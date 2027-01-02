using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using LibCpp2IL.BinaryStructures;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeAffineArrayAccessTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase("int", false)]
    [TestCase("long", false)]
    [TestCase("string", false)]
    [TestCase("int", true)]
    [TestCase("long", true)]
    [TestCase("string", true)]
    [TestCase("object", true)]
    [TestCase("generic", true)]
    public void CheckedOutlinedStoresKeepElementsIdentityAndFailurePaths(string kind, bool allocate)
    {
        var fixture = Fixture(kind, allocate);
        ArrayRecovery.Run(fixture.Context);
        Assert.That(fixture.Store.Destination, Is.TypeOf<ArrayAccess>());
        DeadCodeEliminator.Run(fixture.Context);
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var cil = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([fixture.Assembly], [cil])[0];
        var runtimeType = kind == "int" ? typeof(int) : kind == "long" ? typeof(long) : kind == "string" ? typeof(string) : typeof(object);
        object?[] values = kind == "int" ? [0, -1, int.MinValue, int.MaxValue, 1234567]
            : kind == "long" ? [0L, -1L, long.MinValue, long.MaxValue, 0x123456789ABCDEFL]
            : kind == "string" ? [null, new string(['x', 'y'])] : [null, new object(), new string(['z'])];
        foreach (var image in new[] { cil, source })
        {
            var run = Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            if (kind == "generic") run = run.MakeGenericMethod(runtimeType);
            foreach (var length in new[] { 0, 1, 4 })
            foreach (var index in new[] { -1, 0, 1, 3, 4, int.MinValue, int.MaxValue })
            foreach (var value in values)
            {
                var array = Array.CreateInstance(runtimeType, length);
                var result = run.Invoke(null, [allocate ? length : array, index, value]);
                var valid = (uint)index < (uint)length;
                if (allocate)
                {
                    var created = (Array)result!;
                    Assert.That(created.Length, Is.EqualTo(length));
                    Assert.That(created, Is.Not.SameAs(run.Invoke(null, [length, index, value])));
                    array = created;
                }
                else Assert.That(result, Is.EqualTo(valid ? 7 : -101));
                GC.Collect(); GC.WaitForPendingFinalizers();
                for (var slot = 0; slot < length; slot++)
                {
                    var expected = valid && slot == index ? value : runtimeType.IsValueType ? Activator.CreateInstance(runtimeType) : null;
                    if (runtimeType.IsValueType) Assert.That(array.GetValue(slot), Is.EqualTo(expected));
                    else Assert.That(array.GetValue(slot), Is.SameAs(expected));
                }
            }
            if (!allocate) Assert.That(run.Invoke(null, [null, 0, values.Last()]), Is.EqualTo(-102));
        }
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64) return;
        // Independent Win64 instructions execute the same checked outlined
        // address against an unmanaged array layout. Managed reference identity
        // and GC rooting are checked separately above on the actual CLR arrays.
        using var cpu = new X86PointerMemoryTests.NativeProgram(NativeBody(fixture.Width));
        var native = Marshal.GetDelegateForFunctionPointer<NativeWrite>(cpu.Address);
        var storage = Marshal.AllocHGlobal(32 + 4 * fixture.Width / 8);
        try
        {
            foreach (var index in new[] { -1, 0, 1, 3, 4, int.MinValue, int.MaxValue })
            foreach (var value in new[] { 0L, -1L, 0x123456789ABCDEFL })
            {
                for (var offset = 0; offset < 32 + 4 * fixture.Width / 8; offset += 4) Marshal.WriteInt32(storage, offset, 0);
                Marshal.WriteInt64(storage, 24, 4);
                Assert.That(native(storage, index, value), Is.EqualTo((uint)index < 4 ? 7 : -101));
                for (var slot = 0; slot < 4; slot++)
                {
                    var expected = slot == index ? value : 0;
                    if (fixture.Width == 32) Assert.That(Marshal.ReadInt32(storage, 32 + 4 * slot), Is.EqualTo(unchecked((int)expected)));
                    else Assert.That(Marshal.ReadInt64(storage, 32 + 8 * slot), Is.EqualTo(expected));
                }
                Assert.That(Marshal.ReadInt64(storage, 24), Is.EqualTo(4));
            }
            Assert.That(native(IntPtr.Zero, 0, 7), Is.EqualTo(-102));
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("missing bounds")]
    [TestCase("wrong stride")]
    [TestCase("wrong header")]
    [TestCase("partial width")]
    [TestCase("floating access")]
    [TestCase("floating element")]
    [TestCase("floating value")]
    [TestCase("alignment")]
    [TestCase("changed index")]
    [TestCase("changed array")]
    [TestCase("escaped index")]
    [TestCase("escaped array")]
    [TestCase("multiple addresses")]
    [TestCase("future address")]
    [TestCase("real load")]
    [TestCase("narrow arithmetic")]
    [TestCase("wide unchecked index")]
    [TestCase("covariance")]
    [TestCase("future allocation")]
    [TestCase("unconstrained generic")]
    [TestCase("overflow")]
    public void UnprovenAddressesAndStorageKeepTheNativeStoreVisible(string reason)
    {
        var fixture = Fixture(reason is "covariance" or "future allocation" ? "object" : reason == "unconstrained generic" ? "generic" : "long", reason == "future allocation");
        var graph = fixture.Context.ControlFlowGraph!; var store = fixture.Store; var original = store.Operands[0];
        var memory = (MemoryOperand)original; var pointer = (LocalVariable)memory.Base!;
        var address = graph.Instructions.Single(instruction => ReferenceEquals(instruction.Destination, pointer));
        var product = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.Multiply);
        var shifted = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.Add && !ReferenceEquals(instruction, address));
        var block = graph.FindBlockByInstruction(store)!;
        var array = (LocalVariable)address.Operands[1];
        var index = (LocalVariable)shifted.Operands[1];
        var predicate = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.IntegerCompareFlag);
        if (reason == "missing bounds") predicate.SetOperand(4, new Immediate((int)IntegerFlag.Zero));
        if (reason == "wrong stride") product.SetOperand(2, new Immediate(4));
        if (reason == "wrong header") shifted.SetOperand(2, new Immediate(3));
        if (reason == "partial width") memory.WidthBits = 32;
        if (reason == "floating access") memory.IsFloatingPoint = true;
        if (reason == "alignment") memory.RequiredAlignment = 8;
        if (reason is "partial width" or "floating access" or "alignment") { store.SetOperand(0, memory); original = store.Operands[0]; }
        if (reason == "floating element") array.Type = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemDoubleType);
        if (reason == "floating value") ((LocalVariable)store.Operands[1]).Type = app.SystemTypes.SystemDoubleType;
        if (reason is "changed index" or "changed array")
            block.Instructions.Insert(block.Instructions.IndexOf(store), new Instruction(-1, OpCode.Move,
                reason == "changed index" ? index : array, new Immediate(0)));
        if (reason is "escaped index" or "escaped array")
            block.Instructions.Insert(block.Instructions.IndexOf(store), new Instruction(-1, OpCode.Move,
                new LocalVariable("escaped", new Register(null, "escaped")), new AddressOf(reason == "escaped index" ? index : array)));
        if (reason == "multiple addresses") block.Instructions.Insert(block.Instructions.IndexOf(store), new Instruction(-1, OpCode.Move, pointer, new Immediate(0)));
        if (reason == "future address") { block.Instructions.Remove(address); block.Instructions.Insert(block.Instructions.IndexOf(store) + 1, address); }
        if (reason == "real load") { address.OpCode = OpCode.Move; address.SetOperands(pointer, new MemoryOperand(array, addend: 32) { WidthBits = 64 }); }
        if (reason == "narrow arithmetic") ((LocalVariable)shifted.Destination!).Type = app.SystemTypes.SystemInt32Type;
        if (reason == "wide unchecked index") graph.Instructions.Single(instruction => instruction.OpCode == OpCode.IntegerExtract).SetOperand(2, new Immediate(64));
        if (reason == "unconstrained generic") fixture.Context.GenericParameters[0].Attributes = GenericParameterAttributes.None;
        if (reason == "overflow") { shifted.SetOperand(2, new Immediate(long.MaxValue)); product.SetOperand(2, new Immediate(8)); }
        if (reason == "future allocation")
        {
            var allocation = graph.Instructions.Single(instruction => instruction.OpCode == OpCode.NewArr);
            graph.FindBlockByInstruction(allocation)!.Instructions.Remove(allocation);
            block.Instructions.Insert(block.Instructions.IndexOf(store) + 1, allocation);
        }
        ArrayRecovery.Run(fixture.Context);
        Assert.That(store.Operands[0], Is.SameAs(original));
    }

    [TestCase("insert32")]
    [TestCase("insert64")]
    [TestCase("extract32 unsigned")]
    [TestCase("extract32 signed")]
    [TestCase("extract64")]
    public void ArrayLengthBitOperationsRetainTheCheckedStore(string form)
    {
        var fixture = Fixture("long", false);
        var length = fixture.Context.ControlFlowGraph!.Instructions.Single(instruction => instruction is { OpCode: OpCode.Move, Operands: [_, ArrayLength] });
        ((LocalVariable)length.Destination!).Type = app.SystemTypes.SystemInt64Type;
        var arrayLength = length.Operands[1];
        var width = form.Contains("64") ? 64 : 32;
        if (form.StartsWith("insert", StringComparison.Ordinal))
        {
            length.OpCode = OpCode.IntegerInsert;
            length.SetOperands(length.Operands[0], new Immediate(long.MinValue), arrayLength, new Immediate(width), new Immediate(0));
        }
        else
        {
            length.OpCode = OpCode.IntegerExtract;
            length.SetOperands(length.Operands[0], arrayLength, new Immediate(width), new Immediate(0), new Immediate(form.EndsWith(" signed", StringComparison.Ordinal) ? 1 : 0));
        }
        ArrayRecovery.Run(fixture.Context);
        Assert.That(fixture.Store.Destination, Is.TypeOf<ArrayAccess>());
        DeadCodeEliminator.Run(fixture.Context);
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var cil = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([fixture.Assembly], [cil])[0];
        foreach (var image in new[] { cil, source })
        {
            var run = Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var size in new[] { 0, 1, 4 })
            foreach (var index in new[] { -1, 0, 3, 4, int.MinValue, int.MaxValue })
            foreach (var value in new[] { 0L, -1L, long.MinValue, long.MaxValue })
            {
                var array = new long[size];
                Assert.That(run.Invoke(null, [array, index, value]), Is.EqualTo((uint)index < size ? 7 : -101));
                for (var slot = 0; slot < size; slot++) Assert.That(array[slot], Is.EqualTo(slot == index ? value : 0));
            }
            Assert.That(run.Invoke(null, [null, 0, 7L]), Is.EqualTo(-102));
        }
    }

    [TestCase(16, 0)]
    [TestCase(32, 8)]
    [TestCase(64, 8)]
    public void PartialLengthBitsCannotProveAnElementBound(int width, int position)
    {
        var fixture = Fixture("long", false);
        var length = fixture.Context.ControlFlowGraph!.Instructions.Single(instruction => instruction is { OpCode: OpCode.Move, Operands: [_, ArrayLength] });
        ((LocalVariable)length.Destination!).Type = app.SystemTypes.SystemInt64Type;
        var value = length.Operands[1];
        length.OpCode = OpCode.IntegerExtract;
        length.SetOperands(length.Operands[0], value, new Immediate(width), new Immediate(position), new Immediate(0));
        var original = fixture.Store.Operands[0];
        ArrayRecovery.Run(fixture.Context);
        Assert.That(fixture.Store.Operands[0], Is.SameAs(original));
    }

    private (AssemblyDefinition Assembly, MethodDefinition Method, MethodAnalysisContext Context, Instruction Store, int Width) Fixture(string kind, bool allocate)
    {
        var element = kind == "int" ? app.SystemTypes.SystemInt32Type : kind == "long" ? app.SystemTypes.SystemInt64Type
            : kind == "string" ? app.SystemTypes.SystemStringType : app.SystemTypes.SystemObjectType;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, []);
        if (kind == "generic")
        {
            var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.ReferenceTypeConstraint, context);
            context.GenericParameters.Add(parameter); element = parameter;
        }
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var input = new LocalVariable("input", new Register(null, "input"), allocate ? app.SystemTypes.SystemInt32Type : arrayType) { ParameterIndex = 0 };
        var array = allocate ? new LocalVariable("array", new Register(null, "array"), arrayType) : input;
        var index = new LocalVariable("index", new Register(null, "index"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 1 };
        var value = new LocalVariable("value", new Register(null, "value"), element) { ParameterIndex = 2 };
        var length = new LocalVariable("length", new Register(null, "length"), app.SystemTypes.SystemInt32Type);
        var wide = new LocalVariable("wide", new Register(null, "wide"), app.SystemTypes.SystemInt64Type);
        var shifted = new LocalVariable("shifted", new Register(null, "shifted"), app.SystemTypes.SystemInt64Type);
        var offset = new LocalVariable("offset", new Register(null, "offset"), app.SystemTypes.SystemInt64Type);
        var pointer = new LocalVariable("pointer", new Register(null, "pointer"), app.SystemTypes.SystemInt64Type);
        var isNull = new LocalVariable("isNull", new Register(null, "isNull"), app.SystemTypes.SystemBooleanType);
        var valid = new LocalVariable("valid", new Register(null, "valid"), app.SystemTypes.SystemBooleanType);
        var width = kind == "int" ? 32 : 64;
        var store = new Instruction(10, OpCode.Move, new MemoryOperand(pointer) { WidthBits = width }, value);
        var success = new Instruction(6, OpCode.Nop);
        var nil = new Instruction(12, OpCode.Return, allocate ? array : new Immediate(-102));
        var program = new List<Instruction>();
        if (allocate) program.Add(new Instruction(-1, OpCode.NewArr, array, arrayType, input, new Immediate(64)));
        program.AddRange([new(0, OpCode.CheckEqual, isNull, array, new Immediate(0)), new(1, OpCode.ConditionalJump, nil, isNull),
            new(2, OpCode.Move, length, new ArrayLength(array)), new(3, OpCode.IntegerExtract, wide, index, new Immediate(32), new Immediate(0), new Immediate(1)),
            new(4, OpCode.IntegerCompareFlag, valid, index, length, new Immediate(32), new Immediate((int)IntegerFlag.Carry)),
            new(5, OpCode.ConditionalJump, success, valid), new(6, OpCode.Return, allocate ? array : new Immediate(-101)), success,
            new(7, OpCode.Add, shifted, wide, new Immediate(32 / (width / 8))), new(8, OpCode.Multiply, offset, shifted, new Immediate(width / 8)),
            new(9, OpCode.Add, pointer, array, offset), store, new(11, OpCode.Return, allocate ? array : new Immediate(7)), nil]);
        context.ControlFlowGraph = new ISILControlFlowGraph(program);
        context.ParameterLocals = [input, index, value];
        context.Locals = new[] { input, array, index, value, length, wide, shifted, offset, pointer, isNull, valid }.Distinct().ToList();
        context.OverrideReturnType = allocate ? arrayType : app.SystemTypes.SystemInt32Type;
        var assembly = new AssemblyDefinition("AffineArray" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("AffineArray.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        TypeSignature signature = kind == "int" ? module.CorLibTypeFactory.Int32 : kind == "long" ? module.CorLibTypeFactory.Int64
            : kind == "string" ? module.CorLibTypeFactory.String : kind == "generic" ? new GenericParameterSignature(GenericParameterType.Method, 0) : module.CorLibTypeFactory.Object;
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(allocate ? new SzArrayTypeSignature(signature) : module.CorLibTypeFactory.Int32,
                kind == "generic" ? 1 : 0, [allocate ? module.CorLibTypeFactory.Int32 : new SzArrayTypeSignature(signature), module.CorLibTypeFactory.Int32, signature]));
        type.Methods.Add(method);
        if (kind == "generic") method.GenericParameters.Add(new GenericParameter("T", A.GenericParameterAttributes.ReferenceTypeConstraint));
        return (assembly, method, context, store, width);
    }

    private static byte[] NativeBody(int width)
    {
        var bytes = Convert.FromHexString("4885C974003B511873004863C24C8D48" + (width == 32 ? "08" : "04")
            + (width == 32 ? "4E8D0C89458901" : "4E8D0CC94D8901") + "B807000000C3B89BFFFFFFC3B89AFFFFFFC3");
        bytes[4] = (byte)(bytes.Length - 6 - 5);
        bytes[9] = (byte)(bytes.Length - 12 - 10);
        return bytes;
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeWrite(IntPtr array, int index, long value);
}
