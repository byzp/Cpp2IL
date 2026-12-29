using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeValueStorageViewTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void DifferentReferenceFreeViewsShareTheirOriginalAddressAndWritesBeforeAValueCopy(bool instance)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var small = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var large = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Quaternion")!;
        var assembly = new AssemblyDefinition("StorageViews" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("StorageViews.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        TypeDefinition Model(TypeAnalysisContext type, string name)
        {
            var model = new TypeDefinition("Tests", name, A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); type.PutExtraData("AsmResolverType", model);
            foreach (var field in type.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset))
            {
                var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
                model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
            }
            return model;
        }
        var smallModel = Model(small, "Small"); var largeModel = Model(large, "Large");
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var same = new InjectedMethodAnalysisContext(instance ? small : app.SystemTypes.SystemObjectType, "MutateAndCompare", app.SystemTypes.SystemBooleanType,
            R.MethodAttributes.Public | (instance ? 0 : R.MethodAttributes.Static), instance
                ? [new ByRefTypeAnalysisContext(large)] : [new ByRefTypeAnalysisContext(small), new ByRefTypeAnalysisContext(large)]);
        var emittedSame = new MethodDefinition("MutateAndCompare", A.MethodAttributes.Public | (instance ? 0 : A.MethodAttributes.Static), instance
            ? MethodSignature.CreateInstance(module.CorLibTypeFactory.Boolean, [largeModel.ToTypeSignature().MakeByReferenceType()])
            : MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean, [smallModel.ToTypeSignature().MakeByReferenceType(), largeModel.ToTypeSignature().MakeByReferenceType()]));
        (instance ? smallModel : owner).Methods.Add(emittedSame); same.PutExtraData("AsmResolverMethod", emittedSame); emittedSame.CilMethodBody = new CilMethodBody();
        var il = emittedSame.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4, 0x3f800001); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ceq); il.Add(CilOpCodes.Ret);
        var observe = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [large]);
        var emittedObserve = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [largeModel.ToTypeSignature()])); owner.Methods.Add(emittedObserve); observe.PutExtraData("AsmResolverMethod", emittedObserve);
        emittedObserve.CilMethodBody = new CilMethodBody(); il = emittedObserve.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarga_S, emittedObserve.Parameters[0]); il.Add(CilOpCodes.Ldind_I8);
        il.Add(CilOpCodes.Ldarga_S, emittedObserve.Parameters[0]); il.Add(CilOpCodes.Ldc_I4_8); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ldind_I8); il.Add(CilOpCodes.Xor); il.Add(CilOpCodes.Ret);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [large]);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.UInt64, [largeModel.ToTypeSignature()])); owner.Methods.Add(run);
        var head = Convert.FromHexString("534883ec404889cbf30f6f03f30f7f442420488d4c2420488d542420");
        var first = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5)).ToArray();
        var secondHead = Convert.FromHexString("85c07410488d4c2420");
        var second = secondHead.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - first.Length - secondHead.Length - 5)).ToArray();
        var program = first.Concat(second).Concat(Convert.FromHexString("4883c4405bc331c04883c4405bc3")).ToArray();
        app.MethodsByAddress[128] = [same]; app.MethodsByAddress[256] = [observe];
        try { NativeReturnBufferMethodTests.Lift(caller, program); IlGenerator.GenerateIl(caller, run); }
        finally { app.MethodsByAddress.Remove(128); app.MethodsByAddress.Remove(256); }
        Assert.That(caller.AnalysisWarnings, Is.Empty); Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var original = MetadataInitializationFlagRecoveryTests.Serialize(assembly); var rebuilt = NativeScalarStackStorageTests.Recompile(original);
        var sameBytes = Convert.FromHexString("c7010100803f4839d10f94c00fb6c0c3");
        var nativeBytes = program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Length)).Concat(sameBytes)
            .Concat(Enumerable.Repeat((byte)0x90, 256 - 128 - sameBytes.Length)).Concat(Convert.FromHexString("488b0148334108c3")).ToArray();
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        var storage = Marshal.AllocHGlobal(16);
        try
        {
            uint[] patterns = [0, 1, uint.MaxValue, 0x80000000, 0x3f800000, 0x7f800000, 0x7fc12345, 0x7f812345];
            foreach (var image in new[] { original, rebuilt })
            {
                var loaded = R.Assembly.Load(image); var largeType = loaded.GetType("Tests.Large")!; var call = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var fields = large.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
                foreach (var pattern in patterns)
                {
                    uint[] bits = [pattern, pattern ^ 0x12345678, pattern ^ 0x9abcdef0, pattern ^ 0xfedcba98];
                    var value = Activator.CreateInstance(largeType)!;
                    for (var index = 0; index < 4; index++)
                    {
                        Marshal.WriteInt32(storage, index * 4, unchecked((int)bits[index]));
                        largeType.GetField(fields[index].Name)!.SetValue(value, BitConverter.Int32BitsToSingle(unchecked((int)bits[index])));
                    }
                    var expected = native(storage);
                    Assert.That(expected, Is.EqualTo((0x3f800001UL | (ulong)bits[1] << 32) ^ (bits[2] | (ulong)bits[3] << 32)));
                    Assert.That(call.Invoke(null, [value]), Is.EqualTo(expected));
                    for (var index = 0; index < 4; index++) Assert.That(unchecked((uint)Marshal.ReadInt32(storage, index * 4)), Is.EqualTo(bits[index]));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("uninitialized")]
    [TestCase("references")]
    [TestCase("bounds")]
    [TestCase("layout")]
    public void ViewsCannotUseUndefinedBytesReferencesOrUnprovedStorageLayouts(string mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var small = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var large = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Quaternion")!;
        var source = mismatch == "bounds" ? small : large;
        TypeAnalysisContext view = mismatch == "bounds" ? large : small;
        if (mismatch is "references" or "layout")
        {
            var custom = new InjectedTypeAnalysisContext(app.AssembliesByName["Assembly-CSharp"], "Tests", "View",
                app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType"), R.TypeAttributes.Public | R.TypeAttributes.ExplicitLayout);
            var first = custom.InjectFieldContext("First", mismatch == "references" ? app.SystemTypes.SystemObjectType : app.SystemTypes.SystemSingleType, R.FieldAttributes.Public); first.Offset = 0;
            var second = custom.InjectFieldContext("Second", mismatch == "references" ? app.SystemTypes.SystemUInt64Type : app.SystemTypes.SystemSingleType, R.FieldAttributes.Public); second.Offset = mismatch == "references" ? 8 : 0;
            if (mismatch == "layout") { var last = custom.InjectFieldContext("Last", app.SystemTypes.SystemSingleType, R.FieldAttributes.Public); last.Offset = 8; }
            view = custom;
        }
        var input = new Register(null, "rcx"); var result = new Register(null, "rax");
        var observer = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "UseView", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [new ByRefTypeAnalysisContext(view)]);
        var copied = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "UseValue", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [source]);
        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.Move, new StackOffset(-32) { WidthBits = 64 }, new Immediate(1)),
        };
        if (mismatch != "uninitialized") instructions.Add(new Instruction(1, OpCode.Move, new StackOffset(-24) { WidthBits = 32 }, new Immediate(2)));
        if (mismatch is not ("uninitialized" or "bounds")) instructions.Add(new Instruction(2, OpCode.Move, new StackOffset(-20) { WidthBits = 32 }, new Immediate(3)));
        instructions.Add(new Instruction(3, OpCode.Move, input, new AddressOf(new StackOffset(-32))));
        instructions.Add(new Instruction(4, OpCode.CallVoid, observer, input));
        instructions.Add(new Instruction(5, OpCode.Move, new StackOffset(-32) { WidthBits = 64 }, new Immediate(4)));
        instructions.Add(new Instruction(6, OpCode.Move, new StackOffset(-24) { WidthBits = 32 }, new Immediate(5)));
        if (mismatch != "bounds") instructions.Add(new Instruction(7, OpCode.Move, new StackOffset(-20) { WidthBits = 32 }, new Immediate(6)));
        instructions.Add(new Instruction(8, OpCode.Call, copied, result, new AddressOf(new StackOffset(-32))));
        instructions.Add(new Instruction(9, OpCode.Return, result));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        Assert.That(() => NativeStackValueArguments.Bind(context), Throws.TypeOf<DecompilerException>());
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AValueCopyCannotShareItsCallStorageWithAReferenceOrReceiverView(bool instance)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var small = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var large = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Quaternion")!;
        var callee = new InjectedMethodAnalysisContext(instance ? small : app.SystemTypes.SystemObjectType, "UseAliasedValue",
            app.SystemTypes.SystemUInt64Type, R.MethodAttributes.Public | (instance ? 0 : R.MethodAttributes.Static),
            instance ? [large] : [new ByRefTypeAnalysisContext(small), large]);
        var address = new Register(null, "rcx"); var result = new Register(null, "rax");
        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.Move, new StackOffset(-32) { WidthBits = 64 }, new Immediate(1)),
            new(1, OpCode.Move, new StackOffset(-24) { WidthBits = 64 }, new Immediate(2)),
            new(2, OpCode.Move, address, new AddressOf(new StackOffset(-32))),
            new(3, OpCode.Call, callee, result, address, address),
            new(4, OpCode.Return, result),
        };
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemUInt64Type,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        Assert.That(() => NativeStackValueArguments.Bind(caller), Throws.TypeOf<DecompilerException>()
            .With.Message.Contains("Native value argument aliases a managed reference"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AReferenceViewKeepsTheStorageEscapedForReturnBufferInitialization(bool earlierCall)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var small = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var large = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Quaternion")!;
        var callee = app.AllTypes.SelectMany(type => type.Methods).FirstOrDefault(method => method.UnderlyingPointer != 0
            && ReferenceEquals(method.ReturnType, large)
            && X86ReturnBufferEntryOverwrite.OverwritesAllBytes(method, Iced.Intel.Register.RCX, 16));
        Assert.That(callee, Is.Not.Null, "the fixture must provide a proved complete native overwrite");
        var storage = new Register(null, "native_stack_buffer_view") { IsStorage = true, LocalStorageSizeBytes = 16 };
        var types = new System.Collections.Generic.Dictionary<string, TypeAnalysisContext> { [storage.Name] = large };
        var view = new AddressOf(new MemoryOperand(storage)
            { IsLocalStorage = true, IsWholeValue = true, ValueViewType = small, WidthBits = 96 });
        var result = new Register(null, "rax");
        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.Move, new MemoryOperand(storage) { IsLocalStorage = true, WidthBits = 64 }, new Immediate(1)),
            new(1, OpCode.Move, new MemoryOperand(storage, addend: 8) { IsLocalStorage = true, WidthBits = 32 }, new Immediate(2)),
        };
        if (earlierCall) instructions.Add(new Instruction(2, OpCode.CallVoid, new Immediate(0x1234), view));
        instructions.Add(new Instruction(3, OpCode.Call, callee!, result, new AddressOf(storage)) { HasNativeReturnBuffer = true });
        instructions.Add(new Instruction(4, OpCode.Return));
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            R.MethodAttributes.Public | R.MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        if (!earlierCall)
        {
            Assert.DoesNotThrow(() => NativeReturnBufferInitialization.Verify(caller, types));
            instructions[2].SetOperands(callee!, result, view, new AddressOf(storage));
        }
        Assert.That(() => NativeReturnBufferInitialization.Verify(caller, types), Throws.TypeOf<DecompilerException>()
            .With.Message.Contains("uninitialized return-buffer byte"));
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeCall(IntPtr input);
}
