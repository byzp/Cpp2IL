using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class NativeFloatingValueCopyTests
{
    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    [TestCase(false, true, true)]
    [TestCase(true, true, true)]
    public void ScalarFloatingRegistersSupplyAllOriginalValueBitsWithoutNumericConversion(bool single, bool call, bool byref)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = new InjectedTypeAnalysisContext(app.AssembliesByName["Assembly-CSharp"], "Tests", "Bits",
            app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType"),
            R.TypeAttributes.Public | R.TypeAttributes.Sealed | R.TypeAttributes.SequentialLayout);
        var low = value.InjectFieldContext("Low", app.SystemTypes.SystemUInt32Type, R.FieldAttributes.Public); low.Offset = 0;
        if (!single) { var high = value.InjectFieldContext("High", app.SystemTypes.SystemUInt32Type, R.FieldAttributes.Public); high.Offset = 4; }
        var assembly = new AssemblyDefinition("FloatingValue" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FloatingValue.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Bits", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
        foreach (var field in value.Fields)
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.UInt32);
            model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var integer = single ? app.SystemTypes.SystemUInt32Type : app.SystemTypes.SystemUInt64Type;
        var integerSignature = single ? module.CorLibTypeFactory.UInt32 : module.CorLibTypeFactory.UInt64;
        var target = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", integer,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [byref ? new ByRefTypeAnalysisContext(value) : value]);
        var observe = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(integerSignature, [byref ? model.ToTypeSignature().MakeByReferenceType() : model.ToTypeSignature()])); owner.Methods.Add(observe); target.PutExtraData("AsmResolverMethod", observe);
        observe.CilMethodBody = new CilMethodBody();
        if (byref) observe.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        else observe.CilMethodBody.Instructions.Add(CilOpCodes.Ldarga_S, observe.Parameters[0]);
        observe.CilMethodBody.Instructions.Add(single ? CilOpCodes.Ldind_U4 : CilOpCodes.Ldind_I8); observe.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var floating = single ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType;
        var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", call ? integer : value,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [pointer, app.SystemTypes.SystemInt64Type, floating]);
        var emittedRun = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(call ? integerSignature : model.ToTypeSignature(), [pointer.ToTypeSignature(), module.CorLibTypeFactory.Int64, single ? module.CorLibTypeFactory.Single : module.CorLibTypeFactory.Double]));
        owner.Methods.Add(emittedRun);
        byte[] program;
        if (call)
        {
            var head = Convert.FromHexString(byref
                ? single ? "4883ec28f30f11542420488d4c2420" : "4883ec28f20f11542420488d4c2420"
                : single ? "4883ec28660f7ed1" : "4883ec2866480f7ed1");
            program = head.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(128 - head.Length - 5)).Concat(Convert.FromHexString("4883c428c3")).ToArray();
        }
        else program = Convert.FromHexString(single ? "660f7ed0c3" : "66480f7ed0c3");
        app.MethodsByAddress[128] = [target];
        try { NativeReturnBufferMethodTests.Lift(context, program); }
        finally { app.MethodsByAddress.Remove(128); }
        IlGenerator.GenerateIl(context, emittedRun);
        Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var original = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(original);
        var nativeBytes = call ? program.Concat(Enumerable.Repeat((byte)0x90, 128 - program.Length))
            .Concat(Convert.FromHexString(byref ? single ? "8b01c3" : "488b01c3" : single ? "89c8c3" : "4889c8c3")).ToArray() : program;
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes, floating: true);
        var nativeSingle = single ? Marshal.GetDelegateForFunctionPointer<SingleCall>(cpu.Address) : null;
        var nativeDouble = !single ? Marshal.GetDelegateForFunctionPointer<DoubleCall>(cpu.Address) : null;
        ulong[] patterns = single ? [0, 1, 0x80000000, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 0xffffffff]
            : [0, 1, 0x8000000000000000, 0x3ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0x7ff0123456789abc, ulong.MaxValue, 0x123456789abcdef0];
        foreach (var image in new[] { original, rebuilt })
        {
            var run = R.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var bits in patterns)
            {
                object input = single ? (object)BitConverter.Int32BitsToSingle(unchecked((int)bits)) : BitConverter.Int64BitsToDouble(unchecked((long)bits));
                var expected = single ? nativeSingle!(null, 0, (float)input) : nativeDouble!(null, 0, (double)input);
                Assert.That(expected, Is.EqualTo(bits));
                var result = run.Invoke(null, [R.Pointer.Box(null, typeof(byte*)), 0L, input])!;
                var actual = call ? single ? (uint)result : (ulong)result
                    : (uint)result.GetType().GetField("Low")!.GetValue(result)!
                        | (single ? 0 : (ulong)(uint)result.GetType().GetField("High")!.GetValue(result)! << 32);
                Assert.That(actual, Is.EqualTo(expected));
            }
        }
    }

    [TestCase("width")]
    [TestCase("references")]
    [TestCase("padding")]
    [TestCase("field order")]
    public void UndefinedOrUnprovenValueBytesCannotBeFilledFromAFloatingScalar(string mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = new InjectedTypeAnalysisContext(app.AssembliesByName["Assembly-CSharp"], "Tests", "Bits",
            app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ValueType"),
            R.TypeAttributes.Public | R.TypeAttributes.Sealed | R.TypeAttributes.SequentialLayout);
        var first = value.InjectFieldContext("First", mismatch == "references" ? app.SystemTypes.SystemObjectType
            : mismatch == "padding" ? app.SystemTypes.SystemByteType : app.SystemTypes.SystemUInt32Type, R.FieldAttributes.Public);
        first.Offset = 0;
        if (mismatch != "references") { var second = value.InjectFieldContext("Second", app.SystemTypes.SystemUInt32Type, R.FieldAttributes.Public); second.Offset = 4; }
        var module = new ModuleDefinition("InvalidFloatingValue.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var model = new TypeDefinition("Tests", "Bits", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); value.PutExtraData("AsmResolverType", model);
        foreach (var field in value.Fields)
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            model.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        }
        if (mismatch == "field order") { var field = model.Fields[0]; model.Fields.Remove(field); model.Fields.Add(field); }
        var floating = mismatch == "width" ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType;
        var input = new LocalVariable("input", new Register(null, "xmm0"), floating) { ParameterIndex = 0 };
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", value,
            R.MethodAttributes.Public | R.MethodAttributes.Static, [floating])
        { Locals = [input], ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return, input)]) };
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(model.ToTypeSignature(), [floating.ToTypeSignature()])); owner.Methods.Add(method);
        Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>());
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate uint SingleCall(byte* unused, long ignored, float input);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong DoubleCall(byte* unused, long ignored, double input);
}
