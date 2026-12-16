using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class MethodInfoCallRecoveryTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AMethodInfoArgumentDoesNotIdentifyAnUnrelatedNativeHelper(bool copied)
    {
        RequireNativeHost();
        using var helper = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("FF01B80D000000C3"));
        using var targetBody = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("B82A000000C3"));
        var counter = 0;
        var native = Marshal.GetDelegateForFunctionPointer<NativeHelper>(helper.Address);
        Assert.That(native(&counter), Is.EqualTo(13));
        Assert.That(counter, Is.EqualTo(1), "this helper consumes the metadata pointer as data");
        var target = new NativeMethod(app, (ulong)targetBody.Address, false);
        var metadata = new RuntimeMethodInfoAnalysisContext(target, target.DeclaringType!.DeclaringAssembly);
        var local = new LocalVariable("info", new Register(null, "rcx"), metadata);
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(1, OpCode.Call, new Immediate(helper.Address.ToInt64()), result, copied ? local : metadata);
        var context = Caller([new Instruction(0, OpCode.Move, local, metadata), call, new Instruction(2, OpCode.Return, result)]);
        app.MethodsByAddress.Remove((ulong)helper.Address);
        var before = call.Operands.ToArray();
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(context), Is.False);
        Assert.That(call.Operands, Is.EqualTo(before), "replacing this call would lose the helper's result and mutation");
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void AnOrdinaryArgumentOrADifferentHiddenMethodInfoDoesNotDisambiguateTheCallee(bool mapped, bool differentHidden)
    {
        const ulong address = 0x123456700;
        var target = new NativeMethod(app, address, true);
        var metadata = new RuntimeMethodInfoAnalysisContext(target, target.DeclaringType!.DeclaringAssembly);
        var other = new NativeMethod(app, address + 16, false);
        IOperand hidden = differentHidden ? new RuntimeMethodInfoAnalysisContext(other, other.DeclaringType!.DeclaringAssembly) : new Immediate(0);
        var result = new LocalVariable("result", new Register(null, "rax"));
        var call = new Instruction(0, OpCode.Call, new Immediate((long)address), result, metadata, hidden);
        if (mapped) app.MethodsByAddress[address] = [target, other]; else app.MethodsByAddress.Remove(address);
        var before = call.Operands.ToArray();
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(Caller([call, new Instruction(1, OpCode.Return, result)])), Is.False);
        Assert.That(call.Operands, Is.EqualTo(before));
        app.MethodsByAddress.Remove(address);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AZeroCallTargetCannotBecomeAMethodFromTheZeroAddressBucket(bool mapped)
    {
        var target = new NativeMethod(app, 0, true);
        var metadata = new RuntimeMethodInfoAnalysisContext(target, target.DeclaringType!.DeclaringAssembly);
        var result = new LocalVariable("result", new Register(null, "rax"));
        var call = new Instruction(0, OpCode.Call, new Immediate(0), result, new Immediate(7), metadata);
        app.MethodsByAddress.TryGetValue(0, out var previous);
        if (mapped) app.MethodsByAddress[0] = [target, new NativeMethod(app, 0, true)];
        else app.MethodsByAddress.Remove(0);
        try
        {
            var before = call.Operands.ToArray();
            Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(Caller([call, new Instruction(1, OpCode.Return, result)])), Is.False);
            Assert.That(call.Operands, Is.EqualTo(before));
        }
        finally
        {
            if (previous != null) app.MethodsByAddress[0] = previous;
            else app.MethodsByAddress.Remove(0);
        }
    }

    [Test]
    public void AnExactRecursiveTargetDoesNotRequireAnAddressMapEntry()
    {
        var target = new NativeMethod(app, 0x123456789, true);
        var metadata = new RuntimeMethodInfoAnalysisContext(target, target.DeclaringType!.DeclaringAssembly);
        var result = new LocalVariable("result", new Register(null, "rax"));
        var call = new Instruction(0, OpCode.Call, new Immediate((long)target.UnderlyingPointer), result, new Immediate(7), metadata);
        target.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]);
        app.MethodsByAddress.Remove(target.UnderlyingPointer);
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(target), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(target));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ProvenRegisteredTargetsKeepArgumentsAndMatchNativeAndUnchangedRecompiledCSharp(bool mapped)
    {
        RequireNativeHost();
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("8D4107C3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeAdd>(cpu.Address);
        var target = new NativeMethod(app, (ulong)cpu.Address, true);
        var metadata = new RuntimeMethodInfoAnalysisContext(target, target.DeclaringType!.DeclaringAssembly);
        if (mapped) app.MethodsByAddress[target.UnderlyingPointer] = [target, new NativeMethod(app, target.UnderlyingPointer, true)];
        else app.MethodsByAddress.Remove(target.UnderlyingPointer);

        var assembly = new AssemblyDefinition("MethodInfoCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var targetDefinition = new MethodDefinition("Add", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int32]));
        owner.Methods.Add(targetDefinition); targetDefinition.CilMethodBody = new CilMethodBody();
        targetDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        targetDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_7);
        targetDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        targetDefinition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        target.PutExtraData("AsmResolverMethod", targetDefinition);
        var values = new[] { int.MinValue, -7, 0, 1, int.MaxValue };
        for (var index = 0; index < values.Length; index++)
        {
            var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
            var value = new Immediate(values[index]);
            var call = new Instruction(0, OpCode.Call, new Immediate(cpu.Address.ToInt64()), result, value, metadata);
            var context = Caller([call, new Instruction(1, OpCode.Return, result)]); context.Locals = [result];
            Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(context), Is.True);
            Assert.That(call.Operands[0], Is.SameAs(target));
            Assert.That(call.Operands[2], Is.EqualTo(value));
            var method = new MethodDefinition("Run" + index, IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32)); owner.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        using var binary = new MemoryStream(); assembly.WriteManifest(binary);
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(binary.ToArray()));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("MethodInfoSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(root, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        foreach (var loaded in new[] { Assembly.Load(binary.ToArray()), Assembly.Load(output.ToArray()) })
        for (var index = 0; index < values.Length; index++)
            Assert.That(loaded.GetType(owner.FullName)!.GetMethod("Run" + index)!.Invoke(null, null), Is.EqualTo(native(values[index], 0)));
        app.MethodsByAddress.Remove(target.UnderlyingPointer);
    }

    private InjectedMethodAnalysisContext Caller(System.Collections.Generic.List<Instruction> instructions) =>
        new(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph(instructions) };

    private sealed class NativeMethod(ApplicationAnalysisContext app, ulong address, bool parameter)
        : InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Add", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, parameter ? [app.SystemTypes.SystemInt32Type] : [])
    {
        public override ulong UnderlyingPointer => address;
    }

    private static void RequireNativeHost()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeHelper(int* metadata);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeAdd(int value, long metadata);
}
