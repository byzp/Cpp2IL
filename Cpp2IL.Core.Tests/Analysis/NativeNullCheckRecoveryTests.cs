using System;
using System.Collections.Generic;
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
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeNullCheckRecoveryTests
{
    private const string Helper = "48 83 ec 28 48 85 c9 74 05 48 83 c4 28 c3 e8 ed 0f 00 00 cc";

    [Test]
    public void CompleteWrapperProvesItsExactNullPathWithoutChangingNativeInstructions()
    {
        var body = Decode(Hex(Helper), 0x1000);
        var before = body.ToArray();
        Assert.That(X86NullCheckHelpers.FindThrowTarget(body), Is.EqualTo(0x2000));
        Assert.That(body, Is.EqualTo(before));
    }

    [TestCase("74 05", "75 05")]
    [TestCase("74 05", "74 04")]
    [TestCase("48 85 c9", "48 85 d2")]
    [TestCase("48 85 c9", "85 c9")]
    [TestCase("48 83 ec 28", "48 83 ec 20")]
    [TestCase("48 83 c4 28", "48 83 c4 20")]
    [TestCase("48 83 c4 28", "48 ff c2 48 83 c4 28")]
    [TestCase("c3 e8", "c2 08 00 e8")]
    [TestCase("e8 ed", "e9 ed")]
    [TestCase("00 cc", "00 90")]
    [TestCase("48 85 c9", "f3 48 85 c9")]
    public void PartialOrEffectfulWrappersRemainUnresolved(string from, string to)
        => Assert.That(X86NullCheckHelpers.FindThrowTarget(Decode(Hex(Helper.Replace(from, to)), 0x1000)), Is.Zero);

    [TestCase("reference", false, true)]
    [TestCase("reference", true, true)]
    [TestCase("integer", false, false)]
    [TestCase("pointer", false, false)]
    [TestCase("byref", false, false)]
    [TestCase("live result", false, false)]
    [TestCase("wrong register", false, false)]
    [TestCase("buffer", false, false)]
    [TestCase("virtual", false, false)]
    [TestCase("own initializer", false, false)]
    public void CallerMustHaveAnExactReferenceArgumentAndNoObservedNativeResult(string kind, bool voidCall, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var exception = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "ObservedException",
            app.SystemTypes.SystemExceptionType, TypeAttributes.Public);
        var constructor = exception.InjectMethodContext(".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        if (kind == "own initializer") exception.InjectMethodContext(".cctor", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var inputType = kind switch
        {
            "integer" => app.SystemTypes.SystemInt64Type,
            "pointer" => new PointerTypeAnalysisContext(app.SystemTypes.SystemInt32Type),
            "byref" => new ByRefTypeAnalysisContext(app.SystemTypes.SystemObjectType),
            _ => app.SystemTypes.SystemObjectType,
        };
        var argument = new LocalVariable("argument", new Register(null, "rcx"), inputType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var call = new Instruction(0, voidCall ? OpCode.CallVoid : OpCode.Call);
        call.SetOperands(voidCall ? [new Immediate(0x1000), argument] : [new Immediate(0x1000), result, argument]);
        call.NativeArgumentRegisters = [kind == "wrong register" ? "rdx" : "rcx"];
        call.HasNativeReturnBuffer = kind == "buffer";
        call.IsVirtualCall = kind == "virtual";
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, [inputType])
        {
            ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return,
                kind == "live result" ? result : new Immediate(7))]),
        };
        var operands = call.Operands.ToArray();
        NativeNullCheckRecovery.Run(context, _ => constructor);
        Assert.That(call.OpCode == OpCode.NullCheck, Is.EqualTo(expected));
        if (expected) Assert.That(call.Operands, Is.EqualTo(new IOperand[] { argument, constructor }));
        else Assert.That(call.Operands, Is.EqualTo(operands));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void NullBranchKeepsConstructorEffectsAndFailuresInCilAndUnchangedCSharp(bool constructorThrows)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var ownerContext = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "Calls",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var exceptionContext = new InjectedTypeAnalysisContext(app.AssembliesByName["mscorlib"], "Tests", "ObservedException",
            app.SystemTypes.SystemExceptionType, TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var constructor = exceptionContext.InjectMethodContext(".ctor", app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var assembly = new AssemblyDefinition("NullGuard" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.BeforeFieldInit, module.CorLibTypeFactory.Object.Type);
        var observed = new TypeDefinition("Tests", "ObservedException", A.TypeAttributes.Public | A.TypeAttributes.BeforeFieldInit,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Exception"));
        module.TopLevelTypes.Add(owner); module.TopLevelTypes.Add(observed);
        ownerContext.PutExtraData("AsmResolverType", owner); exceptionContext.PutExtraData("AsmResolverType", observed);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        var after = new FieldDefinition("After", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        owner.Fields.Add(count); owner.Fields.Add(after);
        var afterContext = ownerContext.InjectFieldContext("After", app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static);
        afterContext.PutExtraData("AsmResolverField", after);
        var ctor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        observed.Methods.Add(ctor); constructor.PutExtraData("AsmResolverMethod", ctor);
        ctor.CilMethodBody = new CilMethodBody();
        var il = ctor.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldstr, "original constructor message");
        il.Add(CilOpCodes.Call, observed.BaseType!.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String])));
        il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
        if (constructorThrows)
        {
            il.Add(CilOpCodes.Ldstr, "constructor failed");
            il.Add(CilOpCodes.Newobj, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String])));
            il.Add(CilOpCodes.Throw);
        }
        else il.Add(CilOpCodes.Ret);
        var argument = new LocalVariable("argument", new Register(null, "rcx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        var result = new LocalVariable("deadResult", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var call = new Instruction(0, OpCode.Call, new Immediate(0x1000), result, argument) { NativeArgumentRegisters = ["rcx"] };
        var ownerLocal = new LocalVariable("owner", new Register(null, "owner"), ownerContext);
        var context = new InjectedMethodAnalysisContext(ownerContext, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemObjectType])
        {
            Locals = [argument],
            ControlFlowGraph = new ISILControlFlowGraph([call,
                new Instruction(1, OpCode.Move, new FieldReference(afterContext, ownerLocal, 0), new Immediate(1)),
                new Instruction(2, OpCode.Return, new Immediate(7))]),
        };
        var nativeHelper = Decode(Hex(Helper), 0x1000);
        NativeNullCheckRecovery.Run(context, address => address == 0x1000 && X86NullCheckHelpers.FindThrowTarget(nativeHelper) == 0x2000 ? constructor : null);
        DeadCodeEliminator.Run(context);
        Assert.That(context.ControlFlowGraph.Instructions.Contains(call), Is.True);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.NullCheck));
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Object]));
        owner.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var sourceBinary = Recompile(binary);

        // The terminal native test stub unwinds both native frames to the
        // harness. It records the same constructor/abort effects without
        // throwing a managed exception across an unmanaged callback boundary.
        var nativeProgram = NativeProgram(constructorThrows);
        foreach (var image in new[] { binary, sourceBinary })
        {
            var type = Assembly.Load(image).GetType("Tests.Calls")!;
            using var cpu = new X86PointerMemoryTests.NativeProgram(nativeProgram, writableDataSize: 64);
            var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
            foreach (var value in new object?[] { new object(), null, "value", null })
            {
                type.GetField("Count")!.SetValue(null, 0); type.GetField("After")!.SetValue(null, 0);
                Marshal.WriteInt32(cpu.CodeAddress + 0x1000, 0); Marshal.WriteInt32(cpu.CodeAddress + 0x1004, 0);
                var status = native(value == null ? 0 : 1);
                if (value != null) Assert.That(type.GetMethod("Run")!.Invoke(null, [value]), Is.EqualTo(status));
                else
                {
                    var failure = Assert.Throws<TargetInvocationException>(() => type.GetMethod("Run")!.Invoke(null, [value]))!.InnerException!;
                    Assert.That(failure.GetType().Name, Is.EqualTo(constructorThrows ? "InvalidOperationException" : "ObservedException"));
                    Assert.That(failure.Message, Is.EqualTo(constructorThrows ? "constructor failed" : "original constructor message"));
                    Assert.That(status, Is.EqualTo(constructorThrows ? 19 : 17));
                }
                Assert.That(type.GetField("Count")!.GetValue(null), Is.EqualTo(Marshal.ReadInt32(cpu.CodeAddress + 0x1000)));
                Assert.That(type.GetField("After")!.GetValue(null), Is.EqualTo(Marshal.ReadInt32(cpu.CodeAddress + 0x1004)));
            }
        }
    }

    private static byte[] Recompile(byte[] binary)
    {
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var syntax = CSharpSyntaxTree.ParseText(source);
        Assert.That(syntax.GetDiagnostics().Any(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error), Is.False, source);
        var compilation = CSharpCompilation.Create("NullGuardSource" + Guid.NewGuid().ToString("N"), [syntax],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(root, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var stream = new MemoryStream(); var emit = compilation.Emit(stream);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + source);
        return stream.ToArray();
    }

    private static byte[] NativeProgram(bool constructorThrows)
    {
        var bytes = new List<byte>();
        void Emit(string hex) => bytes.AddRange(Hex(hex));
        void Rip(string opcode, int address)
        {
            Emit(opcode); bytes.AddRange(BitConverter.GetBytes(address - bytes.Count - 4));
        }
        Emit("48 83 ec 28"); Rip("e8", 0x100);
        Rip("ff 05", 0x1004); Emit("b8 07 00 00 00 48 83 c4 28 c3");
        while (bytes.Count < 0x100) bytes.Add(0x90);
        Emit("48 83 ec 28 48 85 c9 74 05 48 83 c4 28 c3"); Rip("e8", 0x200); Emit("cc");
        while (bytes.Count < 0x200) bytes.Add(0x90);
        Rip("ff 05", 0x1000); Emit(constructorThrows ? "b8 13 00 00 00" : "b8 11 00 00 00");
        Emit("48 83 c4 60 c3");
        return bytes.ToArray();
    }

    private static byte[] Hex(string hex) => Convert.FromHexString(hex.Replace(" ", ""));
    private static List<N.Instruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var body = new List<N.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeCall(nint argument);
}
