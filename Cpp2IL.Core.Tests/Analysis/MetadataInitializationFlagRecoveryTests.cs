using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using FieldAttributes = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using MethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using TypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class MetadataInitializationFlagRecoveryTests
{
    private const ulong Flag = 0x1000;
    private const string Program = "48 83 ec 28 80 3d f5 0f 00 00 00 75 18 48 8d 0d ec 1f 00 00 e8 e7 2f 00 00 f0 83 0c 24 00 c6 05 db 0f 00 00 01 b8 07 00 00 00 48 83 c4 28 c3";

    [Test]
    public void FindsTheBytePublishedAfterTheCanonicalCallAndFence()
    {
        Assert.That(MetadataInitializationFlagRecovery.Find(Decode(Program), 0x3000), Is.EqualTo(Flag));
    }

    [TestCase("valid")]
    [TestCase("wrong home")]
    [TestCase("wrong register")]
    [TestCase("narrow save")]
    [TestCase("missing save")]
    public void PublicationMayPrecedeOnlyAnExactPrivateIncomingArgumentRestore(string reason)
    {
        var original = Hex(Program); var prefix = Hex("4c 89 44 24 18"); var reload = Hex("4c 8b 44 24 40");
        if (reason == "wrong home") reload[4] += 8;
        if (reason == "wrong register") reload[0] = 0x48;
        if (reason == "narrow save") prefix[0] = 0x44;
        if (reason == "missing save") Array.Fill(prefix, (byte)0x90);
        var output = prefix.Concat(original.Take(0x25)).Concat(reload).Concat(original.Skip(0x25)).ToArray();
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(original));
        while (decoder.IP < (ulong)original.Length)
        {
            var instruction = decoder.Decode(); var constants = decoder.GetConstantOffsets(instruction);
            var offset = (int)instruction.IP + prefix.Length + (instruction.IP >= 0x25 ? reload.Length : 0);
            var next = offset + instruction.Length;
            if (instruction.IsIPRelativeMemoryOperand)
                BitConverter.GetBytes(checked((int)instruction.IPRelativeMemoryAddress - next)).CopyTo(output, offset + constants.DisplacementOffset);
            if (instruction.Mnemonic == Iced.Intel.Mnemonic.Call)
                BitConverter.GetBytes(checked((int)instruction.NearBranchTarget - next)).CopyTo(output, offset + constants.ImmediateOffset);
            if (instruction.Mnemonic == Iced.Intel.Mnemonic.Jne)
                output[offset + constants.ImmediateOffset] = checked((byte)((int)instruction.NearBranchTarget + prefix.Length + reload.Length - next));
        }
        var body = Decode(Convert.ToHexString(output));
        Assert.That(MetadataInitializationFlagRecovery.Find(body, 0x3000), Is.EqualTo(reason == "valid" ? Flag : 0));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void IndependentInlinedGuardsEachRequireACompletePublicationProtocol(bool brokenSecondFence)
    {
        var first = Hex(Program).Take(0x25).ToArray();
        var second = Hex(Program);
        // Both byte tables use the same instruction layout. Relocate the
        // second region's call while giving it a distinct shared flag byte.
        var displacement = first.Length - 4;
        BitConverter.GetBytes(0x2000 - displacement - 0xb).CopyTo(second, 6);
        BitConverter.GetBytes(0x2000 - displacement - 0x25).CopyTo(second, 0x20);
        BitConverter.GetBytes(0x3000 - displacement - 0x19).CopyTo(second, 0x15);
        if (brokenSecondFence) Array.Fill(second, (byte)0x90, 0x19, 5);
        var body = Decode(Convert.ToHexString(first.Concat(second.Skip(4)).ToArray()));
        var flags = MetadataInitializationFlagRecovery.FindAll(body, 0x3000);
        Assert.That(flags, Is.EquivalentTo(brokenSecondFence ? new[] { Flag } : new[] { Flag, Flag + 0x1000 }));
    }

    [TestCase("75 18", "74 18")]
    [TestCase("e8 e7 2f 00 00", "e8 e8 2f 00 00")]
    [TestCase("f0 83 0c 24 00", "90 90 90 90 90")]
    [TestCase("c6 05 db 0f 00 00 01", "c6 05 dc 0f 00 00 01")]
    [TestCase("c6 05 db 0f 00 00 01", "c6 05 db 0f 00 00 02")]
    [TestCase("75 18", "75 19")]
    [TestCase("48 8d 0d ec 1f 00 00", "eb 05 90 90 90 90 90")]
    public void UnprovenProtocolsDoNotCreateNativeStorage(string from, string to)
    {
        Assert.That(MetadataInitializationFlagRecovery.Find(Decode(Program.Replace(from, to)), 0x3000), Is.Zero);
    }

    [Test]
    public void ResolvingStoragePreservesTheCallFenceAndBranchAndRejectsWiderAliases()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        MetadataInitializationFlagRecovery.Install(app, [Flag]);
        var type = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Object")!;
        var context = Context(type, "Storage");
        var value = new LocalVariable("value", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(1, OpCode.Call, new StringLiteral("il2cpp_codegen_initialize_runtime_metadata"), value, new Immediate(0x2000));
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, value, Memory(8)), call,
            new Instruction(2, OpCode.MemoryBarrier), new Instruction(3, OpCode.Move, Memory(8), new Immediate(1)),
            new Instruction(4, OpCode.Move, value, Memory(32)), new Instruction(5, OpCode.Return, value)]);
        var before = context.ControlFlowGraph.Instructions.ToArray();
        MetadataInitializationFlagRecovery.Resolve(context);
        Assert.That(context.ControlFlowGraph.Instructions, Is.EqualTo(before));
        Assert.That(before[0].Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)before[0].Operands[1]).Field, Is.SameAs(((FieldReference)before[3].Operands[0]).Field));
        Assert.That(before[4].Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(call.Operands[0], Is.TypeOf<StringLiteral>());
        var holder = ((FieldReference)before[0].Operands[1]).Field.DeclaringType;
        Assert.That(holder.DeclaringAssembly.Name, Is.EqualTo(MetadataInitializationFlagRecovery.AssemblyName));
        Assert.That(CsRecoveryOutputFormat.IsFrameworkAssembly(holder.DeclaringAssembly.Name), Is.False);
        Assert.That(holder.Methods.Any(method => method.Name == ".cctor"), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void SeparateAssembliesShareOneByteInCilAndUnchangedRecompiledCSharp(bool wide)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 Linux or Windows host.");
        var app = TestGameLoader.LoadSimple2019Game();
        MetadataInitializationFlagRecovery.Install(app, [Flag, Flag]);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = app.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName].GetTypeByFullName("Cpp2ILInjected.MetadataInitializationFlags")!;
        var holder = owner.GetExtraData<TypeDefinition>("AsmResolverType")!;
        Assert.That(holder.Fields.Count, Is.EqualTo(1));
        Assert.That(holder.Methods, Is.Empty);
        var suffix = Guid.NewGuid().ToString("N");
        var core = owner.DeclaringAssembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var first = Caller(app, "FlagFirst" + suffix, owner, true);
        var second = Caller(app, "FlagSecond" + suffix, owner, false, wide);
        var definitions = new[] { core, first, second };
        var binaries = definitions.Select(Serialize).ToArray();
        var recompiled = Recompile(definitions, binaries);
        using var readCpu = new X86PointerMemoryTests.NativeProgram(Hex("0f b6 01 c3"));
        using var writeCpu = new X86PointerMemoryTests.NativeProgram(Hex("88 11 0f b6 01 c3"));
        var nativeRead = Marshal.GetDelegateForFunctionPointer<NativeAccess>(readCpu.Address);
        var nativeWrite = Marshal.GetDelegateForFunctionPointer<NativeAccess>(writeCpu.Address);
        foreach (var images in new[] { binaries, recompiled })
        {
            var loader = new AssemblyLoadContext("Flags" + Guid.NewGuid().ToString("N"), true);
            var loaded = loader.LoadFromStream(new MemoryStream(images[0]));
            loader.Resolving += (_, name) => name.Name == loaded.GetName().Name ? loaded : null;
            var writer = loader.LoadFromStream(new MemoryStream(images[1])).GetType("Tests.Caller")!.GetMethod("Write")!;
            var reader = loader.LoadFromStream(new MemoryStream(images[2])).GetType("Tests.Caller")!.GetMethod("Read")!;
            byte flag = 0;
            Assert.That(Convert.ToInt64(reader.Invoke(null, null)), Is.EqualTo(nativeRead(&flag, 0, 0)));
            foreach (var value in new[] { 1, 0, 255, 256, -1, int.MinValue, int.MaxValue })
            {
                nativeWrite(&flag, value, 0);
                writer.Invoke(null, [value]);
                Assert.That(Convert.ToInt64(reader.Invoke(null, null)), Is.EqualTo(nativeRead(&flag, 0, 0)));
            }
            loader.Unload();
        }
    }

    private static AssemblyDefinition Caller(ApplicationAnalysisContext app, string name, TypeAnalysisContext owner, bool write, bool wide = false)
    {
        var assembly = Assembly(name);
        var type = new TypeDefinition("Tests", "Caller", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit,
            assembly.ManifestModule!.CorLibTypeFactory.Object.Type);
        assembly.ManifestModule.TopLevelTypes.Add(type);
        var context = Context(owner, write ? "Write" : "Read");
        if (write) context.ReturnType = app.SystemTypes.SystemVoidType;
        else if (wide) context.ReturnType = app.SystemTypes.SystemInt64Type;
        var value = new LocalVariable("value", new Register(null, "rax"), wide ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemInt32Type);
        context.Locals = [value];
        if (write) value.ParameterIndex = 0;
        context.ControlFlowGraph = new ISILControlFlowGraph(write
            ? [new Instruction(0, OpCode.Move, Memory(8), value), new Instruction(1, OpCode.Return)]
            : [new Instruction(0, OpCode.Move, value, Memory(8)), new Instruction(1, OpCode.Return, value)]);
        MetadataInitializationFlagRecovery.Resolve(context);
        var factory = assembly.ManifestModule.CorLibTypeFactory;
        var method = new MethodDefinition(context.Name, MethodAttributes.Public | MethodAttributes.Static,
            write ? MethodSignature.CreateStatic(factory.Void, [factory.Int32]) : MethodSignature.CreateStatic(wide ? factory.Int64 : factory.Int32));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        return assembly;
    }

    internal static byte[][] Recompile(AssemblyDefinition[] assemblies, byte[][] binaries)
    {
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(root, file))).ToList<MetadataReference>();
        var results = new List<byte[]>();
        for (var index = 0; index < binaries.Length; index++)
        {
            var resolver = new UniversalAssemblyResolver("Flags.dll", false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root);
            using var pe = new PEFile("Flags.dll", new MemoryStream(binaries[index]));
            var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
            var compilation = CSharpCompilation.Create(assemblies[index].Name!.ToString(), [CSharpSyntaxTree.ParseText(source)], references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
            using var stream = new MemoryStream();
            var emit = compilation.Emit(stream);
            Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics) + Environment.NewLine + source);
            results.Add(stream.ToArray());
            if (index == 0) references.Add(MetadataReference.CreateFromImage(results[0]));
        }
        return results.ToArray();
    }

    private static MethodAnalysisContext Context(TypeAnalysisContext type, string name) => new InjectedMethodAnalysisContext(type, name,
        type.AppContext.SystemTypes.SystemInt32Type, System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, []);
    private static MemoryOperand Memory(int width) => new(null, null, (long)Flag) { WidthBits = width };
    private static AssemblyDefinition Assembly(string name)
    {
        var assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
        assembly.Modules.Add(new ModuleDefinition(name + ".dll"));
        return assembly;
    }
    internal static byte[] Serialize(AssemblyDefinition assembly)
    {
        using var stream = new MemoryStream();
        assembly.WriteManifest(stream);
        return stream.ToArray();
    }
    private static byte[] Hex(string text) => Convert.FromHexString(text.Replace(" ", ""));
    private static IReadOnlyList<Iced.Intel.Instruction> Decode(string program)
    {
        var bytes = Hex(program);
        var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(bytes));
        var body = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        return body;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeAccess(byte* pointer, long value, long unused);
}
