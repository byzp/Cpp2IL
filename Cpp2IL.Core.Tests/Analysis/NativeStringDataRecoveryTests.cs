using System;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeStringDataRecoveryTests
{
    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public unsafe void OriginalUtf16StorageSurvivesCompactingGcAndUnmodifiedCSharpRecompilation(bool jumpToRead, bool supportLibrary)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var app = TestGameLoader.LoadSimple2022Game();
        var assembly = app.InjectAssembly((supportLibrary ? "Mono.StringStorage" : "StringStorage") + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        var read = owner.InjectMethodContext("Read", app.SystemTypes.SystemCharType, R.MethodAttributes.Public | R.MethodAttributes.Static,
            app.SystemTypes.SystemStringType, app.SystemTypes.SystemInt32Type);
        var scalar = owner.InjectMethodContext("First", app.SystemTypes.SystemCharType, R.MethodAttributes.Public | R.MethodAttributes.Static, app.SystemTypes.SystemStringType);
        var forwarding = owner.InjectMethodContext("Forward", app.SystemTypes.SystemCharType, R.MethodAttributes.Public | R.MethodAttributes.Static, app.SystemTypes.SystemStringType);
        var dereference = owner.InjectMethodContext("Dereference", app.SystemTypes.SystemCharType, R.MethodAttributes.Public | R.MethodAttributes.Static,
            new ByRefTypeAnalysisContext(app.SystemTypes.SystemCharType));
        NativeStringDataRecovery.Prepare(app);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var helper = assembly.Types.Single(type => type.Name.StartsWith("Cpp2ILStringData", StringComparison.Ordinal)).Methods.Single();
        IlGenerator.GenerateIl(helper, helper.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        var first = app.SystemTypes.SystemStringType.Fields.Single(field => field.Name == "_firstChar");
        var text = new LocalVariable("text", new Register(null, "rcx"), app.SystemTypes.SystemStringType) { ParameterIndex = 0 };
        var index = new LocalVariable("index", new Register(null, "rdx"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 1 };
        var data = new LocalVariable("data", new Register(null, "data"), helper.ReturnType);
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemCharType);
        var gc = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.GC")!;
        var collect = new InjectedMethodAnalysisContext(gc, "Collect", app.SystemTypes.SystemVoidType, R.MethodAttributes.Public | R.MethodAttributes.Static, []);
        var gcDefinition = gc.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var collectDefinition = new MethodDefinition("Collect", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(gcDefinition.DeclaringModule!.CorLibTypeFactory.Void));
        gcDefinition.Methods.Add(collectDefinition); collect.PutExtraData("AsmResolverMethod", collectDefinition);
        read.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, data, new AddressOf(new FieldReference(first, text, first.Offset))),
            new Instruction(1, OpCode.Move, text, new Immediate(0)),
            new Instruction(2, OpCode.CallVoid, collect),
            new Instruction(3, OpCode.Move, result, new MemoryOperand(data, index, scale: 2) { WidthBits = 16 }),
            new Instruction(4, OpCode.Return, result),
        ]);
        var scalarLoad = new Instruction(0, OpCode.Move, result, new FieldReference(first, text, first.Offset));
        scalar.ControlFlowGraph = new ISILControlFlowGraph(jumpToRead
            ? [new Instruction(-1, OpCode.Jump, scalarLoad), scalarLoad, new Instruction(1, OpCode.Return, result)]
            : [scalarLoad, new Instruction(1, OpCode.Return, result)]);
        forwarding.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Call, dereference, result, new AddressOf(new FieldReference(first, text, first.Offset))), new Instruction(1, OpCode.Return, result),
        ]);
        var dereferenceDefinition = dereference.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        dereferenceDefinition.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
        dereferenceDefinition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldarg_0);
        dereferenceDefinition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldind_U2);
        dereferenceDefinition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
        foreach (var method in new[] { read, scalar, forwarding })
        {
            IlGenerator.GenerateIl(method, method.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
            Assert.That(method.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var definition = assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var contexts = new[] { read, scalar, forwarding, helper }.ToDictionary(method => method.GetExtraData<MethodDefinition>("AsmResolverMethod")!);
        var dereferenceBody = dereferenceDefinition.CilMethodBody;
        dereferenceDefinition.CilMethodBody = null;
        foreach (var method in contexts.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "StringDataStream" + Guid.NewGuid().ToString("N"));
        byte[] streamed;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([definition], directory, releaseMethodBodies: true,
                fillOneMethod: method =>
                {
                    if (contexts.TryGetValue(method, out var context)) IlGenerator.GenerateIl(context, method);
                    else if (ReferenceEquals(method, dereferenceDefinition)) method.CilMethodBody = dereferenceBody;
                    else Assert.Fail("Unexpected streamed method: " + method.FullName);
                });
            Assert.That(contexts.Keys.All(method => method.CilMethodBody == null), Is.True);
            streamed = File.ReadAllBytes(Path.Combine(directory, definition.ManifestModule!.Name!));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("0fb7445114c3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image), streamed, NativeScalarStackStorageTests.Recompile(streamed) })
        {
            var loaded = R.Assembly.Load(bytes);
            var invoke = (Func<string, int, char>)loaded.GetType("Tests.Calls")!.GetMethod("Read")!.CreateDelegate(typeof(Func<string, int, char>));
            var readFirst = (Func<string, char>)loaded.GetType("Tests.Calls")!.GetMethod("First")!.CreateDelegate(typeof(Func<string, char>));
            var forward = (Func<string, char>)loaded.GetType("Tests.Calls")!.GetMethod("Forward")!.CreateDelegate(typeof(Func<string, char>));
            var getter = (DataGetter)loaded.GetTypes().Single(type => type.Name.StartsWith("Cpp2ILStringData", StringComparison.Ordinal)).GetMethod("GetData")!.CreateDelegate(typeof(DataGetter));
            Assert.That(Address(ref getter(null!)), Is.EqualTo((nint)first.Offset));
            Assert.Throws<NullReferenceException>(() => invoke(null!, 0));
            Assert.Throws<NullReferenceException>(() => readFirst(null!));
            Assert.Throws<NullReferenceException>(() => forward(null!));
            foreach (var value in new[] { "", "a", "\0abc\0", "中文", "\ud83d\ude03", "\ud800\udfff", new string('q', 1024) })
            {
                var input = new string(value.ToCharArray());
                var storage = Marshal.AllocHGlobal(first.Offset + 2 * (input.Length + 1));
                try
                {
                    Marshal.WriteInt32(storage, first.Offset - 4, input.Length);
                    for (var offset = 0; offset <= input.Length; offset++) Marshal.WriteInt16(storage, first.Offset + offset * 2, (short)(offset == input.Length ? 0 : input[offset]));
                    ref var character = ref getter(input);
                    var positions = input.Length <= 8 ? Enumerable.Range(0, input.Length + 1)
                        : new[] { 0, 1, input.Length / 2, input.Length - 1, input.Length };
                    foreach (var offset in positions)
                    {
                        Assert.That(invoke(input, offset), Is.EqualTo((char)native(storage, offset)));
                        GC.Collect(2, GCCollectionMode.Forced, true, true);
                        fixed (char* actual = input) Assert.That(Address(ref character), Is.EqualTo((nint)actual));
                    }
                    Assert.That(readFirst(input), Is.EqualTo((char)native(storage, 0)));
                    Assert.That(forward(input), Is.EqualTo((char)native(storage, 0)));
                    Assert.That(input, Is.EqualTo(value));
                    Assert.That(Marshal.ReadInt32(storage, first.Offset - 4), Is.EqualTo(input.Length));
                }
                finally { Marshal.FreeHGlobal(storage); }
            }
        }
    }

    [TestCase("char offset")]
    [TestCase("length offset")]
    [TestCase("char type")]
    [TestCase("modified type")]
    [TestCase("static field")]
    public void AnUnprovenStringLayoutDoesNotAcquireAStorageHelper(string reason)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var text = app.SystemTypes.SystemStringType;
        var first = text.Fields.Single(field => field.Name == "_firstChar");
        var length = text.Fields.Single(field => field.Name == "_stringLength");
        var raw = first.BackingData!.Field.RawFieldType!;
        var modifiers = raw.NumMods;
        try
        {
            if (reason == "char offset") first.Offset++;
            if (reason == "length offset") length.Offset++;
            if (reason == "char type") first.FieldType = app.SystemTypes.SystemInt32Type;
            if (reason == "modified type") raw.NumMods = 1;
            if (reason == "static field") first.Attributes |= R.FieldAttributes.Static;
            NativeStringDataRecovery.Prepare(app);
            Assert.That(app.AllTypes.Any(type => type.Name.StartsWith("Cpp2ILStringData", StringComparison.Ordinal)), Is.False);
        }
        finally { raw.NumMods = modifiers; }
    }

    private static unsafe nint Address(ref char value) { fixed (char* pointer = &value) return (nint)pointer; }
    private delegate ref char DataGetter(string text);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeRead(IntPtr text, int index);
}
