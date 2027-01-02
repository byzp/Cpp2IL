using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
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
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativePrivateScalarCopyTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void PrivateFrameworkScalarLeavesKeepRawBitsThroughReadonlyGenericStorage(bool privateRoot)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        using var fixture = new Fixture(privateRoot);
        var programs = new Dictionary<string, byte[]>
        {
            ["Read8"] = Convert.FromHexString("0fb6411cc3"),
            ["Read16"] = Convert.FromHexString("0fb7411cc3"),
            ["Read32"] = Convert.FromHexString("8b411cc3"),
            ["MaskedZero"] = Convert.FromHexString("f7411cffffff7f0f94c00fb6c0c3"),
        };
        foreach (var (name, program) in programs)
        {
            var (context, method) = fixture.Prepare(name, program);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.AnalysisWarnings, Is.Empty);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IMethodDescriptor descriptor && descriptor.Name == "get_Length"), Is.False);
            Assert.That(method.CilMethodBody.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Box
                || instruction.OpCode == CilOpCodes.Conv_I || instruction.OpCode == CilOpCodes.Conv_U), Is.False);
        }
        Assert.That(FrameworkMethodAccessorTests.Image(fixture.FrameworkDefinition), Is.EqualTo(fixture.OriginalFramework));
        var images = fixture.Images();
        var memory = Marshal.AllocHGlobal(40);
        try
        {
            foreach (var image in images)
            {
                var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
                try
                {
                    var framework = loader.LoadFromStream(new MemoryStream(fixture.OriginalFramework));
                    var bridge = loader.LoadFromStream(new MemoryStream(fixture.Bridge));
                    loader.Resolving += (_, name) => name.Name == fixture.Framework.Name ? framework
                        : name.Name == FrameworkMethodAccessors.AssemblyName ? bridge : null;
                    var source = loader.LoadFromStream(new MemoryStream(image));
                    var viewType = framework.GetType("Tests.View`1")!.MakeGenericType(typeof(object));
                    var length = viewType.GetField("_length", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    var reference = viewType.GetField("_object", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    var index = viewType.GetField("_index", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    Assert.That(length.IsPrivate && length.IsInitOnly && reference.IsPrivate && reference.IsInitOnly, Is.True);
                    var ownerType = source.GetType("Tests.Owner")!;
                    var storage = ownerType.GetField("View", BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!;
                    Assert.That(storage.IsPrivate, Is.EqualTo(privateRoot)); Assert.That(storage.IsInitOnly, Is.True);
                    var calls = source.GetType("Tests.Calls")!;
                    foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678, 0x80, 0x100, 0x8000, 0x10000, unchecked((int)0x80000005) })
                    {
                        var owner = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(ownerType);
                        var view = Activator.CreateInstance(viewType)!; var identity = new object();
                        length.SetValue(view, bits); reference.SetValue(view, identity); index.SetValue(view, 0x10203040);
                        storage.SetValue(owner, view);
                        Marshal.WriteInt64(memory, 16, 0x123456789abcdef); Marshal.WriteInt32(memory, 24, 0x10203040);
                        Marshal.WriteInt32(memory, 28, bits); Marshal.WriteInt64(memory, 32, 0x7654321012345678);
                        foreach (var (name, program) in programs)
                        {
                            using var cpu = new X86PointerMemoryTests.NativeProgram(program);
                            var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
                            var expected = native(memory);
                            Assert.That(expected, Is.EqualTo(name switch
                            {
                                "Read8" => (ulong)(byte)bits, "Read16" => (ulong)(ushort)bits,
                                "Read32" => (uint)bits, _ => (bits & int.MaxValue) == 0 ? 1UL : 0UL,
                            }));
                            var result = calls.GetMethod(name)!.Invoke(null, [owner]);
                            Assert.That(result, name == "MaskedZero" ? Is.EqualTo(expected != 0) : Is.EqualTo(expected));
                            Assert.That(Assert.Throws<TargetInvocationException>(() => calls.GetMethod(name)!.Invoke(null, [null]))!.InnerException,
                                Is.TypeOf<NullReferenceException>());
                        }
                        GC.Collect();
                        var after = storage.GetValue(owner)!;
                        Assert.That(length.GetValue(after), Is.EqualTo(bits)); Assert.That(reference.GetValue(after), Is.SameAs(identity));
                        Assert.That(index.GetValue(after), Is.EqualTo(0x10203040));
                        Assert.That(Marshal.ReadInt64(memory, 16), Is.EqualTo(0x123456789abcdef));
                        Assert.That(Marshal.ReadInt64(memory, 32), Is.EqualTo(0x7654321012345678));
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("missing bridge")]
    [TestCase("readonly write")]
    [TestCase("wide read")]
    [TestCase("interior read")]
    public void AScalarCopyCannotSupplyAnUnprovenReadOrMutableAlias(string refusal)
    {
        using var fixture = new Fixture(false, refusal != "missing bridge");
        if (refusal == "readonly write")
        {
            fixture.Storage.Attributes &= ~FieldAttributes.InitOnly;
            fixture.Storage.GetExtraData<FieldDefinition>("AsmResolverField")!.IsInitOnly = false;
        }
        var program = Convert.FromHexString(refusal switch
        {
            "readonly write" => "89511cc3", "wide read" => "488b411cc3", "interior read" => "0fb6411dc3", _ => "8b411cc3",
        });
        var exception = Assert.Throws<DecompilerException>(() =>
        {
            var (context, method) = fixture.Prepare("Refusal", program, refusal == "readonly write");
            IlGenerator.GenerateIl(context, method);
        });
        if (refusal == "readonly write")
            Assert.That(exception!.Message, Does.Contain("private scalar field address"));
    }

    private sealed class Fixture : IDisposable
    {
        internal readonly ApplicationAnalysisContext App;
        internal readonly AssemblyAnalysisContext Framework, Source;
        internal readonly AssemblyDefinition FrameworkDefinition;
        internal readonly FieldAnalysisContext Storage;
        internal readonly byte[] OriginalFramework;
        internal byte[] Bridge = [];
        private readonly InjectedTypeAnalysisContext owner, calls;
        private readonly string directory = Path.Combine(Path.GetTempPath(), "cpp2il-private-scalar-copy-" + Guid.NewGuid().ToString("N"));

        internal Fixture(bool privateRoot, bool prepareBridge = true)
        {
            App = TestGameLoader.LoadSimple2019Game();
            Framework = App.InjectAssembly("System.ScalarView" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var view = Framework.InjectType("Tests", "View`1", App.SystemTypes.SystemValueTypeType,
                TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, view);
            view.GenericParameters.Add(parameter);
            view.Fields.Add(new InjectedFieldAnalysisContext("_object", parameter, FieldAttributes.Private | FieldAttributes.InitOnly, view, 0));
            view.Fields.Add(new InjectedFieldAnalysisContext("_index", App.SystemTypes.SystemInt32Type, FieldAttributes.Private | FieldAttributes.InitOnly, view, 8));
            var bits = new InjectedFieldAnalysisContext("_length", App.SystemTypes.SystemInt32Type, FieldAttributes.Private | FieldAttributes.InitOnly, view, 12);
            view.Fields.Add(bits);
            var getter = view.InjectMethodContext("get_Length", App.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.SpecialName);
            view.Properties.Add(new InjectedPropertyAnalysisContext("Length", App.SystemTypes.SystemInt32Type, getter, null, PropertyAttributes.None, view));
            var closed = view.MakeGenericInstanceType([App.SystemTypes.SystemObjectType]);
            Source = App.InjectAssembly("ScalarCopy" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            owner = Source.InjectType("Tests", "Owner", App.SystemTypes.SystemObjectType, TypeAttributes.Public);
            Storage = new InjectedFieldAnalysisContext("View", closed,
                (privateRoot ? FieldAttributes.Private : FieldAttributes.Public) | FieldAttributes.InitOnly, owner, 16);
            owner.Fields.Add(Storage);
            calls = Source.InjectType("Tests", "Calls", App.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            if (prepareBridge) FrameworkMethodAccessors.PrepareAssembly(App);
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(App);
            var declared = getter.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            declared.CilMethodBody = new CilMethodBody(); var il = declared.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, new MemberReference(
                new GenericInstanceTypeSignature(view.GetExtraData<TypeDefinition>("AsmResolverType")!, true,
                    [new GenericParameterSignature(GenericParameterType.Type, 0)]).ToTypeDefOrRef(), "_length", new FieldSignature(declared.DeclaringModule!.CorLibTypeFactory.Int32)));
            il.Add(CilOpCodes.Ldc_I4, int.MaxValue); il.Add(CilOpCodes.And); il.Add(CilOpCodes.Ret);
            FrameworkDefinition = Framework.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
            OriginalFramework = FrameworkMethodAccessorTests.Image(FrameworkDefinition);
            NativePropertyFieldReads.PrepareStorageHelpers(App); RecoveredMethodAccessors.Prepare(App);
            if (prepareBridge)
                Assert.That(NativePropertyFieldReads.StorageHelper(GenericInstanceFieldLayout.FindFieldAtOffset(closed, 12)!, false), Is.Not.Null);
        }

        internal (MethodAnalysisContext Context, MethodDefinition Method) Prepare(string name, byte[] program, bool write = false)
        {
            var resultType = write ? App.SystemTypes.SystemVoidType : name == "MaskedZero" ? App.SystemTypes.SystemBooleanType : App.SystemTypes.SystemUInt64Type;
            TypeAnalysisContext[] parameters = write ? [owner, App.SystemTypes.SystemUInt32Type] : [owner];
            var context = calls.InjectMethodContext(name, resultType, MethodAttributes.Public | MethodAttributes.Static, parameters);
            var module = Source.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!.ManifestModule!;
            var definition = new MethodDefinition(name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(resultType.ToTypeSignature(), parameters.Select(parameter => parameter.ToTypeSignature()).ToArray()));
            calls.GetExtraData<TypeDefinition>("AsmResolverType")!.Methods.Add(definition); context.PutExtraData("AsmResolverMethod", definition);
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
            var native = new List<Iced.Intel.Instruction>(); while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
            context.RawBytes = new BinarySlice(program);
            context.ControlFlowGraph = new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context, native));
            context.ParameterOperands = App.InstructionSet.GetParameterOperandsFromMethod(context);
            StackAnalyzer.Analyze(context); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context); LocalVariables.CreateAll(context); IntegerSliceRecovery.Run(context.ControlFlowGraph);
            FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); MetadataResolver.ResolveAll(context);
            LocalVariables.ResolveTypesAndFields(context); SsaSimplifier.Run(context); IntegerStorageRecovery.Run(context);
            DeadCodeEliminator.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
            return (context, definition);
        }

        internal byte[][] Images()
        {
            Directory.CreateDirectory(directory);
            var original = FrameworkMethodAccessorTests.Image(Source.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
            Bridge = FrameworkMethodAccessorTests.Image(App.AssembliesByName[FrameworkMethodAccessors.AssemblyName].GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
            File.WriteAllBytes(Path.Combine(directory, Source.Name + ".dll"), original);
            File.WriteAllBytes(Path.Combine(directory, Framework.Name + ".dll"), OriginalFramework);
            File.WriteAllBytes(Path.Combine(directory, FrameworkMethodAccessors.AssemblyName + ".dll"), Bridge);
            using var resource = typeof(CSharpMetadataRestorer).Assembly.GetManifestResourceStream("Cpp2IL.Core.Framework.mscorlib.dll")!;
            using var buffer = new MemoryStream(); resource.CopyTo(buffer);
            var core = ModuleDefinition.FromBytes(buffer.ToArray()); core.Name = "mscorlib.dll";
            foreach (var method in core.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.CilMethodBody != null))
            {
                method.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = false, MaxStack = 1 };
                method.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull); method.CilMethodBody.Instructions.Add(CilOpCodes.Throw);
            }
            core.Write(Path.Combine(directory, "mscorlib.dll"));
            var references = new ModuleDefinition("Cpp2IL.NativeReferences.dll", new AssemblyReference(core.Assembly!));
            new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0)).Modules.Add(references);
            references.Write(Path.Combine(directory, references.Name!));
            var normalizedDirectory = Path.Combine(directory, "Normalized");
            CSharpMetadataRestorer.Restore(directory, normalizedDirectory, preserveMethodBodies: true);
            var normalized = File.ReadAllBytes(Path.Combine(normalizedDirectory, Source.Name + ".dll"));
            var normalizedFramework = File.ReadAllBytes(Path.Combine(normalizedDirectory, Framework.Name + ".dll"));
            var normalizedBridge = File.ReadAllBytes(Path.Combine(normalizedDirectory, FrameworkMethodAccessors.AssemblyName + ".dll"));
            Assert.That(ModuleDefinition.FromBytes(normalizedFramework).GetAllTypes().Single(type => type.Name == "View`1").Fields.Select(field => field.FullName + " " + field.Attributes),
                Is.EqualTo(FrameworkDefinition.ManifestModule!.GetAllTypes().Single(type => type.Name == "View`1").Fields.Select(field => field.FullName + " " + field.Attributes)));
            return [original, normalized, FrameworkMethodAccessorTests.Recompile(normalizedDirectory, Source.Name!, [normalizedFramework, normalizedBridge])];
        }

        public void Dispose() { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong NativeRead(IntPtr owner);
}
