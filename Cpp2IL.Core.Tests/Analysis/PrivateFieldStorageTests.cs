using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class PrivateFieldStorageTests
{
    [TestCase(FieldAttributes.Private)]
    [TestCase(FieldAttributes.Assembly)]
    [TestCase(FieldAttributes.Family)]
    [TestCase(FieldAttributes.FamORAssem)]
    public void FrameworkPrivateStorageIsRegisteredBeforeStreamingAndRetainsItsAliasAcrossAssemblies(FieldAttributes access)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var ownerAssembly = app.InjectAssembly("UnityEngine.PrivateStorage", new Version(1, 0, 0, 0));
        var holder = ownerAssembly.InjectType("Tests", "Holder", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        holder.Fields.Add(new InjectedFieldAnalysisContext("Storage", app.SystemTypes.SystemInt64Type, access, holder, 16));
        var callerAssembly = app.InjectAssembly("PrivateStorageCalls", new Version(1, 0, 0, 0));
        var calls = callerAssembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var read = new NativeMethod(calls, "Read", app.SystemTypes.SystemInt64Type, [holder], "488b4110c3");
        var write = new NativeMethod(calls, "Write", app.SystemTypes.SystemInt64Type, [holder, app.SystemTypes.SystemInt64Type], "48895110488b4110c3");
        var address = new NativeMethod(calls, "Address", new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt64Type), [holder], "488d4110c3");
        calls.Methods.Add(read); calls.Methods.Add(write); calls.Methods.Add(address);
        var directory = Path.Combine(Path.GetTempPath(), "PrivateStorage" + Guid.NewGuid().ToString("N"));
        try
        {
            new Output().DoOutput(app, directory);
            foreach (var method in new[] { read, write, address })
                Assert.That(method.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo("Recovered"));
            var originalOwner = File.ReadAllBytes(Path.Combine(directory, "UnityEngine.PrivateStorage.dll"));
            var originalCalls = File.ReadAllBytes(Path.Combine(directory, "PrivateStorageCalls.dll"));
            var rebuiltOwner = Recompile(directory, "UnityEngine.PrivateStorage", []);
            File.WriteAllBytes(Path.Combine(directory, "UnityEngine.PrivateStorage.dll"), rebuiltOwner);
            var rebuiltCalls = Recompile(directory, "PrivateStorageCalls", [rebuiltOwner]);
            foreach (var pair in new[] { (originalOwner, originalCalls), (rebuiltOwner, rebuiltCalls) })
            {
                var loader = new AssemblyLoadContext("PrivateStorage" + Guid.NewGuid().ToString("N"), true);
                try
                {
                    LoadReferenceHelpers(loader, directory);
                    var owner = loader.LoadFromStream(new MemoryStream(pair.Item1));
                    loader.Resolving += (_, name) => name.Name == owner.GetName().Name ? owner : null;
                    var caller = loader.LoadFromStream(new MemoryStream(pair.Item2));
                    var holderType = owner.GetType("Tests.Holder")!;
                    var field = holderType.GetField("Storage", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    Assert.That(field.Attributes & FieldAttributes.FieldAccessMask, Is.EqualTo(access));
                    var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holderType);
                    var callerType = caller.GetType("Tests.Calls")!;
                    foreach (var value in new[] { 0L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL })
                    {
                        field.SetValue(instance, value);
                        Assert.That(callerType.GetMethod("Read")!.Invoke(null, [instance]), Is.EqualTo(value));
                        var replacement = ~value;
                        Assert.That(callerType.GetMethod("Write")!.Invoke(null, [instance, replacement]), Is.EqualTo(replacement));
                        Assert.That(field.GetValue(instance), Is.EqualTo(replacement));
                    }
                    var readError = Assert.Throws<TargetInvocationException>(() => callerType.GetMethod("Read")!.Invoke(null, [null]));
                    Assert.That(readError!.InnerException, Is.TypeOf<NullReferenceException>());
                    var writeError = Assert.Throws<TargetInvocationException>(() => callerType.GetMethod("Write")!.Invoke(null, [null, 7L]));
                    Assert.That(writeError!.InnerException, Is.TypeOf<NullReferenceException>());
                    // Consume the returned managed reference inside the caller
                    // assembly, preserving the alias without boxing its value.
                    var alias = callerType.GetMethod("SetThroughAddress")!;
                    alias.Invoke(null, [instance, 0x76543210L]);
                    Assert.That(field.GetValue(instance), Is.EqualTo(0x76543210L));
                }
                finally { loader.Unload(); }
            }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [Test]
    public void LiteralFieldsDoNotAcquireStorageOrReferenceAccessors()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("LiteralFields" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var owner = assembly.InjectType("Tests", "Constants", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = new InjectedFieldAnalysisContext("Limit", app.SystemTypes.SystemInt32Type, FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.Literal | FieldAttributes.HasDefault, owner, constantValue: 256);
        owner.Fields.Add(field);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        NativePropertyFieldReads.PrepareStorageHelpers(app);
        Assert.That(NativePropertyFieldReads.StorageHelper(field, false), Is.Null);
        Assert.That(NativePropertyFieldReads.StorageHelper(field, true), Is.Null);
        var definition = owner.GetExtraData<TypeDefinition>("AsmResolverType")!;
        var getter = new MethodDefinition("Read", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(definition.DeclaringModule!.CorLibTypeFactory.Int32));
        definition.Methods.Add(getter); getter.CilMethodBody = new CilMethodBody();
        getter.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 256); getter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var type = Assembly.Load(bytes).GetType("Tests.Constants")!;
            Assert.That(type.GetField("Limit", BindingFlags.NonPublic | BindingFlags.Static)!.GetRawConstantValue(), Is.EqualTo(256));
            Assert.That(type.GetMethod("Read")!.Invoke(null, []), Is.EqualTo(256));
        }
    }

    [Test]
    public void StaticReadonlyValueCopyRetainsTheOriginalInitializerAndReadonlyMetadata()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var assembly = new AssemblyDefinition("ReadonlyStorage" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReadonlyStorage.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var context = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Quaternion")!;
        var owner = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(owner);
        context.PutExtraData("AsmResolverType", owner);
        var field = new InjectedFieldAnalysisContext("Identity", app.SystemTypes.SystemInt32Type,
            FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly, context, 0);
        var emitted = new FieldDefinition("Identity", A.FieldAttributes.Private | A.FieldAttributes.Static | A.FieldAttributes.InitOnly, module.CorLibTypeFactory.Int32);
        owner.Fields.Add(emitted); field.PutExtraData("AsmResolverField", emitted);
        var initializer = new MethodDefinition(".cctor", A.MethodAttributes.Private | A.MethodAttributes.Static | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); owner.Methods.Add(initializer);
        initializer.CilMethodBody = new CilMethodBody();
        initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 0x12345678);
        initializer.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, emitted);
        initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var helper = NativePropertyFieldReads.StorageHelper(field, false);
        Assert.That(helper, Is.Not.Null);
        Assert.That(NativePropertyFieldReads.StorageHelper(field, true), Is.Null);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded = Assembly.Load(bytes).GetType("Tests.Value")!;
            var original = loaded.GetField("Identity", BindingFlags.NonPublic | BindingFlags.Static)!;
            Assert.That(original.IsPrivate && original.IsInitOnly, Is.True);
            Assert.That(loaded.GetMethod(helper!.Name!)!.Invoke(null, []), Is.EqualTo(0x12345678));
            Assert.That(original.GetValue(null), Is.EqualTo(0x12345678));
        }
    }

    internal static byte[] Recompile(string directory, string name, byte[][] dependencies, bool escapeIdentifiers = false)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var path = Path.Combine(directory, name + ".dll");
        var resolver = new UniversalAssemblyResolver(path, false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile(path);
        var decompiler = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false });
        // WholeProjectDecompiler applies this transform to compiler-generated
        // capture names before writing the production source files.
        if (escapeIdentifiers) decompiler.AstTransforms.Add(new EscapeInvalidIdentifiers());
        var source = decompiler.DecompileWholeModuleAsString();
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "mscorlib.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)))
            .Concat(dependencies.Select(bytes => MetadataReference.CreateFromImage(bytes)))
            .Concat(ReferenceHelpers(directory).Select(file => MetadataReference.CreateFromFile(file)));
        var compilation = CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + Environment.NewLine + source);
        return output.ToArray();
    }

    internal static IEnumerable<string> ReferenceHelpers(string directory) => Directory.GetFiles(directory, "*.dll")
        .Where(file => Path.GetFileNameWithoutExtension(file) is "System.Cpp2IL.FrameworkMethods" or "Cpp2IL.NativeReferences");

    internal static void LoadReferenceHelpers(AssemblyLoadContext loader, string directory)
    {
        foreach (var file in ReferenceHelpers(directory)) loader.LoadFromStream(new MemoryStream(File.ReadAllBytes(file)));
    }

    private sealed class NativeMethod : InjectedMethodAnalysisContext
    {
        public NativeMethod(TypeAnalysisContext owner, string name, TypeAnalysisContext result, TypeAnalysisContext[] parameters, string bytes)
            : base(owner, name, result, MethodAttributes.Public | MethodAttributes.Static, parameters)
            => RawBytes = new BinarySlice(Convert.FromHexString(bytes));
        public override ulong UnderlyingPointer => 0x1000;
    }

    private sealed class Output : AsmResolverDllOutputFormatIlRecovery
    {
        protected override List<AssemblyDefinition> PrepareAssemblies(ApplicationAnalysisContext app)
        {
            var assemblies = base.PrepareAssemblies(app).Where(assembly => assembly.Name is not null && (assembly.Name == "UnityEngine.PrivateStorage"
                || assembly.Name == "PrivateStorageCalls" || assembly.Name == "System.Cpp2IL.FrameworkMethods" || assembly.Name == "Cpp2IL.NativeReferences")).ToList();
            var calls = assemblies.Single(assembly => assembly.Name == "PrivateStorageCalls").ManifestModule!.GetAllTypes().Single(type => type.Name == "Calls");
            var address = calls.Methods.Single(method => method.Name == "Address");
            var setter = new MethodDefinition("SetThroughAddress", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(calls.DeclaringModule!.CorLibTypeFactory.Void, [address.Signature!.ParameterTypes[0], calls.DeclaringModule.CorLibTypeFactory.Int64]));
            calls.Methods.Add(setter); setter.CilMethodBody = new CilMethodBody();
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); setter.CilMethodBody.Instructions.Add(CilOpCodes.Call, address);
            setter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1); setter.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I8); setter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            return assemblies.OrderBy(assembly => assembly.Name == "UnityEngine.PrivateStorage" ? 0 : 1).ToList();
        }
        protected override void FillMethodBody(MethodDefinition method, MethodAnalysisContext context)
        {
            var count = context.AppContext.AllTypes.Sum(type => type.GetExtraData<TypeDefinition>("AsmResolverType")?.Methods.Count ?? 0);
            base.FillMethodBody(method, context);
            Assert.That(context.AppContext.AllTypes.Sum(type => type.GetExtraData<TypeDefinition>("AsmResolverType")?.Methods.Count ?? 0), Is.EqualTo(count));
        }
    }
}
