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
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using LibCpp2IL;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.PE;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class FinalPublicGetterFieldReadTests
{
    private ApplicationAnalysisContext app = null!;
    private GenericInstanceTypeAnalysisContext list = null!;
    private FieldAnalysisContext size = null!;
    private MethodAnalysisContext count = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        list = new GenericInstanceTypeAnalysisContext(definition, [app.SystemTypes.SystemObjectType]);
        size = GenericInstanceFieldLayout.FindFieldAtOffset(list, 24)!;
        Assert.That(size.Name, Is.EqualTo("_size"));
        count = definition.Methods.Single(method => method.Name == "get_Count");
        Assert.That(count.IsVirtual, Is.True); Assert.That((count.Attributes & MethodAttributes.Final) != 0, Is.True);
        Assert.That(definition.IsSealed, Is.False);
        // The small fixture strips this closed getter. Add its exact pure body
        // and registration to this in-memory test model before building indices.
        var seed = app.ConcreteGenericMethodsByRef.Values.First(candidate => candidate.TypeGenericParameters.Count == 1
            && candidate.MethodGenericParameters.Count == 0 && ReferenceEquals(candidate.TypeGenericParameters[0], app.SystemTypes.SystemObjectType));
        var index = app.Metadata.genericMethodTables.First(table => ReferenceEquals(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), seed.MethodRef)).GenericMethodIndex;
        var spec = (Il2CppMethodSpec)typeof(object).GetMethod("MemberwiseClone", BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(app.Metadata.GetMethodSpec(index), null)!;
        spec.methodDefinitionIndex = count.Definition!.MethodIndex;
        var pe = (PE)app.Binary; var body = Convert.FromHexString("8B4118C3");
        var used = app.Binary.ConcreteGenericMethods.Values.SelectMany(value => value).Select(value => value.GenericVariantPtr).ToHashSet();
        var address = app.MethodsByAddress.Keys.First(address => address != 0 && !used.Contains(address)
            && pe.GetRuntimeFunctionRange(address) is { } range && range.Start == address && range.End - address >= (ulong)body.Length
            && pe.IsExceptionHandlerFree(address) && pe.TryReadReadOnlyUnrelocatedBytes(address, 32, out _));
        var raw = (byte[])typeof(PE).GetField("raw", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(pe)!;
        body.CopyTo(raw, checked((int)pe.MapVirtualAddressToRaw(address)));
        var registration = new Cpp2IlMethodRef(spec) { GenericVariantPtr = address };
        app.Binary.ConcreteGenericMethods[count.Definition] = [registration];
        app.ConcreteGenericMethodsByRef.Add(registration, new ConcreteGenericMethodAnalysisContext(registration, app));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FinalSlotPreservesNativeCountWhenADerivedTypeHidesThePublicProperty(bool derivedParameter)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var fixture = Fixture(derivedParameter);
        Assert.That(NativePropertyFieldReads.FindGetter(size, fixture.Method), Is.Not.Null);
        IlGenerator.GenerateIlDirect(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("8B4118C3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeCount>(cpu.Address);
        var memory = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var binary in new[] { image, Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(binary);
                var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var derived = loaded.GetType("Tests.Derived")!;
                var instance = Activator.CreateInstance(derived)!;
                Assert.That(derived.GetProperty("Count")!.GetValue(instance), Is.EqualTo(901));
                var field = typeof(List<object>).GetField("_size", BindingFlags.Instance | BindingFlags.NonPublic)!;
                foreach (var value in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
                {
                    field.SetValue(instance, value);
                    var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 17 + 11)).ToArray();
                    BitConverter.GetBytes(value).CopyTo(before, 24); Marshal.Copy(before, 0, memory, before.Length);
                    Assert.That(run.Invoke(null, [instance]), Is.EqualTo(native(memory)));
                    Assert.That(field.GetValue(instance), Is.EqualTo(value));
                    var after = new byte[64]; Marshal.Copy(memory, after, 0, after.Length); Assert.That(after, Is.EqualTo(before));
                }
                var exception = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]));
                Assert.That(exception!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase("non-final")]
    [TestCase("explicit interface")]
    [TestCase("synchronized")]
    [TestCase("wrong field")]
    public void UnprovenDispatchAndMethodBodiesCannotReplacePrivateStorage(string reason)
    {
        var fixture = Fixture(false);
        Assert.That(NativePropertyFieldReads.FindGetter(size, fixture.Method), Is.Not.Null);
        var attributes = count.OverrideAttributes; var implementation = count.OverrideImplAttributes; var name = count.OverrideName; var offset = size.OverrideOffset;
        try
        {
            if (reason == "non-final") count.Attributes &= ~MethodAttributes.Final;
            if (reason == "explicit interface") count.Name = "System.Collections.ICollection.get_Count";
            if (reason == "synchronized") count.ImplAttributes |= MethodImplAttributes.Synchronized;
            if (reason == "wrong field") size.OverrideOffset = 28;
            Assert.That(NativePropertyFieldReads.FindGetter(size, fixture.Method), Is.Null);
        }
        finally { count.OverrideAttributes = attributes; count.OverrideImplAttributes = implementation; count.OverrideName = name; size.OverrideOffset = offset; }
    }

    [Test]
    public void AScalarGetterCopyCannotInventTheAdjacentVersionWord()
    {
        var fixture = Fixture(false);
        fixture.Result.Type = app.SystemTypes.SystemUInt64Type; fixture.Context.ReturnType = app.SystemTypes.SystemUInt64Type;
        fixture.Method.Signature = MethodSignature.CreateStatic(app.SystemTypes.SystemUInt64Type.ToTypeSignature(), [list.ToTypeSignature()]);
        var access = NativeScalarFieldAccessAnalysisContext.Create(size, new MemoryOperand { WidthBits = 64 });
        fixture.Context.ControlFlowGraph!.Instructions[0].SetOperand(1, new FieldReference(access, fixture.Receiver, access.Offset));
        Assert.That(() => IlGenerator.GenerateIlDirect(fixture.Context, fixture.Method), Throws.TypeOf<DecompilerException>()
            .With.Message.Contains("copied managed field value"));
    }

    private sealed record Input(AssemblyDefinition Assembly, InjectedMethodAnalysisContext Context, MethodDefinition Method, LocalVariable Receiver, LocalVariable Result);

    private Input Fixture(bool derivedParameter)
    {
        var assembly = new AssemblyDefinition("FinalGetter" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FinalGetter.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var derived = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Derived", list, TypeAttributes.Public);
        var definition = new TypeDefinition("Tests", "Derived", A.TypeAttributes.Public, list.ToTypeSignature().ToTypeDefOrRef()); module.TopLevelTypes.Add(definition);
        derived.PutExtraData("AsmResolverType", definition);
        var getterContext = derived.InjectMethodContext("get_Count", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.SpecialName);
        derived.InjectPropertyContext("Count", app.SystemTypes.SystemInt32Type, getterContext, null, PropertyAttributes.None);
        var getter = new MethodDefinition("get_Count", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32)); definition.Methods.Add(getter);
        getter.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = true };
        getter.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 901); getter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        getterContext.PutExtraData("AsmResolverMethod", getter);
        definition.Properties.Add(new PropertyDefinition("Count", A.PropertyAttributes.None, PropertySignature.CreateInstance(module.CorLibTypeFactory.Int32)) { GetMethod = getter });
        var ctor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)); definition.Methods.Add(ctor);
        ctor.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = true };
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, new ConcreteGenericMethodAnalysisContext(list.GenericType.Methods.Single(method => method.Name == ".ctor" && method.Parameters.Count == 0), list.GenericArguments, []).ToMethodDescriptor());
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        TypeAnalysisContext parameter = derivedParameter ? derived : list;
        var receiver = new LocalVariable("list", new Register(null, "list"), parameter) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "result"), app.SystemTypes.SystemInt32Type);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [parameter]) { Locals = [receiver, result], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph(
                [new Instruction(0, OpCode.Move, result, new FieldReference(size, receiver, 24)), new Instruction(1, OpCode.Return, result)]) };
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [parameter.ToTypeSignature()])); calls.Methods.Add(method);
        return new(assembly, context, method, receiver, result);
    }

    private static byte[] Recompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("FinalGetter.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("FinalGetter.dll", new MemoryStream(image));
        var source = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsString();
        Assert.That(source, Does.Not.Contain("_size").And.Contain(".Count"));
        var compilation = CSharpCompilation.Create("FinalGetterSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, emitted.Diagnostics)); return output.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int NativeCount(nint list);
}
