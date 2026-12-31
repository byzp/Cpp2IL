using System;
using System.Linq;
using System.Reflection;
using System.IO;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class FreshReadonlyReferenceInitializationTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void FreshInitializationPreservesReadonlyMetadataIdentityAndSkipsTheUncalledConstructor(bool copied)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var owner = new GenericInstanceTypeAnalysisContext(definition, [app.SystemTypes.SystemInt32Type]);
        var original = definition.Fields.Single(field => field.Name == "_items");
        var field = new ConcreteGenericFieldAnalysisContext(original, owner);
        var assembly = new AssemblyDefinition("FreshReadonly" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FreshReadonly.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        FrameworkReferenceFieldEmitter.Prepare(module);
        var model = new TypeDefinition("Tests", "State`1", A.TypeAttributes.Public | A.TypeAttributes.BeforeFieldInit, module.CorLibTypeFactory.Object.Type);
        model.GenericParameters.Add(new GenericParameter("T")); module.TopLevelTypes.Add(model); definition.PutExtraData("AsmResolverType", model);
        var data = new FieldDefinition(original.Name, A.FieldAttributes.Private | A.FieldAttributes.InitOnly,
            new GenericParameterSignature(GenericParameterType.Type, 0).MakeSzArrayType()); model.Fields.Add(data); original.PutExtraData("AsmResolverField", data);
        var count = new FieldDefinition("ConstructorCount", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        var tag = new FieldDefinition("Tag", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32); model.Fields.Add(count); model.Fields.Add(tag);
        var constructor = new MethodDefinition(".ctor", A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)); model.Methods.Add(constructor); constructor.CilMethodBody = new CilMethodBody();
        var il = constructor.CilMethodBody.Instructions;
        var self = new GenericInstanceTypeSignature(model, false, [new GenericParameterSignature(GenericParameterType.Type, 0)]).ToTypeDefOrRef();
        var tagAccess = new MemberReference(self, tag.Name, tag.Signature);
        var countAccess = new MemberReference(self, count.Name, count.Signature);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, module.CorLibTypeFactory.Object.Type.CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4, 917); il.Add(CilOpCodes.Stfld, tagAccess);
        il.Add(CilOpCodes.Ldsfld, countAccess); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, countAccess); il.Add(CilOpCodes.Ret);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var input = new LocalVariable("value", new Register(null, "rcx"), field.FieldType) { ParameterIndex = 0 };
        var allocated = new LocalVariable("allocated", new Register(null, "rax"), owner);
        var alias = new LocalVariable("alias", new Register(null, "rbx"), owner);
        var receiver = copied ? alias : allocated;
        var rows = new System.Collections.Generic.List<Instruction> { new(0, OpCode.Newobj, allocated, owner) { NativeAllocatorInitializesClass = true } };
        if (copied) rows.Add(new Instruction(1, OpCode.Move, alias, allocated));
        rows.Add(new Instruction(rows.Count, OpCode.Move, new FieldReference(field, receiver, field.Offset), input));
        rows.Add(new Instruction(rows.Count, OpCode.Return, receiver));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", owner,
            MethodAttributes.Public | MethodAttributes.Static, [field.FieldType])
        { Locals = [input, allocated, alias], ParameterLocals = [input], ControlFlowGraph = new ISILControlFlowGraph(rows) };
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(owner.ToTypeSignature(), [field.FieldType.ToTypeSignature()])); calls.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var binary in new[] { image, Recompile(image) })
        {
            var loaded = System.Reflection.Assembly.Load(binary); var state = loaded.GetType("Tests.State`1")!.MakeGenericType(typeof(int));
            var storage = state.GetField(original.Name, BindingFlags.Instance | BindingFlags.NonPublic)!;
            Assert.That(storage.IsInitOnly, Is.True);
            foreach (var value in new object?[] { null, new[] { 11, 22, 33 }, new[] { 71, 72 } })
            {
                var returned = loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null, [value])!;
                GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
                Assert.That(storage.GetValue(returned), Is.SameAs(value));
                Assert.That(state.GetField("Tag")!.GetValue(returned), Is.EqualTo(0));
                Assert.That(state.GetField("ConstructorCount")!.GetValue(null), Is.EqualTo(0));
            }
        }
    }

    private static byte[] Recompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("FreshReadonly.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("FreshReadonly.dll", new MemoryStream(image));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("FreshReadonlySource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Runtime.Serialization.Formatters.dll" }
                .Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))), new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, emitted.Diagnostics));
        return output.ToArray();
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExistingOrPublishedReceiversCannotAuthorizeReadonlyInitialization(bool published)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var owner = new GenericInstanceTypeAnalysisContext(definition, [app.SystemTypes.SystemInt32Type]);
        var field = new ConcreteGenericFieldAnalysisContext(definition.Fields.Single(field => field.Name == "_items"), owner);
        var receiver = new LocalVariable("receiver", new Register(null, "rax"), owner);
        var value = new LocalVariable("value", new Register(null, "rdx"), app.SystemTypes.SystemObjectType) { ParameterIndex = 1 };
        var rows = new System.Collections.Generic.List<Instruction>();
        if (published)
        {
            rows.Add(new Instruction(0, OpCode.Newobj, receiver, owner));
            var escape = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", app.SystemTypes.SystemVoidType,
                MethodAttributes.Static, [owner]);
            rows.Add(new Instruction(1, OpCode.CallVoid, escape, receiver));
        }
        else receiver.ParameterIndex = 0;
        var access = new FieldReference(field, receiver, field.Offset);
        var store = new Instruction(rows.Count, OpCode.Move, access, value); rows.Add(store); rows.Add(new Instruction(rows.Count, OpCode.Return));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, [owner, app.SystemTypes.SystemObjectType]) { ControlFlowGraph = new ISILControlFlowGraph(rows) };
        Assert.That(Cpp2IL.Core.Analysis.NativeFreshObjectInitialization.IsUnescaped(context, store, access), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ABackEdgeCannotRepeatInitializationOfTheSameAllocatedObject(bool published)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = app.SystemTypes.SystemObjectType;
        var receiver = new LocalVariable("receiver", new Register(null, "rax"), owner);
        var field = new InjectedFieldAnalysisContext("Value", owner, FieldAttributes.Public, owner, 16);
        var access = new FieldReference(field, receiver, 16);
        var header = new Instruction(2, OpCode.Nop);
        var store = new Instruction(3, OpCode.Move, access, new Immediate(0));
        var rows = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.Newobj, receiver, owner), new(1, OpCode.Jump, header), header, store
        };
        if (published)
        {
            var observe = new InjectedMethodAnalysisContext(owner, "Observe", app.SystemTypes.SystemVoidType,
                MethodAttributes.Static, [owner]);
            rows.Add(new Instruction(rows.Count, OpCode.CallVoid, observe, receiver));
        }
        rows.Add(new Instruction(rows.Count, OpCode.ConditionalJump, header, new Immediate(1)));
        rows.Add(new Instruction(rows.Count, OpCode.Return));
        var context = new InjectedMethodAnalysisContext(owner, "Run", app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, []) { ControlFlowGraph = new ISILControlFlowGraph(rows) };
        Assert.That(Cpp2IL.Core.Analysis.NativeFreshObjectInitialization.IsUnescaped(context, store, access), Is.False);
    }
}
