using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericBaseTypeTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup() => app = TestGameLoader.LoadSimple2019Game();

    [Test]
    public void RawMetadataGenericInstancesRetainTheirDeclaredBases()
    {
        var instances = app.AllTypes.SelectMany(type => type.Fields).Select(field => field.FieldType)
            .OfType<GenericInstanceTypeAnalysisContext>().Where(type => type.GenericType.BaseType != null).ToArray();
        Assert.That(instances, Is.Not.Empty);
        foreach (var instance in instances)
        {
            Assert.That(instance.BaseType, Is.Not.Null, instance.FullName);
            if (instance.GenericType.BaseType is not GenericInstanceTypeAnalysisContext)
                Assert.That(instance.BaseType, Is.SameAs(instance.GenericType.BaseType), instance.FullName);
        }
    }

    [Test]
    public void ClosedBasesSubstituteReorderedAndNestedArguments()
    {
        var assembly = app.InjectAssembly("GenericBases" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var parent = Generic(assembly, "Parent", 2, app.SystemTypes.SystemObjectType);
        var child = Generic(assembly, "Child", 2, app.SystemTypes.SystemObjectType);
        child.BaseType = parent.MakeGenericInstanceType([new SzArrayTypeAnalysisContext(child.GenericParameters[1]), child.GenericParameters[0]]);
        var instance = child.MakeGenericInstanceType([app.SystemTypes.SystemInt32Type, app.SystemTypes.SystemStringType]);
        var actual = (GenericInstanceTypeAnalysisContext)instance.BaseType!;
        Assert.That(actual.GenericType, Is.SameAs(parent));
        Assert.That(((SzArrayTypeAnalysisContext)actual.GenericArguments[0]).ElementType, Is.SameAs(app.SystemTypes.SystemStringType));
        Assert.That(actual.GenericArguments[1], Is.SameAs(app.SystemTypes.SystemInt32Type));
        Assert.That(actual.BaseType, Is.SameAs(app.SystemTypes.SystemObjectType));
        Assert.That(instance.BaseType, Is.SameAs(actual), "The resolved hierarchy has a stable identity.");
    }

    [Test]
    public void ABaseCanMentionTheDerivedGenericInstanceWithoutEagerRecursion()
    {
        var assembly = app.InjectAssembly("RecursiveBases" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var node = Generic(assembly, "Node", 1, app.SystemTypes.SystemObjectType);
        var tree = Generic(assembly, "Tree", 1, app.SystemTypes.SystemObjectType);
        tree.BaseType = node.MakeGenericInstanceType([tree.MakeGenericInstanceType([tree.GenericParameters[0]])]);
        var instance = tree.MakeGenericInstanceType([app.SystemTypes.SystemInt32Type]);
        var actual = (GenericInstanceTypeAnalysisContext)instance.BaseType!;
        var argument = (GenericInstanceTypeAnalysisContext)actual.GenericArguments[0];
        Assert.That(actual.GenericType, Is.SameAs(node));
        Assert.That(argument.GenericType, Is.SameAs(tree));
        Assert.That(argument.GenericArguments[0], Is.SameAs(app.SystemTypes.SystemInt32Type));
        Assert.That(actual.BaseType, Is.SameAs(app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void GenericInterfacesHaveNoClassBase()
    {
        var assembly = app.InjectAssembly("InterfaceBases" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var contract = Generic(assembly, "Contract", 1, null);
        contract.OverrideAttributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract;
        Assert.That(contract.MakeGenericInstanceType([app.SystemTypes.SystemStringType]).BaseType, Is.Null);
    }

    [Test]
    public void AFieldOnANonGenericAncestorSurvivesAGenericIntermediateBase()
    {
        var assembly = app.InjectAssembly("InheritedField" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var parent = assembly.InjectType("Tests", "Parent", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = parent.InjectFieldContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        field.OverrideOffset = 16;
        var middle = Generic(assembly, "Middle", 1, parent);
        var leaf = assembly.InjectType("Tests", "Leaf", middle.MakeGenericInstanceType([app.SystemTypes.SystemStringType]), TypeAttributes.Public);
        var context = leaf.InjectMethodContext("Read", app.SystemTypes.SystemInt32Type, MethodAttributes.Public);
        var receiver = new LocalVariable("this", new Register(null, "rcx"), leaf) { IsThis = true };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        context.Locals = [receiver, result];
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Move, result, new MemoryOperand(receiver, addend: 16) { WidthBits = 32 }),
            new Instruction(1, OpCode.Return, result)]);
        Assert.That(MetadataResolver.ResolveFieldOffsets(context), Is.True);
        var resolved = (FieldReference)context.ControlFlowGraph.Instructions.First().Operands[1];
        Assert.That(resolved.Field, Is.SameAs(field));
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var definition = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        IlGenerator.GenerateIl(context, definition);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var model = assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var module = model.ManifestModule!;
        var leafType = leaf.GetExtraData<TypeDefinition>("AsmResolverType")!;
        // A static observer takes an existing instance, so no constructor or
        // unrelated empty method body participates in the execution check.
        var observer = new MethodDefinition("Observe", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public
            | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [leafType.ToTypeSignature()]));
        leafType.Methods.Add(observer);
        observer.CilMethodBody = new CilMethodBody();
        observer.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        observer.CilMethodBody.Instructions.Add(CilOpCodes.Call, definition);
        observer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(model);
        var source = NativeScalarStackStorageTests.Recompile(image);
        foreach (var binary in new[] { image, source })
        {
            var loaded = Assembly.Load(binary);
            var type = loaded.GetType("Tests.Leaf")!;
            var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
            var value = type.GetField("Value")!;
            foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
            {
                value.SetValue(instance, bits);
                Assert.That(type.GetMethod("Observe")!.Invoke(null, [instance]), Is.EqualTo(bits));
            }
        }
    }

    private static InjectedTypeAnalysisContext Generic(AssemblyAnalysisContext assembly, string name, int arity, TypeAnalysisContext? parent)
    {
        var type = assembly.InjectType("Tests", name + "`" + arity, parent, TypeAttributes.Public);
        for (var index = 0; index < arity; index++)
            type.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T" + index, index,
                Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, type));
        return type;
    }
}
