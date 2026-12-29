using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Metadata;
using LibCpp2IL.BinaryStructures;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ValueTypeMethodAccessorTests
{
    public sealed class Marker { public int Number = 71; }

    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, false, true)]
    [TestCase(true, true, true)]
    public void InterfaceAccessorsKeepStructStorageReferenceArgumentsAndMappedBody(bool genericOwner, bool explicitName, bool genericMethod)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("StructAccessor" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var contract = assembly.InjectType("Tests", "IUpdate", null, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var reference = new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var declaration = contract.InjectMethodContext("Update", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot, reference);
        var owner = assembly.InjectType("Tests", "Owner", app.SystemTypes.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        if (genericOwner)
            owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
                GenericParameterAttributes.None, owner));
        owner.InterfaceContexts.Add(contract);
        var field = owner.InjectFieldContext("Value", app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("Identity", app.SystemTypes.SystemObjectType, FieldAttributes.Public);
        var target = owner.InjectMethodContext(explicitName ? "alias::Tests.IUpdate.Update" : "Update", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot, reference);
        target.Overrides.Add(declaration);
        InjectedMethodAnalysisContext? factory = null;
        if (genericMethod)
        {
            factory = assembly.InjectType("Tests", "Factory", app.SystemTypes.SystemObjectType, TypeAttributes.Public)
                .InjectMethodContext("New", app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static);
            foreach (var method in new[] { declaration, target, factory })
            {
                var parameter = new GenericParameterTypeAnalysisContext(method == target ? "Cpp2ILExplicitImplementation_0" : "Tag", 0,
                    Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.ReferenceTypeConstraint | GenericParameterAttributes.DefaultConstructorConstraint, method);
                method.GenericParameters.Add(parameter);
                if (method == factory) method.ReturnType = parameter;
            }
        }
        var aliases = new[] { "RunAliasDirect", "RunAliasVirtual" }.Select(name => owner.InjectMethodContext(name,
            app.SystemTypes.SystemInt32Type, MethodAttributes.Public)).ToArray();
        var boxed = owner.InjectMethodContext("RunBoxed", app.SystemTypes.SystemInt32Type, MethodAttributes.Public, reference);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        var value = field.GetExtraData<FieldDefinition>("AsmResolverField")!;
        var receiverType = genericOwner ? new GenericInstanceTypeSignature(original.DeclaringType!, true,
            [new GenericParameterSignature(GenericParameterType.Type, 0)]).ToTypeDefOrRef() : original.DeclaringType!;
        var valueReference = new MemberReference(receiverType, value.Name, value.Signature);
        original.CilMethodBody = new CilMethodBody(); var il = original.CilMethodBody.Instructions;
        if (factory != null)
        {
            var creator = factory.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            var creatorBody = (creator.CilMethodBody = new CilMethodBody()).Instructions;
            creatorBody.Add(CilOpCodes.Call, ((IMethodDefOrRef)creator.DeclaringModule!.DefaultImporter.ImportMethod(typeof(Activator).GetMethods()
                .Single(method => method.Name == "CreateInstance" && method.IsGenericMethodDefinition)))
                .MakeGenericInstanceMethod([new GenericParameterSignature(GenericParameterType.Method, 0)]));
            creatorBody.Add(CilOpCodes.Ret);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, creator.MakeGenericInstanceMethod([new GenericParameterSignature(GenericParameterType.Method, 0)]));
            il.Add(CilOpCodes.Stfld, new MemberReference(receiverType, "Identity", new FieldSignature(original.DeclaringModule!.CorLibTypeFactory.Object)));
        }
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, valueReference);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, valueReference);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4, 17);
        il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stind_I4);
        var success = new CilInstruction(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ldc_I4, 54); il.Add(CilOpCodes.Bne_Un, success.CreateLabel());
        il.Add(CilOpCodes.Ldstr, "mapped body failure");
        il.Add(CilOpCodes.Newobj, original.DeclaringModule!.DefaultImporter.ImportMethod(typeof(InvalidOperationException).GetConstructor([typeof(string)])!));
        il.Add(CilOpCodes.Throw); il.Add(success); il.Add(CilOpCodes.Ldfld, valueReference); il.Add(CilOpCodes.Ret);
        RecoveredMethodAccessors.Prepare(app);
        var helpers = original.DeclaringType!.Methods.Where(method => method.Name!.ToString().StartsWith("Cpp2IL_Invoke")).ToArray();
        Assert.That(helpers, Has.Length.EqualTo(2));
        Assert.That(helpers.Single(method => method.Name!.ToString().StartsWith("Cpp2IL_InvokeVirtual")).CilMethodBody!.Instructions
            .Any(instruction => instruction.OpCode == CilOpCodes.Constrained), Is.True);
        Assert.That(helpers.All(method => method.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call || instruction.OpCode == CilOpCodes.Callvirt)
            .Operand is IMethodDescriptor destination && destination.Name == original.Name), Is.True);
        foreach (var alias in aliases)
        {
            var method = alias.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            var helper = helpers.Single(helper => helper.Name!.ToString().StartsWith(alias.Name.EndsWith("Virtual") ? "Cpp2IL_InvokeVirtual" : "Cpp2IL_InvokeMethod"));
            IMethodDescriptor call = new MemberReference(receiverType, helper.Name, helper.Signature);
            if (genericMethod) call = ((IMethodDefOrRef)call).MakeGenericInstanceMethod([method.DeclaringModule!.CorLibTypeFactory.Object]);
            var body = (method.CilMethodBody = new CilMethodBody()).Instructions;
            body.Add(CilOpCodes.Ldarg_0); body.Add(CilOpCodes.Ldarg_0); body.Add(CilOpCodes.Ldflda, valueReference); body.Add(CilOpCodes.Call, call); body.Add(CilOpCodes.Ret);
        }
        var boxedBody = (boxed.GetExtraData<MethodDefinition>("AsmResolverMethod")!.CilMethodBody = new CilMethodBody()).Instructions;
        boxedBody.Add(CilOpCodes.Ldarg_0); boxedBody.Add(CilOpCodes.Ldobj, receiverType); boxedBody.Add(CilOpCodes.Box, receiverType);
        var boxedCall = declaration.ToMethodDescriptor();
        if (genericMethod) boxedCall = ((IMethodDefOrRef)boxedCall).MakeGenericInstanceMethod([original.DeclaringModule!.CorLibTypeFactory.Object]);
        boxedBody.Add(CilOpCodes.Ldarg_1); boxedBody.Add(CilOpCodes.Callvirt, boxedCall); boxedBody.Add(CilOpCodes.Ret);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!);
        var legacy = ModuleDefinition.FromBytes(image);
        var legacyOwner = legacy.GetAllTypes().Single(type => type.Name == "Owner");
        foreach (var helper in legacyOwner.Methods.Where(method => method.Name!.ToString().StartsWith("Cpp2IL_Invoke")))
        {
            var body = helper.CilMethodBody!;
            foreach (var prefix in body.Instructions.Where(instruction => instruction.OpCode == CilOpCodes.Constrained).ToArray()) body.Instructions.Remove(prefix);
            var call = body.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Call || instruction.OpCode == CilOpCodes.Callvirt);
            IMethodDefOrRef oldTarget = legacyOwner.MethodImplementations.Single().Declaration!;
            call.OpCode = CilOpCodes.Callvirt;
            call.Operand = genericMethod ? oldTarget.MakeGenericInstanceMethod([new GenericParameterSignature(GenericParameterType.Method, 0)]) : oldTarget;
        }
        var reports = new System.Collections.Generic.List<string>();
        // Round-trip the legacy graph so the proof uses parsed CIL operands.
        using var legacyImage = new MemoryStream(); legacy.Write(legacyImage); legacy = ModuleDefinition.FromBytes(legacyImage.ToArray());
        foreach (var kind in new[] { "effect", "load", "name", "signature", "local" })
        {
            var rejected = ModuleDefinition.FromBytes(legacyImage.ToArray());
            var helper = rejected.GetAllTypes().SelectMany(type => type.Methods).Single(method => method.Name!.ToString().StartsWith("Cpp2IL_InvokeMethod"));
            if (kind == "effect") helper.CilMethodBody!.Instructions.Insert(0, new CilInstruction(CilOpCodes.Call,
                rejected.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!)));
            if (kind == "load") helper.CilMethodBody!.Instructions[0].OpCode = CilOpCodes.Ldarg_1;
            if (kind == "name") helper.Name = "UserForwarder";
            if (kind == "signature") helper.Signature!.ReturnType = rejected.CorLibTypeFactory.Int64;
            if (kind == "local") helper.CilMethodBody!.LocalVariables.Add(new CilLocalVariable(rejected.CorLibTypeFactory.Object));
            var before = helper.CilMethodBody!.Instructions.Select(instruction => instruction.ToString()).ToArray();
            CSharpValueTypeMethodAccessors.Restore([rejected], []);
            Assert.That(helper.CilMethodBody.Instructions.Select(instruction => instruction.ToString()), Is.EqualTo(before), kind);
        }
        CSharpValueTypeMethodAccessors.Restore([legacy], reports);
        Assert.That(reports, Has.Count.EqualTo(2));
        CSharpValueTypeMethodAccessors.Restore([legacy], reports);
        Assert.That(reports, Has.Count.EqualTo(2), "Restoration is idempotent.");
        using var repairedImage = new MemoryStream(); legacy.Write(repairedImage);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("StructAccessor.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("StructAccessor.dll", new MemoryStream(repairedImage.ToArray()));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredExplicitInterfaceCalls());
        decompiler.AstTransforms.Add(new EscapeInvalidIdentifiers());
        var source = decompiler.DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("StructAccessorSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source);
        foreach (var bytes in new[] { image, repairedImage.ToArray(), output.ToArray() })
        {
            var loader = new AssemblyLoadContext("StructAccessor" + Guid.NewGuid().ToString("N"), true);
            try
            {
                var loaded = loader.LoadFromStream(new MemoryStream(bytes));
                var ownerType = loaded.GetTypes().Single(type => type.Namespace == "Tests" && type.Name.StartsWith("Owner", StringComparison.Ordinal));
                if (genericOwner) ownerType = ownerType.MakeGenericType(typeof(string));
                Assert.That(ownerType.IsValueType, Is.True);
                var mapping = ownerType.GetInterfaceMap(loaded.GetType("Tests.IUpdate")!);
                Assert.That(mapping.TargetMethods.Single().IsPrivate, Is.True);
                foreach (var definition in ownerType.GetMethods().Where(method => method.Name.StartsWith("Cpp2IL_Invoke")))
                foreach (var input in new[] { 0, -1, int.MinValue, int.MaxValue, 37 })
                {
                    var helper = genericMethod ? definition.MakeGenericMethod(typeof(Marker)) : definition;
                    if (genericMethod) Assert.That(definition.GetGenericArguments().Single().GenericParameterAttributes,
                        Is.EqualTo(GenericParameterAttributes.ReferenceTypeConstraint | GenericParameterAttributes.DefaultConstructorConstraint));
                    var receiver = Activator.CreateInstance(ownerType)!; var marker = new object();
                    ownerType.GetField("Value")!.SetValue(receiver, 11); ownerType.GetField("Identity")!.SetValue(receiver, marker);
                    object[] arguments = [input];
                    if (input == 37)
                    {
                        var failure = Assert.Throws<TargetInvocationException>(() => helper.Invoke(receiver, arguments));
                        Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>().With.Message.EqualTo("mapped body failure"));
                    }
                    else
                    {
                        Assert.That(helper.Invoke(receiver, arguments), Is.EqualTo(unchecked(11 + input)), source);
                        Assert.That(arguments[0], Is.EqualTo(unchecked(input + 17)));
                    }
                    Assert.That(ownerType.GetField("Value")!.GetValue(receiver), Is.EqualTo(unchecked(11 + input)), source);
                    var stored = ownerType.GetField("Identity")!.GetValue(receiver);
                    if (genericMethod) { Assert.That(stored, Is.TypeOf<Marker>()); Assert.That(((Marker)stored!).Number, Is.EqualTo(71)); }
                    else Assert.That(stored, Is.SameAs(marker));
                    GC.Collect(); Assert.That(ownerType.GetField("Identity")!.GetValue(receiver), Is.SameAs(stored));
                }
                foreach (var alias in aliases)
                {
                    var receiver = Activator.CreateInstance(ownerType)!; ownerType.GetField("Value")!.SetValue(receiver, 11);
                    Assert.That(ownerType.GetMethod(alias.Name)!.Invoke(receiver, []), Is.EqualTo(39));
                    Assert.That(ownerType.GetField("Value")!.GetValue(receiver), Is.EqualTo(39), "The ref argument aliases the original receiver field.");
                }
                var boxedReceiver = Activator.CreateInstance(ownerType)!; ownerType.GetField("Value")!.SetValue(boxedReceiver, 11);
                object[] boxedArguments = [7];
                Assert.That(ownerType.GetMethod("RunBoxed")!.Invoke(boxedReceiver, boxedArguments), Is.EqualTo(18));
                Assert.That(boxedArguments[0], Is.EqualTo(24));
                Assert.That(ownerType.GetField("Value")!.GetValue(boxedReceiver), Is.EqualTo(11), "An original boxing call still mutates its boxed copy.");
            }
            finally { loader.Unload(); }
        }
    }
}
