using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Utils;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class EventStorageMetadataTests
{
    [TestCase("assembly")]
    [TestCase("signature")]
    [TestCase("public")]
    public void RenamingRequiresTheExactPrivateFieldAndAssemblyIdentity(string kind)
    {
        var assembly = new AssemblyDefinition("EventNames", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("EventNames.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Owner", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var action = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Action");
        var field = new FieldDefinition("Changed", kind == "public" ? AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public : AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Private, action.ToTypeSignature(false)); owner.Fields.Add(field);
        owner.Events.Add(new EventDefinition("Changed", 0, action));
        var referenceOwner = kind == "assembly" ? new TypeReference(module, new AssemblyReference("EventNames", new Version(2, 0, 0, 0)), "Tests", "Owner") : (ITypeDefOrRef)owner;
        var reference = new MemberReference(referenceOwner, "Changed", new FieldSignature(kind == "signature" ? module.CorLibTypeFactory.Int32 : action.ToTypeSignature(false)));
        var method = new MethodDefinition("Read", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); owner.Methods.Add(method);
        method.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
        method.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldnull);
        method.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldfld, reference);
        method.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Pop);
        method.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
        var parsed = ModuleDefinition.FromBytes(Serialize(module));
        CSharpEventStorage.Restore([parsed], []);
        Assert.That(parsed.GetImportedMemberReferences().Single(member => member.Signature is FieldSignature).Name!.ToString(), Is.EqualTo("Changed"));
        Assert.That(parsed.GetAllTypes().Single(type => type.Name == "Owner").Fields.Single().Name!.ToString() == "Changed", Is.EqualTo(kind == "public"));
    }

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, true, false)]
    [TestCase(false, false, true)]
    [TestCase(true, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, true, true)]
    public void EventFieldReferencesKeepStorageIdentityAcrossGenericOwnersAndCSharp(bool generic, bool isStatic, bool nested)
    {
        var suffix = generic ? "<T>" : "";
        var argument = generic ? "T" : "int";
        var qualifier = isStatic ? "static " : "";
        var source = "using System; namespace Tests { " + (nested ? "public class Container { " : "") + "public class Owner" + suffix + " { private " + qualifier
            + "Action<" + argument + "> storage; private int Cpp2IL_EventStorage_0; public " + qualifier
            + "event Action<" + argument + "> Changed { add { storage += value; } remove { storage -= value; } } public " + qualifier
            + "void Replace(Action<" + argument + "> value) { storage = value; } public " + qualifier
            + "void Raise(" + argument + " value) { storage?.Invoke(value); } public " + qualifier
            + "ref Action<" + argument + "> Address() { return ref storage; } } }" + (nested ? " }" : "");
        var module = ModuleDefinition.FromBytes(Compile(source));
        // The fixture models stripped native metadata. The modern compiler's
        // reserved ref-safety module marker is not part of that input.
        foreach (var attribute in module.CustomAttributes.Where(attribute =>
            attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.Name!.ToString().Split('`')[0] == "Owner");
        var field = owner.Fields.Single(candidate => candidate.Name == "storage");
        foreach (var reference in module.GetImportedMemberReferences().Where(reference => reference.Name == "storage" && reference.Signature is FieldSignature))
            reference.Name = "Changed";
        field.Name = "Changed";
        var raw = Serialize(module);
        var rawMethods = owner.Methods.ToDictionary(method => method.FullName, method => method.CilMethodBody!.Instructions.Count);
        var report = new List<string>();
        CSharpEventStorage.Restore([module], report);
        Assert.That(field.Name!.ToString(), Is.Not.EqualTo("Changed").And.Not.EqualTo("Cpp2IL_EventStorage_0"));
        Assert.That(owner.Events.Single().Name!.ToString(), Is.EqualTo("Changed"));
        Assert.That(field.IsPrivate, Is.True);
        Assert.That(owner.Methods.ToDictionary(method => method.FullName, method => method.CilMethodBody!.Instructions.Count), Is.EquivalentTo(rawMethods));
        Assert.That(report, Has.Count.EqualTo(1));
        var restored = Serialize(module);
        var rebuilt = NativeScalarStackStorageTests.Recompile(restored);
        foreach (var image in new[] { raw, restored, rebuilt })
        {
            var loaded = Reflection.Assembly.Load(image);
            var type = loaded.GetType((nested ? "Tests.Container+" : "Tests.") + (generic ? "Owner`1" : "Owner"))!;
            if (generic) type = type.MakeGenericType(typeof(int));
            var instance = isStatic ? null : Activator.CreateInstance(type);
            var changed = type.GetEvent("Changed")!;
            var replace = type.GetMethod("Replace")!; var raise = type.GetMethod("Raise")!;
            var effects = new List<int>();
            Action<int> first = value => effects.Add(value + 10); Action<int> second = value => effects.Add(value + 100);
            changed.AddEventHandler(instance, first); changed.AddEventHandler(instance, second);
            raise.Invoke(instance, [3]); Assert.That(effects, Is.EqualTo(new[] { 13, 103 })); effects.Clear();
            changed.RemoveEventHandler(instance, first); raise.Invoke(instance, [4]); Assert.That(effects, Is.EqualTo(new[] { 104 })); effects.Clear();
            replace.Invoke(instance, [first]); raise.Invoke(instance, [5]); Assert.That(effects, Is.EqualTo(new[] { 15 })); effects.Clear();
            replace.Invoke(instance, [null]); raise.Invoke(instance, [6]); Assert.That(effects, Is.Empty);
            var address = type.GetMethod("Address")!.CreateDelegate<StorageAddress>(instance);
            ref var storage = ref address(); storage = second;
            raise.Invoke(instance, [7]); Assert.That(effects, Is.EqualTo(new[] { 107 })); effects.Clear();
            replace.Invoke(instance, [first]); Assert.That(ReferenceEquals(storage, first), Is.True);
        }
        Assert.That(ModuleDefinition.FromBytes(raw).GetAllTypes().Single(type => type.Name!.ToString().Split('`')[0] == "Owner").Fields.Any(candidate => candidate.Name == "Changed"), Is.True);
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("EventStorage" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(LanguageVersion.CSharp10))],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var stream = new MemoryStream(); var result = compilation.Emit(stream);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics)); return stream.ToArray();
    }

    private static byte[] Serialize(ModuleDefinition module)
    {
        using var stream = new MemoryStream(); module.Write(stream); return stream.ToArray();
    }

    private delegate ref Action<int> StorageAddress();
}
