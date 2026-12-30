using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;

namespace Cpp2IL.Core.Utils;

// A private field can share its metadata name with an event. Give that
// storage its own C# name, including references through generic owners.
internal static class CSharpEventStorage
{
    private sealed record Storage(FieldDefinition Field, string Name);

    internal static void Restore(IReadOnlyList<ModuleDefinition> modules, List<string> report)
    {
        var fields = modules.Where(module => !OutputFormats.CsRecoveryOutputFormat.IsFrameworkAssembly(module.Assembly!.Name!))
            .SelectMany(module => module.GetAllTypes()).SelectMany(type => type.Fields)
            .Where(field => field.IsPrivate && field.Signature != null && field.DeclaringType!.Events.Any(@event =>
                @event.Name == field.Name && @event.EventType != null
                && SignatureComparer.Default.Equals(@event.EventType.ToTypeSignature(false), field.Signature.FieldType)))
            .GroupBy(field => Key(field.DeclaringModule!.Assembly!.FullName, field.DeclaringType!.FullName, field.Name!))
            .Where(group => group.Count() == 1).ToDictionary(group => group.Key, group => group.Single());
        if (fields.Count == 0) return;
        var storages = new Dictionary<string, Storage>();
        foreach (var pair in fields)
        {
            var field = pair.Value;
            var owner = field.DeclaringType!;
            var occupied = new HashSet<string>(owner.Fields.Select(member => member.Name!.ToString())
                .Concat(owner.Events.Select(member => member.Name!.ToString()))
                .Concat(owner.Properties.Select(member => member.Name!.ToString()))
                .Concat(owner.Methods.Select(member => member.Name!.ToString())));
            var ordinal = 0;
            var name = "Cpp2IL_EventStorage_" + ordinal;
            while (occupied.Contains(name)) name = "Cpp2IL_EventStorage_" + ++ordinal;
            // Reserve names before changing definitions so two event fields
            // in one owner cannot select the same new identifier.
            while (storages.Values.Any(storage => ReferenceEquals(storage.Field.DeclaringType, owner) && storage.Name == name))
                name = "Cpp2IL_EventStorage_" + ++ordinal;
            storages.Add(pair.Key, new Storage(field, name));
        }
        foreach (var module in modules)
        foreach (var reference in module.GetImportedMemberReferences())
        {
            if (reference.Signature is not FieldSignature signature || reference.DeclaringType is not { } owner) continue;
            var declaration = owner switch
            {
                TypeSpecification { Signature: GenericInstanceTypeSignature generic } => generic.GenericType,
                _ => owner,
            };
            var scope = declaration.Scope;
            while (scope is TypeReference parent) scope = parent.Scope;
            var assembly = declaration is TypeDefinition definition ? definition.DeclaringModule!.Assembly!.FullName
                : scope is AssemblyReference referenced ? referenced.FullName
                : scope is ModuleDefinition local ? local.Assembly!.FullName : null;
            if (assembly != null && storages.TryGetValue(Key(assembly, declaration.FullName, reference.Name!), out var storage)
                && SignatureComparer.Default.Equals(signature, storage.Field.Signature)) reference.Name = storage.Name;
        }
        foreach (var storage in storages.Values)
        {
            var field = storage.Field;
            report.Add($"{field.DeclaringModule!.Name}: {field.FullName}: represented private event storage as {storage.Name}");
            field.Name = storage.Name;
        }
    }

    private static string Key(string assembly, string type, string name) => assembly + "\n" + type + "\n" + name;
}
