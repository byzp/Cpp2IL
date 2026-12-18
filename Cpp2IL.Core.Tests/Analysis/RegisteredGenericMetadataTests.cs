using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;

namespace Cpp2IL.Core.Tests.Analysis;

public class RegisteredGenericMetadataTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void ExactMethodSpecMetadataReusesTheRegisteredEntryAndManagedContext(bool newer)
    {
        var app = newer ? TestGameLoader.LoadSimple2022Game() : TestGameLoader.LoadSimple2019Game();
        var count = 0;
        foreach (var group in app.Metadata.genericMethodTables.GroupBy(table => table.GenericMethodIndex))
        {
            var indices = group.Select(table => (table.methodIndex, table.adjustorThunk)).Distinct().ToArray();
            if (indices.Length != 1) continue;
            var index = group.Key;
            var registered = app.Binary.GetRegisteredGenericMethod(index);
            Assert.That(registered, Is.Not.Null);
            var usage = new MetadataUsage(MetadataUsageType.MethodRef, 0x1000, (uint)index, app.LibCpp2IlContext);
            var resolved = usage.AsGenericMethodRef();
            Assert.That(resolved, Is.SameAs(registered), "metadata identity must retain the registration rather than reconstruct a zero-address reference");
            Assert.That(usage.AsGenericMethodRef(), Is.SameAs(resolved));
            var context = app.ResolveContextForMethod(usage)!;
            Assert.That(context, Is.SameAs(app.ConcreteGenericMethodsByRef[resolved]));
            Assert.That(context.UnderlyingPointer, Is.EqualTo(registered!.GenericVariantPtr));
            Assert.That(((ConcreteGenericMethodAnalysisContext)context).MethodRef!.AdjustorThunkPtr, Is.EqualTo(registered.AdjustorThunkPtr));
            if (registered.GenericVariantPtr != 0) count++;
        }
        Assert.That(count, Is.GreaterThan(0));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AnUnregisteredSpecializationNeverBorrowsAnotherSpecializationsBody(bool newer)
    {
        var app = newer ? TestGameLoader.LoadSimple2022Game() : TestGameLoader.LoadSimple2019Game();
        var registered = app.Metadata.genericMethodTables.Select(table => table.GenericMethodIndex).ToHashSet();
        var count = 0;
        for (var index = 0; index < app.Metadata.AllGenericMethodSpecs.Length; index++)
        {
            if (registered.Contains(index)) continue;
            var usage = new MetadataUsage(MetadataUsageType.MethodRef, 0x1000, (uint)index, app.LibCpp2IlContext);
            var unresolved = usage.AsGenericMethodRef();
            Assert.That(unresolved.GenericVariantPtr, Is.Zero);
            Assert.That(unresolved.AdjustorThunkPtr, Is.Zero);
            Assert.That(app.Binary.GetRegisteredGenericMethod(index), Is.Null);
            if (app.Binary.ConcreteGenericMethods.TryGetValue(unresolved.BaseMethod, out var others)
                && others.Any(method => method.GenericVariantPtr != 0)) count++;
        }
        Assert.That(count, Is.GreaterThan(0), "the fixture must exercise other registered specializations of the same definition");
    }

    [TestCase("identical")]
    [TestCase("entry conflict")]
    [TestCase("adjustor conflict")]
    public void DuplicateRegistrationsRetainIdentityOnlyWhenBothEntryPointersAgree(string duplicate)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        var table = app.Metadata.genericMethodTables.First(table => table.methodIndex >= 0
            && app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex)?.GenericVariantPtr > 0);
        var original = app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex)!;
        var add = typeof(Il2CppBinary).GetMethod("GetGenericMethodFromIndex", BindingFlags.Instance | BindingFlags.NonPublic)!;
        add.Invoke(app.Binary, [app.Metadata, table.GenericMethodIndex, duplicate == "entry conflict" ? -1 : table.methodIndex,
            duplicate == "adjustor conflict" ? original.AdjustorThunkPtr ^ 1UL : original.AdjustorThunkPtr]);
        var resolved = new MetadataUsage(MetadataUsageType.MethodRef, 0x1000, (uint)table.GenericMethodIndex, app.LibCpp2IlContext).AsGenericMethodRef();
        if (duplicate == "identical") Assert.That(resolved, Is.SameAs(original));
        else
        {
            Assert.That(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), Is.Null);
            Assert.That(resolved.GenericVariantPtr, Is.Zero);
            Assert.That(resolved.AdjustorThunkPtr, Is.Zero);
            // Another matching row cannot undo an earlier conflict.
            add.Invoke(app.Binary, [app.Metadata, table.GenericMethodIndex, table.methodIndex, original.AdjustorThunkPtr]);
            Assert.That(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), Is.Null);
        }
    }
}
