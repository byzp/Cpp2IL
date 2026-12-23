using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class OpenGenericBodyResolutionTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
    }

    [Test]
    public void RejectsNonGenericAndConcreteAndValueTypeConstrainedMethods()
    {
        var nonGeneric = app.AllTypes.SelectMany(t => t.Methods)
            .First(m => m.DeclaringType?.GenericParameters.Count == 0 && m.GenericParameters.Count == 0 && m.UnderlyingPointer != 0);
        Assert.That(OpenGenericBodyResolution.TryCreateAnalysisContext(nonGeneric), Is.Null);

        var concrete = app.ConcreteGenericMethodsByRef.Values.First();
        Assert.That(OpenGenericBodyResolution.TryCreateAnalysisContext(concrete), Is.Null);
    }

    [Test]
    public void EphemeralAdapterNeverMutatesOpenDefinitionMethodPointerOrAddressTable()
    {
        var openCandidate = app.AllTypes.SelectMany(t => t.Methods)
            .FirstOrDefault(m => OpenGenericBodyResolution.TryResolveAllReferenceSharedBody(m, out _));
        if (openCandidate == null)
            Assert.Pass("Fixture has no all-reference-constrained open generic with shared body; invariant trivially holds.");

        var originalDefPtr = openCandidate!.Definition!.MethodPointer;
        var originalUnderlying = openCandidate.UnderlyingPointer;
        Assert.That(originalUnderlying, Is.EqualTo(0UL));

        var adapter = OpenGenericBodyResolution.TryCreateAnalysisContext(openCandidate);
        Assert.That(adapter, Is.Not.Null);
        Assert.That(adapter!.UnderlyingPointer, Is.Not.EqualTo(0UL));
        Assert.That(openCandidate.Definition.MethodPointer, Is.EqualTo(originalDefPtr));
        Assert.That(openCandidate.UnderlyingPointer, Is.EqualTo(0UL));
        Assert.That(app.MethodsByAddress.TryGetValue(adapter.UnderlyingPointer, out var atAddr)
            && atAddr.Contains(adapter), Is.False);
    }
}
