using System;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class MethodPointerProvenanceTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void DefinitionAddressesComeFromTheirRegisteredModuleAndGenericInstancesKeepTheirOwnBodies(bool newer)
    {
        var app = newer ? TestGameLoader.LoadSimple2022Game() : TestGameLoader.LoadSimple2019Game();
        var binary = app.Binary;
        var missingDefinitionsWithInstances = 0;
        foreach (var image in app.Metadata.imageDefinitions)
        {
            var module = binary.GetCodegenModuleByName(image.Name!)!;
            foreach (var type in image.Types)
            foreach (var definition in type.Methods!)
            {
                var rid = definition.token & 0x00FFFFFFu;
                Assert.That(rid, Is.InRange(1u, (uint)module.methodPointerCount));
                var registered = binary.ReadPointerAtVirtualAddress(module.methodPointers + (rid - 1) * binary.PointerSize);
                Assert.That(definition.MethodPointer, Is.EqualTo(registered), definition.GlobalKey);
                if (registered != 0 || !binary.ConcreteGenericMethods.TryGetValue(definition, out var instances)) continue;
                foreach (var instance in instances.Where(instance => instance.GenericVariantPtr != 0))
                {
                    missingDefinitionsWithInstances++;
                    var concrete = new ConcreteGenericMethodAnalysisContext(instance, app);
                    Assert.That(concrete.UnderlyingPointer, Is.EqualTo(instance.GenericVariantPtr));
                    Assert.That(app.MethodsByAddress[instance.GenericVariantPtr].OfType<ConcreteGenericMethodAnalysisContext>()
                        .Any(method => ReferenceEquals(method.MethodRef, instance)), Is.True,
                        "the concrete instance remains available to native call resolution");
                }
            }
        }
        Assert.That(missingDefinitionsWithInstances, Is.GreaterThan(0), "the real fixture must contain generic-only bodies");
    }
}
