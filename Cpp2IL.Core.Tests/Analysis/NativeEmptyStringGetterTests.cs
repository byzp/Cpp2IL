using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeEmptyStringGetterTests
{
    private const ulong FirstFlag = 0x1000, SecondFlag = 0x1001, Slot = 0x2000;
    private const string Getter = "48 83 ec 28 80 3d f5 0f 00 00 00 75 18 48 8d 0d ec 1f 00 00 e8 e7 2f 00 00 f0 83 0c 24 00 c6 05 db 0f 00 00 01 48 8b 05 d4 1f 00 00 48 83 c4 28 c3";

    [Test]
    public void TheWholeNativeGetterMustReadTheInitializedSlotAndRetainTheSameGuard()
    {
        var match = NativeEmptyStringGetterRecovery.Match(Decode(Getter), 0x3000);
        Assert.That(match, Is.EqualTo((FirstFlag, Slot)));
    }

    [TestCase("75 18", "74 18")]
    [TestCase("e8 e7 2f 00 00", "e8 e8 2f 00 00")]
    [TestCase("f0 83 0c 24 00", "90 83 0c 24 00")]
    [TestCase("f0 83 0c 24 00", "f0 83 0c 24 01")]
    [TestCase("c6 05 db 0f 00 00 01", "c6 05 db 0f 00 00 02")]
    [TestCase("48 8b 05 d4 1f 00 00", "48 8b 05 d5 1f 00 00")]
    [TestCase("48 83 c4 28", "48 83 c4 20")]
    public void UnprovenBodiesDoNotBecomeEmptyStringReturns(string from, string to)
        => Assert.That(NativeEmptyStringGetterRecovery.Match(Decode(Getter.Replace(from, to)), 0x3000), Is.Null);

    [Test]
    public void AFlagOverlappingThePointerCannotBecomeIndependentManagedStorage()
        => Assert.That(NativeEmptyStringGetterRecovery.Match(Decode(Getter
            .Replace("f5 0f 00 00", "fc 1f 00 00").Replace("db 0f 00 00", "e2 1f 00 00")), 0x3000), Is.Null);

    [TestCase(false)]
    [TestCase(true)]
    public void SlotPublicationCacheIdentityAndGuardBypassesSurviveUnchangedCSharp(bool distinctSlots)
    {
        var app = TestGameLoader.LoadSimple2022Game();
        MetadataInitializationFlagRecovery.Install(app, [FirstFlag, SecondFlag]);
        var assemblyContext = app.AssembliesByName[MetadataInitializationFlagRecovery.AssemblyName];
        var owner = assemblyContext.InjectType("Tests", "Getters", app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit);
        var first = owner.InjectMethodContext("First", app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static, app.SystemTypes.SystemStringType);
        var second = owner.InjectMethodContext("Second", app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static, app.SystemTypes.SystemStringType);
        NativeEmptyStringGetterRecovery.Install(app,
            [(first, Slot, 0, MetadataInitializationFlagRecovery.GetField(app, FirstFlag)!),
             (second, distinctSlots ? Slot + 8 : Slot, 0, MetadataInitializationFlagRecovery.GetField(app, SecondFlag)!)]);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var output = new Emitter(); output.Fill(first); output.Fill(second);
        foreach (var initializer in assemblyContext.Types.SelectMany(type => type.Methods).Where(method => method.Name.StartsWith("InitializeSlot_")))
            output.Fill(initializer);
        foreach (var context in new[] { first, second })
        {
            var method = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            Assert.That(context.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo("Recovered"));
            Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Ldstr), Is.False,
                "the native empty object does not require an interned string carrier");
        }
        var assembly = assemblyContext.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        var rebuilt = AssemblyDefinition.FromBytes(source);
        foreach (var method in rebuilt.ManifestModule!.GetAllTypes().SelectMany(type => type.Methods).Where(method => method.Name == "First" || method.Name == "Second"))
        {
            var calls = method.CilMethodBody!.Instructions.Select(instruction => instruction.Operand).OfType<IMethodDescriptor>().ToArray();
            Assert.That(calls.Any(call => call.DeclaringType?.FullName == "System.Threading.Volatile" && call.Name == "Read"), Is.True,
                "the C# compiler must retain the native cache's acquire read");
            Assert.That(calls.Any(call => call.DeclaringType?.FullName == "System.Threading.Volatile" && call.Name == "Write"), Is.True,
                "the C# compiler must retain metadata slot publication");
        }
        foreach (var bytes in new[] { binary, source })
        {
            var loader = new AssemblyLoadContext("EmptyGetters" + Guid.NewGuid().ToString("N"), true);
            var loaded = loader.LoadFromStream(new MemoryStream(bytes));
            var getters = loaded.GetType(owner.FullName)!;
            var slots = loaded.GetType("Cpp2ILInjected.EmptyStringMetadata")!;
            var flags = loaded.GetType("Cpp2ILInjected.MetadataInitializationFlags")!;
            var firstMethod = getters.GetMethod("First")!; var secondMethod = getters.GetMethod("Second")!;
            var firstField = flags.GetField("Flag_1000")!; var secondField = flags.GetField("Flag_1001")!;
            var slotField = slots.GetField("Slot_2000")!; var cacheField = slots.GetField("Literal_0")!;
            foreach (var argument in new string?[] { null, "ignored", "" })
            {
                Assert.That(firstMethod.Invoke(null, [argument]), Is.SameAs(string.Empty));
                Assert.That(secondMethod.Invoke(null, [argument]), Is.SameAs(string.Empty));
                Assert.That(firstField.GetValue(null), Is.EqualTo((byte)1));
                Assert.That(secondField.GetValue(null), Is.EqualTo((byte)1));
                Assert.That(slotField.GetValue(null), Is.SameAs(string.Empty));
                Assert.That(cacheField.GetValue(null), Is.SameAs(string.Empty));
            }
            // An already published pointer is returned exactly, without changing
            // the literal table or eagerly replacing it by String.Empty.
            var existing = new string('x', 3);
            firstField.SetValue(null, (byte)0); slotField.SetValue(null, existing);
            Assert.That(firstMethod.Invoke(null, [null]), Is.SameAs(existing));
            Assert.That(cacheField.GetValue(null), Is.SameAs(string.Empty));

            // A published guard bypasses initialization even when the slot has
            // been cleared. A populated cache wins on a cold slot without
            // allocating or replacing the already cached object.
            firstField.SetValue(null, (byte)1); slotField.SetValue(null, null);
            Assert.That(firstMethod.Invoke(null, [null]), Is.Null);
            Assert.That(cacheField.GetValue(null), Is.SameAs(string.Empty));
            firstField.SetValue(null, (byte)0); cacheField.SetValue(null, existing);
            Assert.That(firstMethod.Invoke(null, [null]), Is.SameAs(existing));
            Assert.That(slotField.GetValue(null), Is.SameAs(existing));
            Assert.That(cacheField.GetValue(null), Is.SameAs(existing));
            firstField.SetValue(null, (byte)0); secondField.SetValue(null, (byte)0);
            foreach (var field in slots.GetFields()) field.SetValue(null, null);
            Parallel.For(0, 128, index => Assert.That((index % 2 == 0 ? firstMethod : secondMethod).Invoke(null, [null]), Is.SameAs(string.Empty)));
            Assert.That(cacheField.GetValue(null), Is.SameAs(string.Empty));
            loader.Unload();
        }
    }

    private static Instruction[] Decode(string program)
    {
        var bytes = Convert.FromHexString(program.Replace(" ", ""));
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var body = new System.Collections.Generic.List<Instruction>();
        while (decoder.IP < (ulong)bytes.Length) body.Add(decoder.Decode());
        return body.ToArray();
    }
    private sealed class Emitter : AsmResolverDllOutputFormatIlRecovery
    {
        internal void Fill(MethodAnalysisContext context) => FillMethodBody(context.GetExtraData<MethodDefinition>("AsmResolverMethod")!, context);
    }
}
