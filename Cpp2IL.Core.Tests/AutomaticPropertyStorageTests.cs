using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class AutomaticPropertyStorageTests
{
    [TestCase("class", false, false)]
    [TestCase("class", true, false)]
    [TestCase("class", false, true)]
    [TestCase("virtual", false, false)]
    [TestCase("virtual", true, false)]
    [TestCase("struct", false, false)]
    [TestCase("struct", true, false)]
    [TestCase("struct", false, true)]
    [TestCase("static", false, false)]
    [TestCase("static", true, false)]
    [TestCase("static", false, true)]
    [TestCase("copy", false, true)]
    [TestCase("nested", false, false)]
    [TestCase("readonly", false, true)]
    [TestCase("readonly", true, true)]
    public void HiddenBackingFieldAliasesAndMetadataSurviveOriginalSourceRecompilation(string kind, bool genericOwner, bool readonlyField)
    {
        var identity = "AutomaticStorage" + Guid.NewGuid().ToString("N");
        var declaration = "Item" + (genericOwner ? "<T>" : "");
        var constraints = genericOwner ? "where T : class, new()" : "";
        var instance = kind == "static" ? "static " : "";
        var property = kind == "virtual" ? "virtual " : "";
        var source = $$"""
            namespace Tests {
                public struct Cell { public int Count; public object Identity;
                    public int Mutate(int mask) { Count ^= mask; System.GC.Collect(); return Count; }
                }
                {{(kind == "nested" ? "public class Outer {" : "")}}
                {{(kind == "nested" ? "private" : "public")}} {{(kind == "readonly" ? "readonly struct" : kind == "struct" ? "struct" : "class")}} {{declaration}} {{constraints}} {
                    public static int Changes;
                    {{(kind == "nested" ? "public Item() {}" : "")}}
                    public {{instance}}{{property}}Cell Value { get; {{(readonlyField ? "" : "set;")}} }
                    public {{instance}}int Run(int mask) { return 0; }
                    public {{instance}}int Alias(int mask) { return 0; }
                }
                {{(kind == "nested" ? "}" : "")}}
                {{(kind != "virtual" ? "" : "public class Derived" + (genericOwner ? "<T>" : "") + " : " + declaration + " " + constraints + " { public override Cell Value { get { Changes++; return new Cell { Count = 99 }; } set { Changes++; } } }")}}
            }
            """;
        var module = ModuleDefinition.FromBytes(Compile(source, identity));
        // Like the recovered images, retain the field marker but not the
        // accessor marker. The decompiler then hides an addressed field.
        foreach (var attribute in module.CustomAttributes.Where(a => a.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.Name!.ToString().StartsWith("Item", StringComparison.Ordinal));
        foreach (var method in owner.Methods.Where(method => method.IsSpecialName))
        foreach (var attribute in method.CustomAttributes.Where(a => a.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute").ToArray())
            method.CustomAttributes.Remove(attribute);
        var field = owner.Fields.Single(field => field.Name == "<Value>k__BackingField");
        IFieldDescriptor storage = field;
        if (genericOwner)
        {
            var receiver = new GenericInstanceTypeSignature(owner, owner.IsValueType,
                [new GenericParameterSignature(GenericParameterType.Type, 0)]);
            storage = new MemberReference(receiver.ToTypeDefOrRef(), field.Name, field.Signature);
        }
        var mutate = module.GetAllTypes().Single(type => type.Name == "Cell").Methods.Single(method => method.Name == "Mutate");
        foreach (var method in owner.Methods.Where(method => method.Name == "Run" || method.Name == "Alias"))
        {
            var body = method.CilMethodBody = new CilMethodBody();
            if (!field.IsStatic) body.Instructions.Add(CilOpCodes.Ldarg_0);
            body.Instructions.Add(field.IsStatic ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, storage);
            if (kind == "copy")
            {
                var copy = new CilLocalVariable(field.Signature!.FieldType); body.LocalVariables.Add(copy);
                body.Instructions.Add(CilOpCodes.Ldobj, field.Signature.FieldType.ToTypeDefOrRef());
                body.Instructions.Add(CilOpCodes.Stloc, copy); body.Instructions.Add(CilOpCodes.Ldloca, copy);
            }
            if (method.Name == "Alias")
            {
                var alias = new CilLocalVariable(field.Signature!.FieldType.MakeByReferenceType()); body.LocalVariables.Add(alias);
                body.Instructions.Add(CilOpCodes.Stloc, alias);
                body.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!));
                body.Instructions.Add(CilOpCodes.Ldloc, alias);
            }
            body.Instructions.Add(field.IsStatic ? CilOpCodes.Ldarg_0 : CilOpCodes.Ldarg_1);
            body.Instructions.Add(CilOpCodes.Call, mutate); body.Instructions.Add(CilOpCodes.Ret);
        }
        var original = Write(module);
        var helperAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var helper = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)module.CorLibTypeFactory.CorLibScope);
        helperAssembly.Modules.Add(helper);
        var instructions = owner.Methods.ToDictionary(method => method.Name!.ToString(), method => string.Join("\n", method.CilMethodBody!.Instructions));
        var reports = new System.Collections.Generic.List<string>();
        CSharpAutomaticPropertyStorage.Restore([module, helper], helper, reports);
        Assert.That(reports, Is.Not.Empty);
        var count = reports.Count;
        CSharpAutomaticPropertyStorage.Restore([module, helper], helper, reports);
        Assert.That(reports.Count, Is.EqualTo(count));
        Assert.That(owner.Methods.Where(method => !readonlyField || method.Name != "Run" && method.Name != "Alias")
            .All(method => instructions[method.Name!.ToString()] == string.Join("\n", method.CilMethodBody!.Instructions)), Is.True);
        if (readonlyField)
            Assert.That(owner.Methods.Where(method => method.Name == "Run" || method.Name == "Alias")
                .All(method => method.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Call
                    && instruction.Operand is IMethodDescriptor { Name: { } name } && name.ToString().StartsWith("Address_", StringComparison.Ordinal))), Is.True);
        var root = Path.Combine(Path.GetTempPath(), identity); Directory.CreateDirectory(root);
        try
        {
            var helperImage = Write(helper); var helperPath = Path.Combine(root, helper.Name!); File.WriteAllBytes(helperPath, helperImage);
            File.WriteAllBytes(Path.Combine(root, module.Name!), Write(module));
            var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(runtime);
            using var pe = new PEFile(module.Name!, new MemoryStream(Write(module)));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            Assert.That(decompiler.TypeSystem.FindType(new FullTypeName(CSharpAutomaticPropertyStorage.HelperType)).GetMethods(), Is.Not.Empty,
                string.Join("\n", decompiler.TypeSystem.Modules.Select(m => m.FullAssemblyName)));
            decompiler.AstTransforms.Add(new RecoveredAutomaticPropertyAccess());
            var recovered = decompiler.DecompileWholeModuleAsString();
            Assert.That(recovered, Does.Contain("AutomaticPropertyStorage.Address_"));
            var rebuilt = Compile(recovered, identity, helperPath);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext(identity, true);
                try
                {
                    var loaded = loader.LoadFromStream(new MemoryStream(image));
                    if (ReferenceEquals(image, rebuilt)) loader.LoadFromStream(new MemoryStream(helperImage));
                    var type = loaded.GetTypes().Single(type => type.Name.StartsWith(kind == "virtual" ? "Derived" : "Item", StringComparison.Ordinal));
                    if (genericOwner) type = type.MakeGenericType(typeof(Tag));
                    var declaringType = kind == "virtual" ? type.BaseType! : type;
                    if (kind == "nested") Assert.That(declaringType.IsNestedPrivate, Is.True);
                    var backing = declaringType.GetField("<Value>k__BackingField", BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic)!;
                    Assert.That(backing.IsPrivate && backing.IsInitOnly == readonlyField, Is.True);
                    var instanceValue = kind == "static" ? null : Activator.CreateInstance(type);
                    var initial = backing.GetValue(instanceValue)!;
                    var cellType = initial.GetType(); var marker = new object();
                    // Static init-only storage starts at its original default.
                    if (!(kind == "static" && readonlyField))
                    {
                        cellType.GetField("Count")!.SetValue(initial, 17); cellType.GetField("Identity")!.SetValue(initial, marker);
                        backing.SetValue(instanceValue, initial);
                    }
                    else marker = null!;
                    var expected = kind == "static" && readonlyField ? 0 : 17;
                    foreach (var name in new[] { "Run", "Alias", "Run", "Alias" })
                    foreach (var mask in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
                    {
                        expected = kind == "copy" ? 17 ^ mask : expected ^ mask;
                        Assert.That(declaringType.GetMethod(name)!.Invoke(instanceValue, [mask]), Is.EqualTo(expected), recovered);
                        var observed = backing.GetValue(instanceValue)!;
                        Assert.That(cellType.GetField("Count")!.GetValue(observed), Is.EqualTo(kind == "copy" ? 17 : expected),
                            $"{(ReferenceEquals(image, original) ? "original" : "source")}/{kind}/{name}/{mask}\n{recovered}");
                        Assert.That(cellType.GetField("Identity")!.GetValue(observed), Is.SameAs(marker));
                        Assert.That(declaringType.GetField("Changes")!.GetValue(null), Is.EqualTo(0), "No virtual getter or setter may run.");
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(root, true); }
    }

    public class Tag { }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void ScalarPointerReadsOfHiddenStorageKeepTheirBitsAcrossCollection(bool valueOwner, bool readonlyField)
    {
        var identity = "AutomaticScalar" + Guid.NewGuid().ToString("N");
        var module = ModuleDefinition.FromBytes(Compile($$"""
            namespace Tests { public {{(valueOwner ? "struct" : "class")}} Item {
                public long Value { get; {{(readonlyField ? "" : "set;")}} }
                public static double Read(Item receiver) { return 0; }
                public static double ReadCollected(Item receiver) { return 0; }
            } }
            """, identity));
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.Name == "Item");
        foreach (var method in owner.Methods.Where(method => method.IsSpecialName))
        foreach (var attribute in method.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute").ToArray())
            method.CustomAttributes.Remove(attribute);
        var field = owner.Fields.Single(field => field.Name == "<Value>k__BackingField");
        foreach (var read in owner.Methods.Where(method => method.Name == "Read" || method.Name == "ReadCollected"))
        {
            var body = read.CilMethodBody = new CilMethodBody();
            if (valueOwner) body.Instructions.Add(CilOpCodes.Ldarga, read.Parameters[0]);
            else body.Instructions.Add(CilOpCodes.Ldarg_0);
            body.Instructions.Add(CilOpCodes.Ldflda, field);
            if (read.Name == "ReadCollected")
                body.Instructions.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!));
            body.Instructions.Add(CilOpCodes.Ldind_R8); body.Instructions.Add(CilOpCodes.Ret);
        }
        var original = Write(module);
        var helperAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var helper = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)module.CorLibTypeFactory.CorLibScope);
        helperAssembly.Modules.Add(helper); CSharpAutomaticPropertyStorage.Restore([module, helper], helper, []);
        var referenceStorage = new TypeDefinition("Cpp2ILInjected", "NativeReferenceStorage",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public
            | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Abstract
            | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Sealed, helper.CorLibTypeFactory.Object.Type);
        helper.TopLevelTypes.Add(referenceStorage);
        CSharpMetadataRestorer.RestoreReferenceArithmeticApis(referenceStorage, []);
        var root = Path.Combine(Path.GetTempPath(), identity); Directory.CreateDirectory(root);
        try
        {
            var helperImage = Write(helper); var helperPath = Path.Combine(root, helper.Name!); File.WriteAllBytes(helperPath, helperImage);
            File.WriteAllBytes(Path.Combine(root, module.Name!), Write(module));
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(Path.Combine(root, module.Name!));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredAutomaticPropertyAccess());
            decompiler.AstTransforms.Add(new RecoveredReferenceArithmetic());
            decompiler.AstTransforms.Add(new RecoveredAssemblyTypeAliases());
            var source = decompiler.DecompileWholeModuleAsString();
            Assert.That(source, Does.Contain("NativeReferenceStorage.Reinterpret"));
            var rebuilt = Compile(source, identity, helperPath);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext(identity, true);
                try
                {
                    var loaded = loader.LoadFromStream(new MemoryStream(image));
                    if (ReferenceEquals(image, rebuilt)) loader.LoadFromStream(new MemoryStream(helperImage));
                    var item = loaded.GetType("Tests.Item")!;
                    var backing = item.GetField("<Value>k__BackingField", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    Assert.That(backing.IsPrivate && backing.IsInitOnly == readonlyField, Is.True);
                    foreach (var method in new[] { item.GetMethod("Read")!, item.GetMethod("ReadCollected")! })
                    {
                        foreach (var bits in new[] { 0L, long.MinValue, 0x3FF0000000000000, 0x7FF0000000000000,
                            unchecked((long)0xFFF0000000000000), 0x7FF8000000000023, 0x0123456789ABCDEF })
                        {
                            var receiver = Activator.CreateInstance(item)!; backing.SetValue(receiver, bits);
                            Assert.That(BitConverter.DoubleToInt64Bits((double)method.Invoke(null, [receiver])!), Is.EqualTo(bits), source);
                            Assert.That(backing.GetValue(receiver), Is.EqualTo(bits));
                        }
                        if (!valueOwner)
                            Assert.That(Assert.Throws<TargetInvocationException>(() => method.Invoke(null, [null]))!.InnerException, Is.TypeOf<NullReferenceException>());
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(root, true); }
    }

    [Test]
    public void GenericReferenceFieldAliasesKeepTheExactInstantiatedTypeAndGcStorage()
    {
        var identity = "AutomaticGeneric" + Guid.NewGuid().ToString("N");
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests { public class Box<T> where T : class, new() {
                public T Value { get; private set; }
                public T Replace(T value) { return value; }
            } }
            """, identity));
        foreach (var attribute in module.CustomAttributes.Where(a => a.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.Name == "Box`1");
        var field = owner.Fields.Single(field => field.Name == "<Value>k__BackingField");
        foreach (var method in owner.Methods.Where(method => method.IsSpecialName))
        foreach (var attribute in method.CustomAttributes.Where(a => a.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute").ToArray())
            method.CustomAttributes.Remove(attribute);
        var receiver = new GenericInstanceTypeSignature(owner, false, [new GenericParameterSignature(GenericParameterType.Type, 0)]);
        var storage = new MemberReference(receiver.ToTypeDefOrRef(), field.Name, field.Signature);
        var methodBody = owner.Methods.Single(method => method.Name == "Replace").CilMethodBody = new CilMethodBody();
        var alias = new CilLocalVariable(field.Signature!.FieldType.MakeByReferenceType()); methodBody.LocalVariables.Add(alias);
        var il = methodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldflda, storage); il.Add(CilOpCodes.Stloc, alias);
        il.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(GC).GetMethod(nameof(GC.Collect), Type.EmptyTypes)!));
        il.Add(CilOpCodes.Ldloc, alias); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stobj, field.Signature.FieldType.ToTypeDefOrRef());
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, storage); il.Add(CilOpCodes.Ret);
        var original = Write(module);
        var helperAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var helper = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)module.CorLibTypeFactory.CorLibScope);
        helperAssembly.Modules.Add(helper); CSharpAutomaticPropertyStorage.Restore([module, helper], helper, []);
        var bridge = helper.GetAllTypes().Single(type => type.FullName == CSharpAutomaticPropertyStorage.HelperType).Methods
            .Single(method => method.Name!.ToString().StartsWith("Address_", StringComparison.Ordinal));
        Assert.That(bridge.Signature!.ReturnType, Is.TypeOf<ByReferenceTypeSignature>());
        Assert.That(((ByReferenceTypeSignature)bridge.Signature.ReturnType).BaseType,
            Is.TypeOf<GenericParameterSignature>().With.Property(nameof(GenericParameterSignature.ParameterType)).EqualTo(GenericParameterType.Method));
        var root = Path.Combine(Path.GetTempPath(), identity); Directory.CreateDirectory(root);
        try
        {
            var helperImage = Write(helper); var helperPath = Path.Combine(root, helper.Name!); File.WriteAllBytes(helperPath, helperImage);
            File.WriteAllBytes(Path.Combine(root, module.Name!), Write(module));
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(Write(module)));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredAutomaticPropertyAccess());
            var source = decompiler.DecompileWholeModuleAsString(); var rebuilt = Compile(source, identity, helperPath);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext(identity, true);
                try
                {
                    var loaded = loader.LoadFromStream(new MemoryStream(image));
                    if (ReferenceEquals(image, rebuilt)) loader.LoadFromStream(new MemoryStream(helperImage));
                    var box = loaded.GetType("Tests.Box`1")!.MakeGenericType(typeof(Tag));
                    var instance = Activator.CreateInstance(box)!;
                    var marker = new Tag();
                    foreach (var value in new Tag?[] { marker, null, new(), marker })
                    {
                        Assert.That(box.GetMethod("Replace")!.Invoke(instance, [value]), Is.SameAs(value));
                        Assert.That(box.GetField("<Value>k__BackingField", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(instance), Is.SameAs(value));
                        Assert.That(box.GetProperty("Value")!.GetValue(instance), Is.SameAs(value));
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(root, true); }
    }

    [Test]
    public void DirectWritesEvaluateReceiverAndValueBeforeNullFailureWithoutVirtualDispatch()
    {
        var identity = "AutomaticWrites" + Guid.NewGuid().ToString("N");
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public struct Cell { public int Count; public object Identity; }
                public class Item {
                    public static int Trace, Overrides; public static object Marker = new object();
                    public virtual Cell Value { get; set; }
                    private static Item Receive(Item item) { Trace = Trace * 10 + 1; return item; }
                    private static Cell Next(int value) { Trace = Trace * 10 + 2;
                        if (value == 13) throw new System.InvalidOperationException("value failure");
                        return new Cell { Count = value, Identity = Marker }; }
                    public static Cell Store(Item item, int value) { return Receive(item).Value = Next(value); }
                }
                public class Derived : Item { public override Cell Value { get { Overrides++; return default; } set { Overrides++; } } }
            }
            """, identity));
        foreach (var attribute in module.CustomAttributes.Where(a => a.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var owner = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        var field = owner.Fields.Single(field => field.Name == "<Value>k__BackingField");
        foreach (var method in owner.Methods.Where(method => method.IsSpecialName))
        foreach (var attribute in method.CustomAttributes.Where(a => a.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute").ToArray())
            method.CustomAttributes.Remove(attribute);
        foreach (var instruction in owner.Methods.Single(method => method.Name == "Store").CilMethodBody!.Instructions)
            if (instruction.Operand is IMethodDescriptor { Name: { } name } && name == "set_Value")
            { instruction.OpCode = CilOpCodes.Stfld; instruction.Operand = field; }
        var original = Write(module);
        var helperAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
        var helper = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)module.CorLibTypeFactory.CorLibScope);
        helperAssembly.Modules.Add(helper);
        CSharpAutomaticPropertyStorage.Restore([module, helper], helper, []);
        var root = Path.Combine(Path.GetTempPath(), identity); Directory.CreateDirectory(root);
        try
        {
            var helperImage = Write(helper); var helperPath = Path.Combine(root, helper.Name!); File.WriteAllBytes(helperPath, helperImage);
            File.WriteAllBytes(Path.Combine(root, module.Name!), Write(module));
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(module.Name!, new MemoryStream(Write(module)));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredAutomaticPropertyAccess());
            var source = decompiler.DecompileWholeModuleAsString();
            Assert.That(source, Does.Contain("AutomaticPropertyStorage.Write_"));
            var rebuilt = Compile(source, identity, helperPath);
            foreach (var image in new[] { original, rebuilt })
            {
                var loader = new AssemblyLoadContext(identity, true);
                try
                {
                    var loaded = loader.LoadFromStream(new MemoryStream(image));
                    if (ReferenceEquals(image, rebuilt)) loader.LoadFromStream(new MemoryStream(helperImage));
                    var item = loaded.GetType("Tests.Item")!;
                    foreach (var nullReceiver in new[] { false, true })
                    foreach (var value in new[] { 0, -1, int.MinValue, int.MaxValue, 13 })
                    {
                        item.GetField("Trace")!.SetValue(null, 0);
                        var receiver = nullReceiver ? null : Activator.CreateInstance(loaded.GetType("Tests.Derived")!);
                        object? result = null; Exception? failure = null;
                        try { result = item.GetMethod("Store")!.Invoke(null, [receiver, value]); }
                        catch (TargetInvocationException exception) { failure = exception.InnerException; }
                        Assert.That(item.GetField("Trace")!.GetValue(null), Is.EqualTo(12));
                        Assert.That(item.GetField("Overrides")!.GetValue(null), Is.EqualTo(0));
                        Assert.That(failure?.GetType(), Is.EqualTo(value == 13 ? typeof(InvalidOperationException)
                            : nullReceiver ? typeof(NullReferenceException) : null), source);
                        if (failure == null)
                        {
                            var stored = item.GetField("<Value>k__BackingField", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(receiver)!;
                            Assert.That(stored.GetType().GetField("Count")!.GetValue(stored), Is.EqualTo(value));
                            Assert.That(stored.GetType().GetField("Identity")!.GetValue(stored), Is.SameAs(item.GetField("Marker")!.GetValue(null)));
                            Assert.That(result, Is.EqualTo(stored));
                        }
                    }
                }
                finally { loader.Unload(); }
            }
        }
        finally { Directory.Delete(root, true); }
    }

    private static byte[] Compile(string source, string identity, string? helper = null)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))).ToList();
        if (helper != null) references.Add(CSharpAssemblyAliases.Reference(helper));
        var compilation = CSharpCompilation.Create(identity, [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + Environment.NewLine + source);
        return output.ToArray();
    }

    private static byte[] Write(ModuleDefinition module) { using var stream = new MemoryStream(); module.Write(stream); return stream.ToArray(); }
}
