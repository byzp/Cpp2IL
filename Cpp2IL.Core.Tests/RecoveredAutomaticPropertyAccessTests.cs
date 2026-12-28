using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class RecoveredAutomaticPropertyAccessTests
{
    [Test]
    public void VirtualPropertyDispatchCannotReplaceDirectBackingFieldEffects()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public class Item { public virtual int Value { get; set; }
                    public static int Read(Item receiver) { return receiver.Value; }
                    public static void Write(Item receiver, int value) { receiver.Value = value; }
                }
                public class Derived : Item { public static int Changes;
                    public override int Value { get { return 91; } set { Changes++; } }
                }
            }
            """));
        var item = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        RemoveAccessorMarkers(item);
        var field = item.Fields.Single(field => field.Name == "<Value>k__BackingField");
        foreach (var method in item.Methods.Where(method => method.Name == "Read" || method.Name == "Write"))
        foreach (var instruction in method.CilMethodBody!.Instructions)
            if (instruction.Operand is IMethodDescriptor { Name: { } name } && (name == "get_Value" || name == "set_Value"))
            { instruction.OpCode = name == "get_Value" ? CilOpCodes.Ldfld : CilOpCodes.Stfld; instruction.Operand = field; }
        using var image = new MemoryStream(); module.Write(image);
        var loaded = System.Reflection.Assembly.Load(image.ToArray());
        var receiver = Activator.CreateInstance(loaded.GetType("Tests.Derived")!)!;
        var baseType = loaded.GetType("Tests.Item")!;
        baseType.GetField("<Value>k__BackingField", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(receiver, 17);
        Assert.That(baseType.GetMethod("Read")!.Invoke(null, [receiver]), Is.EqualTo(17));
        baseType.GetMethod("Write")!.Invoke(null, [receiver, 23]);
        Assert.That(baseType.GetMethod("Read")!.Invoke(null, [receiver]), Is.EqualTo(23));
        Assert.That(receiver.GetType().GetField("Changes")!.GetValue(null), Is.EqualTo(0));
        var tree = Decompile(image.ToArray());
        var fields = tree.Descendants.OfType<Expression>().Where(expression => expression.GetSymbol() is IField { Name: "<Value>k__BackingField" }).ToArray();
        Assert.That(fields, Is.Not.Empty);
        var before = fields.Select(expression => expression.ToString()).ToArray();
        new RecoveredAutomaticPropertyAccess().Run(tree, null!);
        Assert.That(fields.Select(expression => expression.ToString()), Is.EqualTo(before), "An override would change the field read, write and side effects.");
    }

    [Test]
    public void ParenthesizedMutableValueReceiversKeepTheirOriginalStorage()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public struct Counter { public int Count; public void Increment() { Count++; } }
                public class Item { public Counter Value { get; private set; }
                    public void Increment() { var value = Value; value.Increment(); Value = value; }
                }
            }
            """));
        var item = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        RemoveAccessorMarkers(item);
        var field = item.Fields.Single(field => field.Name == "<Value>k__BackingField");
        var method = item.Methods.Single(method => method.Name == "Increment");
        method.CilMethodBody = new CilMethodBody();
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); method.CilMethodBody.Instructions.Add(CilOpCodes.Ldflda, field);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Call, module.GetAllTypes().Single(type => type.FullName == "Tests.Counter").Methods.Single(method => method.Name == "Increment"));
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        using var image = new MemoryStream(); module.Write(image);
        var type = System.Reflection.Assembly.Load(image.ToArray()).GetType("Tests.Item")!;
        var instance = Activator.CreateInstance(type)!; type.GetMethod("Increment")!.Invoke(instance, null);
        var counter = type.GetProperty("Value")!.GetValue(instance)!;
        Assert.That(counter.GetType().GetField("Count")!.GetValue(counter), Is.EqualTo(1));
        var tree = Decompile(image.ToArray());
        var expression = tree.Descendants.OfType<Expression>().Single(expression => expression.GetSymbol() is IField { Name: "<Value>k__BackingField" });
        var wrapped = new ParenthesizedExpression(expression.Clone()); expression.ReplaceWith(wrapped);
        var before = wrapped.ToString();
        new RecoveredAutomaticPropertyAccess().Run(tree, null!);
        Assert.That(wrapped.ToString(), Is.EqualTo(before), "A property getter would increment a copy rather than the original field.");
    }

    [Test]
    public void ABackingFieldAddressCannotBecomeAPropertyValue()
    {
        var module = ModuleDefinition.FromBytes(Compile("namespace Tests { public class Item { public int Value { get; private set; } } }"));
        var type = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        RemoveAccessorMarkers(type);
        var field = type.Fields.Single(field => field.Name == "<Value>k__BackingField");
        var address = new MethodDefinition("Address", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public,
            AsmResolver.DotNet.Signatures.MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32.MakeByReferenceType()));
        type.Methods.Add(address); address.CilMethodBody = new CilMethodBody();
        address.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); address.CilMethodBody.Instructions.Add(CilOpCodes.Ldflda, field);
        address.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        using var output = new MemoryStream(); module.Write(output);
        var tree = Decompile(output.ToArray());
        new RecoveredAutomaticPropertyAccess().Run(tree, null!);
        Assert.That(tree.Descendants.OfType<Expression>().Any(expression => expression.GetSymbol() is IField { Name: "<Value>k__BackingField" }), Is.True,
            "The original managed alias must not be replaced by a getter's copied value.");
        var source = tree.ToString();
        Assert.That(CSharpSyntaxTree.ParseText(source).GetDiagnostics().Any(diagnostic => diagnostic.Severity == DiagnosticSeverity.Error), Is.True,
            "This address remains an explicit unsupported source path.");
    }

    [TestCase(false)]
    [TestCase(true)]
    public void InlinedAutomaticPropertyFieldsKeepTheirValuesInitializationExceptionsAndMetadata(bool readonlyField)
    {
        var originalSource = $$"""
            namespace Tests {
                public class Item {
                    public static int Trace;
                    public int Value { get; {{(readonlyField ? "" : "private set;")}} }
                    private static int Next(int value) { Trace++; if (value == 13) throw new System.InvalidOperationException(); return value; }
                    public Item(int value) { Value = Next(value); }
                    public static int Read(Item receiver) { return receiver.Value; }
                    {{(readonlyField ? "" : "public void Write(int value) { Value = Next(value); }")}}
                }
            }
            """;
        var module = ModuleDefinition.FromBytes(Compile(originalSource));
        // This fixture models IL2CPP assemblies predating the compiler-owned
        // module ref-safety marker. It is unrelated to property storage.
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        var type = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        RemoveAccessorMarkers(type);
        var field = type.Fields.Single(field => field.Name == "<Value>k__BackingField");
        foreach (var method in type.Methods.Where(method => !method.IsSpecialName))
        foreach (var instruction in method.CilMethodBody!.Instructions)
            if (instruction.Operand is IMethodDescriptor { Name: { } name } && (name == "get_Value" || name == "set_Value"))
            {
                instruction.OpCode = name == "get_Value" ? CilOpCodes.Ldfld : CilOpCodes.Stfld;
                instruction.Operand = field;
            }
        using var raw = new MemoryStream(); module.Write(raw);
        var image = raw.ToArray();
        var tree = Decompile(image);
        var property = tree.Descendants.OfType<PropertyDeclaration>().Single(property => property.Name == "Value");
        Assert.That(property.Getter!.Body, Is.Null, "The backing field is hidden by automatic property reconstruction.");
        Assert.That(tree.Descendants.OfType<Expression>().Any(expression => expression.GetSymbol() is IField { Name: "<Value>k__BackingField" }), Is.True);
        new RecoveredAutomaticPropertyAccess().Run(tree, null!);
        var rebuilt = Compile(tree.ToString());
        foreach (var binary in new[] { image, rebuilt })
        {
            var loaded = System.Reflection.Assembly.Load(binary).GetType("Tests.Item")!;
            var backing = loaded.GetField("<Value>k__BackingField", BindingFlags.Instance | BindingFlags.NonPublic)!;
            Assert.That(backing.IsPrivate && backing.IsInitOnly == readonlyField, Is.True);
            Assert.That(loaded.GetProperty("Value")!.SetMethod?.IsPrivate, readonlyField ? Is.Null : Is.True);
            var read = loaded.GetMethod("Read")!;
            var nullFailure = Assert.Throws<TargetInvocationException>(() => read.Invoke(null, [null]));
            Assert.That(nullFailure!.InnerException, Is.TypeOf<NullReferenceException>());
            var trace = loaded.GetField("Trace")!;
            foreach (var value in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
            {
                trace.SetValue(null, 0);
                var receiver = Activator.CreateInstance(loaded, value)!;
                Assert.That(trace.GetValue(null), Is.EqualTo(1));
                Assert.That(read.Invoke(null, [receiver]), Is.EqualTo(value));
                Assert.That(backing.GetValue(receiver), Is.EqualTo(value));
                if (!readonlyField)
                {
                    loaded.GetMethod("Write")!.Invoke(receiver, [~value]);
                    Assert.That(trace.GetValue(null), Is.EqualTo(2));
                    Assert.That(backing.GetValue(receiver), Is.EqualTo(~value));
                    var failure = Assert.Throws<TargetInvocationException>(() => loaded.GetMethod("Write")!.Invoke(receiver, [13]));
                    Assert.That(failure!.InnerException, Is.TypeOf<InvalidOperationException>());
                    Assert.That(trace.GetValue(null), Is.EqualTo(3));
                    Assert.That(backing.GetValue(receiver), Is.EqualTo(~value));
                }
            }
            trace.SetValue(null, 0);
            var constructorFailure = Assert.Throws<TargetInvocationException>(() => Activator.CreateInstance(loaded, 13));
            Assert.That(constructorFailure!.InnerException, Is.TypeOf<InvalidOperationException>());
            Assert.That(trace.GetValue(null), Is.EqualTo(1));
        }
    }

    private static ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree Decompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("AutomaticProperty.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("AutomaticProperty.dll", new MemoryStream(image));
        return new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsSingleFile();
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("AutomaticProperty" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.CSharp10))],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics));
        return output.ToArray();
    }

    private static void RemoveAccessorMarkers(TypeDefinition type)
    {
        // IL2CPP can strip accessor markers while retaining the backing-field
        // marker. ILSpy then hides the field but leaves inlined field accesses.
        foreach (var method in type.Methods.Where(method => method.Name == "get_Value" || method.Name == "set_Value"))
        foreach (var attribute in method.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.CompilerGeneratedAttribute").ToArray())
            method.CustomAttributes.Remove(attribute);
    }
}
