using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class CSharpFrameworkConstructorAccessTests
{
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    [TestCase(true, false, true)]
    [TestCase(true, true, true)]
    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    public void CompilerVisibilityRetainsTheOriginalCallersRuntimeAccess(bool hiddenOwner, bool hiddenConstructor, bool genericType)
    {
        var frameworkName = "System.ConstructorAccess" + Guid.NewGuid().ToString("N");
        var runtimeImage = Compile(frameworkName, $$"""
            namespace Tests {
                public static class Trace { public static int Types; public static int Calls; }
                {{(hiddenOwner ? "internal" : "public")}} class State{{(genericType ? "<T>" : "")}} {
                    public {{(genericType ? "T" : "object")}} Value; public int Tag;
                    static State() { Trace.Types++; }
                    {{(hiddenConstructor ? "private" : "public")}} State({{(genericType ? "T" : "object")}} value, int tag) {
                        if (tag < 0) throw new System.ArgumentOutOfRangeException("tag");
                        Value = value; Tag = tag; Trace.Calls++;
                    }
                    public static State{{(genericType ? "<T>" : "")}} Create({{(genericType ? "T" : "object")}} value) => new State{{(genericType ? "<T>" : "")}}(value, 99);
                }
            }
            """);
        var framework = ModuleDefinition.FromBytes(runtimeImage);
        var state = framework.GetAllTypes().Single(type => type.FullName == (genericType ? "Tests.State`1" : "Tests.State"));
        var constructor = state.Methods.Single(method => method.Name == ".ctor");
        var callerName = "ConstructorAccessCaller" + Guid.NewGuid().ToString("N");
        var caller = ModuleDefinition.FromBytes(Compile(callerName, "public class Calls { public Calls(object receiver, object value, int tag) { } public static object New(object value, int tag) { return null; } }"));
        var shared = new ModuleDefinition(FrameworkMethodAccessors.AssemblyName + ".dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        new AssemblyDefinition(FrameworkMethodAccessors.AssemblyName, new Version(1, 0, 0, 0)).Modules.Add(shared);
        FrameworkMethodAccessors.AllowAccess(shared, frameworkName);
        FrameworkMethodAccessors.AllowCallerAccess(caller, shared, [frameworkName]);
        var storage = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AsmResolver.DotNet.AssemblyReference)caller.CorLibTypeFactory.CorLibScope);
        new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0)).Modules.Add(storage);
        var calls = caller.GetAllTypes().Single(type => type.Name == "Calls");
        var run = calls.Methods.Single(method => method.Name == ".ctor");
        TypeSignature closed = genericType ? new GenericInstanceTypeSignature(caller.DefaultImporter.ImportType(state), false, [caller.CorLibTypeFactory.Object])
            : caller.DefaultImporter.ImportType(state).ToTypeSignature(false);
        run.Signature!.ParameterTypes[0] = closed;
        var target = new MemberReference(closed.ToTypeDefOrRef(), constructor.Name, caller.DefaultImporter.ImportMethodSignature(constructor.Signature!));
        run.CilMethodBody = new CilMethodBody();
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Call, caller.DefaultImporter.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!));
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_2);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_3);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Call, target);
        run.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var create = calls.Methods.Single(method => method.Name == "New");
        create.CilMethodBody = new CilMethodBody();
        create.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        create.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        create.CilMethodBody.Instructions.Add(CilOpCodes.Newobj, target);
        create.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        foreach (var attribute in caller.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray()) caller.CustomAttributes.Remove(attribute);
        var original = Image(caller);
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        CSharpFrameworkTypeVisibility.Restore([caller, framework, shared, core], []);
        Assert.That(state.IsPublic && constructor.IsPublic, Is.True);
        CSharpGenericObjectConstructors.Restore([caller, framework, core, storage], storage, []);
        CSharpExistingObjectConstructors.Restore([caller, framework, core, storage], storage, []);
        CSharpAccessAttributeIdentity.Restore([caller, framework, core, storage, shared], []);
        var bridge = run.CilMethodBody.Instructions.Last(instruction => instruction.OpCode == CilOpCodes.Call).Operand as IMethodDescriptor;
        Assert.That(bridge, Is.Not.Null);
        Assert.That(bridge!.Name!.ToString(), Does.StartWith(genericType ? "Generic_" : "Initialize_"));
        var directory = Path.Combine(Path.GetTempPath(), "ConstructorAccess" + Guid.NewGuid().ToString("N")); Directory.CreateDirectory(directory);
        try
        {
            File.WriteAllBytes(Path.Combine(directory, framework.Name!), Image(framework));
            File.WriteAllBytes(Path.Combine(directory, shared.Name!), Image(shared));
            File.WriteAllBytes(Path.Combine(directory, storage.Name!), Image(storage));
            var resolver = new UniversalAssemblyResolver(caller.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(directory); resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
            using var pe = new PEFile(caller.Name!, new MemoryStream(Image(caller)));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredAssemblyTypeAliases());
            var tree = decompiler.DecompileWholeModuleAsSingleFile();
            foreach (var attribute in tree.Children.OfType<AttributeSection>().Where(attribute => attribute.AttributeTarget == "module").ToArray()) attribute.Remove();
            var rebuilt = Compile(callerName, tree.ToString(), Image(framework), Image(shared), Image(storage));
            foreach (var tag in new[] { -1, 0, 7 })
            foreach (var initial in new[] { "null", "uninitialized", "initialized" })
            {
                var outcomes = new System.Collections.Generic.List<(Type? Failure, string? Parameter, int Types, int Calls, int Tag, bool Value)>();
                foreach (var bytes in new[] { original, Image(caller), rebuilt })
                {
                    var loader = new AssemblyLoadContext("ConstructorAccess" + Guid.NewGuid().ToString("N"), true);
                    try
                    {
                        var loadedFramework = loader.LoadFromStream(new MemoryStream(runtimeImage));
                        var loadedShared = loader.LoadFromStream(new MemoryStream(Image(shared)));
                        var loadedStorage = loader.LoadFromStream(new MemoryStream(Image(storage)));
                        loader.Resolving += (_, name) => name.Name == frameworkName ? loadedFramework : name.Name == shared.Assembly!.Name ? loadedShared
                            : name.Name == storage.Assembly!.Name ? loadedStorage : null;
                        var api = loader.LoadFromStream(new MemoryStream(bytes)).GetType("Calls")!;
                        var definition = loadedFramework.GetType(state.FullName)!;
                        var record = genericType ? definition.MakeGenericType(typeof(object)) : definition;
                        Assert.That(record.IsNotPublic, Is.EqualTo(hiddenOwner));
                        Assert.That(record.GetConstructors(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance).Single().IsPrivate, Is.EqualTo(hiddenConstructor));
                        var trace = loadedFramework.GetType("Tests.Trace")!;
                        Assert.That(trace.GetField("Types")!.GetValue(null), Is.EqualTo(0));
                        var old = new object(); var value = new object();
                        var receiver = initial == "null" ? null : initial == "uninitialized" ? RuntimeHelpers.GetUninitializedObject(record)
                            : record.GetMethod("Create")!.Invoke(null, [old]);
                        Exception? failure = null;
                        try { api.GetConstructors().Single().Invoke([receiver, value, tag]); }
                        catch (TargetInvocationException error) { failure = error.InnerException; }
                        GC.Collect();
                        outcomes.Add((failure?.GetType(), (failure as ArgumentException)?.ParamName, (int)trace.GetField("Types")!.GetValue(null)!,
                            (int)trace.GetField("Calls")!.GetValue(null)!, receiver == null ? -1 : (int)record.GetField("Tag")!.GetValue(receiver)!,
                            receiver != null && ReferenceEquals(record.GetField("Value")!.GetValue(receiver), failure == null ? value : initial == "initialized" ? old : null)));
                    }
                    finally { loader.Unload(); }
                }
                Assert.That(outcomes[1], Is.EqualTo(outcomes[0]), initial + " " + tag);
                Assert.That(outcomes[2], Is.EqualTo(outcomes[0]), initial + " " + tag);
            }
            if (hiddenOwner || hiddenConstructor)
            {
                var denied = ModuleDefinition.FromBytes(original); denied.Assembly!.Name += "Denied";
                foreach (var attribute in denied.Assembly.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute").ToArray()) denied.Assembly.CustomAttributes.Remove(attribute);
                var body = denied.GetAllTypes().Single(type => type.Name == "Calls").Methods.Single(method => method.Name == ".ctor").CilMethodBody!;
                var invocation = body.Instructions.Last(instruction => instruction.OpCode == CilOpCodes.Call); var operand = invocation.Operand;
                CSharpGenericObjectConstructors.Restore([denied, framework, core, storage], storage, []);
                CSharpExistingObjectConstructors.Restore([denied, framework, core, storage], storage, []);
                Assert.That(invocation.Operand, Is.SameAs(operand), "Another caller's compiler visibility must not authorize this caller.");
            }
        }
        finally { Directory.Delete(directory, true); }
    }

    private static byte[] Image(ModuleDefinition module) { using var image = new MemoryStream(); module.Write(image); return image.ToArray(); }
    private static byte[] Compile(string name, string source, params byte[][] images)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create(name, [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => CSharpAssemblyAliases.Reference(Path.Combine(runtime, file)))
                .Concat(images.Select(image => MetadataReference.CreateFromImage(image, MetadataReferenceProperties.Assembly.WithAliases(
                    new[] { "global", CSharpAssemblyAliases.Name(ModuleDefinition.FromBytes(image).Assembly!.Name!) })))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var result = new MemoryStream(); var emitted = compilation.Emit(result);
        Assert.That(emitted.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, emitted.Diagnostics)); return result.ToArray();
    }
}
