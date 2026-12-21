using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReadonlyPropertySourceTests
{
    [Test]
    public void GetterOnlyPropertyKeepsItsPrivateReadonlyBackingFieldAfterSourceCompilation()
    {
        var assembly = new AssemblyDefinition("ReadonlyProperty" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ReadonlyProperty.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Item", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(type);
        var field = new FieldDefinition("<Id>k__BackingField", A.FieldAttributes.Private | A.FieldAttributes.InitOnly, module.CorLibTypeFactory.Int32);
        type.Fields.Add(field);
        var getter = new MethodDefinition("get_Id", A.MethodAttributes.Public | A.MethodAttributes.SpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32));
        type.Methods.Add(getter);
        getter.CilMethodBody = new CilMethodBody();
        getter.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        getter.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, field);
        getter.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var property = new PropertyDefinition("Id", A.PropertyAttributes.None, PropertySignature.CreateInstance(module.CorLibTypeFactory.Int32));
        type.Properties.Add(property); property.GetMethod = getter;
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ReadonlyProperty.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("ReadonlyProperty.dll", new MemoryStream(binary));
        // Keep this test executable usable with the preceding library. Its
        // exporter used the default settings, including the field keyword.
        var factory = typeof(CsRecoveryOutputFormat).GetMethod("CreateDecompilerSettings", BindingFlags.Static | BindingFlags.NonPublic);
        var settings = (DecompilerSettings?)factory?.Invoke(null, null) ?? new DecompilerSettings { ThrowOnAssemblyResolveErrors = false };
        var source = new CSharpDecompiler(pe, resolver, settings).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ReadonlyPropertySource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var output = new MemoryStream(); var emitted = compilation.Emit(output);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source);
        foreach (var image in new[] { binary, output.ToArray() })
        {
            var loaded = System.Reflection.Assembly.Load(image).GetType("Tests.Item")!;
            var backing = loaded.GetField("<Id>k__BackingField", BindingFlags.Instance | BindingFlags.NonPublic)!;
            Assert.That(backing, Is.Not.Null, source);
            Assert.That(backing.IsPrivate && backing.IsInitOnly, Is.True, source);
            var actualProperty = loaded.GetProperty("Id")!;
            Assert.That(actualProperty.CanRead && !actualProperty.CanWrite, Is.True);
            foreach (var value in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
            {
                var receiver = Activator.CreateInstance(loaded)!; backing.SetValue(receiver, value);
                Assert.That(actualProperty.GetValue(receiver), Is.EqualTo(value));
                Assert.That(backing.GetValue(receiver), Is.EqualTo(value));
            }
        }
    }
}
