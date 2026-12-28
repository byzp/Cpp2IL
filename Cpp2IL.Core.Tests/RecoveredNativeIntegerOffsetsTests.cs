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
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class RecoveredNativeIntegerOffsetsTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void SynthesizedByrefOffsetsRecompileAndPreserveSignedReads(bool wide)
    {
        var assembly = new AssemblyDefinition("OffsetIl" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Offsets.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Offsets", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var integer = wide ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.Int32;
        var callsField = new FieldDefinition("Calls", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        type.Fields.Add(callsField);
        var next = new MethodDefinition("Next", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(integer));
        type.Methods.Add(next);
        next.CilMethodBody = new CilMethodBody();
        next.CilMethodBody.Instructions.Add(CilOpCodes.Ldsfld, callsField);
        next.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_1);
        next.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        next.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, callsField);
        next.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_4);
        if (wide) next.CilMethodBody.Instructions.Add(CilOpCodes.Conv_I8);
        next.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var readNext = new MethodDefinition("ReadNext", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [new ByReferenceTypeSignature(module.CorLibTypeFactory.Int64)]));
        type.Methods.Add(readNext);
        readNext.CilMethodBody = new CilMethodBody();
        readNext.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        readNext.CilMethodBody.Instructions.Add(CilOpCodes.Call, next);
        readNext.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        readNext.CilMethodBody.Instructions.Add(CilOpCodes.Ldind_I4);
        readNext.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        foreach (var backwards in new[] { false, true })
        {
            var method = new MethodDefinition(backwards ? "ReadBack" : "Read", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,
                    [new ByReferenceTypeSignature(module.CorLibTypeFactory.Int64), integer]));
            type.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody();
            var il = method.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0);
            if (backwards)
            {
                il.Add(CilOpCodes.Ldc_I4_4);
                il.Add(CilOpCodes.Add);
            }
            il.Add(CilOpCodes.Ldarg_1);
            il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Ldind_I4);
            il.Add(CilOpCodes.Ret);
        }

        using var image = new MemoryStream();
        assembly.WriteManifest(image);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Offsets.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("Offsets.dll", new MemoryStream(image.ToArray()));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredNativeIntegerOffsets());
        var tree = decompiler.DecompileWholeModuleAsSingleFile();
        var calls = tree.Descendants.OfType<InvocationExpression>()
            .Where(call => call.Target is MemberReferenceExpression { MemberName: "AddByteOffset" }).ToArray();
        Assert.That(calls, Has.Length.EqualTo(4));
        Assert.That(calls.All(call => call.Arguments.Last() is UncheckedExpression
            { Expression: CastExpression { Type: PrimitiveType { Keyword: "nint" } } }), Is.True);
        var source = tree.ToString();
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)));
        var compilation = CSharpCompilation.Create("OffsetSource" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var rebuilt = new MemoryStream();
        var emitted = compilation.Emit(rebuilt);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source);
        foreach (var bytes in new[] { image.ToArray(), rebuilt.ToArray() })
        {
            var loaded = Assembly.Load(bytes).GetType("Tests.Offsets")!;
            foreach (var value in new[] { 0L, -1, long.MinValue, long.MaxValue, 0x123456789abcdefL })
            foreach (var backwards in new[] { false, true })
            foreach (var offset in new[] { 0, backwards ? -4 : 4 })
            {
                object[] arguments = [value, wide ? (object)(long)offset : offset];
                var result = loaded.GetMethod(backwards ? "ReadBack" : "Read")!.Invoke(null, arguments);
                var expected = unchecked((int)((ulong)value >> ((backwards ? 4 : 0) + offset) * 8));
                Assert.That(result, Is.EqualTo(expected));
                Assert.That(arguments[0], Is.EqualTo(value));
            }
            object[] nextArguments = [0x123456789abcdefL];
            Assert.That(loaded.GetMethod("ReadNext")!.Invoke(null, nextArguments), Is.EqualTo(0x1234567));
            Assert.That(loaded.GetField("Calls")!.GetValue(null), Is.EqualTo(1));
        }
    }

    [Test]
    public void OrdinaryCallsAndOtherHelpersKeepTheirArgumentTypes()
    {
        const string source = """
            public static class Offsets {
                public static long Real(ref long value, System.IntPtr offset) =>
                    System.Runtime.CompilerServices.Unsafe.AddByteOffset(ref value, offset);
                public static int Other(ref long value, int offset) => global::Other.Unsafe.AddByteOffset(ref value, offset);
            }
            namespace Other { public static class Unsafe {
                public static int AddByteOffset(ref long value, int offset) => offset;
            } }
            """;
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)));
        var compilation = CSharpCompilation.Create("OrdinaryOffsets", [CSharpSyntaxTree.ParseText(source)], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var image = new MemoryStream();
        var emitted = compilation.Emit(image);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics));
        var resolver = new UniversalAssemblyResolver("OrdinaryOffsets.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("OrdinaryOffsets.dll", new MemoryStream(image.ToArray()));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredNativeIntegerOffsets());
        var tree = decompiler.DecompileWholeModuleAsSingleFile();
        Assert.That(tree.Descendants.OfType<InvocationExpression>()
            .Where(call => call.Target is MemberReferenceExpression { MemberName: "AddByteOffset" })
            .Any(call => call.Arguments.Last() is UncheckedExpression), Is.False);
    }
}
