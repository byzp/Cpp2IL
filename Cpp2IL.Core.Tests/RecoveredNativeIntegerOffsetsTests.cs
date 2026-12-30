using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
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
    [TestCase(1, false)]
    [TestCase(4, false)]
    [TestCase(8, false)]
    [TestCase(1, true)]
    [TestCase(4, true)]
    [TestCase(8, true)]
    public unsafe void SynthesizedNativeSubtractionKeepsHighBitsSignsAndEvaluationCount(int size, bool directUnsignedCall)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64.");
        var assembly = new AssemblyDefinition("Subtraction" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Subtraction.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var element = size == 1 ? module.CorLibTypeFactory.Byte : size == 4 ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Int64;
        var field = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32); owner.Fields.Add(field);
        var next = new MethodDefinition("Next", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.IntPtr)); owner.Methods.Add(next);
        next.CilMethodBody = new CilMethodBody();
        var step = next.CilMethodBody.Instructions;
        step.Add(CilOpCodes.Ldsfld, field); step.Add(CilOpCodes.Ldc_I4_1); step.Add(CilOpCodes.Add); step.Add(CilOpCodes.Stsfld, field);
        step.Add(CilOpCodes.Ldc_I4_1); step.Add(CilOpCodes.Conv_I); step.Add(CilOpCodes.Ret);
        foreach (var effect in new[] { false, true })
        {
            var method = new MethodDefinition(effect ? "NextAddress" : "Address", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.IntPtr, effect ? [element.MakeByReferenceType()]
                    : [element.MakeByReferenceType(), directUnsignedCall ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.IntPtr])); owner.Methods.Add(method);
            method.CilMethodBody = new CilMethodBody(); var il = method.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0);
            if (effect) il.Add(CilOpCodes.Call, next); else il.Add(CilOpCodes.Ldarg_1);
            if (directUnsignedCall)
            {
                var api = typeof(Unsafe).GetMethods().Single(candidate => candidate.Name == "Subtract" && candidate.IsGenericMethodDefinition
                    && candidate.GetParameters().Length == 2 && candidate.GetParameters()[1].ParameterType == typeof(nuint));
                var subtract = (IMethodDefOrRef)module.DefaultImporter.ImportMethod(api);
                il.Add(CilOpCodes.Conv_U);
                il.Add(CilOpCodes.Call, new MethodSpecification(subtract, new GenericInstanceMethodSignature([element])));
            }
            else
            {
                if (size != 1) { il.Add(CilOpCodes.Ldc_I4, size); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Mul); }
                il.Add(CilOpCodes.Sub);
            }
            il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Ret);
        }
        using var image = new MemoryStream(); assembly.WriteManifest(image);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Subtraction.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("Subtraction.dll", new MemoryStream(image.ToArray()));
        var tree = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsSingleFile();
        new RecoveredNativeIntegerOffsets().Run(tree, null!);
        var calls = tree.Descendants.OfType<InvocationExpression>().Where(call => call.Target is MemberReferenceExpression { MemberName: "Subtract" }).ToArray();
        Assert.That(calls, Has.Length.EqualTo(2), tree.ToString());
        if (!directUnsignedCall)
            Assert.That(calls.All(call => call.Arguments.Last() is UncheckedExpression
                { Expression: CastExpression { Type: PrimitiveType { Keyword: "nuint" } } }), Is.True, tree.ToString());
        var source = tree.ToString(); new RecoveredNativeIntegerOffsets().Run(tree, null!); Assert.That(tree.ToString(), Is.EqualTo(source));
        var compilation = CSharpCompilation.Create("SubtractionSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var rebuilt = new MemoryStream(); var emitted = compilation.Emit(rebuilt);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source);
        var code = Convert.FromHexString((size == 1 ? "" : size == 4 ? "48c1e202" : "48c1e203") + "4889c84829d0c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(code);
        var native = Marshal.GetDelegateForFunctionPointer<NativeSubtract>(cpu.Address);
        foreach (var bytes in new[] { image.ToArray(), rebuilt.ToArray() })
        {
            var loaded = Assembly.Load(bytes).GetType("Tests.Calls")!;
            if (size == 1) Check<byte>(loaded, native, directUnsignedCall);
            if (size == 4) Check<int>(loaded, native, directUnsignedCall);
            if (size == 8) Check<long>(loaded, native, directUnsignedCall);
        }
    }

    private static unsafe void Check<T>(Type owner, NativeSubtract native, bool wide) where T : unmanaged
    {
        var run = wide ? null : owner.GetMethod("Address")!.CreateDelegate<Subtract<T>>();
        var wideRun = wide ? owner.GetMethod("Address")!.CreateDelegate<WideSubtract<T>>() : null;
        var next = owner.GetMethod("NextAddress")!.CreateDelegate<NextSubtract<T>>();
        var memory = Marshal.AllocHGlobal(128);
        try
        {
            ref var value = ref Unsafe.AsRef<T>((void*)(memory + 64));
            var high = unchecked((nint)(1L << 32));
            foreach (var offset in new nint[] { 0, 1, -1, 4, -4, high + 3, -high - 3, nint.MinValue, nint.MaxValue })
                Assert.That(wide ? wideRun!(ref value, (long)offset) : run!(ref value, offset), Is.EqualTo(native(memory + 64, offset)));
            Assert.That(next(ref value), Is.EqualTo(native(memory + 64, 1)));
            Assert.That(owner.GetField("Count")!.GetValue(null), Is.EqualTo(1));
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    private delegate nint Subtract<T>(ref T value, nint offset);
    private delegate nint WideSubtract<T>(ref T value, long offset);
    private delegate nint NextSubtract<T>(ref T value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeSubtract(nint value, nint offset);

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
                public static byte RealSubtract(ref byte value, nuint offset) => System.Runtime.CompilerServices.Unsafe.Subtract(ref value, offset);
                public static int OtherSubtract(ref long value, nint offset) => global::Other.Unsafe.Subtract(ref value, offset);
            }
            namespace Other { public static class Unsafe {
                public static int AddByteOffset(ref long value, int offset) => offset;
                public static int Subtract(ref long value, nint offset) => (int)offset;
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
            .Where(call => call.Target is MemberReferenceExpression { MemberName: "AddByteOffset" or "Subtract" })
            .Any(call => call.Arguments.Last() is UncheckedExpression), Is.False);
    }
}
