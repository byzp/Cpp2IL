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
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public unsafe class NativeZeroPointerTests
{
    private delegate ref int RefCall(bool useInput, ref int input);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeCall(bool useInput, nint input);

    [TestCase("pointer")]
    [TestCase("IntPtr")]
    [TestCase("UIntPtr")]
    [TestCase("byref")]
    public void NativeZeroAddressesAndNonzeroInputsKeepTheirBitsAndReferenceIdentity(string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        TypeAnalysisContext addressType = kind switch
        {
            "pointer" => new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType),
            "byref" => new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type),
            _ => app.AssembliesByName["mscorlib"].GetTypeByFullName("System." + kind)!,
        };
        var assembly = new AssemblyDefinition("ZeroAddresses" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ZeroAddresses.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", addressType,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemBooleanType, addressType]);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(addressType.ToTypeSignature(), [module.CorLibTypeFactory.Boolean, addressType.ToTypeSignature()]));
        owner.Methods.Add(method);
        var nativeBytes = Convert.FromHexString("84c97404488bc2c331c0c3");
        NativeReturnBufferMethodTests.Lift(context, nativeBytes); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Ldnull), Is.False,
            "a native address is an integer stack value");
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = Recompile(image, kind != "byref");
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCall>(cpu.Address);
        foreach (var bytes in new[] { image, rebuilt })
        {
            var run = Assembly.Load(bytes).GetType("Tests.Calls")!.GetMethod("Run")!;
            if (kind == "byref")
            {
                var forward = run.CreateDelegate<RefCall>();
                foreach (var useInput in new[] { false, true })
                {
                    var input = 37;
                    ref var alias = ref forward(useInput, ref input);
                    Assert.That(Unsafe.IsNullRef(ref alias), Is.EqualTo(!useInput));
                    Assert.That(native(useInput, (nint)Unsafe.AsPointer(ref input)),
                        Is.EqualTo(useInput ? (nint)Unsafe.AsPointer(ref input) : 0));
                    if (useInput) { Assert.That(Unsafe.AreSame(ref alias, ref input), Is.True); alias = 61; }
                    Assert.That(input, Is.EqualTo(useInput ? 61 : 37));
                }
                continue;
            }
            foreach (var input in new nint[] { 0, 1, -1, nint.MinValue, nint.MaxValue, 0x12345678 })
            foreach (var useInput in new[] { false, true })
            {
                object value = kind == "pointer" ? Pointer.Box((void*)input, run.GetParameters()[1].ParameterType)
                    : kind == "IntPtr" ? input : unchecked((nuint)input);
                var returned = run.Invoke(null, [useInput, value])!;
                var actual = kind == "pointer" ? (nint)Pointer.Unbox(returned)
                    : kind == "IntPtr" ? (nint)returned : unchecked((nint)(nuint)returned);
                Assert.That(actual, Is.EqualTo(native(useInput, input)));
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void LegacyNativeNullConversionsKeepCallEffectsAndDoNotTurnUnboxingIntoZero(bool unsigned)
    {
        var nativeType = unsigned ? "nuint" : "nint";
        var fixture = ModuleDefinition.FromBytes(Compile($$"""
            public static class Calls {
                public static int Trace;
                public static int Next() { Trace++; return Trace; }
                public static {{nativeType}} Null() => 0;
                public static {{nativeType}} Choose(bool useInput, {{nativeType}} input) => useInput ? input : 0;
                public static long Run(bool useInput, {{nativeType}} input) {
                    Trace = 0; var first = Next(); var value = Choose(useInput, input); var last = Next();
                    return unchecked((long)value) ^ ((long)first << 32) ^ last;
                }
                public static {{nativeType}} Unbox() => ({{nativeType}})(object)null;
                public static object ObjectNull() => null;
                public static {{nativeType}}? NullableNull() => null;
            }
            namespace User {
                public sealed class Source {
                    public static int Count;
                    public static explicit operator {{nativeType}}(Source value) { Count++; return 17; }
                }
                public static class Calls { public static {{nativeType}} Convert() => ({{nativeType}})(Source)null; }
            }
            """));
        var type = fixture.GetAllTypes().Single(type => type.FullName == "Calls");
        foreach (var attribute in fixture.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName
                     == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray()) fixture.CustomAttributes.Remove(attribute);
        foreach (var method in type.Methods.Where(method => method.Name!.ToString() is "Null" or "Choose"))
        {
            var il = (method.CilMethodBody = new CilMethodBody()).Instructions;
            var input = new CilInstruction(CilOpCodes.Ldarg_1);
            if (method.Name == "Choose") { il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Brtrue, input.CreateLabel()); }
            il.Add(CilOpCodes.Ldnull); il.Add(CilOpCodes.Conv_U); il.Add(CilOpCodes.Ret);
            if (method.Name == "Choose") { il.Add(input); il.Add(CilOpCodes.Ret); }
        }
        using var stream = new MemoryStream(); fixture.Write(stream); var original = stream.ToArray();
        var tree = Decompile(original);
        var unbox = tree.Descendants.OfType<MethodDeclaration>().Single(method => method.Name == "Unbox").ToString();
        new RecoveredNullReferences().Run(tree, null!);
        Assert.That(tree.Descendants.OfType<MethodDeclaration>().Single(method => method.Name == "Unbox").ToString(), Is.EqualTo(unbox));
        var source = tree.ToString(); new RecoveredNullReferences().Run(tree, null!); Assert.That(tree.ToString(), Is.EqualTo(source));
        var rebuilt = Compile(source);
        foreach (var image in new[] { original, rebuilt })
        {
            var loaded = Assembly.Load(image); var calls = loaded.GetType("Calls")!;
            Assert.That(calls.GetMethod("Null")!.Invoke(null, null), Is.EqualTo(unsigned ? (object)(nuint)0 : (nint)0));
            Assert.That(calls.GetMethod("ObjectNull")!.Invoke(null, null), Is.Null);
            Assert.That(calls.GetMethod("NullableNull")!.Invoke(null, null), Is.Null);
            Assert.That(Assert.Throws<TargetInvocationException>(() => calls.GetMethod("Unbox")!.Invoke(null, null))!.InnerException,
                Is.TypeOf<NullReferenceException>());
            var user = loaded.GetType("User.Source")!; user.GetField("Count")!.SetValue(null, 0);
            Assert.That(loaded.GetType("User.Calls")!.GetMethod("Convert")!.Invoke(null, null),
                Is.EqualTo(unsigned ? (object)(nuint)17 : (nint)17));
            Assert.That(user.GetField("Count")!.GetValue(null), Is.EqualTo(1));
            foreach (var input in new nint[] { 0, 1, -1, nint.MinValue, nint.MaxValue })
            foreach (var useInput in new[] { false, true })
            {
                object value = unsigned ? (object)unchecked((nuint)input) : input;
                Assert.That(calls.GetMethod("Run")!.Invoke(null, [useInput, value]),
                    Is.EqualTo((useInput ? (long)input : 0) ^ (1L << 32) ^ 2));
                Assert.That(calls.GetField("Trace")!.GetValue(null), Is.EqualTo(2));
            }
        }
    }

    private static byte[] Recompile(byte[] image, bool repairNativeNulls)
    {
        var tree = Decompile(image);
        if (repairNativeNulls) new RecoveredNullReferences().Run(tree, null!);
        return Compile(tree.ToString());
    }

    private static ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree Decompile(byte[] image)
    {
        var resolver = new UniversalAssemblyResolver("ZeroAddresses.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        using var pe = new PEFile("ZeroAddresses.dll", new MemoryStream(image));
        var settings = CsRecoveryOutputFormat.CreateDecompilerSettings(); settings.FileScopedNamespaces = false;
        return new CSharpDecompiler(pe, resolver, settings).DecompileWholeModuleAsSingleFile();
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var compilation = CSharpCompilation.Create("ZeroSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var image = new MemoryStream(); var result = compilation.Emit(image);
        Assert.That(result.Success, Is.True, string.Join(Environment.NewLine, result.Diagnostics) + source);
        return image.ToArray();
    }
}
