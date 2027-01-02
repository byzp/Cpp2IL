using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public unsafe class RecoveredPointerNullStoreTests
{
    private delegate void PointerWrite(out byte* value, int mode);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate void NativeWrite(byte* destination, int mode, int* count, int unused);

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void SynthesizedNullStoresPreservePointerBitsAndAddressEffects(bool output, bool addressCall)
    {
        var assembly = new AssemblyDefinition("PointerNull" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition(assembly.Name + ".dll",
            new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var pointer = module.CorLibTypeFactory.Byte.MakePointerType();
        var reference = pointer.MakeByReferenceType();
        var count = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        owner.Fields.Add(count);
        var next = new MethodDefinition("Next", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(reference, [reference]));
        owner.Methods.Add(next);
        next.CilMethodBody = new CilMethodBody();
        var il = next.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ret);
        var write = new MethodDefinition("Write", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [reference, module.CorLibTypeFactory.Int32]));
        owner.Methods.Add(write);
        write.ParameterDefinitions.Add(new ParameterDefinition(1, "value", output ? A.ParameterAttributes.Out : 0));
        write.CilMethodBody = new CilMethodBody();
        il = write.CilMethodBody.Instructions;
        var exit = new CilInstruction(CilOpCodes.Ret);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Brfalse, exit.CreateLabel());
        il.Add(CilOpCodes.Ldarg_0);
        if (addressCall) il.Add(CilOpCodes.Call, next);
        il.Add(CilOpCodes.Ldnull); il.Add(CilOpCodes.Stind_Ref); il.Add(exit);
        using var original = new MemoryStream(); assembly.WriteManifest(original);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile(module.Name!, new MemoryStream(original.ToArray()));
        var tree = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsSingleFile();
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)));
        CSharpCompilation Compile() => CSharpCompilation.Create("PointerSource" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(tree.ToString())], references,
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        Assert.That(Compile().GetDiagnostics().Any(diagnostic => diagnostic.Id is "CS0306" or "CS0246"), Is.True, tree.ToString());
        new RecoveredNullReferences().Run(tree, null!);
        new RecoveredOutParameterStorage().Run(tree, null!);
        var source = tree.ToString();
        Assert.That(source, Does.Not.Contain("Unsafe.As"));
        new RecoveredNullReferences().Run(tree, null!);
        Assert.That(tree.ToString(), Is.EqualTo(source));
        using var rebuilt = new MemoryStream(); var emitted = Compile().Emit(rebuilt);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + source);
        X86PointerMemoryTests.NativeProgram? cpu = null;
        NativeWrite? native = null;
        if (OperatingSystem.IsLinux() && RuntimeInformation.ProcessArchitecture == Architecture.X64)
        {
            // Win64: conditionally zero exactly one pointer word and count
            // address evaluation. A skipped store must retain every seed bit.
            cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(addressCall
                ? "85d2740841ff0031c0488901c3" : "85d2740531c0488901c3"), fourIntegerArguments: true);
            native = Marshal.GetDelegateForFunctionPointer<NativeWrite>(cpu.Address);
        }
        try
        {
            foreach (var image in new[] { original.ToArray(), rebuilt.ToArray() })
            {
                var type = Assembly.Load(image).GetType("Tests.Calls")!;
                var run = type.GetMethod("Write")!.CreateDelegate<PointerWrite>();
                foreach (var seed in new nint[] { 0, 1, -1, nint.MinValue, nint.MaxValue, 0x12345678 })
                foreach (var mode in new[] { 0, 1, -1 })
                {
                    byte* actual = (byte*)seed; byte* expected = (byte*)seed;
                    var expectedCount = mode != 0 && addressCall ? 1 : 0;
                    if (native != null)
                    {
                        var nativeCount = 0;
                        native((byte*)&expected, mode, &nativeCount, 0);
                        Assert.That(nativeCount, Is.EqualTo(expectedCount));
                    }
                    else if (mode != 0) expected = null;
                    type.GetField("Count")!.SetValue(null, 0);
                    run(out actual, mode);
                    Assert.That((nint)actual, Is.EqualTo((nint)expected));
                    Assert.That(type.GetField("Count")!.GetValue(null), Is.EqualTo(expectedCount));
                }
            }
        }
        finally { cpu?.Dispose(); }
    }
}
