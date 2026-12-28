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
using ICSharpCode.Decompiler.TypeSystem;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public unsafe class RecoveredOutParameterStorageTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void OutStorageRecompilesWithoutReadingOrClearingUntouchedBytes(bool aggregate)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64 execution.");
        var assembly = new AssemblyDefinition("OutStorage" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("OutStorage.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(value);
        value.Fields.Add(new FieldDefinition("x", A.FieldAttributes.Public, module.CorLibTypeFactory.Single));
        value.Fields.Add(new FieldDefinition("y", A.FieldAttributes.Public, module.CorLibTypeFactory.Single));
        value.Fields.Add(new FieldDefinition("z", A.FieldAttributes.Public, module.CorLibTypeFactory.Int32));
        var output = aggregate ? value.ToTypeSignature() : module.CorLibTypeFactory.Int64;
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var write = new MethodDefinition("Write", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                [new ByReferenceTypeSignature(output), module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Int32]));
        owner.Methods.Add(write);
        write.ParameterDefinitions.Add(new ParameterDefinition(1, "result", A.ParameterAttributes.Out));
        write.CilMethodBody = new CilMethodBody();
        var il = write.CilMethodBody.Instructions;
        var exit = new CilInstruction(CilOpCodes.Ret);
        il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Brfalse, exit.CreateLabel());
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stind_I8);
        if (aggregate)
        {
            il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Beq, exit.CreateLabel());
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4_8); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Stind_I4);
        }
        il.Add(exit);
        using var image = new MemoryStream(); assembly.WriteManifest(image);
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("OutStorage.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("OutStorage.dll", new MemoryStream(image.ToArray()));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        var tree = decompiler.DecompileWholeModuleAsSingleFile();
        var references = new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }
            .Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file)));
        CSharpCompilation Compile(string source) => CSharpCompilation.Create("OutSource" + Guid.NewGuid().ToString("N"),
            [CSharpSyntaxTree.ParseText(source)], references, new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        Assert.That(Compile(tree.ToString()).GetDiagnostics().Any(diagnostic => diagnostic.Id == "CS0177"), Is.True);
        new RecoveredOutParameterStorage().Run(tree, null!);
        Assert.That(tree.Descendants.OfType<FixedStatement>().Count(), Is.EqualTo(1));
        using var rebuilt = new MemoryStream(); var emitted = Compile(tree.ToString()).Emit(rebuilt);
        Assert.That(emitted.Success, Is.True, string.Join(Environment.NewLine, emitted.Diagnostics) + tree);
        var program = Convert.FromHexString(aggregate ? "4585c9740d4889114183f901740444894108c3" : "4585c97403488911c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program, fourIntegerArguments: true);
        var native = Marshal.GetDelegateForFunctionPointer<WriteNative>(cpu.Address);
        byte* storage = stackalloc byte[16];
        foreach (var binary in new[] { image.ToArray(), rebuilt.ToArray() })
        {
            var run = Assembly.Load(binary).GetType("Tests.Calls")!.GetMethod("Write")!;
            var type = run.GetParameters()[0].ParameterType.GetElementType()!;
            foreach (var bits in new[] { 0L, -1, long.MinValue, long.MaxValue, 0x7f81234580000000L })
            foreach (var mode in new[] { 0, 1, 2 })
            {
                const long seed = 0x123456789abcdef;
                const int tail = 0x13579bdf;
                *(long*)storage = seed; *(int*)(storage + 8) = tail; *(int*)(storage + 12) = 0x2468ace0;
                native(storage, bits, unchecked((int)bits), mode);
                object original = seed;
                if (aggregate)
                {
                    original = Activator.CreateInstance(type)!;
                    type.GetField("x")!.SetValue(original, BitConverter.Int32BitsToSingle(unchecked((int)seed)));
                    type.GetField("y")!.SetValue(original, BitConverter.Int32BitsToSingle((int)(seed >> 32)));
                    type.GetField("z")!.SetValue(original, tail);
                }
                object[] arguments = [original, bits, unchecked((int)bits), mode];
                run.Invoke(null, arguments);
                var actual = aggregate
                    ? (long)(uint)BitConverter.SingleToInt32Bits((float)type.GetField("x")!.GetValue(arguments[0])!)
                        | (long)BitConverter.SingleToInt32Bits((float)type.GetField("y")!.GetValue(arguments[0])!) << 32
                    : (long)arguments[0];
                Assert.That(actual, Is.EqualTo(*(long*)storage));
                if (aggregate) Assert.That(type.GetField("z")!.GetValue(arguments[0]), Is.EqualTo(*(int*)(storage + 8)));
                Assert.That(*(int*)(storage + 12), Is.EqualTo(0x2468ace0));
            }
        }
    }

    [Test]
    public void UnknownOutTypesAreNotPinned()
    {
        var tree = new ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree();
        var method = new MethodDeclaration { Name = "Write", ReturnType = new PrimitiveType("void"), Body = new BlockStatement() };
        method.Parameters.Add(new ParameterDeclaration { Name = "value", Type = new PrimitiveType("string"), ParameterModifier = ReferenceKind.Out });
        tree.Members.Add(method);
        var before = tree.ToString();
        new RecoveredOutParameterStorage().Run(tree, null!);
        Assert.That(tree.ToString(), Is.EqualTo(before));
    }

    [Test]
    public void ManagedOutTypesKeepTheirOriginalManagedAssignments()
    {
        var assembly = new AssemblyDefinition("ManagedOut", new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ManagedOut.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var record = new TypeDefinition("Tests", "Record", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        record.Fields.Add(new FieldDefinition("Reference", A.FieldAttributes.Public, module.CorLibTypeFactory.Object));
        module.TopLevelTypes.Add(record);
        foreach (var type in new[] { (TypeSignature)module.CorLibTypeFactory.String, record.ToTypeSignature() })
        {
            var method = new MethodDefinition(type.Name!, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [new ByReferenceTypeSignature(type)]));
            record.Methods.Add(method);
            method.ParameterDefinitions.Add(new ParameterDefinition(1, "result", A.ParameterAttributes.Out));
            method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Initobj, type.ToTypeDefOrRef());
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        using var image = new MemoryStream(); assembly.WriteManifest(image);
        using var pe = new PEFile("ManagedOut.dll", new MemoryStream(image.ToArray()));
        var resolver = new UniversalAssemblyResolver("ManagedOut.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
        var tree = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings()).DecompileWholeModuleAsSingleFile();
        var before = tree.ToString();
        new RecoveredOutParameterStorage().Run(tree, null!);
        Assert.That(tree.ToString(), Is.EqualTo(before));
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate void WriteNative(byte* destination, long bits, int tail, int mode);
}
