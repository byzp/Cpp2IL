using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using AssemblyReference = AsmResolver.DotNet.AssemblyReference;

namespace Cpp2IL.Core.Tests;

public class RecoveredReferenceArithmeticTests
{
    [TestCase(1)]
    [TestCase(4)]
    [TestCase(8)]
    public unsafe void PortableReferenceOperationsPreserveHighBitsWritesAndOriginalCallScope(int size)
    {
        var root = Path.Combine(Path.GetTempPath(), "ReferenceArithmetic" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(root);
        try
        {
            var assembly = new AssemblyDefinition("ReferenceCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var runtimeModule = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
            var module = new ModuleDefinition(assembly.Name + ".dll", new AssemblyReference(runtimeModule.Assembly!));
            assembly.Modules.Add(module);
            var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
            module.TopLevelTypes.Add(owner);
            var element = size == 1 ? module.CorLibTypeFactory.Byte : size == 4 ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Int64;
            var count = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
            owner.Fields.Add(count);
            var next = Method("Next", module.CorLibTypeFactory.IntPtr, []);
            var il = next.CilMethodBody!.Instructions;
            il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, count);
            il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Ret);
            foreach (var name in new[] { "Add", "Subtract", "ByteOffset", "NextAddress" })
            {
                var method = Method(name, module.CorLibTypeFactory.IntPtr, name == "NextAddress"
                    ? [element.MakeByReferenceType()] : [element.MakeByReferenceType(), module.CorLibTypeFactory.IntPtr]);
                il = method.CilMethodBody!.Instructions;
                il.Add(CilOpCodes.Ldarg_0);
                if (name == "NextAddress") il.Add(CilOpCodes.Call, next); else il.Add(CilOpCodes.Ldarg_1);
                if (name != "ByteOffset" && size != 1) { il.Add(CilOpCodes.Ldc_I4, size); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Mul); }
                il.Add(name == "Subtract" ? CilOpCodes.Sub : CilOpCodes.Add);
                il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Ret);
            }
            var apiAssembly = new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0, 0, 0));
            var apiModule = new ModuleDefinition("Cpp2IL.NativeReferences.dll", (AssemblyReference)module.CorLibTypeFactory.CorLibScope);
            apiAssembly.Modules.Add(apiModule);
            var storage = new TypeDefinition("Cpp2ILInjected", "NativeReferenceStorage",
                A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, apiModule.CorLibTypeFactory.Object.Type);
            apiModule.TopLevelTypes.Add(storage);
            CSharpMetadataRestorer.RestoreReferenceArithmeticApis(storage, []);
            CSharpMetadataRestorer.RestoreReferenceArithmeticApis(storage, []);
            Assert.That(storage.Methods.Count, Is.EqualTo(4));
            module.AssemblyReferences.Add(new AssemblyReference(apiAssembly));

            // A same-named method in another DLL has real side effects. The
            // source transform must preserve that DLL, even for the same signature.
            var decoyAssembly = new AssemblyDefinition("System.ArithmeticDecoy", new Version(1, 0, 0, 0));
            var decoy = new ModuleDefinition("System.ArithmeticDecoy.dll", (AssemblyReference)module.CorLibTypeFactory.CorLibScope);
            decoyAssembly.Modules.Add(decoy);
            var unsafeType = new TypeDefinition("System.Runtime.CompilerServices", "Unsafe",
                A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed, decoy.CorLibTypeFactory.Object.Type);
            decoy.TopLevelTypes.Add(unsafeType);
            var sideEffects = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, decoy.CorLibTypeFactory.Int32);
            unsafeType.Fields.Add(sideEffects);
            var from = new GenericParameterSignature(GenericParameterType.Method, 0);
            var to = new GenericParameterSignature(GenericParameterType.Method, 1);
            var asMethod = new MethodDefinition("As", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(to.MakeByReferenceType(), 2, [from.MakeByReferenceType()]));
            asMethod.GenericParameters.Add(new GenericParameter("TFrom")); asMethod.GenericParameters.Add(new GenericParameter("TTo"));
            unsafeType.Methods.Add(asMethod); asMethod.CilMethodBody = new CilMethodBody();
            il = asMethod.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldsfld, sideEffects); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, sideEffects);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ret);
            var host = typeof(Unsafe).GetMethods().Single(method => method.Name == "As" && method.IsGenericMethodDefinition
                && method.GetGenericArguments().Length == 2 && method.GetParameters().Length == 1 && method.GetParameters()[0].ParameterType.IsByRef);
            foreach (var (name, target) in new[] { ("HostRead", module.DefaultImporter.ImportMethod(host)), ("DecoyRead", module.DefaultImporter.ImportMethod(asMethod)) })
            {
                var method = Method(name, module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Int64.MakeByReferenceType()]);
                il = method.CilMethodBody!.Instructions; il.Add(CilOpCodes.Ldarg_0);
                il.Add(CilOpCodes.Call, ((IMethodDefOrRef)target).MakeGenericInstanceMethod([module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int32]));
                il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ret);
            }
            var write = Method("HostWrite", module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.Int64.MakeByReferenceType(), module.CorLibTypeFactory.Int32]);
            il = write.CilMethodBody!.Instructions; il.Add(CilOpCodes.Ldarg_0);
            il.Add(CilOpCodes.Call, ((IMethodDefOrRef)module.DefaultImporter.ImportMethod(host)).MakeGenericInstanceMethod([module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int32]));
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stind_I4); il.Add(CilOpCodes.Ret);
            var readByte = Method("ReadByte", module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Byte.MakeByReferenceType()]);
            il = readByte.CilMethodBody!.Instructions; il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldind_U1); il.Add(CilOpCodes.Ret);
            var nextChar = Method("NextChar", module.CorLibTypeFactory.Char.MakeByReferenceType(), [module.CorLibTypeFactory.Char.MakeByReferenceType()]);
            il = nextChar.CilMethodBody!.Instructions; il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Stsfld, count); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ret);
            var callRead = Method("CallRead", module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.Char.MakeByReferenceType()]);
            il = callRead.CilMethodBody!.Instructions; il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, nextChar); il.Add(CilOpCodes.Call, readByte); il.Add(CilOpCodes.Ret);
            var nextIndex = Method("NextIndex", module.CorLibTypeFactory.Int32, []);
            il = nextIndex.CilMethodBody!.Instructions; il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add);
            il.Add(CilOpCodes.Stsfld, count); il.Add(CilOpCodes.Ldsfld, count); il.Add(CilOpCodes.Ret);
            var instanceWrite = new MethodDefinition("InstanceWrite", A.MethodAttributes.Public,
                MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32,
                    [module.CorLibTypeFactory.Int32, module.CorLibTypeFactory.Byte.MakeByReferenceType(), module.CorLibTypeFactory.Int32]));
            owner.Methods.Add(instanceWrite); instanceWrite.CilMethodBody = new CilMethodBody();
            il = instanceWrite.CilMethodBody.Instructions; il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Stind_I1);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldc_I4, 100); il.Add(CilOpCodes.Mul); il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ret);
            var callWrite = Method("CallWrite", module.CorLibTypeFactory.Int32, [owner.ToTypeSignature(false), module.CorLibTypeFactory.Char.MakeByReferenceType()]);
            il = callWrite.CilMethodBody!.Instructions; il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Call, nextIndex);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Call, nextChar); il.Add(CilOpCodes.Call, nextIndex);
            il.Add(CilOpCodes.Callvirt, instanceWrite); il.Add(CilOpCodes.Ret);
            var original = Image(assembly);
            File.WriteAllBytes(Path.Combine(root, module.Name!), original);
            File.WriteAllBytes(Path.Combine(root, apiModule.Name!), Image(apiAssembly));
            File.WriteAllBytes(Path.Combine(root, decoy.Name!), Image(decoyAssembly));
            var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            File.CreateSymbolicLink(Path.Combine(root, Path.GetFileName(typeof(object).Assembly.Location)), typeof(object).Assembly.Location);
            var resolver = new UniversalAssemblyResolver(module.Name!, false, ".NETCoreApp,Version=v10.0");
            resolver.AddSearchDirectory(root); resolver.AddSearchDirectory(runtime);
            using var pe = new PEFile(Path.Combine(root, module.Name!));
            var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
            decompiler.AstTransforms.Add(new RecoveredNativeIntegerOffsets());
            decompiler.AstTransforms.Add(new RecoveredReferenceArithmetic());
            decompiler.AstTransforms.Add(new RecoveredAssemblyTypeAliases());
            var source = decompiler.DecompileWholeModuleAsSingleFile().ToString();
            Assert.That(source, Does.Contain("NativeReferenceStorage.Add"));
            Assert.That(source, Does.Contain("NativeReferenceStorage.Subtract"));
            Assert.That(source, Does.Contain("NativeReferenceStorage.Reinterpret"));
            Assert.That(source, Does.Contain(CSharpAssemblyAliases.Name(decoyAssembly.Name!) + "::System.Runtime.CompilerServices.Unsafe.As"));
            var compilation = CSharpCompilation.Create(assembly.Name!, [CSharpSyntaxTree.ParseText(source)],
                new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(file => CSharpAssemblyAliases.Reference(Path.Combine(runtime, file)))
                    .Concat(new[] { apiModule.Name!, decoy.Name! }.Select(file => CSharpAssemblyAliases.Reference(Path.Combine(root, file)))),
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
            using var rebuilt = new MemoryStream(); var emitted = compilation.Emit(rebuilt);
            Assert.That(emitted.Success, Is.True, source + string.Join(Environment.NewLine, emitted.Diagnostics));
            foreach (var bytes in new[] { original, rebuilt.ToArray() })
            {
                var loader = new AssemblyLoadContext(Guid.NewGuid().ToString(), true);
                try
                {
                    loader.LoadFromStream(new MemoryStream(Image(apiAssembly)));
                    var loadedDecoy = loader.LoadFromStream(new MemoryStream(Image(decoyAssembly)));
                    var calls = loader.LoadFromStream(new MemoryStream(bytes)).GetType(owner.FullName)!;
                    if (size == 1) Check<byte>(calls, size);
                    if (size == 4) Check<int>(calls, size);
                    if (size == 8) Check<long>(calls, size);
                    foreach (var value in new[] { 0L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL })
                    {
                        object[] args = [value];
                        Assert.That(calls.GetMethod("HostRead")!.Invoke(null, args), Is.EqualTo(unchecked((int)value)));
                        Assert.That(calls.GetMethod("DecoyRead")!.Invoke(null, args), Is.EqualTo(unchecked((int)value)));
                        object[] writeArgs = [value, -17]; calls.GetMethod("HostWrite")!.Invoke(null, writeArgs);
                        Assert.That(writeArgs[0], Is.EqualTo((value & unchecked((long)0xffffffff00000000)) | unchecked((uint)-17)));
                    }
                    Assert.That(loadedDecoy.GetType(unsafeType.FullName)!.GetField("Count")!.GetValue(null), Is.EqualTo(5));
                    var read = calls.GetMethod("CallRead")!.CreateDelegate<ReadChar>();
                    foreach (var value in new[] { '\0', 'A', '\u1234', '\uffff' })
                    {
                        var copied = value; var before = (int)calls.GetField("Count")!.GetValue(null)!;
                        Assert.That(read(ref copied), Is.EqualTo((byte)value)); Assert.That(copied, Is.EqualTo(value));
                        Assert.That(calls.GetField("Count")!.GetValue(null), Is.EqualTo(before + 1), "argument evaluated once");
                    }
                    foreach (var value in new[] { '\0', 'A', '\u1234', '\uffff' })
                    {
                        var before = (int)calls.GetField("Count")!.GetValue(null)!;
                        object[] args = [RuntimeHelpers.GetUninitializedObject(calls), value];
                        Assert.That(calls.GetMethod("CallWrite")!.Invoke(null, args), Is.EqualTo((before + 1) * 100 + before + 3));
                        Assert.That(args[1], Is.EqualTo((char)((value & 0xff00) | ((before + 1) & 0xff))), "write uses the same reference");
                        Assert.That(calls.GetField("Count")!.GetValue(null), Is.EqualTo(before + 3), "instance arguments evaluated once in order");
                    }
                }
                finally { loader.Unload(); }
            }

            MethodDefinition Method(string name, TypeSignature result, TypeSignature[] parameters)
            {
                var method = new MethodDefinition(name, A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(result, parameters));
                owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody(); return method;
            }
        }
        finally { Directory.Delete(root, true); }
    }

    private static byte[] Image(AssemblyDefinition assembly)
    {
        using var image = new MemoryStream(); assembly.WriteManifest(image); return image.ToArray();
    }

    private static unsafe void Check<T>(Type calls, int size) where T : unmanaged
    {
        var memory = Marshal.AllocHGlobal(128);
        try
        {
            ref var value = ref Unsafe.AsRef<T>((void*)(memory + 64));
            foreach (var name in new[] { "Add", "Subtract", "ByteOffset" })
            {
                var call = calls.GetMethod(name)!.CreateDelegate<Address<T>>();
                foreach (var offset in new nint[] { 0, 1, -1, 4, -4, unchecked((nint)(1L << 32)) + 3, unchecked((nint)(-(1L << 32))) - 3, nint.MinValue, nint.MaxValue })
                {
                    var delta = unchecked(offset * (name == "ByteOffset" ? 1 : size));
                    Assert.That(call(ref value, offset), Is.EqualTo(unchecked((memory + 64) + (name == "Subtract" ? -delta : delta))));
                }
            }
            var next = calls.GetMethod("NextAddress")!.CreateDelegate<NextAddress<T>>();
            Assert.That(next(ref value), Is.EqualTo(memory + 64 + size));
            Assert.That(calls.GetField("Count")!.GetValue(null), Is.EqualTo(1));
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    private delegate nint Address<T>(ref T value, nint offset);
    private delegate nint NextAddress<T>(ref T value);
    private delegate int ReadChar(ref char value);
}
