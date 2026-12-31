using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeArrayHelperTests
{
    private ApplicationAnalysisContext _app = null!;
    // Original Windows helper instructions, with a relocatable bounds-error call.
    private static readonly byte[] Store16 = Hex("48 83 ec 28 3b 51 18 73 0b 66 44 89 44 51 20 48 83 c4 28 c3 e8 00 00 00 00 cc");
    private static readonly byte[] LoadReference = Hex("48 83 ec 28 3b 51 18 73 0a 48 8b 44 d1 20 48 83 c4 28 c3 e8 00 00 00 00 cc");
    internal static readonly byte[] StoreReference = Hex(
        "48 83 ec 28 49 8b c0 3b 51 18 73 5a 83 3d 00 00 00 00 00 " +
        "4c 8d 42 04 4e 8d 04 c1 49 89 00 74 41 49 c1 e8 0c " +
        "48 8d 0d 00 00 00 00 41 81 e0 ff ff 1f 00 41 8b c0 " +
        "48 c1 e8 06 41 83 e0 3f 48 8d 14 c1 0f 0d 0a " +
        "0f 1f 40 00 0f 1f 84 00 00 00 00 00 48 8b 02 48 8b c8 " +
        "4c 0f ab c1 f0 48 0f b1 0a 75 ef 48 83 c4 28 c3 e8 00 00 00 00 cc");

    [OneTimeSetUp]
    public void Setup()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(_app);
    }

    [Test]
    public void MatchesCompleteBodiesAndRejectsChangedBehavior()
    {
        var load = NativeArrayHelperRecovery.MatchBody(LoadReference, 0x1000);
        Assert.That(load, Is.EqualTo(new NativeArrayHelperRecovery.Helper(false, 64, false, 0x1018)));
        Assert.That(NativeArrayHelperRecovery.MatchBody(Store16, 0)?.Width, Is.EqualTo(16));
        Assert.That(NativeArrayHelperRecovery.MatchBody(StoreReference, 0)?.References, Is.True);

        // Every non-relocation byte contributes to the recognized behavior.
        foreach (var bytes in new[] { Store16, LoadReference, StoreReference })
        {
            var relocations = bytes == StoreReference
                ? new[] { 14, 15, 16, 17, 39, 40, 41, 42, bytes.Length - 5, bytes.Length - 4, bytes.Length - 3, bytes.Length - 2 }
                : new[] { bytes.Length - 5, bytes.Length - 4, bytes.Length - 3, bytes.Length - 2 };
            for (var i = 0; i < bytes.Length; i++)
            {
                if (relocations.Contains(i)) continue;
                var changed = (byte[])bytes.Clone();
                changed[i] ^= 1;
                Assert.That(NativeArrayHelperRecovery.MatchBody(changed, 0), Is.Null, $"changed byte {i}");
            }
        }
    }

    [Test]
    public void RecoveredStoreMatchesNativeInstructionAndCSharpRoundTrip()
    {
        var (context, call) = Context(_app.AssembliesByName["mscorlib"].GetTypeByFullName("System.UInt16")!, true, false);
        Assert.That(NativeArrayHelperRecovery.RecoverCall(context, call, NativeArrayHelperRecovery.MatchBody(Store16, 0)!), Is.True);
        var methods = Compile(context);
        foreach (var method in methods)
        {
            ushort[] array = [1, 2, 3, 4];
            foreach (var index in Enumerable.Range(0, array.Length))
                foreach (var value in new[] { 0, 1, -1, 32768, 65535, 65536, int.MinValue, int.MaxValue })
                {
                    method.Invoke(null, [array, index, value]);
                    Assert.That(array[index], Is.EqualTo(unchecked((ushort)value)));
                }
            AssertFault<IndexOutOfRangeException>(method, array, -1, 99);
            AssertFault<IndexOutOfRangeException>(method, array, 4, 99);
            AssertFault<NullReferenceException>(method, null, 0, 99);
            Assert.That(array[3], Is.EqualTo(ushort.MaxValue), "a failed store must not mutate elements");
        }

        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            return;
        using var native = new NativeStore(Store16);
        foreach (var index in Enumerable.Range(0, 4))
            foreach (var value in new[] { 0, -1, 32768, 65535, 65536, int.MinValue, int.MaxValue })
            {
                ushort[] managed = [1, 2, 3, 4];
                methods[1].Invoke(null, [managed, index, value]);
                Assert.That(native.Run(index, value), Is.EqualTo(managed), "original x86 versus recompiled C#");
            }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ReferenceLoadKeepsExceptionsEvenWhenResultIsUnused(bool unused)
    {
        var (context, call) = Context(_app.SystemTypes.SystemObjectType, false, unused);
        Assert.That(NativeArrayHelperRecovery.RecoverCall(context, call, NativeArrayHelperRecovery.MatchBody(LoadReference, 0)!), Is.True);
        DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context);
        Simplifier.Simplify(context);
        var methods = Compile(context);
        object[] array = [new object(), "text", null!];
        foreach (var method in methods)
        {
            for (var i = 0; i < array.Length; i++)
                Assert.That(method.Invoke(null, [array, i, 0]), Is.SameAs(unused ? null : array[i]));
            AssertFault<IndexOutOfRangeException>(method, array, -1, 0);
            AssertFault<IndexOutOfRangeException>(method, array, 3, 0);
            AssertFault<NullReferenceException>(method, null, 0, 0);
        }
    }

    [Test]
    public void BranchSelectedWideLocalsKeepTheirProvenArrayIndexes()
    {
        var (context, call) = Context(_app.SystemTypes.SystemUInt16Type, true, false);
        var merged = new LocalVariable("merged", new Register(null, "merged"), _app.SystemTypes.SystemInt64Type);
        var other = new Instruction(3, OpCode.Move, merged, Imm(3));
        call.Index = 4; call.SetOperand(3, merged);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.ConditionalJump, other, context.ParameterLocals[1]),
            new Instruction(1, OpCode.Move, merged, Imm(0)), new Instruction(2, OpCode.Jump, call),
            other, call, new Instruction(5, OpCode.Return, Imm(0))]);
        context.Locals.Add(merged);
        Assert.That(NativeArrayHelperRecovery.RecoverCall(context, call, NativeArrayHelperRecovery.MatchBody(Store16, 0)!), Is.True);
        foreach (var method in Compile(context))
        foreach (var branch in new[] { 0, 1 })
        {
            ushort[] array = [11, 23, 37, 41];
            method.Invoke(null, [array, branch, 65539]);
            Assert.That(array, Is.EqualTo(branch == 0 ? new ushort[] { 3, 23, 37, 41 } : new ushort[] { 11, 23, 37, 3 }));
        }
    }

    [TestCase("wide")]
    [TestCase("uninitialized")]
    [TestCase("escaped")]
    public void ABranchSelectedIndexMustBeNarrowOnEveryIncomingPath(string change)
    {
        var (context, call) = Context(_app.SystemTypes.SystemUInt16Type, true, false);
        var merged = new LocalVariable("merged", new Register(null, "merged"), _app.SystemTypes.SystemInt64Type);
        var other = change == "uninitialized" ? new Instruction(3, OpCode.Nop)
            : new Instruction(3, OpCode.Move, merged, new Immediate(change == "wide" ? 1L << 32 : 3));
        call.Index = 4; call.SetOperand(3, merged);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.ConditionalJump, other, context.ParameterLocals[1]),
            new Instruction(1, OpCode.Move, merged, Imm(0)), new Instruction(2, OpCode.Jump, call),
            other, call, new Instruction(5, OpCode.Return, change == "escaped" ? new AddressOf(merged) : Imm(0))]);
        var operands = call.Operands.ToArray();
        Assert.That(NativeArrayHelperRecovery.RecoverCall(context, call, NativeArrayHelperRecovery.MatchBody(Store16, 0)!), Is.False);
        Assert.That(call.Operands, Is.EqualTo(operands));
    }

    [Test]
    public void ReferenceStoreRejectsUnprovenCovariantReceiver()
    {
        var (context, call) = Context(_app.SystemTypes.SystemObjectType, true, false);
        var helper = NativeArrayHelperRecovery.MatchBody(StoreReference, 0)!;
        Assert.That(NativeArrayHelperRecovery.RecoverCall(context, call, helper), Is.False,
            "a native unchecked store must not acquire an ArrayTypeMismatchException");
        call.SetOperand(4, Imm(0));
        Assert.That(NativeArrayHelperRecovery.RecoverCall(context, call, helper), Is.True, "null is safe for every reference-array element type");
    }

    [Test]
    public void ExactReferenceArrayStorePreservesObjectIdentity()
    {
        var (context, call) = Context(_app.SystemTypes.SystemObjectType, true, false);
        var arrayType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType);
        var array = new LocalVariable("allocated", new Register(null, "allocated"), arrayType);
        call.SetOperand(2, array);
        call.SetOperand(3, Imm(0));
        call.Index = 1;
        context.ReturnType = _app.SystemTypes.SystemObjectType;
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.NewArr, array, arrayType, Imm(2)), call,
            new Instruction(2, OpCode.Return, new ArrayAccess(array, Imm(0))),
        ]);
        Assert.That(NativeArrayHelperRecovery.RecoverCall(context, call, NativeArrayHelperRecovery.MatchBody(StoreReference, 0)!), Is.True);
        foreach (var method in Compile(context))
            foreach (var value in new object?[] { new object(), "text", 42, null })
                Assert.That(method.Invoke(null, [new object[0], 0, value]), Is.SameAs(value));
    }

    [Test]
    public void UnusedDivisionStillThrowsAtItsOriginalPosition()
    {
        var (context, _) = Context(_app.SystemTypes.SystemInt32Type, false, true);
        var index = context.ParameterLocals[1];
        var unused = new LocalVariable("unused", new Register(null, "unused"), _app.SystemTypes.SystemInt32Type);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.Divide, unused, Imm(1), index),
            new Instruction(1, OpCode.Return, Imm(42)),
        ]);
        context.ReturnType = _app.SystemTypes.SystemInt32Type;
        DeadCodeEliminator.Run(context);
        foreach (var method in Compile(context))
        {
            AssertFault<DivideByZeroException>(method, new int[0], 0, 0);
            Assert.That(method.Invoke(null, [new int[0], 1, 0]), Is.EqualTo(42));
        }
    }

    [Test]
    public void ArrayInitializersKeepTheValueAtEachOriginalStore()
    {
        var (context, _) = Context(_app.SystemTypes.SystemInt32Type, false, false);
        var arrayType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemInt32Type);
        var array = new LocalVariable("allocated", new Register(null, "allocated"), arrayType);
        var value = new LocalVariable("changing", new Register(null, "changing"), _app.SystemTypes.SystemInt32Type);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.NewArr, array, arrayType, Imm(2)),
            new Instruction(1, OpCode.Move, value, Imm(1)),
            new Instruction(2, OpCode.Move, new ArrayAccess(array, Imm(0)), value),
            new Instruction(3, OpCode.Move, value, Imm(2)),
            new Instruction(4, OpCode.Move, new ArrayAccess(array, Imm(1)), value),
            new Instruction(5, OpCode.Return, new ArrayAccess(array, Imm(0))),
        ]);
        ArrayRecovery.Run(context);
        foreach (var method in Compile(context))
            Assert.That(method.Invoke(null, [new int[0], 0, 0]), Is.EqualTo(1));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ExplicitExceptionChecksSurviveWithoutAnEquivalentAccess(bool nullCheck)
    {
        var (context, _) = Context(_app.SystemTypes.SystemInt32Type, false, false);
        var condition = new LocalVariable("condition", new Register(null, "condition"), _app.SystemTypes.SystemBooleanType);
        var exception = _app.AssembliesByName["mscorlib"].GetTypeByFullName(nullCheck ? "System.NullReferenceException" : "System.IndexOutOfRangeException")!;
        var failure = new Instruction(3, OpCode.Throw, exception);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.CheckEqual, condition, context.ParameterLocals[nullCheck ? 0 : 1], Imm(0)),
            new Instruction(1, OpCode.ConditionalJump, failure, condition),
            new Instruction(2, OpCode.Return, Imm(7)), failure,
        ]);
        InjectedCheckRemover.Run(context);
        foreach (var method in Compile(context))
        {
            if (nullCheck) AssertFault<NullReferenceException>(method, null, 1, 0);
            else AssertFault<IndexOutOfRangeException>(method, new int[0], 0, 0);
            Assert.That(method.Invoke(null, [new int[0], 1, 0]), Is.EqualTo(7));
        }
    }

    [Test]
    public void ConstantIdentityCannotDiscardAFaultingArrayRead()
    {
        var (context, _) = Context(_app.SystemTypes.SystemInt32Type, false, false);
        var result = new LocalVariable("result", new Register(null, "result"), _app.SystemTypes.SystemInt32Type);
        context.ControlFlowGraph = new ISILControlFlowGraph([
            new Instruction(0, OpCode.And, result, new ArrayAccess(context.ParameterLocals[0], context.ParameterLocals[1]), Imm(0)),
            new Instruction(1, OpCode.Return, result),
        ]);
        ConstantFolder.Run(context);
        foreach (var method in Compile(context))
        {
            AssertFault<NullReferenceException>(method, null, 0, 0);
            AssertFault<IndexOutOfRangeException>(method, new int[0], 0, 0);
            Assert.That(method.Invoke(null, [new[] { 17 }, 0, 0]), Is.EqualTo(0));
        }
    }

    [Test]
    public void FloatingPointAdditionKeepsSignedZeroBehavior()
    {
        var input = new LocalVariable("input", new Register(null, "input"), _app.SystemTypes.SystemSingleType) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "result"), _app.SystemTypes.SystemSingleType);
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Run", _app.SystemTypes.SystemSingleType,
            MethodAttributes.Public | MethodAttributes.Static, [_app.SystemTypes.SystemSingleType])
        {
            ParameterLocals = [input], Locals = [input, result],
            ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Add, result, input, Imm(0)),
                new Instruction(1, OpCode.Return, result),
            ]),
        };
        ConstantFolder.Run(context);
        foreach (var method in Compile(context))
        {
            var value = (float)method.Invoke(null, [BitConverter.Int32BitsToSingle(int.MinValue)])!;
            Assert.That(BitConverter.SingleToInt32Bits(value), Is.Zero, "-0.0 + 0.0 must produce +0.0");
        }
    }

    private (InjectedMethodAnalysisContext Context, Instruction Call) Context(TypeAnalysisContext element, bool store, bool unused)
    {
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var array = new LocalVariable("array", new Register(null, "rcx"), arrayType) { ParameterIndex = 0 };
        var index = new LocalVariable("index", new Register(null, "rdx"), _app.SystemTypes.SystemInt32Type) { ParameterIndex = 1 };
        var valueType = element.IsValueType ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemObjectType;
        var value = new LocalVariable("value", new Register(null, "r8"), valueType) { ParameterIndex = 2 };
        var result = new LocalVariable("result", new Register(null, "rax"));
        var call = store ? new Instruction(0, OpCode.Call, Imm(0x1000), result, array, index, value)
            : new Instruction(0, OpCode.Call, Imm(0x1000), result, array, index);
        var context = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Run",
            store ? _app.SystemTypes.SystemInt32Type : element, MethodAttributes.Public | MethodAttributes.Static,
            [arrayType, _app.SystemTypes.SystemInt32Type, valueType])
        {
            ParameterLocals = [array, index, value], Locals = [array, index, value, result],
            ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, store ? Imm(0) : unused ? Imm(0) : result)]),
        };
        return (context, call);
    }

    internal static MethodInfo[] Compile(MethodAnalysisContext context, bool allowUnsafe = true)
    {
        var assembly = new AssemblyDefinition("ArrayTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Test.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "ArrayTest", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(context.ReturnType.ToTypeSignature(), context.Parameters.Select(p => p.ParameterType.ToTypeSignature())));
        type.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        using var il = new MemoryStream();
        assembly.WriteManifest(il);
        var bytes = il.ToArray();
        var direct = System.Reflection.Assembly.Load(bytes).GetType("Tests.ArrayTest")!.GetMethod("Run")!;
        var root = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("Test.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(root);
        using var pe = new PEFile("Test.dll", new MemoryStream(bytes));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        var compilation = CSharpCompilation.Create("ArraySource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(p => MetadataReference.CreateFromFile(Path.Combine(root, p))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: allowUnsafe));
        using var output = new MemoryStream();
        var emit = compilation.Emit(output);
        Assert.That(emit.Success, Is.True, string.Join(Environment.NewLine, emit.Diagnostics));
        return [direct, System.Reflection.Assembly.Load(output.ToArray()).GetType("Tests.ArrayTest")!.GetMethod("Run")!];
    }

    private static void AssertFault<T>(MethodInfo method, object? array, int index, object value) where T : Exception
    {
        var failure = Assert.Throws<TargetInvocationException>(() => method.Invoke(null, [array, index, value]));
        Assert.That(failure!.InnerException, Is.TypeOf<T>());
    }

    private static byte[] Hex(string text) => text.Split(' ').Select(s => Convert.ToByte(s, 16)).ToArray();

    private sealed class NativeStore : IDisposable
    {
        private readonly IntPtr _code;
        private readonly IntPtr _array = Marshal.AllocHGlobal(40);
        private readonly Store _store;
        [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void Store(IntPtr array, int index, int value);
        public NativeStore(byte[] helper)
        {
            // Linux SysV arguments -> the original helper's Windows register arguments.
            var code = Hex("49 89 d0 48 89 f2 48 89 f9").Concat(helper).ToArray();
            _code = mmap(IntPtr.Zero, 4096, 3, 0x22, -1, IntPtr.Zero);
            if (_code == (IntPtr)(-1)) throw new InvalidOperationException("native test allocation failed");
            Marshal.Copy(code, 0, _code, code.Length);
            if (mprotect(_code, 4096, 5) != 0) throw new InvalidOperationException("native test execution setup failed");
            _store = Marshal.GetDelegateForFunctionPointer<Store>(_code);
            Marshal.WriteInt64(_array, 24, 4);
        }
        public ushort[] Run(int index, int value)
        {
            for (var i = 0; i < 4; i++) Marshal.WriteInt16(_array, 32 + 2 * i, (short)(i + 1));
            _store(_array, index, value);
            return Enumerable.Range(0, 4).Select(i => unchecked((ushort)Marshal.ReadInt16(_array, 32 + 2 * i))).ToArray();
        }
        public void Dispose() { Marshal.FreeHGlobal(_array); munmap(_code, 4096); }
        [DllImport("libc")] private static extern IntPtr mmap(IntPtr address, nuint length, int protection, int flags, int descriptor, IntPtr offset);
        [DllImport("libc")] private static extern int mprotect(IntPtr address, nuint length, int protection);
        [DllImport("libc")] private static extern int munmap(IntPtr address, nuint length);
    }
}
