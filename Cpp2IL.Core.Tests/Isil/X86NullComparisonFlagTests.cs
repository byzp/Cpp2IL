using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86NullComparisonFlagTests
{
    [TestCase("48 83 f9 00")]
    [TestCase("83 f9 00")]
    [TestCase("66 83 f9 00")]
    [TestCase("80 f9 00")]
    public void SubtractingZeroClearsCarryAndOverflowForEveryReferenceBitPattern(string compare)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var result = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!;
        var fixtures = new[] { ("Carry", "92"), ("NoCarry", "93"), ("Overflow", "90"), ("NoOverflow", "91") }
            .Select(flag => (flag.Item1, compare + " 0f " + flag.Item2 + " c0 c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, result, app.SystemTypes.SystemObjectType,
            app.SystemTypes.SystemObjectType, foldConstants: true);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<NativeReference>(cpu.Address);
            foreach (var type in types)
            foreach (var pointer in new long[] { 0, 1, 128, 255, 256, 65536, uint.MaxValue, long.MinValue, long.MaxValue, -1 })
                Assert.That(type.GetMethod(name)!.Invoke(null, [pointer == 0 ? null : new object(), null, (byte)0]),
                    Is.EqualTo(unchecked((byte)native((nint)pointer, 0, 0))), $"{name} {compare} pointer={pointer:X}");
        }
    }

    [Test]
    public void UnsignedReferenceComparisonAgainstNullKeepsTheNullPredicate()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var result = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!;
        var fixtures = new[] { ("Above", "97"), ("BelowOrEqual", "96") }
            .Select(flag => (flag.Item1, "48 83 f9 00 0f " + flag.Item2 + " c0 c3")).ToArray();
        var types = X86PointerMemoryTests.Compile(app, fixtures, result, app.SystemTypes.SystemObjectType,
            app.SystemTypes.SystemObjectType, foldConstants: true);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<NativeReference>(cpu.Address);
            foreach (var type in types)
            foreach (var pointer in new long[] { 0, 1, 128, 256, long.MinValue, long.MaxValue, -1 })
                Assert.That(type.GetMethod(name)!.Invoke(null, [pointer == 0 ? null : new object(), null, (byte)0]),
                    Is.EqualTo(unchecked((byte)native((nint)pointer, 0, 0))), $"{name} pointer={pointer:X}");
        }
    }

    [Test]
    public void AComparisonLoadStillFaultsWhenItsCarryResultIsConstant()
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var result = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!;
        const string bytes = "48 83 39 00 0f 92 c0 c3";
        var types = X86PointerMemoryTests.Compile(app, [("ReadCarry", bytes)], result, foldConstants: true);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
        var native = Marshal.GetDelegateForFunctionPointer<NativeMemory>(cpu.Address);
        foreach (var type in types)
        {
            var recovered = (ManagedMemory)type.GetMethod("ReadCarry")!.CreateDelegate(typeof(ManagedMemory));
            Assert.Throws<NullReferenceException>(() => recovered(null, 0, 0));
            foreach (var value in new long[] { 0, 1, long.MinValue, long.MaxValue, -1 })
            {
                var data = value;
                Assert.That(recovered((byte*)&data, 0, 0), Is.EqualTo(unchecked((byte)native((byte*)&data, 0, 0))));
                Assert.That(data, Is.EqualTo(value));
            }
        }
    }

    [TestCase("48 39 d1 0f 92 c0 c3")]
    [TestCase("48 83 f9 00 0f 98 c0 c3")]
    [TestCase("48 83 f9 00 0f 9a c0 c3")]
    public void AddressDependentReferenceFlagsRemainUnresolved(string bytes)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var result = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!;
        Assert.That(() => X86PointerMemoryTests.Compile(app, [("Unknown", bytes)], result,
            app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType, foldConstants: true),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("integer address flags"));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FoldedBooleanNegationRetainsItsCanonicalByteResult(bool input)
    {
        RequireNative();
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var result = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Byte")!;
        var flag = new LocalVariable("flag", new Register(null, "flag"), app.SystemTypes.SystemBooleanType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", result,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [])
        {
            Locals = [flag],
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Not, flag, new Immediate(input ? 1 : 0)),
                new Instruction(1, OpCode.Return, flag)]),
        };
        ConstantFolder.Run(context); SsaSimplifier.Run(context);
        var assembly = new AssemblyDefinition("BooleanConstants" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Flags.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Flags", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Byte)); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var output = new System.IO.MemoryStream(); assembly.WriteManifest(output);
        using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(input ? "b8 01 00 00 00 83 f8 00 0f 94 c0 c3" : "b8 00 00 00 00 83 f8 00 0f 94 c0 c3"));
        var native = Marshal.GetDelegateForFunctionPointer<NativeConstant>(cpu.Address);
        Assert.That(System.Reflection.Assembly.Load(output.ToArray()).GetType("Tests.Flags")!.GetMethod("Run")!.Invoke(null, null),
            Is.EqualTo(unchecked((byte)native())));
    }

    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    private static void RequireNative()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsWindows() || OperatingSystem.IsLinux()))
            Assert.Ignore("Native null comparisons require x64 Windows or Linux");
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate uint NativeReference(nint value, nint unused, long third);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate uint NativeMemory(byte* value, long unused, long third);
    private delegate byte ManagedMemory(byte* value, long unused, byte third);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate uint NativeConstant();
}
