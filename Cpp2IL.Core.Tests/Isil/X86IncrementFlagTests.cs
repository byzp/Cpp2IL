using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86IncrementFlagTests
{
    [TestCase(8, true)] [TestCase(8, false)]
    [TestCase(16, true)] [TestCase(16, false)]
    [TestCase(32, true)] [TestCase(32, false)]
    [TestCase(64, true)] [TestCase(64, false)]
    [TestCase(8, true, true)] [TestCase(8, false, true)]
    public void IncDecRetainCarryAndMatchNativeFlagsAndPartialRegisterWrites(int width, bool increment, bool highByte = false)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native flag comparison requires x64 Windows or Linux");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var instruction = new List<byte>();
        if (width == 16) instruction.Add(0x66);
        if (width == 64) instruction.Add(0x48);
        instruction.Add(width == 8 ? (byte)0xfe : (byte)0xff);
        instruction.Add((byte)(0xc0 | (increment ? 0 : 8) | (highByte ? 4 : 0)));
        var program = Hex("48 83 fa 01 48 89 c8").Concat(instruction).ToArray();
        var assembly = new AssemblyDefinition("IncrementFlags" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("IncrementFlags.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Flags", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var names = new[] { "rax", "CF", "OF", "SF", "ZF", "PF" };
        foreach (var name in names)
        {
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, name,
                name == "rax" ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemBooleanType,
                System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static,
                [app.SystemTypes.SystemInt64Type, app.SystemTypes.SystemInt64Type]);
            var decoder = Iced.Intel.Decoder.Create(64, new Iced.Intel.ByteArrayCodeReader(program));
            var native = new List<Iced.Intel.Instruction>();
            while (decoder.IP < (ulong)program.Length) native.Add(decoder.Decode());
            var isil = native.SelectMany(nativeInstruction => new X86InstructionSet().GetIsilFromInstruction(nativeInstruction)).ToList();
            isil.Add(new Instruction(isil.Count, OpCode.Return, Reg(name)));
            for (var index = 0; index < isil.Count; index++) isil[index].Index = index;
            context.ControlFlowGraph = new ISILControlFlowGraph(isil);
            context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
            context.ParameterOperands = [Reg("rcx"), Reg("rdx"), Reg("r8")];
            SsaForm.Build(context); LocalVariables.CreateAll(context); LocalVariables.ResolveTypesAndFields(context); DeadCodeEliminator.Run(context);
            SsaSimplifier.Run(context); SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(name == "rax" ? module.CorLibTypeFactory.Int64 : module.CorLibTypeFactory.Boolean,
                    [module.CorLibTypeFactory.Int64, module.CorLibTypeFactory.Int64]));
            type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [binary])[0];
        var types = new[] { binary, rebuilt }.Select(image => System.Reflection.Assembly.Load(image).GetType("Tests.Flags")!).ToArray();
        var suffix = Hex("49 89 00 41 0f 92 40 08 41 0f 90 40 09 41 0f 98 40 0a 41 0f 94 40 0b 41 0f 9a 40 0c c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program.Concat(suffix).ToArray());
        var run = Marshal.GetDelegateForFunctionPointer<NativeOperation>(cpu.Address);
        var result = stackalloc byte[16];
        var values = new long[] { 0, 1, -1, 127, 128, 255, 256, 32767, 32768, 65535, 65536,
            int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue, 0xABCD7F00, 0xABCD8000, 0xABCDFF00 };
        foreach (var value in values)
        foreach (var carry in new long[] { 0, 1 })
        {
            run(value, carry, result);
            Assert.That(result[8] != 0, Is.EqualTo(carry == 0), "INC/DEC must preserve CF from CMP");
            foreach (var current in types)
            {
                var actual = (Func<long, long, long>)current.GetMethod("rax")!.CreateDelegate(typeof(Func<long, long, long>));
                Assert.That(actual(value, carry), Is.EqualTo(*(long*)result), $"{width} bits value={value:X}");
                for (var flag = 1; flag < names.Length; flag++)
                {
                    var read = (Func<long, long, bool>)current.GetMethod(names[flag])!.CreateDelegate(typeof(Func<long, long, bool>));
                    Assert.That(read(value, carry), Is.EqualTo(result[7 + flag] != 0), $"{width} bits {names[flag]} value={value:X}");
                }
            }
        }
    }

    [TestCase(8, true)] [TestCase(8, false)]
    [TestCase(16, true)] [TestCase(16, false)]
    [TestCase(32, true)] [TestCase(32, false)]
    [TestCase(64, true)] [TestCase(64, false)]
    public void MemoryIncDecMatchNativeFlagsAndWriteExactlyTheOperandWidth(int width, bool increment)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native flag comparison requires x64 Windows or Linux");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var instruction = (width == 16 ? "66 " : width == 64 ? "48 " : "")
            + (width == 8 ? "fe " : "ff ") + (increment ? "01" : "09");
        var program = "48 83 fa 01 " + instruction + " ";
        var fixtures = new[]
        {
            ("Result", program + "48 8b 01 c3"),
            ("CF", program + "72 06 b8 00 00 00 00 c3 b8 01 00 00 00 c3"),
            ("OF", program + "70 06 b8 00 00 00 00 c3 b8 01 00 00 00 c3"),
            ("SF", program + "78 06 b8 00 00 00 00 c3 b8 01 00 00 00 c3"),
            ("ZF", program + "74 06 b8 00 00 00 00 c3 b8 01 00 00 00 c3"),
            ("PF", program + "7a 06 b8 00 00 00 00 c3 b8 01 00 00 00 c3"),
        };
        var types = X86PointerMemoryTests.Compile(app, fixtures, app.SystemTypes.SystemInt64Type);
        foreach (var (name, bytes) in fixtures)
        {
            using var cpu = new X86PointerMemoryTests.NativeProgram(Hex(bytes));
            var native = Marshal.GetDelegateForFunctionPointer<MemoryOperation>(cpu.Address);
            foreach (var type in types)
            {
                var run = (MemoryOperation)type.GetMethod(name)!.CreateDelegate(typeof(MemoryOperation));
                foreach (var value in new long[] { 0, 1, -1, 127, 128, 255, 256, 32767, 32768, 65535,
                    int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue })
                foreach (var carry in new long[] { 0, 1 })
                {
                    var original = Enumerable.Range(0, 16).Select(index => (byte)(index * 37 + 11)).ToArray();
                    BitConverter.GetBytes(value).CopyTo(original, 0);
                    var recovered = (byte[])original.Clone();
                    fixed (byte* input = original, output = recovered)
                        Assert.That(run(output, carry, 0), Is.EqualTo(native(input, carry, 0)), $"{width} bits {name} value={value:X}");
                    Assert.That(recovered, Is.EqualTo(original), "The store must preserve all neighboring bytes");
                }
            }
        }
    }

    private static Register Reg(string name) => new(null, name);
    private static byte[] Hex(string bytes) => Convert.FromHexString(bytes.Replace(" ", ""));
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void NativeOperation(long value, long carry, byte* result);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long MemoryOperation(byte* pointer, long carry, long unused);
}
