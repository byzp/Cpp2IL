using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Analysis;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using N = Iced.Intel;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Isil;

public class X86HoistedJumpTableTests
{
    private const string Body = "56488d35f8ffffff89c883f8030f872300000048988b8c86800000004803ceffe1b80a0000005ec3b8140000005ec3b81e0000005ec3b8ffffffff5ec3";
    private const string Loop = "56488d35f8ffffff31d24531c089c883f80377224898448b8c86000100004901f141ffe14883c20aeb104883c214eb0a4883c21eeb044883c2ff41ffc04183f805730583c001ebc74889d05ec3";
    private static readonly uint[] Rvas = [0x21, 0x28, 0x21, 0x2f];

    [TestCase(false)]
    [TestCase(true)]
    public void HoistedNonvolatileImageBasesKeepAllNativeCasesInIlAndUnchangedCSharp(bool loop)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64) Assert.Ignore("Requires x64 native execution.");
        var bytes = Convert.FromHexString(loop ? Loop : Body); var program = new byte[0x110]; bytes.CopyTo(program, 0);
        var rvas = loop ? new uint[] { 0x24, 0x2a, 0x24, 0x30 } : Rvas;
        var tableOffset = loop ? 0x100 : 0x80;
        rvas.SelectMany(BitConverter.GetBytes).ToArray().CopyTo(program, tableOffset);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Decode(bytes, (ulong)cpu.CodeAddress);
        bool Read(ulong address, int length, out byte[] table)
        { table = rvas.SelectMany(BitConverter.GetBytes).ToArray(); return address == (ulong)cpu.CodeAddress + (uint)tableOffset && length == table.Length; }
        Assert.That(X86JumpTableRecovery.Find(native, Read), Is.Empty, "the adjacent-image contract does not guess a hoisted value");
        var dispatch = X86JumpTableRecovery.Find(native, Read, windows64HoistedImage: true);
        Assert.That(dispatch, Has.Count.EqualTo(1)); Assert.That(dispatch[0].Targets[0], Is.EqualTo(dispatch[0].Targets[2]));
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var context = new NativeMethod(app, (ulong)cpu.CodeAddress, bytes);
        var isil = new X86InstructionSet().ConvertMethodInstructions(context, native, Read, windows64HoistedImage: true);
        Assert.That(isil.Any(instruction => instruction.OpCode == OpCode.IndirectJump), Is.False);
        context.ControlFlowGraph = new ISILControlFlowGraph(isil); StackAnalyzer.Analyze(context);
        context.ControlFlowGraph.RemoveUnreachableBlocks(); context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        context.ParameterOperands = [new Register(null, "rcx")]; SsaForm.Build(context); LocalVariables.CreateAll(context);
        IntegerSliceRecovery.Run(context.ControlFlowGraph);
        FlagConditionRecovery.Run(context); DeadCodeEliminator.Run(context); LocalVariables.ResolveTypesAndFields(context);
        DeadCodeEliminator.Run(context);
        SsaSimplifier.Run(context);
        for (var iteration = 0; iteration < 8 && ConstantFolder.Run(context); iteration++) SsaSimplifier.Run(context);
        DeadCodeEliminator.Run(context);
        SsaForm.Remove(context); CopyCoalescer.Run(context); Simplifier.Simplify(context);
        var assembly = new AssemblyDefinition("HoistedSwitch" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Switch.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64, [module.CorLibTypeFactory.Int64])); owner.Methods.Add(method);
        IlGenerator.GenerateIl(context, method); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        using var output = new MemoryStream(); assembly.WriteManifest(output); var image = output.ToArray();
        var execute = Marshal.GetDelegateForFunctionPointer<Dispatch>(cpu.Address);
        foreach (var rebuilt in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var run = R.Assembly.Load(rebuilt).GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var value in new[] { -1L, 0, 1, 2, 3, 4, int.MinValue, long.MinValue, long.MaxValue, 0x100000001L, 0x7fffffff00000003L })
            {
                Assert.That(run.Invoke(null, [value]), Is.EqualTo(execute(value)), $"selector {value:X}");
                if (loop)
                {
                    var selector = unchecked((uint)value); var total = 0;
                    for (var iteration = 0; iteration < 5; iteration++, selector = unchecked(selector + 1))
                        total += selector switch { 0 or 2 => 10, 1 => 20, 3 => 30, _ => -1 };
                    Assert.That(run.Invoke(null, [value]), Is.EqualTo((long)total), "original managed loop behavior");
                }
            }
        }
    }

    [TestCase("missing image")]
    [TestCase("bypass image")]
    [TestCase("full write")]
    [TestCase("partial write")]
    [TestCase("conditional write")]
    [TestCase("volatile base")]
    [TestCase("different constants")]
    [TestCase("signed guard")]
    [TestCase("guard bypass")]
    [TestCase("bad target")]
    [TestCase("mutable table")]
    [TestCase("unknown jump")]
    [TestCase("segment table")]
    public void IncompleteImageOrControlFlowEvidenceKeepsTheIndirectBranch(string mismatch)
    {
        var native = Decode(Convert.FromHexString(Body), 0x1000); var image = native[1];
        if (mismatch == "missing image") native[1] = At(N.Instruction.Create(N.Code.Nopd), image.IP);
        if (mismatch == "bypass image") native.Insert(0, At(N.Instruction.CreateBranch(N.Code.Je_rel32_64, native[2].IP), 0xff0));
        if (mismatch == "full write") native.Insert(2, At(N.Instruction.Create(N.Code.Mov_r64_rm64, N.Register.RSI, N.Register.RAX), 0xff0));
        if (mismatch == "partial write") native.Insert(2, At(N.Instruction.Create(N.Code.Mov_r8_rm8, N.Register.SIL, N.Register.AL), 0xff0));
        if (mismatch == "conditional write") native.Insert(2, At(N.Instruction.Create(N.Code.Cmovne_r64_rm64, N.Register.RSI, N.Register.RAX), 0xff0));
        if (mismatch == "volatile base")
        {
            var changed = native[1]; changed.Op0Register = N.Register.RDX; native[1] = changed;
            changed = native[6]; changed.MemoryBase = N.Register.RDX; native[6] = changed;
            changed = native[7]; changed.Op1Register = N.Register.RDX; native[7] = changed;
        }
        if (mismatch == "different constants") { var other = image; other.MemoryDisplacement64++; other.IP = 0xff0; native.Insert(2, other); }
        if (mismatch == "signed guard") native[4] = At(N.Instruction.CreateBranch(N.Code.Jg_rel32_64, native[4].NearBranchTarget), native[4].IP);
        if (mismatch == "guard bypass") native.Insert(0, At(N.Instruction.CreateBranch(N.Code.Jmp_rel32_64, native[6].IP), 0xff0));
        if (mismatch == "unknown jump") native.Add(At(N.Instruction.Create(N.Code.Jmp_rm64, N.Register.RDX), 0x1040));
        if (mismatch == "segment table") { var changed = native[6]; changed.SegmentPrefix = N.Register.GS; native[6] = changed; }
        bool Read(ulong address, int length, out byte[] table)
        {
            table = Rvas.SelectMany(BitConverter.GetBytes).ToArray();
            if (mismatch == "bad target") BitConverter.GetBytes(0x22u).CopyTo(table, 0);
            return mismatch != "mutable table" && address == 0x1080 && length == table.Length;
        }
        Assert.That(X86JumpTableRecovery.Find(native, Read, windows64HoistedImage: true), Is.Empty);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void WindowsCallsPreserveTheHoistedNonvolatileBase(bool indirect)
    {
        var native = Decode(Convert.FromHexString(Body), 0x1000);
        var call = indirect ? N.Instruction.Create(N.Code.Call_rm64, N.Register.RAX) : N.Instruction.CreateBranch(N.Code.Call_rel32_64, 0x2000);
        native.Insert(2, At(call, 0xff0));
        bool Read(ulong address, int length, out byte[] table) { table = Rvas.SelectMany(BitConverter.GetBytes).ToArray(); return address == 0x1080 && length == table.Length; }
        Assert.That(X86JumpTableRecovery.Find(native, Read, windows64HoistedImage: true), Has.Count.EqualTo(1));
    }

    [TestCase(false, false)]
    [TestCase(true, true)]
    public void EveryProvenSwitchCaseMustStopReadingBeforeAnIndependentWrite(bool overwritten, bool expected)
    {
        var code = Decode(Convert.FromHexString("ffe0"), 0x1000).Concat(Decode(Convert.FromHexString("c3"), 0x2000))
            .Concat(Decode(Convert.FromHexString((overwritten ? "4531c9" : "") + "498bc1c3"), 0x3000)).ToDictionary(instruction => instruction.IP);
        var inputs = new X86RegisterInputs(address => code.TryGetValue(address, out var instruction) ? instruction : null,
            indirectBranchTargets: address => address == 0x1000 ? new ulong[] { 0x2000, 0x3000 } : null);
        Assert.That(inputs.DoesNotRead(0x1000, N.Register.R9), Is.EqualTo(expected));
        Assert.That(inputs.DoesNotRead(0x1000, N.Register.RAX), Is.False, "the actual dispatch operand remains an input");
    }

    [Test]
    public void EmptyOrUnavailableSwitchTargetsCannotInventNonUse()
    {
        var native = Decode(Convert.FromHexString("ffe0"), 0x1000)[0];
        foreach (var targets in new[] { Array.Empty<ulong>(), new ulong[] { 0x2000 } })
        {
            var inputs = new X86RegisterInputs(address => address == 0x1000 ? native : null, indirectBranchTargets: _ => targets);
            Assert.That(inputs.DoesNotRead(0x1000, N.Register.R9), Is.False);
        }
    }

    [TestCase("", true)]
    [TestCase("handler", false)]
    [TestCase("chained", false)]
    [TestCase("missing range", false)]
    [TestCase("truncated function", false)]
    [TestCase("writable", false)]
    [TestCase("relocated table", false)]
    [TestCase("relocated code", false)]
    [TestCase("bad target", false)]
    public void NativeInputSwitchTargetsRequireCompleteImmutableFunctionEvidence(string mismatch, bool expected)
    {
        var (original, imageBase) = PeImageMemoryTests.Image(false);
        var input = new MemoryStream(); input.Write(original.GetRawBinaryContent()); input.SetLength(0x1000);
        using var writer = new BinaryWriter(input, System.Text.Encoding.ASCII, leaveOpen: true);
        var section = 0x98 + 240 + 40;
        input.Position = section + 8; writer.Write(0x600u); writer.Write(0x2000u); writer.Write(0x600u); writer.Write(0x400u);
        input.Position = section + 36; writer.Write(mismatch == "writable" ? 0xe0000020u : 0x60000020u);
        var bytes = Convert.FromHexString(Body);
        input.Position = 0x400; writer.Write(bytes);
        input.Position = 0x480;
        foreach (var rva in Rvas) writer.Write(mismatch == "bad target" ? 0x22u : rva);
        var directories = 0x98 + 112;
        input.Position = directories + 3 * 8;
        writer.Write(mismatch == "missing range" ? 0u : 0x2100u); writer.Write(mismatch == "missing range" ? 0u : 12u);
        input.Position = 0x500; writer.Write(0x2000u); writer.Write(0x2000u + (uint)bytes.Length - (mismatch == "truncated function" ? 1u : 0u)); writer.Write(0x2400u);
        input.Position = 0x800; writer.Write((byte)(mismatch == "handler" ? 9 : mismatch == "chained" ? 33 : 1)); writer.Write(new byte[3]);
        if (mismatch is "relocated table" or "relocated code")
        {
            input.Position = directories + 5 * 8; writer.Write(0x2500u); writer.Write(12u);
            input.Position = 0x900; writer.Write(0x2000u); writer.Write(12u);
            writer.Write((ushort)(mismatch == "relocated table" ? 0xa080 : 0xa008)); writer.Write((ushort)0);
        }
        input.Position = 0;
        var pe = new LibCpp2IL.PE.PE(input); var switches = X86NativeSwitchTargets.ForBinary(pe);
        var jump = imageBase + 0x201f;
        foreach (var attempt in Enumerable.Range(0, 2))
        {
            var targets = switches.Targets(jump);
            if (expected) Assert.That(targets, Is.EqualTo(Rvas.Select(rva => imageBase + 0x2000 + rva)), $"cached lookup {attempt}");
            else Assert.That(targets, Is.Null, $"cached rejection {attempt}");
        }
        Assert.That(switches.Targets(jump + 1), Is.Null, "an instruction's interior is not a branch boundary");
        Assert.That(switches.Targets(ulong.MaxValue), Is.Null);
    }

    private static N.Instruction At(N.Instruction instruction, ulong address) { instruction.IP = address; return instruction; }
    private sealed class NativeMethod : InjectedMethodAnalysisContext
    {
        private readonly ulong address;
        public override ulong UnderlyingPointer => address;
        public NativeMethod(ApplicationAnalysisContext app, ulong address, byte[] bytes)
            : base(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt64Type,
                R.MethodAttributes.Public | R.MethodAttributes.Static, [app.SystemTypes.SystemInt64Type])
        {
            this.address = address;
            RawBytes = new BinarySlice(bytes);
        }
    }
    private static List<N.Instruction> Decode(byte[] bytes, ulong address)
    {
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<N.Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode()); return result;
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Dispatch(long value);
}
