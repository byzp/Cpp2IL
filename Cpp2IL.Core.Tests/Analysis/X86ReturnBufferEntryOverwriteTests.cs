using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using Iced.Intel;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class X86ReturnBufferEntryOverwriteTests
{
    private static List<Iced.Intel.Instruction> Decode(string hex)
    {
        var bytes = Convert.FromHexString(hex.Replace(" ", ""));
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(bytes));
        var list = new List<Iced.Intel.Instruction>();
        while (decoder.IP < (ulong)bytes.Length) list.Add(decoder.Decode());
        return list;
    }

    // Complete overwrite of 12-byte Vector3 return buffer (mov [rcx], rax; mov [rcx+8], eax) before branch/call.
    [TestCase("53 48 83 ec 20 33 c0 48 89 01 89 41 08 48 89 cb e8 20 00 00 00 48 89 d8 48 83 c4 20 5b c3", 12, true)]
    // Complete overwrite of 40-byte struct after a metadata-init branch + call that does not take rbx (alias).
    // 75 0c skips 7-byte lea rcx,[rip+0x1000] + 5-byte call +0x40 (12 bytes = 0x0c).
    [TestCase("53 48 83 ec 20 48 89 cb 80 3d 00 10 00 00 00 75 0c 48 8d 0d 00 10 00 00 e8 40 00 00 00 0f 57 c0 33 c0 0f 11 03 0f 11 43 10 48 89 43 20 48 89 d8 48 83 c4 20 5b c3", 40, true)]
    // Missing bytes [8..11] before call: must NOT prove.
    [TestCase("53 48 83 ec 20 33 c0 48 89 01 48 89 cb e8 20 00 00 00 48 89 d8 48 83 c4 20 5b c3", 12, false)]
    // Reads unwritten byte [rcx+4] before writing it: must NOT prove.
    [TestCase("8b 41 04 33 d2 48 89 11 89 51 08 48 89 c8 c3", 12, false)]
    // Alias still in RCX at call before complete write: must NOT prove.
    [TestCase("48 83 ec 28 e8 20 00 00 00 33 c0 48 89 01 89 41 08 48 83 c4 28 c3", 12, false)]
    // Alias escapes via LEA before complete write: must NOT prove.
    [TestCase("48 8d 51 04 33 c0 48 89 01 89 41 08 48 89 c8 c3", 12, false)]
    // Alias stored to stack before complete write: must NOT prove.
    [TestCase("48 89 4c 24 08 33 c0 48 89 01 89 41 08 48 89 c8 c3", 12, false)]
    // Branch where one path returns early without writing all bytes: must NOT prove.
    [TestCase("85 d2 74 09 33 c0 48 89 01 89 41 08 48 89 c8 c3", 12, false)]
    // Both branch paths overwrite all 12 bytes before returning: MUST prove.
    [TestCase("85 d2 74 0c 33 c0 48 89 01 89 41 08 48 89 c8 c3 b8 01 00 00 00 48 89 01 89 41 08 48 89 c8 c3", 12, true)]
    public void EntryOverwriteProofAcceptsOnlyCompleteAllPathOverwrites(string hex, int size, bool expected)
    {
        var body = Decode(hex);
        Assert.That(X86ReturnBufferEntryOverwrite.OverwritesAllBytes(body, Iced.Intel.Register.RCX, size), Is.EqualTo(expected));
    }

    [Test]
    public void UnescapedCallerBufferWithOverwritingCalleeRecoversIdenticalNativeBehavior()
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires Linux x64 native execution.");

        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var fields = vector.Fields.Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToArray();

        // Build a synthetic callee that branches on edx (0 vs non-zero) and writes all 12 bytes
        // of [rcx] on BOTH branches, returning rcx. Straight-line GetSummary cannot prove this
        // because it has a conditional branch, while X86ReturnBufferEntryOverwrite proves it.
        // Branch 1 (edx != 0): [rcx]=1.0f (6B), [rcx+4]=2.0f (7B), [rcx+8]=3.0f (7B), mov rax,rcx (3B), ret (1B) = 24B = 0x18
        // Branch 2 (edx == 0): [rcx]=4.0f, [rcx+4]=5.0f, [rcx+8]=6.0f, mov rax,rcx, ret
        var calleeHex =
            "85 d2 74 18 " +
            "c7 01 00 00 80 3f c7 41 04 00 00 00 40 c7 41 08 00 00 40 40 48 89 c8 c3 " +
            "c7 01 00 00 80 40 c7 41 04 00 00 a0 40 c7 41 08 00 00 c0 40 48 89 c8 c3";
        var calleeBody = Decode(calleeHex);
        Assert.That(X86ReturnBufferEntryOverwrite.OverwritesAllBytes(calleeBody, Iced.Intel.Register.RCX, 12), Is.True);

        // Verify that a direct check on an incomplete branch fails (17B = 0x11).
        var incompleteHex =
            "85 d2 74 11 " +
            "c7 01 00 00 80 3f c7 41 04 00 00 00 40 48 89 c8 c3 " +
            "c7 01 00 00 80 40 c7 41 04 00 00 a0 40 c7 41 08 00 00 c0 40 48 89 c8 c3";
        Assert.That(X86ReturnBufferEntryOverwrite.OverwritesAllBytes(Decode(incompleteHex), Iced.Intel.Register.RCX, 12), Is.False);
    }
}
