using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86NativeNonReturningCallTests
{
    [TestCase("ba01000000", true)]
    [TestCase("ba00000000", false)]
    [TestCase("ba02000000", false)]
    [TestCase("ba03000000", false)]
    [TestCase("48ba0100000001000000", true)]
    [TestCase("ba010000004531c0", true)]
    [TestCase("ba01000000b200", false)]
    [TestCase("ba0100000066ba0200", false)]
    [TestCase("ba01000000480f44d0", false)]
    [TestCase("ba01000000e8fb0f0000", false)]
    [TestCase("31d2", false)]
    public void RaiseExceptionRequiresItsActualNonContinuableDwordFlags(string prefix, bool expected)
    {
        var native = Decode(prefix + "ff1500000000c3", 0x1000);
        var proof = Inputs(native, _ => ("KERNEL32.dll", "RaiseException"));
        Assert.That(proof.DoesNotReturn(0x1000), Is.EqualTo(expected));
        Assert.That(proof.DoesNotReturn(0x1000), Is.EqualTo(expected));
        Assert.That(native.Last().Mnemonic, Is.EqualTo(N.Mnemonic.Ret), "the proof does not edit the native body");
    }

    [TestCase("KERNEL32.dll", "RaiseException", true)]
    [TestCase("kernel32.DLL", "RaiseException", true)]
    [TestCase("application.dll", "RaiseException", false)]
    [TestCase("KERNEL32.dll", "raiseexception", false)]
    [TestCase("KERNEL32.dll", "RaiseExceptionEx", false)]
    public void OnlyTheExactDocumentedImportCanSupplyTheTerminalContract(string module, string name, bool expected)
    {
        var proof = Inputs(Decode("ba01000000ff1500000000c3", 0x1000), _ => (module, name));
        Assert.That(proof.DoesNotReturn(0x1000), Is.EqualTo(expected));
    }

    [TestCase("ba01000000", true)]
    [TestCase("ba00000000", false)]
    public void BothConditionalPathsMustSupplyNonContinuableFlags(string secondPath, bool expected)
    {
        var proof = Inputs(Decode("85c97407ba01000000eb05" + secondPath + "ff1500000000c3", 0x1000),
            _ => ("KERNEL32.dll", "RaiseException"));
        Assert.That(proof.DoesNotReturn(0x1000), Is.EqualTo(expected));
    }

    [Test]
    public void AReturningBranchCannotBorrowAnotherBranchesTerminalImport()
    {
        var proof = Inputs(Decode("85c9740dba01000000ff1500000000c3c3", 0x1000), _ => ("KERNEL32.dll", "RaiseException"));
        Assert.That(proof.DoesNotReturn(0x1000), Is.False);
    }

    [TestCase(false, false)]
    [TestCase(true, true)]
    public void AReturningIndirectCallInvalidatesFlagsUntilTheyAreDefinedAgain(bool reset, bool expected)
    {
        var native = Decode("ba01000000ff1500000000" + (reset ? "ba01000000" : "") + "ff1500000000c3", 0x1000);
        var lastCall = native.Last(instruction => instruction.FlowControl == N.FlowControl.IndirectCall).IP;
        var proof = Inputs(native, instruction => instruction.IP == lastCall ? ("KERNEL32.dll", "RaiseException") : null);
        Assert.That(proof.DoesNotReturn(0x1000), Is.EqualTo(expected));
    }

    [TestCase("488bc8", true)]
    [TestCase("8bc8", false)]
    [TestCase("488bc831c9", false)]
    [TestCase("4831c0488bc8", false)]
    [TestCase("488bc8ff1500000000", false)]
    public void ProcessTerminationRequiresTheUnchangedFullCurrentProcessHandle(string between, bool expected)
    {
        foreach (var opcode in new[] { "ff15", "ff25" })
        {
            var native = Decode("ff1500000000" + between + "ba170400c0" + opcode + "00000000c3", 0x1000);
            var lastCall = native.Last(instruction => instruction.FlowControl is N.FlowControl.IndirectCall or N.FlowControl.IndirectBranch).IP;
            var proof = Inputs(native, instruction => instruction.IP == 0x1000 ? ("KERNEL32.dll", "GetCurrentProcess")
                : instruction.IP == lastCall ? ("KERNEL32.dll", "TerminateProcess") : null);
            Assert.That(proof.DoesNotReturn(0x1000), Is.EqualTo(expected));
        }
    }

    [TestCase("application.dll", "GetCurrentProcess")]
    [TestCase("KERNEL32.dll", "GetCurrentProcessId")]
    public void OtherProcessImportsCannotEstablishASelfTerminationHandle(string module, string name)
    {
        var proof = Inputs(Decode("ff1500000000488bc8ff2500000000", 0x1000),
            instruction => instruction.IP == 0x1000 ? (module, name) : ("KERNEL32.dll", "TerminateProcess"));
        Assert.That(proof.DoesNotReturn(0x1000), Is.False);
    }

    [TestCase("cd29c3", true)]
    [TestCase("ccc3", false)]
    [TestCase("cd03c3", false)]
    [TestCase("cd2dc3", false)]
    [TestCase("0f0bc3", false)]
    public void OnlyTheWindowsFastFailInterruptIsATerminalContract(string hex, bool expected)
    {
        Assert.That(Inputs(Decode(hex, 0x1000)).DoesNotReturn(0x1000), Is.EqualTo(expected));
    }

    [TestCase("cd29", true)]
    [TestCase("c3", false)]
    public void WrapperProofsRequireEveryBranchOfTheActualCallee(string secondPath, bool expected)
    {
        var caller = Decode("c705000000002a000000e8f10f0000cc", 0x1000);
        var callee = Decode("85c97402cd29" + secondPath, 0x2000);
        var proof = Inputs(caller.Concat(callee));
        Assert.That(proof.DoesNotReturn(0x1000), Is.EqualTo(expected));
        Assert.That(caller[0].Op0Kind, Is.EqualTo(N.OpKind.Memory), "the original observable store remains");
        Assert.That(caller[1].Mnemonic, Is.EqualTo(N.Mnemonic.Call), "the original effectful callee remains");
    }

    [Test]
    public void ReturningReportersDoNotPreventALaterTerminalCalleeProof()
    {
        var caller = Decode("e8fb0f0000e8f61f0000cc", 0x1000);
        var proof = Inputs(caller.Concat(Decode("c3", 0x2000)).Concat(Decode("cd29", 0x3000)));
        Assert.That(proof.DoesNotReturn(0x1000), Is.True);
        Assert.That(proof.DoesNotReturn(0x2000), Is.False);
    }

    [TestCase("ebfe", false)]
    [TestCase("e8fbffffffc3", false)]
    [TestCase("ff2500000000", false)]
    [TestCase("e8fb0f0000cc", false)]
    public void CyclesUnknownTailsAndMissingCalleesDoNotInventTerminalEvidence(string hex, bool expected)
    {
        Assert.That(Inputs(Decode(hex, 0x1000)).DoesNotReturn(0x1000), Is.EqualTo(expected));
    }

    [Test]
    public void InstructionBudgetsRejectIncompleteProofs()
    {
        var native = Decode("ba01000000ff1500000000c3", 0x1000);
        Assert.That(Inputs(native, _ => ("KERNEL32.dll", "RaiseException"), 1).DoesNotReturn(0x1000), Is.False);
        Assert.That(Inputs(native, _ => ("KERNEL32.dll", "RaiseException"), 2).DoesNotReturn(0x1000), Is.True);
    }

    [Test]
    public void RepeatedUnprovenQueriesDoNotWalkTheSameImmutableBodyAgain()
    {
        var inspections = 0;
        var proof = Inputs(Decode("ff1500000000c3", 0x1000), _ => { inspections++; return null; });
        for (var attempt = 0; attempt < 30; attempt++) Assert.That(proof.DoesNotReturn(0x1000), Is.False);
        Assert.That(inspections, Is.EqualTo(1), "the same missing terminal contract must not be rediscovered for every caller");
    }

    [Test]
    public void ANewTerminalCalleeInvalidatesAnEarlierUnprovenCaller()
    {
        var proof = Inputs(Decode("e8fb0f0000c3", 0x1000).Concat(Decode("cd29", 0x2000)), budget: 2);
        Assert.That(proof.DoesNotReturn(0x1000), Is.False);
        Assert.That(proof.DoesNotReturn(0x1000), Is.False);
        Assert.That(proof.DoesNotReturn(0x2000), Is.True);
        Assert.That(proof.DoesNotReturn(0x1000), Is.True, "new callee evidence must be considered with a fresh caller budget");
    }

    [Test]
    public void AQueryThatSpendsItsBudgetProvingACalleeCanRetryWithThatEvidence()
    {
        var proof = Inputs(Decode("e8fb0f0000e9f61f0000", 0x1000)
            .Concat(Decode("cd29", 0x2000)).Concat(Decode("c3", 0x3000)), budget: 4);
        Assert.That(proof.DoesNotReturn(0x1000), Is.False);
        Assert.That(proof.DoesNotReturn(0x1000), Is.True, "a nested proof discovered on the last instruction must invalidate this failed attempt");
    }

    [Test]
    public void ALocalExceptionHandlerCannotBeExcludedByAnOrdinaryControlFlowProof()
    {
        var native = Decode("ba01000000ff1500000000c3", 0x1000).ToDictionary(instruction => instruction.IP);
        var proof = new X86NativeNonReturningCalls(address => native.TryGetValue(address, out var instruction) ? instruction : null,
            _ => ("KERNEL32.dll", "RaiseException"), new HashSet<ulong>(), handlerFree: _ => false);
        Assert.That(proof.DoesNotReturn(0x1000), Is.False, "an exceptional edge may return through a local handler");
        native = Decode("e9fb0f0000", 0x1000).Concat(Decode("cd29", 0x2000)).ToDictionary(instruction => instruction.IP);
        proof = new X86NativeNonReturningCalls(address => native.TryGetValue(address, out var instruction) ? instruction : null,
            _ => null, new HashSet<ulong>(), handlerFree: address => address < 0x2000);
        Assert.That(proof.DoesNotReturn(0x1000), Is.False, "tail targets cannot borrow a handler-free entry contract");
    }

    private static X86NativeNonReturningCalls Inputs(IEnumerable<N.Instruction> native,
        Func<N.Instruction, (string Module, string Name)?>? imported = null, int budget = 1024)
    {
        var map = native.ToDictionary(instruction => instruction.IP);
        return new X86NativeNonReturningCalls(address => map.TryGetValue(address, out var instruction) ? instruction : null,
            imported ?? (_ => null), new HashSet<ulong>(), budget, cacheFailedQueries: true);
    }

    private static List<N.Instruction> Decode(string hex, ulong address)
    {
        var bytes = Convert.FromHexString(hex);
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var native = new List<N.Instruction>();
        while (decoder.IP < address + (ulong)bytes.Length) native.Add(decoder.Decode());
        return native;
    }
}
