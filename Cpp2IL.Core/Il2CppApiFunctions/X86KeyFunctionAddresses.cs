using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.Il2CppApiFunctions;

public class X86KeyFunctionAddresses : BaseKeyFunctionAddresses
{
    // Corlib methods which assign a reference to a field and so are followed by a write barrier. Several,
    // because any one of them can be stripped, and because agreement between them rules out a false match.
    private static readonly (string Namespace, string Type, string Method)[] WriteBarrierAnchors =
    [
        ("System.Threading.Tasks", "Task`1", "GetAwaiter"),
        ("System.Threading.Tasks", "Task", "GetAwaiter"),
        ("System.Threading", "ExecutionContext", "get_LogicalCallContext"),
        ("System.Threading", "CancellationTokenSource", "get_Token"),
        ("System", "BadImageFormatException", "get_Message"),
    ];

    private InstructionList? _cachedDisassembledBytes;

    private InstructionList DisassembleTextSection()
    {
        if (_cachedDisassembledBytes == null)
        {
            var binary = _appContext.Binary;
            var toDisasm = binary.GetEntirePrimaryExecutableSection();
            _cachedDisassembledBytes = X86Utils.Disassemble(toDisasm, binary.GetVirtualAddressOfPrimaryExecutableSection(), binary.is32Bit);
        }

        return _cachedDisassembledBytes;
    }

    public override void Find(ApplicationAnalysisContext applicationAnalysisContext)
    {
        base.Find(applicationAnalysisContext);

        _cachedDisassembledBytes = null; //Clean up once we're done finding everything
    }

    protected override IEnumerable<ulong> FindAllThunkFunctions(ulong addr, uint maxBytesBack = 0, params ulong[] addressesToIgnore)
    {
        //Disassemble .text
        var allInstructions = DisassembleTextSection();

        //Find all jumps to the target address
        var matchingJmps = allInstructions.Where(i => i.Mnemonic is Mnemonic.Jmp or Mnemonic.Call && i.NearBranchTarget == addr).ToList();

        foreach (var matchingJmp in matchingJmps)
        {
            if (addressesToIgnore.Contains(matchingJmp.IP)) continue;

            //Find this instruction in the raw file
            var binary = _appContext.Binary;
            var offsetInPe = (ulong)binary.MapVirtualAddressToRaw(matchingJmp.IP);
            if (offsetInPe == 0 || offsetInPe == (ulong)(binary.RawLength - 1))
                continue;

            //get next and previous bytes
            var previousByte = binary.GetByteAtRawAddress(offsetInPe - 1);
            var nextByte = binary.GetByteAtRawAddress(offsetInPe + (ulong)matchingJmp.Length);

            //Double-cc = thunk
            if (previousByte == 0xCC && nextByte == 0xCC)
            {
                yield return matchingJmp.IP;
                continue;
            }

            if (nextByte == 0xCC && maxBytesBack > 0)
            {
                for (ulong backtrack = 1; backtrack < maxBytesBack && offsetInPe - backtrack > 0; backtrack++)
                {
                    if (addressesToIgnore.Contains(matchingJmp.IP - (backtrack - 1)))
                        //Move to next jmp
                        break;

                    if (binary.GetByteAtRawAddress(offsetInPe - backtrack) == 0xCC)
                    {
                        yield return matchingJmp.IP - (backtrack - 1);
                        break;
                    }
                }
            }
        }
    }

    protected override ulong GetObjectIsInstFromSystemType()
    {
        // System.Type's virtual implementation calls Object.GetType before
        // dispatching IsAssignableFrom. That call is not an IsInst helper.
        var type = _appContext.AssembliesByName.TryGetValue("mscorlib", out var corlib)
            ? corlib.GetTypeByFullName("System.RuntimeType") : null;
        if (type == null || _appContext.Binary.is32Bit)
            return 0;
        var targets = new HashSet<ulong>();
        foreach (var method in type.Methods.Where(m => m.Name == "IsInstanceOfType" && !m.IsStatic
                     && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.Object"
                     && m.ReturnType.FullName == "System.Boolean" && m.UnderlyingPointer != 0))
        {
            try
            {
                var target = MatchRuntimeTypeIsInstanceOfType(X86Utils.Iterate(method));
                if (target != 0 && ReturnsOriginalObjectOrNull(X86Utils.GetMethodBodyAtVirtAddressNew(target, false, _appContext)))
                    targets.Add(target);
            }
            catch
            {
                // An unreadable or different wrapper supplies no identity proof.
            }
        }
        return targets.Count == 1 ? targets.Single() : 0;
    }

    internal static ulong MatchRuntimeTypeIsInstanceOfType(IEnumerable<Instruction> instructions)
    {
        var body = TrimPadding(instructions);
        Mnemonic[] shape = [Mnemonic.Push, Mnemonic.Sub, Mnemonic.Mov, Mnemonic.Mov, Mnemonic.Mov, Mnemonic.Call,
            Mnemonic.Mov, Mnemonic.Mov, Mnemonic.Call, Mnemonic.Test, Mnemonic.Setne, Mnemonic.Add, Mnemonic.Pop, Mnemonic.Ret];
        if (body.Length != shape.Length || body.Where((i, n) => i.Mnemonic != shape[n]).Any()) return 0;
        var savedObject = body[3].Op0Register;
        if (!IsNonvolatile(savedObject) || body[0].Op0Register != savedObject || body[12].Op0Register != savedObject
            || body[1].Op0Register != Register.RSP || !body[1].Op1Kind.IsImmediate() || body[1].GetImmediate(1) < 32
            || body[11].Op0Register != Register.RSP || !body[11].Op1Kind.IsImmediate() || body[11].GetImmediate(1) != body[1].GetImmediate(1)
            || body[2].Op0Register != Register.RCX || body[2].Op1Kind != OpKind.Memory || body[2].MemoryBase != Register.RCX
            || body[2].MemoryIndex != Register.None || body[2].MemoryDisplacement64 != 16 || body[2].MemorySize.GetSize() != 8
            || body[3].Op1Register != Register.RDX || body[4].Op0Register != Register.DL
            || !body[4].Op1Kind.IsImmediate() || body[4].GetImmediate(1) != 1
            || body[5].Op0Kind != OpKind.NearBranch64 || body[8].Op0Kind != OpKind.NearBranch64
            || body[5].NearBranchTarget == body[8].NearBranchTarget || body[8].NearBranchTarget == 0
            || body[6].Op0Register != Register.RDX || body[6].Op1Register != Register.RAX
            || body[7].Op0Register != Register.RCX || body[7].Op1Register != savedObject
            || body[9].Op0Register != Register.RAX || body[9].Op1Register != Register.RAX
            || body[10].Op0Register != Register.AL || body[13].OpCount != 0)
            return 0;
        return body[8].NearBranchTarget;
    }

    private static Instruction[] TrimPadding(IEnumerable<Instruction> instructions) => instructions
        .Where(i => i.Mnemonic != Mnemonic.Nop).Reverse().SkipWhile(i => i.Code == Code.Int3).Reverse().ToArray();

    private static bool IsNonvolatile(Register register) => register is Register.RBX or Register.RBP or Register.RSI or Register.RDI
        or Register.R12 or Register.R13 or Register.R14 or Register.R15;

    internal static bool ReturnsOriginalObjectOrNull(IEnumerable<Instruction> instructions)
    {
        var body = TrimPadding(instructions);
        if (body.Length == 0 || body.Any(i => i.IsInvalid || i.Mnemonic is not (Mnemonic.Mov or Mnemonic.Push or Mnemonic.Sub
                or Mnemonic.Test or Mnemonic.Je or Mnemonic.Jne or Mnemonic.Cmp or Mnemonic.Movzx or Mnemonic.Cmove
                or Mnemonic.Cmovne or Mnemonic.Xor or Mnemonic.Call or Mnemonic.Add or Mnemonic.Pop or Mnemonic.Ret)
            || i.Mnemonic == Mnemonic.Call && i.Op0Kind != OpKind.NearBranch64
            || i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Memory
                && (i.MemoryBase != Register.RSP || i.MemoryIndex != Register.None))) return false;
        if (body.Count(i => i.Mnemonic == Mnemonic.Call) is < 1 or > 2) return false;
        var addresses = new HashSet<ulong>(body.Select(i => i.IP));
        if (body.Any(i => i.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                          && !addresses.Contains(i.NearBranchTarget))) return false;
        var save = Array.FindIndex(body, i => i.Mnemonic == Mnemonic.Mov && IsNonvolatile(i.Op0Register) && i.Op1Register == Register.RCX);
        if (save is < 0 or > 10 || body.Take(save).Any(i => i.FlowControl == FlowControl.Call)) return false;
        var savedObject = body[save].Op0Register;
        var classCall = Array.FindIndex(body, i => i.Mnemonic == Mnemonic.Call);
        if (classCall < 2 || body[classCall - 2].Mnemonic != Mnemonic.Mov || body[classCall - 2].Op0Register != Register.RCX
            || body[classCall - 1].Mnemonic != Mnemonic.Mov || body[classCall - 1].Op0Register != Register.RDX) return false;
        var targetClass = body[classCall - 2].Op1Register;
        var sourceClass = body[classCall - 1].Op1Register;
        var targetSave = Array.FindLastIndex(body, classCall - 3, i => i.Mnemonic == Mnemonic.Mov
            && i.Op0Register == targetClass && i.Op1Register == Register.RDX);
        var headerRead = Array.FindLastIndex(body, classCall - 3, i => i.Mnemonic == Mnemonic.Mov
            && i.Op0Register == sourceClass && i.Op1Kind == OpKind.Memory
            && (i.MemoryBase == Register.RCX || i.MemoryBase == savedObject)
            && i.MemoryIndex == Register.None && i.MemoryDisplacement64 == 0 && i.MemorySize.GetSize() == 8);
        if (targetSave < 0 || headerRead < 0 || body.Take(targetSave).Any(i => WritesRegister(i, Register.RDX))
            || body.Skip(targetSave + 1).Take(classCall - 3 - targetSave).Any(i => WritesRegister(i, targetClass))
            || body.Skip(headerRead + 1).Take(classCall - 2 - headerRead).Any(i => WritesRegister(i, sourceClass))
            || body[headerRead].MemoryBase == Register.RCX && body.Take(headerRead).Any(i => WritesRegister(i, Register.RCX))) return false;
        var returns = 0;
        for (var index = 0; index < body.Length; index++)
        {
            var instruction = body[index];
            if (index != save && instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == savedObject
                && instruction.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Push)
                && !(instruction.Mnemonic == Mnemonic.Pop && index + 1 < body.Length && body[index + 1].Mnemonic == Mnemonic.Ret))
                return false;
            if (instruction.Mnemonic != Mnemonic.Ret) continue;
            returns++;
            var producer = index - 1;
            while (producer >= 0 && IsReturnEpilogue(body[producer])) producer--;
            if (producer < 0 || body.Any(i => i.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && i.NearBranchTarget > body[producer].IP && i.NearBranchTarget <= instruction.IP)) return false;
            var value = body[producer];
            if (value.Mnemonic == Mnemonic.Mov && value.Op0Register == Register.RAX && value.Op1Register == savedObject) continue;
            if (IsZeroReturn(value)) continue;
            if (value.Mnemonic is Mnemonic.Cmove or Mnemonic.Cmovne && value.Op0Register == Register.RAX && value.Op1Register == savedObject
                && producer >= 2 && body[producer - 1].Mnemonic == Mnemonic.Cmp && IsZeroReturn(body[producer - 2])) continue;
            return false;
        }
        return returns > 0;
    }

    private static bool WritesRegister(Instruction instruction, Register register) =>
        instruction.Op0Kind == OpKind.Register && instruction.Op0Register.GetFullRegister() == register
        && instruction.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Push);

    private static bool IsReturnEpilogue(Instruction instruction) =>
        instruction.Mnemonic == Mnemonic.Pop && IsNonvolatile(instruction.Op0Register)
        || instruction.Mnemonic == Mnemonic.Add && instruction.Op0Register == Register.RSP && instruction.Op1Kind.IsImmediate()
        || instruction.Mnemonic == Mnemonic.Mov && instruction.Op0Register != Register.RAX && IsNonvolatile(instruction.Op0Register)
            && instruction.Op1Kind == OpKind.Memory && instruction.MemoryBase == Register.RSP && instruction.MemoryIndex == Register.None;

    private static bool IsZeroReturn(Instruction instruction) => instruction.Mnemonic == Mnemonic.Xor
        && instruction.Op0Register is Register.EAX or Register.RAX && instruction.Op1Register == instruction.Op0Register;

    protected override ulong GetWriteBarrier()
    {
        Logger.Verbose("\tLooking for Il2CppCodeGenWriteBarrier via corlib reference-field stores...");

        var votes = new Dictionary<ulong, int>();

        foreach (var (@namespace, typeName, methodName) in WriteBarrierAnchors)
        {
            var method = ReflectionCache.GetType(typeName, @namespace)?.Methods?.FirstOrDefault(m => m.Name == methodName);

            if (method == null || method.MethodPointer == 0)
                continue;

            var body = X86Utils.GetMethodBodyAtVirtAddressNew(method.MethodPointer, false, _appContext);

            foreach (var target in FindWriteBarrierCalls(body).Distinct())
                votes[target] = (votes.TryGetValue(target, out var count) ? count : 0) + 1;
        }

        var best = 0ul;
        var bestVotes = 0;

        foreach (var vote in votes)
        {
            if (vote.Value <= bestVotes)
                continue;

            best = vote.Key;
            bestVotes = vote.Value;
        }

        if (best == 0)
        {
            Logger.VerboseNewline("Not found. Write barriers disabled?");
            return 0;
        }

        Logger.VerboseNewline($"Found at 0x{best:X} (found in {bestVotes} of {WriteBarrierAnchors.Length} checked methods)");

        return best;
    }

    /// <summary>
    /// Returns the target of every call in <paramref name="body"/> which is preceded by both a 64-bit store
    /// into some slot and an <c>lea rcx</c> of that same slot - that is, Il2CppCodeGenWriteBarrier(&amp;slot, value)
    /// immediately following the store it guards. The two setup instructions appear in either order.
    /// </summary>
    private static IEnumerable<ulong> FindWriteBarrierCalls(InstructionList body)
    {
        const int window = 6;

        for (var i = 0; i < body.Count; i++)
        {
            var call = body[i];

            if (call.Mnemonic != Mnemonic.Call || call.Op0Kind != OpKind.NearBranch64)
                continue;

            if (IsPrecededByGuardedStore(body, i, window))
                yield return call.NearBranchTarget;
        }
    }

    private static bool IsPrecededByGuardedStore(InstructionList body, int callIndex, int window)
    {
        var start = callIndex - window < 0 ? 0 : callIndex - window;

        for (var i = start; i < callIndex; i++)
        {
            var lea = body[i];

            if (lea.Mnemonic != Mnemonic.Lea || lea.Op0Register != Register.RCX || lea.MemoryBase == Register.None)
                continue;

            for (var j = start; j < callIndex; j++)
            {
                var store = body[j];

                if (store.Mnemonic != Mnemonic.Mov || store.Op0Kind != OpKind.Memory || store.Op1Kind != OpKind.Register)
                    continue;

                if (store.MemorySize is not (MemorySize.UInt64 or MemorySize.Int64))
                    continue;

                if (store.MemoryBase == lea.MemoryBase && store.MemoryIndex == lea.MemoryIndex
                    && store.MemoryDisplacement64 == lea.MemoryDisplacement64)
                    return true;
            }
        }

        return false;
    }

    protected override ulong FindFunctionThisIsAThunkOf(ulong thunkPtr, bool prioritiseCall = false)
    {
        var instructions = X86Utils.GetMethodBodyAtVirtAddressNew(thunkPtr, true, _appContext);

        var target = prioritiseCall ? Mnemonic.Call : Mnemonic.Jmp;
        var matchingCall = instructions.FirstOrDefault(i => i.Mnemonic == target);

        if (matchingCall.Mnemonic == Mnemonic.INVALID)
        {
            target = target == Mnemonic.Call ? Mnemonic.Jmp : Mnemonic.Call;
            matchingCall = instructions.FirstOrDefault(i => i.Mnemonic == target);
        }

        return matchingCall.Mnemonic != Mnemonic.INVALID ? matchingCall.NearBranchTarget : 0;
    }
    
    protected override ulong FindFirstCallTargetInMethod(ulong methodVa)
    {
        var disasm = X86Utils.GetMethodBodyAtVirtAddressNew(methodVa, false, _appContext);
        return disasm.FirstOrDefault(i => i.Mnemonic == Mnemonic.Call).NearBranchTarget;
    }

    protected override int GetCallerCount(ulong toWhere)
    {
        //Disassemble .text
        var allInstructions = DisassembleTextSection();

        //Find all jumps to the target address
        return allInstructions.Count(i => i.Mnemonic == Mnemonic.Jmp || i.Mnemonic == Mnemonic.Call && i.NearBranchTarget == toWhere);
    }
}
