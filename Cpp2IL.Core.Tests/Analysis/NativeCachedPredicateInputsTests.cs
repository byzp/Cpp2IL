using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using Native = Iced.Intel;
using R = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeCachedPredicateInputsTests
{
    private const ulong Address = 0x1000, Cache = 0x3000, Name = 0x3100, Resolver = 0x2000;
    private const string Template = "4883ec28488b05000000004885c07518488d0d00000000e8000000004885c0744648890500000000"
        + "ffd083f80b7507b0014883c428c3488b05000000004885c07518488d0d00000000e800000000"
        + "4885c0742b48890500000000ffd083f8080f94c04883c428c3488d0d00000000e800000000"
        + "488bc833d2e800000000cc488d0d00000000e800000000488bc833d2e800000000cc";
    private static readonly (int At, int Next, ulong Target)[] Relocations =
    [
        (7, 11, Cache), (19, 23, Name), (24, 28, Resolver), (36, 40, Cache),
        (57, 61, Cache), (69, 73, Name), (74, 78, Resolver), (86, 90, Cache),
        (106, 110, Name), (111, 115, 0x2200), (121, 125, 0x2300),
        (129, 133, Name), (134, 138, 0x2200), (144, 148, 0x2300),
    ];

    [Test]
    public void EveryInstructionAndBothExceptionPathsAreRequired()
    {
        var body = Body();
        Assert.That(NativeCachedPredicateInputs.MatchBody(body, Address, Resolver, name => name == Name), Is.True);
        var variable = Relocations.SelectMany(value => Enumerable.Range(value.At, 4)).Append(44).Append(94).ToHashSet();
        for (var index = 0; index < body.Length; index++)
        {
            if (variable.Contains(index)) continue;
            var changed = (byte[])body.Clone(); changed[index] ^= 1;
            Assert.That(NativeCachedPredicateInputs.MatchBody(changed, Address, Resolver, name => name == Name), Is.False,
                "changed instruction byte " + index);
        }
        Assert.That(NativeCachedPredicateInputs.MatchBody(body[..^1], Address, Resolver, _ => true), Is.False);
        Assert.That(NativeCachedPredicateInputs.MatchBody(body.Concat(new byte[] { 0x90 }).ToArray(), Address, Resolver, _ => true), Is.False);
    }

    [Test]
    public void CacheNamesResolverAndExceptionDependenciesMustAgree()
    {
        foreach (var relocation in Relocations)
        {
            var body = Body(); body[relocation.At] ^= 1;
            Assert.That(NativeCachedPredicateInputs.MatchBody(body, Address, Resolver, name => name == Name), Is.False,
                "changed relative operand " + relocation.At);
        }
        Assert.That(NativeCachedPredicateInputs.MatchBody(Body(), Address, Resolver, _ => false), Is.False);
        Assert.That(NativeCachedPredicateInputs.MatchBody(Body(), Address, 0, _ => true), Is.False);
    }

    [Test]
    public void OriginalNativeQueriesKeepShortCircuitingAndWarmCacheEffects()
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        const int entry = 14, resolve = 192, getter = 256, trap = 320;
        var data = 4096 - (OperatingSystem.IsWindows() ? 0 : 9);
        var body = Body();
        foreach (var relocation in Relocations)
        {
            var destination = relocation.Target switch
            {
                Cache => data, Name => data + 32, Resolver => resolve, _ => trap,
            };
            BitConverter.GetBytes(destination - entry - relocation.Next).CopyTo(body, relocation.At);
        }
        var code = new byte[322];
        Convert.FromHexString("4883ec28e8050000004883c428c3").CopyTo(code, 0);
        body.CopyTo(code, entry);
        var resolver = Convert.FromHexString("ff0500000000488d050000000048b9ffffffffffffffffc3");
        BitConverter.GetBytes(data + 8 - resolve - 6).CopyTo(resolver, 2);
        BitConverter.GetBytes(getter - resolve - 13).CopyTo(resolver, 9);
        resolver.CopyTo(code, resolve);
        var query = Convert.FromHexString("ff05000000008b0500000000c3");
        BitConverter.GetBytes(data + 12 - getter - 6).CopyTo(query, 2);
        BitConverter.GetBytes(data + 16 - getter - 12).CopyTo(query, 8);
        query.CopyTo(code, getter); code[trap] = 0x0F; code[trap + 1] = 0x0B;
        using var cpu = new X86PointerMemoryTests.NativeProgram(code, writableDataSize: 4096);
        var native = Marshal.GetDelegateForFunctionPointer<Predicate>(cpu.Address);
        var storage = cpu.CodeAddress + data;
        foreach (var value in new[] { int.MinValue, -1, 0, 8, 11, 12, int.MaxValue })
        foreach (var incoming in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue })
        {
            Marshal.WriteIntPtr(storage, IntPtr.Zero);
            Marshal.WriteInt32(storage + 8, 0); Marshal.WriteInt32(storage + 12, 0);
            Marshal.WriteInt32(storage + 16, value);
            Assert.That((byte)native(incoming, 0, 0), Is.EqualTo(value is 8 or 11 ? 1 : 0));
            Assert.That(Marshal.ReadInt32(storage + 8), Is.EqualTo(1));
            Assert.That(Marshal.ReadInt32(storage + 12), Is.EqualTo(value == 11 ? 1 : 2));
            Assert.That(Marshal.ReadIntPtr(storage), Is.EqualTo(cpu.CodeAddress + getter));
            Assert.That((byte)native(~incoming, 0, 0), Is.EqualTo(value is 8 or 11 ? 1 : 0));
            Assert.That(Marshal.ReadInt32(storage + 8), Is.EqualTo(1), "warm calls retain the published pointer");
            Assert.That(Marshal.ReadInt32(storage + 12), Is.EqualTo(value == 11 ? 2 : 4));
        }
    }

    [TestCase("byte", true)]
    [TestCase("copy byte", true)]
    [TestCase("flag", true)]
    [TestCase("wide", false)]
    [TestCase("copy wide", false)]
    [TestCase("initializer", false)]
    [TestCase("metadata read", false)]
    [TestCase("parameter", false)]
    [TestCase("different return", false)]
    [TestCase("duplicate owner", false)]
    [TestCase("virtual", false)]
    [TestCase("return buffer", false)]
    [TestCase("nonreturning", false)]
    public void SharedStaticAliasesRequireExactOwnerSignatureAndObservedReturnBits(string use, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.AssembliesByName["Assembly-CSharp"];
        var owner = assembly.InjectType("Tests", "PredicateOwner", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        var foreign = assembly.InjectType("Tests", "OtherPredicateOwner", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        var own = new NativeMethod(owner, "Predicate", app.SystemTypes.SystemBooleanType, []);
        var other = new NativeMethod(foreign, "Alias", use == "different return" ? app.SystemTypes.SystemInt32Type : own.ReturnType,
            use == "parameter" ? [app.SystemTypes.SystemInt32Type] : []);
        app.MethodsByAddress[Address] = [other, own]; owner.Methods.Add(own); foreign.Methods.Add(other);
        if (use == "duplicate owner") app.MethodsByAddress[Address].Add(new NativeMethod(owner, "Alias2", own.ReturnType, []));
        if (use == "initializer") owner.Methods.Add(new InjectedMethodAnalysisContext(owner, ".cctor", app.SystemTypes.SystemVoidType, R.MethodAttributes.Static, []));
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var observed = new LocalVariable("byte", new Register(null, "byte"), app.SystemTypes.SystemInt64Type);
        var copy = new LocalVariable("copy", new Register(null, "copy"), app.SystemTypes.SystemInt64Type);
        var call = new Instruction(0, OpCode.Call, new Immediate((long)Address), result, new Immediate(0));
        call.IsVirtualCall = use == "virtual";
        call.HasNativeReturnBuffer = use == "return buffer";
        call.IsNonReturning = use == "nonreturning";
        var instructions = new List<Instruction> { call };
        var source = result;
        if (use.StartsWith("copy", StringComparison.Ordinal)) { instructions.Add(new Instruction(1, OpCode.Move, copy, result)); source = copy; }
        if (use == "flag")
            instructions.Add(new Instruction(2, OpCode.IntegerTestFlag, observed, source, source, new Immediate(8), new Immediate(0)));
        else if (!use.EndsWith("wide", StringComparison.Ordinal))
            instructions.Add(new Instruction(2, OpCode.IntegerExtract, observed, source, new Immediate(8), new Immediate(0), new Immediate(0)));
        instructions.Add(new Instruction(3, OpCode.Return, use.EndsWith("wide", StringComparison.Ordinal) ? source : observed));
        var caller = new InjectedMethodAnalysisContext(owner, "Run", app.SystemTypes.SystemInt64Type, R.MethodAttributes.Static, [])
        { ControlFlowGraph = new ISILControlFlowGraph(instructions) };
        var machine = Convert.FromHexString(use == "metadata read" ? "488b01c3" : "b001c3");
        var decoder = Native.Decoder.Create(64, new Native.ByteArrayCodeReader(machine)); decoder.IP = Address;
        var map = new Dictionary<ulong, Native.Instruction>();
        while (decoder.IP < Address + (ulong)machine.Length) { var instruction = decoder.Decode(); map.Add(instruction.IP, instruction); }
        var inputs = new X86RegisterInputs(pointer => map.TryGetValue(pointer, out var instruction) ? instruction : null);
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, inputs), Is.EqualTo(expected));
        Assert.That(call.Operands[0], expected ? Is.SameAs(own) : Is.TypeOf<Immediate>());
    }

    [Test]
    public void RecompiledCallerKeepsTheSelectedPrivateCalleeEffectsAndExceptions()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var sourceAssembly = app.AssembliesByName["Assembly-CSharp"];
        var context = sourceAssembly.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        var foreign = sourceAssembly.InjectType("Tests", "ForeignCalls", app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        var target = new NativeMethod(context, "Predicate", app.SystemTypes.SystemBooleanType, []);
        app.MethodsByAddress[Address] = [new NativeMethod(foreign, "OtherPredicate", target.ReturnType, []), target];
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var narrow = new LocalVariable("narrow", new Register(null, "narrow"), app.SystemTypes.SystemInt64Type);
        var call = new Instruction(0, OpCode.Call, new Immediate((long)Address), result);
        new X64CallingConventionResolver().AddUnmanagedArguments(call, app, Address);
        var caller = new InjectedMethodAnalysisContext(context, "Run", app.SystemTypes.SystemInt64Type, R.MethodAttributes.Static | R.MethodAttributes.Public, [])
        {
            ControlFlowGraph = new ISILControlFlowGraph([call,
                new Instruction(1, OpCode.IntegerExtract, narrow, result, new Immediate(8), new Immediate(0), new Immediate(0)),
                new Instruction(2, OpCode.Return, narrow)]),
        };
        var inputs = new X86RegisterInputs(_ => null, semanticCallDoesNotRead: (address, register) => address == Address && register == Native.Register.RCX);
        Assert.That(MetadataResolver.ResolveAmbiguousCalls(caller, inputs), Is.True);
        Assert.That(call.Operands[0], Is.SameAs(target));
        CallArgumentTrimmer.Run(caller);
        LocalVariables.ResolveTypesAndFields(caller);
        Assert.That(call.Operands.Count, Is.EqualTo(2));
        Assert.That(call.NativeArgumentRegisters, Is.Null);
        var assembly = new AssemblyDefinition("PredicateCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("PredicateCalls.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner); context.PutExtraData("AsmResolverType", owner);
        var mode = new FieldDefinition("Mode", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        var count = new FieldDefinition("Count", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32);
        owner.Fields.Add(mode); owner.Fields.Add(count);
        var predicate = new MethodDefinition(target.Name, A.MethodAttributes.Private | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Boolean));
        owner.Methods.Add(predicate); target.PutExtraData("AsmResolverMethod", predicate);
        predicate.CilMethodBody = new CilMethodBody();
        var body = predicate.CilMethodBody.Instructions;
        body.Add(CilOpCodes.Ldsfld, count); body.Add(CilOpCodes.Ldc_I4_1); body.Add(CilOpCodes.Add); body.Add(CilOpCodes.Stsfld, count);
        body.Add(CilOpCodes.Ldsfld, mode); body.Add(CilOpCodes.Ldc_I4_0);
        var failure = new CilInstruction(CilOpCodes.Newobj, module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "InvalidOperationException")
            .CreateMemberReference(".ctor", MethodSignature.CreateInstance(module.CorLibTypeFactory.Void)));
        body.Add(CilOpCodes.Blt, failure.CreateLabel()); body.Add(CilOpCodes.Ldsfld, mode); body.Add(CilOpCodes.Ldc_I4_1);
        body.Add(CilOpCodes.Ceq); body.Add(CilOpCodes.Ret); body.Add(failure); body.Add(CilOpCodes.Throw);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64));
        owner.Methods.Add(run); IlGenerator.GenerateIl(caller, run);
        Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var type = R.Assembly.Load(bytes).GetType("Tests.Calls")!;
            foreach (var value in new[] { int.MinValue, -1, 0, 1, 8, int.MaxValue })
            {
                type.GetField("Mode")!.SetValue(null, value); type.GetField("Count")!.SetValue(null, 0);
                if (value < 0)
                    Assert.That(Assert.Throws<R.TargetInvocationException>(() => type.GetMethod("Run")!.Invoke(null, null))!.InnerException,
                        Is.TypeOf<InvalidOperationException>());
                else Assert.That(type.GetMethod("Run")!.Invoke(null, null), Is.EqualTo(value == 1 ? 1L : 0L));
                Assert.That(type.GetField("Count")!.GetValue(null), Is.EqualTo(1));
            }
            Assert.That(type.GetMethod("Predicate", R.BindingFlags.NonPublic | R.BindingFlags.Static), Is.Not.Null);
        }
    }

    private static byte[] Body()
    {
        var bytes = Convert.FromHexString(Template);
        foreach (var value in Relocations)
            BitConverter.GetBytes(unchecked((int)(value.Target - Address - (ulong)value.Next))).CopyTo(bytes, value.At);
        return bytes;
    }

    private sealed class NativeMethod(TypeAnalysisContext owner, string name, TypeAnalysisContext returned, TypeAnalysisContext[] parameters)
        : InjectedMethodAnalysisContext(owner, name, returned, R.MethodAttributes.Static | R.MethodAttributes.Public, parameters)
    { public override ulong UnderlyingPointer => Address; }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate ulong Predicate(long metadata, long unused, long extra);
}
