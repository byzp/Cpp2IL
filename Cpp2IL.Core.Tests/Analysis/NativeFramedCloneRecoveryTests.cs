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
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;
using R = System.Reflection;
using N = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeFramedCloneRecoveryTests
{
    private const string Canonical = "48895c24084883ec288b01894424488b4104894424408b442448334424404883c428488b5c2408c3";
    private const string Clone = "48895c240848895424104883ec288b01894424408b4104894424388b442440334424384883c428488b5c2408c3";

    [TestCase(0)]
    [TestCase(12)]
    public void ExactLeadingAndCopiedFieldReceiversKeepNativeBitsThroughSource(int offset)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var fixture = Fixture(offset);
        Assert.That(NativeFramedCloneRecovery.Run(fixture.Caller, fixture.Decode, fixture.Inputs), Is.True);
        Assert.That(fixture.Call.Operands[0], Is.SameAs(fixture.Target));
        Assert.That(fixture.Call.Operands[2], Is.TypeOf<AddressOf>());
        var field = (FieldReference)((AddressOf)fixture.Call.Operands[2]).Target;
        Assert.That(field.Field, Is.SameAs(fixture.Field)); Assert.That(field.Local.IsThis, Is.True);
        Assert.That(fixture.Call.NativeArgumentRegisters, Is.Null);
        SsaSimplifier.Run(fixture.Caller);
        DeadCodeEliminator.Run(fixture.Caller);
        IlGenerator.GenerateIl(fixture.Caller, fixture.Method);
        Assert.That(fixture.Caller.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var blob = new byte[512];
        fixture.NativeCaller.CopyTo(blob, 0); Convert.FromHexString(Clone).CopyTo(blob, 128);
        var wrapper = Convert.FromHexString("4883ec28e8050000004883c428c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(wrapper.Concat(blob).ToArray());
        var run = Marshal.GetDelegateForFunctionPointer<Hash>(cpu.Address);
        var storage = Marshal.AllocHGlobal(24);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var bounds = R.Assembly.Load(binary).GetType("Tests.Bounds")!;
                var vector = bounds.GetField(fixture.Field.Name)!.FieldType;
                var fields = vector.GetFields().OrderBy(f => f.MetadataToken).ToArray();
                foreach (var bits in new[] { 0, 1, -1, int.MinValue, int.MaxValue, unchecked((int)0xdeadbeef) })
                foreach (var metadata in new[] { 0L, -1L, long.MinValue, long.MaxValue })
                {
                    var value = Activator.CreateInstance(bounds)!;
                    var expectedFields = new Dictionary<string, object>();
                    for (var part = 0; part < 2; part++)
                    {
                        var nested = Activator.CreateInstance(vector)!;
                        for (var lane = 0; lane < 3; lane++)
                        {
                            var scalar = unchecked(bits + part * 0x13579bdf + lane * 0x1020304);
                            fields[lane].SetValue(nested, BitConverter.Int32BitsToSingle(scalar)); Marshal.WriteInt32(storage, part * 12 + lane * 4, scalar);
                        }
                        var outer = bounds.GetFields().OrderBy(f => f.MetadataToken).ElementAt(part);
                        outer.SetValue(value, nested); expectedFields.Add(outer.Name, nested);
                    }
                    Assert.That(bounds.GetMethod("Run")!.Invoke(value, null), Is.EqualTo(run(storage, metadata)));
                    foreach (var outer in bounds.GetFields()) Assert.That(outer.GetValue(value), Is.EqualTo(expectedFields[outer.Name]));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("duplicate receiver")]
    [TestCase("foreign receiver")]
    [TestCase("wrong field offset")]
    [TestCase("readonly field")]
    [TestCase("native effect")]
    [TestCase("metadata read")]
    [TestCase("wrong result register")]
    [TestCase("missing operand")]
    [TestCase("duplicate register")]
    [TestCase("shadow read")]
    public void ACloneCannotSupplyAnUnprovenReceiverSignatureOrEffect(string reason)
    {
        var fixture = Fixture(12, reason);
        Assert.That(NativeFramedCloneRecovery.Run(fixture.Caller, fixture.Decode, fixture.Inputs), Is.False);
        Assert.That(fixture.Call.Operands[0], Is.TypeOf<Immediate>());
    }

    private static FixtureData Fixture(int offset, string reason = "")
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var owner = app.AllTypes.Single(type => type.FullName == "UnityEngine.Bounds");
        var value = app.AllTypes.Single(type => type.FullName == "UnityEngine.Vector3");
        var assembly = new AssemblyDefinition("FrameClones" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FrameClones.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        foreach (var model in new[] { value, owner })
        {
            var type = new TypeDefinition("Tests", model == value ? "Vector" : "Bounds",
                A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
            module.TopLevelTypes.Add(type); model.PutExtraData("AsmResolverType", type);
            foreach (var f in model.Fields.Where(f => !f.IsStatic && (f.Attributes & R.FieldAttributes.Literal) == 0))
            {
                var emitted = new FieldDefinition(f.Name, A.FieldAttributes.Public, f.FieldType.ToTypeSignature());
                type.Fields.Add(emitted); f.PutExtraData("AsmResolverField", emitted);
            }
            NativeStackValueArguments.RequireStorageLayout(model, true, false);
        }
        var target = new NativeMethod(value, 0x1200, "HashBits"); value.Methods.Clear(); value.Methods.Add(target);
        var hash = new MethodDefinition(target.Name, A.MethodAttributes.Public, MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32));
        value.GetExtraData<TypeDefinition>("AsmResolverType")!.Methods.Add(hash); target.PutExtraData("AsmResolverMethod", hash);
        var vectorFields = value.Fields.Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToArray();
        hash.CilMethodBody = new CilMethodBody();
        var bitConverter = module.DefaultImporter.ImportMethod(typeof(BitConverter).GetMethod(nameof(BitConverter.SingleToInt32Bits))!);
        foreach (var scalar in vectorFields.Take(2))
        {
            hash.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            hash.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, scalar.ToFieldDescriptor());
            hash.CilMethodBody.Instructions.Add(CilOpCodes.Call, bitConverter);
        }
        hash.CilMethodBody.Instructions.Add(CilOpCodes.Xor); hash.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var caller = new NativeMethod(owner, 0x1000, "Run");
        var method = new MethodDefinition("Run", A.MethodAttributes.Public, MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32));
        owner.GetExtraData<TypeDefinition>("AsmResolverType")!.Methods.Add(method);
        var root = new LocalVariable("this", new Register(null, "rcx"), owner) { IsThis = true };
        var alias = new LocalVariable("saved", new Register(null, "rbx", 1), owner);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx", 2), new ByRefTypeAnalysisContext(value));
        var field = owner.Fields.Single(f => !f.IsStatic && f.Offset == offset);
        if (reason == "readonly field") field.Attributes |= R.FieldAttributes.InitOnly;
        var returned = new LocalVariable("answer", new Register(null, reason == "wrong result register" ? "xmm0" : "rax", 1), app.SystemTypes.SystemInt32Type);
        var call = new Instruction(3, OpCode.Call, new Immediate(0x1100), returned, offset == 0 ? root : receiver, new Immediate(99))
            { NativeArgumentRegisters = ["rcx", "rdx"] };
        var body = new List<Instruction> {
            new(0, OpCode.Move, alias, reason == "foreign receiver" ? new LocalVariable("foreign", new Register(null, "foreign"), owner) : root),
            new(1, OpCode.Move, receiver, new AddressOf(new FieldReference(field, alias, reason == "wrong field offset" ? offset + 4 : offset))),
        };
        if (reason == "duplicate receiver") body.Add(new Instruction(2, OpCode.Move, alias, root));
        if (reason == "missing operand") call.RemoveOperandAt(3);
        if (reason == "duplicate register") call.NativeArgumentRegisters = ["rcx", "rcx"];
        body.Add(call); body.Add(new Instruction(4, OpCode.Return, returned)); caller.ControlFlowGraph = new ISILControlFlowGraph(body);
        var nativeCaller = Convert.FromHexString("48895c2408574883ec204889cb488d4b00e800000000" + (reason == "shadow read" ? "8b4c2410" : "") + "4883c4205f488b5c2408c3");
        nativeCaller[16] = (byte)offset; BitConverter.GetBytes(128 - 22).CopyTo(nativeCaller, 18);
        var canonical = reason == "metadata read" ? Canonical.Replace("8b0189442448", "8b0289442448") : Canonical;
        var clone = reason == "native effect" ? Clone.Replace("8b4104", "8b4108") : reason == "metadata read" ? Clone.Replace("8b0189442440", "8b0289442440") : Clone;
        var decoded = new Dictionary<ulong, N.Instruction[]> { [0x1000] = Decode(nativeCaller, 0x1000), [0x1100] = Decode(Convert.FromHexString(clone), 0x1100), [0x1200] = Decode(Convert.FromHexString(canonical), 0x1200) };
        // The isolated CPU image places the target 128 bytes after the caller;
        // the proof image keeps explicit function identities at 0x100 boundaries.
        var proofCaller = nativeCaller.ToArray(); BitConverter.GetBytes(256 - 22).CopyTo(proofCaller, 18); decoded[0x1000] = Decode(proofCaller, 0x1000);
        var map = decoded.Values.SelectMany(i => i).ToDictionary(i => i.IP);
        return new(caller, target, call, field, assembly, method, address => decoded.GetValueOrDefault(address),
            new X86RegisterInputs(address => map.TryGetValue(address, out var instruction) ? instruction : null), nativeCaller);
    }

    private static N.Instruction[] Decode(byte[] bytes, ulong address)
    {
        var decoder = N.Decoder.Create(64, new N.ByteArrayCodeReader(bytes)); decoder.IP = address;
        var result = new List<N.Instruction>(); while (decoder.IP < address + (ulong)bytes.Length) result.Add(decoder.Decode()); return result.ToArray();
    }

    private sealed class NativeMethod(TypeAnalysisContext owner, ulong address, string name)
        : InjectedMethodAnalysisContext(owner, name, owner.AppContext.SystemTypes.SystemInt32Type, R.MethodAttributes.Public, [])
    { public override ulong UnderlyingPointer => address; }

    private sealed record FixtureData(NativeMethod Caller, NativeMethod Target, Instruction Call, FieldAnalysisContext Field,
        AssemblyDefinition Assembly, MethodDefinition Method, Func<ulong, N.Instruction[]?> Decode, X86RegisterInputs Inputs, byte[] NativeCaller);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int Hash(IntPtr receiver, long metadata);
}
