using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using LibCpp2IL.PE;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeFieldAddressForwarderTests
{
    [TestCase("root")]
    [TestCase("buffer address")]
    [TestCase("alias")]
    [TestCase("jump")]
    public void ProvenOriginalCallKeepsNativeStateChangesAndStreamedRecompiledCSharp(string kind)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        using var f = new Fixture(kind);
        IlGenerator.GenerateIl(f.Context, f.Definition);
        Assert.That(f.Call.Operands[0], Is.SameAs(f.Wrapper));
        Assert.That(f.Address.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(f.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(f.Definition.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IFieldDescriptor), Is.False);
        var ownerDefinition = f.Owner.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var callerDefinition = f.Caller.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!;
        var ownerImage = MetadataInitializationFlagRecoveryTests.Serialize(ownerDefinition);
        var callerImage = MetadataInitializationFlagRecoveryTests.Serialize(callerDefinition);
        var bodies = new[] { ownerDefinition, callerDefinition }.SelectMany(assembly => assembly.ManifestModule!.GetAllTypes())
            .SelectMany(type => type.Methods).ToDictionary(method => method, method => method.CilMethodBody);
        foreach (var method in bodies.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "FieldForwarder" + Guid.NewGuid().ToString("N"));
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([ownerDefinition, callerDefinition], directory, releaseMethodBodies: true,
                fillOneMethod: method =>
                {
                    if (ReferenceEquals(method, f.Definition)) IlGenerator.GenerateIl(f.Context, method);
                    else method.CilMethodBody = bodies[method];
                });
            Assert.That(bodies.Keys.All(method => method.CilMethodBody == null), Is.True);
            var streamedOwner = File.ReadAllBytes(Path.Combine(directory, f.Owner.Name + ".dll"));
            var streamedCaller = File.ReadAllBytes(Path.Combine(directory, f.Caller.Name + ".dll"));
            var rebuiltOwner = PrivateFieldStorageTests.Recompile(directory, f.Owner.Name, []);
            File.WriteAllBytes(Path.Combine(directory, f.Owner.Name + ".dll"), rebuiltOwner);
            var rebuiltCaller = PrivateFieldStorageTests.Recompile(directory, f.Caller.Name, [rebuiltOwner]);
            using var cpu = new X86PointerMemoryTests.NativeProgram(f.NativeCode);
            var native = Marshal.GetDelegateForFunctionPointer<NativeRead>(cpu.Address);
            var storage = Marshal.AllocHGlobal(32);
            try
            {
                foreach (var pair in new[] { (ownerImage, callerImage), (streamedOwner, streamedCaller), (rebuiltOwner, rebuiltCaller) })
                {
                    var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
                    try
                    {
                        var owner = loader.LoadFromStream(new MemoryStream(pair.Item1));
                        loader.Resolving += (_, name) => name.Name == f.Owner.Name ? owner : null;
                        var caller = loader.LoadFromStream(new MemoryStream(pair.Item2));
                        var contextType = owner.GetType("Tests.Context")!;
                        var buffer = contextType.GetField("buffer", BindingFlags.Instance | BindingFlags.NonPublic)!;
                        var state = contextType.GetField("state", BindingFlags.Instance | BindingFlags.NonPublic)!;
                        Assert.That(state.IsAssembly, Is.True); Assert.That(state.FieldType.IsNotPublic, Is.True);
                        var run = caller.GetType("Tests.Calls")!.GetMethod("Read")!;
                        foreach (var value in new[] { 0u, uint.MaxValue, 0x80000000u, 0x12345678u })
                        {
                            var context = Activator.CreateInstance(contextType)!;
                            var bufferValue = Activator.CreateInstance(buffer.FieldType)!; var stateValue = Activator.CreateInstance(state.FieldType)!;
                            buffer.FieldType.GetField("Value")!.SetValue(bufferValue, value); state.FieldType.GetField("Value")!.SetValue(stateValue, ~value);
                            buffer.SetValue(context, bufferValue); state.SetValue(context, stateValue);
                            Marshal.WriteInt32(storage, 0, unchecked((int)value)); Marshal.WriteInt32(storage, 16, unchecked((int)~value));
                            object[] arguments = [context];
                            for (var index = 0; index < 3; index++)
                            {
                                Assert.That(run.Invoke(null, arguments), Is.EqualTo(native(storage)));
                                var updated = state.GetValue(arguments[0])!;
                                Assert.That(state.FieldType.GetField("Value")!.GetValue(updated), Is.EqualTo(unchecked((uint)Marshal.ReadInt32(storage, 16))));
                            }
                        }
                        var error = Assert.Throws<TargetInvocationException>(() => caller.GetType("Tests.Calls")!.GetMethod("ReadNull")!.Invoke(null, []));
                        Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>());
                    }
                    finally { loader.Unload(); }
                }
            }
            finally { Marshal.FreeHGlobal(storage); }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [TestCase("offset")]
    [TestCase("metadata")]
    [TestCase("effect")]
    [TestCase("changed bytes")]
    [TestCase("ambiguous")]
    [TestCase("other root")]
    [TestCase("reassigned")]
    [TestCase("observed")]
    [TestCase("other field")]
    [TestCase("late root alias")]
    [TestCase("incomplete")]
    public void UnprovenBodiesOrStorageDoNotDiscardTheInternalAddress(string kind)
    {
        using var f = new Fixture(kind);
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(f.Context, f.Definition));
        Assert.That(f.Address.OpCode, Is.EqualTo(OpCode.Move));
        if (kind != "observed") Assert.That(f.Call.Operands[0], Is.SameAs(f.Target));
    }

    private sealed class Fixture : IDisposable
    {
        internal readonly AssemblyAnalysisContext Owner, Caller;
        internal readonly InjectedMethodAnalysisContext Context;
        internal readonly MethodDefinition Definition;
        internal readonly MethodAnalysisContext Target, Wrapper;
        internal readonly Instruction Address, Call;
        internal readonly byte[] NativeCode;
        private readonly byte[] raw, saved;
        private readonly int offset;

        internal Fixture(string kind)
        {
            var app = TestGameLoader.LoadSimple2019Game(); var pe = (PE)app.Binary;
            var pointer = app.SystemTypes.SystemStringType.Methods.Single(method => method.Name == "get_Length").UnderlyingPointer;
            Assert.That(pe.IsExceptionHandlerFree(pointer), Is.True);
            Assert.That(pe.TryReadReadOnlyExecutableBytes(pointer, 80, out saved), Is.True);
            raw = (byte[])typeof(PE).GetField("raw", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(pe)!;
            offset = checked((int)pe.MapVirtualAddressToRaw(pointer));
            var wrapperBytes = Convert.FromHexString(kind == "offset" ? "488d51184533c0e934000000"
                : kind == "metadata" ? "488d51104533c9e934000000"
                : kind == "effect" ? "ff01488d51104533c0e932000000" : "488d51104533c0e934000000");
            var targetBytes = Convert.FromHexString("8b010302ff02c3");
            NativeCode = wrapperBytes.Concat(new byte[64 - wrapperBytes.Length]).Concat(targetBytes).ToArray();
            Array.Copy(NativeCode, 0, raw, offset, NativeCode.Length);
            if (kind == "changed bytes") raw[offset + 3]++;
            Owner = app.InjectAssembly("FieldReaders" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var bufferType = Owner.InjectType("Tests", "Buffer", app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            var bufferValue = bufferType.InjectFieldContext("Value", app.SystemTypes.SystemUInt32Type, FieldAttributes.Public);
            for (var index = 0; index < 3; index++) bufferType.InjectFieldContext("Padding" + index, app.SystemTypes.SystemUInt32Type, FieldAttributes.Public);
            var stateType = Owner.InjectType("Tests", "State", app.SystemTypes.SystemValueTypeType, TypeAttributes.NotPublic | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            var stateValue = stateType.InjectFieldContext("Value", app.SystemTypes.SystemUInt32Type, FieldAttributes.Public);
            var contextType = Owner.InjectType("Tests", "Context", app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
            var buffer = new InjectedFieldAnalysisContext("buffer", bufferType, FieldAttributes.Assembly, contextType, 0); contextType.Fields.Add(buffer);
            var state = new InjectedFieldAnalysisContext("state", stateType, FieldAttributes.Assembly, contextType, 16); contextType.Fields.Add(state);
            var otherState = new InjectedFieldAnalysisContext("otherState", stateType, FieldAttributes.Assembly, contextType, 20);
            if (kind == "other field") contextType.Fields.Add(otherState);
            var primitives = Owner.InjectType("Tests", "Primitives", app.SystemTypes.SystemObjectType, TypeAttributes.NotPublic);
            Target = new NativeMethod(primitives, "Consume", app.SystemTypes.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static,
                [new ByRefTypeAnalysisContext(bufferType), new ByRefTypeAnalysisContext(stateType)], pointer + 64, targetBytes);
            primitives.Methods.Add(Target);
            Wrapper = new NativeMethod(contextType, "Read", app.SystemTypes.SystemUInt32Type, MethodAttributes.Public, [], pointer, wrapperBytes);
            contextType.Methods.Add(Wrapper);
            if (kind == "ambiguous") contextType.Methods.Add(new NativeMethod(contextType, "ReadAlias", Wrapper.ReturnType, MethodAttributes.Public, [], pointer, wrapperBytes));
            Caller = app.InjectAssembly("FieldReaderCalls" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var calls = Caller.InjectType("Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var reference = new ByRefTypeAnalysisContext(contextType);
            Context = calls.InjectMethodContext("Read", app.SystemTypes.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static,
                kind == "other root" ? [reference, reference] : [reference]);
            new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var target = Target.GetExtraData<MethodDefinition>("AsmResolverMethod")!; target.CilMethodBody = new CilMethodBody();
            var result = new CilLocalVariable(target.DeclaringModule!.CorLibTypeFactory.UInt32); target.CilMethodBody.LocalVariables.Add(result);
            var il = target.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, bufferValue.GetExtraData<FieldDefinition>("AsmResolverField")!);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldfld, stateValue.GetExtraData<FieldDefinition>("AsmResolverField")!); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stloc, result);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldfld, stateValue.GetExtraData<FieldDefinition>("AsmResolverField")!);
            il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, stateValue.GetExtraData<FieldDefinition>("AsmResolverField")!);
            il.Add(CilOpCodes.Ldloc, result); il.Add(CilOpCodes.Ret);
            foreach (var method in contextType.Methods)
            {
                var definition = method.GetExtraData<MethodDefinition>("AsmResolverMethod")!; definition.CilMethodBody = new CilMethodBody();
                definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldflda, buffer.GetExtraData<FieldDefinition>("AsmResolverField")!);
                definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldflda, state.GetExtraData<FieldDefinition>("AsmResolverField")!);
                definition.CilMethodBody.Instructions.Add(CilOpCodes.Call, target); definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            }
            Definition = Context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            var input = new LocalVariable("input", new Register(null, "rcx"), reference) { ParameterIndex = 0 };
            var other = new LocalVariable("other", new Register(null, "other"), reference) { ParameterIndex = 1 };
            var rootAlias = new LocalVariable("rootAlias", new Register(null, "rootAlias"), reference);
            var alias = new LocalVariable("state", new Register(null, "rdx"), new ByRefTypeAnalysisContext(stateType));
            var value = new LocalVariable("value", new Register(null, "rax"), app.SystemTypes.SystemUInt32Type);
            Address = new Instruction(1, OpCode.Move, alias, new AddressOf(new FieldReference(state, kind == "other root" ? other : kind == "late root alias" ? rootAlias : input, state.Offset)));
            Call = new Instruction(3, OpCode.Call, Target, value,
                kind == "buffer address" ? new AddressOf(new FieldReference(buffer, input, buffer.Offset)) : input, alias);
            var instructions = new System.Collections.Generic.List<Instruction>();
            if (kind == "jump") instructions.Add(new Instruction(0, OpCode.Jump, Address));
            instructions.Add(Address);
            if (kind == "late root alias") instructions.Add(new Instruction(2, OpCode.Move, rootAlias, input));
            if (kind == "reassigned") instructions.Add(new Instruction(2, OpCode.Move, input, new Immediate(0)));
            if (kind == "alias")
            {
                var copied = new LocalVariable("copiedState", new Register(null, "copiedState"), alias.Type);
                instructions.Add(new Instruction(2, OpCode.Move, copied, alias)); Call.SetOperand(3, copied);
            }
            instructions.Add(Call);
            if (kind == "other field")
            {
                var secondAlias = new LocalVariable("secondState", new Register(null, "secondState"), alias.Type);
                Address = new Instruction(4, OpCode.Move, secondAlias, new AddressOf(new FieldReference(otherState, input, otherState.Offset)));
                Call = new Instruction(5, OpCode.Call, Target, value, input, secondAlias);
                instructions.Add(Address); instructions.Add(Call);
            }
            if (kind == "incomplete") Call.RemoveOperandAt(3);
            if (kind == "observed") instructions.Add(new Instruction(4, OpCode.Move, value, new MemoryOperand(alias) { WidthBits = 32 }));
            instructions.Add(new Instruction(5, OpCode.Return, value));
            Context.ControlFlowGraph = new ISILControlFlowGraph(instructions);
            var nullReader = new MethodDefinition("ReadNull", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(Definition.Signature!.ReturnType));
            Definition.DeclaringType!.Methods.Add(nullReader); nullReader.CilMethodBody = new CilMethodBody();
            foreach (var _ in Definition.Signature.ParameterTypes)
            {
                nullReader.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_0); nullReader.CilMethodBody.Instructions.Add(CilOpCodes.Conv_U);
            }
            nullReader.CilMethodBody.Instructions.Add(CilOpCodes.Call, Definition); nullReader.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }

        public void Dispose() => Array.Copy(saved, 0, raw, offset, saved.Length);
    }

    private sealed class NativeMethod : InjectedMethodAnalysisContext
    {
        private readonly ulong pointer;
        internal NativeMethod(TypeAnalysisContext owner, string name, TypeAnalysisContext result, MethodAttributes attributes,
            TypeAnalysisContext[] parameters, ulong pointer, byte[] bytes) : base(owner, name, result, attributes, parameters)
            => (this.pointer, RawBytes) = (pointer, new BinarySlice(bytes));
        public override ulong UnderlyingPointer => pointer;
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate uint NativeRead(IntPtr context);
}
