using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class OrdinaryPrivateFieldGetterTests
{
    [TestCase(FieldAttributes.Private)]
    [TestCase(FieldAttributes.Assembly)]
    [TestCase(FieldAttributes.Family)]
    [TestCase(FieldAttributes.FamORAssem)]
    public void OriginalStringLengthStorageUsesItsProvenPublicGetterInCilAndRecompiledCSharp(FieldAttributes access)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var fixture = Fixture();
        fixture.Field.Visibility = access;
        var emittedField = fixture.Field.GetExtraData<FieldDefinition>("AsmResolverField")!;
        emittedField.Attributes = (emittedField.Attributes & ~A.FieldAttributes.FieldAccessMask) | (A.FieldAttributes)access;
        var getter = NativePropertyFieldReads.FindGetter(fixture.Field, fixture.Method);
        Assert.That(getter, Is.Not.Null);
        Assert.That(getter!.Name, Is.EqualTo("get_Length"));
        Assert.That(NativePropertyFieldReads.StorageHelper(fixture.Field, false), Is.Null, "do not inject helpers into the executing core library");
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(fixture.Method.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IMethodDescriptor method && method.Name == "get_Length"), Is.True);
        Assert.That(fixture.Method.CilMethodBody.Instructions.Any(instruction => instruction.Operand is IFieldDescriptor), Is.False);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        getter.EnsureRawBytes();
        using var cpu = new X86PointerMemoryTests.NativeProgram(getter.RawBytes.ToArray());
        var native = Marshal.GetDelegateForFunctionPointer<ReadLength>(cpu.Address);
        var storage = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var image in new[] { binary, NativeScalarStackStorageTests.Recompile(binary) })
            {
                var run = (Func<string, int>)System.Reflection.Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!.CreateDelegate(typeof(Func<string, int>));
                Assert.Throws<NullReferenceException>(() => run(null!));
                foreach (var text in new[] { "", "a", "\0a\0", "中文", "\ud83d\ude03", "\ud800\udfff\ud800", new string('x', 32768) })
                {
                    var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 17 + 7)).ToArray();
                    BitConverter.GetBytes(text.Length).CopyTo(before, fixture.Field.Offset); Marshal.Copy(before, 0, storage, 64);
                    Assert.That(run(text), Is.EqualTo(native(storage)));
                    var after = new byte[64]; Marshal.Copy(storage, after, 0, 64); Assert.That(after, Is.EqualTo(before));
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("address")]
    [TestCase("write")]
    [TestCase("virtual")]
    [TestCase("synchronized")]
    [TestCase("pinvoke")]
    [TestCase("wrong field")]
    public void GetterCopiesCannotReplaceAddressesWritesOrUnprovenMethodContracts(string reason)
    {
        var f = Fixture(); var getter = f.Field.DeclaringType.Properties.Single(property => property.Name == "Length").Getter!;
        if (reason == "address") f.Load.SetOperand(1, new AddressOf(f.Load.Operands[1]));
        if (reason == "write") f.Load.SetOperands(f.Load.Operands[1], new Immediate(1));
        if (reason == "virtual") getter.Attributes |= MethodAttributes.Virtual;
        if (reason == "synchronized") getter.ImplAttributes |= MethodImplAttributes.Synchronized;
        if (reason == "pinvoke") getter.Attributes |= MethodAttributes.PinvokeImpl;
        if (reason == "wrong field") f.Load.SetOperand(1, new FieldReference(f.Field.DeclaringType.Fields.Single(field => !field.IsStatic && field.FieldType.FullName == "System.Char"), f.Receiver, f.Field.Offset));
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIl(f.Context, f.Method));
    }

    private static FixtureData Fixture()
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var text = app.SystemTypes.SystemStringType;
        var field = text.Fields.Single(field => !field.IsStatic && field.FieldType.FullName == "System.Int32");
        var assembly = new AssemblyDefinition("OrdinaryGetter" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("OrdinaryGetter.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32, [module.CorLibTypeFactory.String])); owner.Methods.Add(method);
        var receiver = new LocalVariable("text", new Register(null, "rcx"), text) { ParameterIndex = 0 };
        var result = new LocalVariable("length", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var load = new Instruction(0, OpCode.Move, result, new FieldReference(field, receiver, field.Offset));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [text])
        { Locals = [receiver, result], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph([load, new Instruction(1, OpCode.Return, result)]) };
        return new FixtureData(assembly, method, context, field, receiver, load);
    }

    private sealed record FixtureData(AssemblyDefinition Assembly, MethodDefinition Method, InjectedMethodAnalysisContext Context, FieldAnalysisContext Field, LocalVariable Receiver, Instruction Load);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate int ReadLength(nint storage);
}
