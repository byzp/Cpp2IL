using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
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
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameworkReferenceFieldTests
{
    [TestCase("_version", false)]
    [TestCase("_version", true)]
    [TestCase("_items", false)]
    [TestCase("_items", true)]
    public void WholeListFieldsRetainNativeValuesIdentityAndOtherStateInIlAndSource(string name, bool write)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 native host.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var listDefinition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var list = new GenericInstanceTypeAnalysisContext(listDefinition, [app.SystemTypes.SystemInt32Type]);
        var field = new ConcreteGenericFieldAnalysisContext(listDefinition.Fields.Single(candidate => candidate.Name == name),
            new GenericInstanceTypeAnalysisContext(listDefinition, [app.SystemTypes.SystemInt32Type]));
        var reference = name == "_items";
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var assembly = new AssemblyDefinition("FrameworkFields" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FrameworkFields.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        FrameworkReferenceFieldEmitter.Prepare(module);
        var caller = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(caller); owner.PutExtraData("AsmResolverType", caller);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), list) { ParameterIndex = 0 };
        var value = new LocalVariable("value", new Register(null, "rdx"), field.FieldType) { ParameterIndex = 1 };
        var old = new LocalVariable("old", new Register(null, "rax"), field.FieldType);
        var access = new FieldReference(field, receiver, field.Offset);
        var context = new InjectedMethodAnalysisContext(owner, "Run", field.FieldType, MethodAttributes.Public | MethodAttributes.Static, [list, field.FieldType])
        {
            Locals = [receiver, value, old], ParameterLocals = [receiver, value],
            ControlFlowGraph = new ISILControlFlowGraph(write
                ? [new Instruction(0, OpCode.Move, old, access), new Instruction(1, OpCode.Move, access, value), new Instruction(2, OpCode.Return, old)]
                : [new Instruction(0, OpCode.Move, old, access), new Instruction(1, OpCode.Return, old)]),
        };
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(field.FieldType.ToTypeSignature(), [list.ToTypeSignature(), field.FieldType.ToTypeSignature()])); caller.Methods.Add(run);
        IlGenerator.GenerateIl(context, run);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var bodies = module.GetAllTypes().SelectMany(type => type.Methods).ToDictionary(method => method, method => method.CilMethodBody);
        foreach (var method in bodies.Keys) method.CilMethodBody = null;
        var directory = Path.Combine(Path.GetTempPath(), "FrameworkFields" + Guid.NewGuid().ToString("N")); byte[] streamed;
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly], directory, releaseMethodBodies: true, fillOneMethod: method =>
            {
                if (ReferenceEquals(method, run)) IlGenerator.GenerateIl(context, method);
                else method.CilMethodBody = bodies[method];
            });
            streamed = File.ReadAllBytes(Path.Combine(directory, module.Name!));
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
        var prefix = reference ? "488b41" : "8b41"; var store = reference ? "488951" : "8951";
        var program = Convert.FromHexString(prefix + field.Offset.ToString("X2") + (write ? store + field.Offset.ToString("X2") : "") + "c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(program); var native = Marshal.GetDelegateForFunctionPointer<NativeField>(cpu.Address);
        var storage = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image), streamed, NativeScalarStackStorageTests.Recompile(streamed) })
            {
                var loaded = System.Reflection.Assembly.Load(binary); var method = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                var runtimeField = typeof(List<int>).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!;
                foreach (var initial in new[] { 0, -1, int.MinValue, int.MaxValue, 0x12345678 })
                foreach (var replacement in new[] { 0, -17, int.MinValue, int.MaxValue, 0x76543210 })
                {
                    var instance = new DerivedList { 11, 22, 33 }; int[] beforeItems = [11, 22, 33, 44]; int[] afterItems = [71, 72, 73, 74];
                    var version = typeof(List<int>).GetField("_version", BindingFlags.Instance | BindingFlags.NonPublic)!;
                    if (reference) runtimeField.SetValue(instance, beforeItems); else runtimeField.SetValue(instance, initial);
                    var priorVersion = version.GetValue(instance); var before = Enumerable.Range(0, 64).Select(index => (byte)(index * 17 + 7)).ToArray();
                    if (reference) BitConverter.GetBytes(1L).CopyTo(before, field.Offset); else BitConverter.GetBytes(initial).CopyTo(before, field.Offset);
                    Marshal.Copy(before, 0, storage, 64); var expected = native(storage, reference ? 2 : replacement);
                    object argument = reference ? afterItems : replacement;
                    var returned = method.Invoke(null, [instance, argument]);
                    if (reference)
                    {
                        Assert.That(returned, Is.SameAs(beforeItems)); Assert.That(expected, Is.EqualTo(1));
                        Assert.That(runtimeField.GetValue(instance), Is.SameAs(write ? afterItems : beforeItems));
                        Assert.That(version.GetValue(instance), Is.EqualTo(priorVersion));
                        Assert.That(instance[0], Is.EqualTo(write ? 71 : 11));
                    }
                    else
                    {
                        Assert.That(returned, Is.EqualTo(unchecked((int)expected)));
                        Assert.That(runtimeField.GetValue(instance), Is.EqualTo(write ? replacement : initial));
                        Assert.That(instance.ToArray(), Is.EqualTo(new[] { 11, 22, 33 }));
                    }
                    Assert.That(instance.Count, Is.EqualTo(3)); Assert.That(instance.HiddenVersion, Is.EqualTo(777));
                    var after = new byte[64]; Marshal.Copy(storage, after, 0, 64);
                    var expectedBytes = before.ToArray();
                    if (write) (reference ? BitConverter.GetBytes(2L) : BitConverter.GetBytes(replacement)).CopyTo(expectedBytes, field.Offset);
                    Assert.That(after, Is.EqualTo(expectedBytes));
                }
                var failure = Assert.Throws<TargetInvocationException>(() => method.Invoke(null, [null, reference ? Array.Empty<int>() : 17]));
                Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    private sealed class DerivedList : List<int>
    {
        private int _version = 777;
        internal int HiddenVersion => _version;
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FrameworkStorageDoesNotExposeAnAddressOrAssignAReadonlyField(bool readonlyWrite)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var owner = new GenericInstanceTypeAnalysisContext(definition, [app.SystemTypes.SystemInt32Type]);
        var field = new ConcreteGenericFieldAnalysisContext(definition.Fields.Single(candidate => candidate.Name == "_items"), owner);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), owner) { ParameterIndex = 0 };
        var value = new LocalVariable("value", new Register(null, "rdx"), field.FieldType) { ParameterIndex = 1 };
        var resultType = readonlyWrite ? field.FieldType : new ByRefTypeAnalysisContext(field.FieldType);
        var result = new LocalVariable("result", new Register(null, "rax"), resultType);
        var access = new FieldReference(field, receiver, field.Offset);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", resultType, MethodAttributes.Public | MethodAttributes.Static, [owner, field.FieldType])
        {
            Locals = [receiver, value, result], ParameterLocals = [receiver, value],
            ControlFlowGraph = new ISILControlFlowGraph(readonlyWrite
                ? [new Instruction(0, OpCode.Move, access, value), new Instruction(1, OpCode.Return, value)]
                : [new Instruction(0, OpCode.Move, result, new AddressOf(access)), new Instruction(1, OpCode.Return, result)]),
        };
        var assembly = new AssemblyDefinition("RefusedFrameworkFields" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("RefusedFrameworkFields.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        FrameworkReferenceFieldEmitter.Prepare(module);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(resultType.ToTypeSignature(), [owner.ToTypeSignature(), field.FieldType.ToTypeSignature()])); calls.Methods.Add(method);
        var declaration = field.GetFieldDefinition(); var originalReadonly = declaration.IsInitOnly;
        try
        {
            // The emitted declaration is authoritative for readonly storage,
            // even when an earlier native context still describes it as mutable.
            if (readonlyWrite) declaration.IsInitOnly = true;
            Assert.That(() => IlGenerator.GenerateIl(context, method), Throws.TypeOf<DecompilerException>().With.Message.Contains("inaccessible field storage"));
            Assert.That(declaration.IsInitOnly, Is.EqualTo(readonlyWrite));
        }
        finally { declaration.IsInitOnly = originalReadonly; }
    }

    [Test]
    public void NullFrameworkFieldAssignmentKeepsPreviouslyEvaluatedArgumentEffects()
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
        var list = new GenericInstanceTypeAnalysisContext(definition, [app.SystemTypes.SystemInt32Type]);
        var field = new ConcreteGenericFieldAnalysisContext(definition.Fields.Single(candidate => candidate.Name == "_version"), list);
        var assembly = new AssemblyDefinition("FrameworkFieldEffects" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FrameworkFieldEffects.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        FrameworkReferenceFieldEmitter.Prepare(module);
        var calls = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var counter = new FieldDefinition("Counter", A.FieldAttributes.Public | A.FieldAttributes.Static, module.CorLibTypeFactory.Int32); calls.Fields.Add(counter);
        var record = new MethodDefinition("Record", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32)); calls.Methods.Add(record);
        record.CilMethodBody = new CilMethodBody(); var il = record.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, counter); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, counter); il.Add(CilOpCodes.Ldc_I4, 17); il.Add(CilOpCodes.Ret);
        var owner = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Calls", app.SystemTypes.SystemObjectType, TypeAttributes.Public); owner.PutExtraData("AsmResolverType", calls);
        var recordContext = owner.InjectMethodContext("Record", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static); recordContext.PutExtraData("AsmResolverMethod", record);
        var receiver = new LocalVariable("receiver", new Register(null, "rcx"), list) { ParameterIndex = 0 };
        var value = new LocalVariable("value", new Register(null, "rax"), app.SystemTypes.SystemInt32Type);
        var context = new InjectedMethodAnalysisContext(owner, "Run", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, [list])
        {
            Locals = [receiver, value], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph([
                new Instruction(0, OpCode.Call, recordContext, value), new Instruction(1, OpCode.Move, new FieldReference(field, receiver, field.Offset), value), new Instruction(2, OpCode.Return)]),
        };
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [list.ToTypeSignature()])); calls.Methods.Add(method);
        IlGenerator.GenerateIl(context, method);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var type = System.Reflection.Assembly.Load(bytes).GetType("Tests.Calls")!;
            var failure = Assert.Throws<TargetInvocationException>(() => type.GetMethod("Run")!.Invoke(null, [null]));
            Assert.That(failure!.InnerException, Is.TypeOf<NullReferenceException>());
            Assert.That(type.GetField("Counter")!.GetValue(null), Is.EqualTo(1));
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeField(IntPtr receiver, long value);
}
