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

public class NestedFrameworkFieldTypeTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void APrivateElementTypeVisibleToTheCallerKeepsFrameworkArrayIdentity(bool write)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution");
        var fixture = new Fixture(false, write);
        IlGenerator.GenerateIl(fixture.Context, fixture.Method);
        Assert.That(fixture.Context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(fixture.Assembly);
        var nativeBytes = Convert.FromHexString("488b41" + fixture.Field.Offset.ToString("X2") + (write ? "488951" + fixture.Field.Offset.ToString("X2") : "") + "c3");
        using var cpu = new X86PointerMemoryTests.NativeProgram(nativeBytes);
        var native = Marshal.GetDelegateForFunctionPointer<NativeField>(cpu.Address);
        var storage = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
            {
                var loaded = System.Reflection.Assembly.Load(bytes); var outer = loaded.GetType("Tests.Outer")!;
                var element = outer.GetNestedType("Hidden", BindingFlags.NonPublic)!;
                Assert.That(element.IsNestedPrivate, Is.True);
                var listType = typeof(List<>).MakeGenericType(element); var list = Activator.CreateInstance(listType)!;
                var field = listType.GetField("_items", BindingFlags.Instance | BindingFlags.NonPublic)!;
                var size = listType.GetField("_size", BindingFlags.Instance | BindingFlags.NonPublic)!;
                var version = listType.GetField("_version", BindingFlags.Instance | BindingFlags.NonPublic)!;
                var method = outer.GetMethod("Run", BindingFlags.NonPublic | BindingFlags.Static)!;
                foreach (var initial in new[] { 1L, 0x12345678L, long.MaxValue })
                {
                    var before = Array.CreateInstance(element, 3); var after = Array.CreateInstance(element, 4);
                    var first = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(element); before.SetValue(first, 0);
                    field.SetValue(list, before); size.SetValue(list, 2); version.SetValue(list, 17);
                    var original = Enumerable.Range(0, 64).Select(index => (byte)(index * 7 + 3)).ToArray();
                    BitConverter.GetBytes(initial).CopyTo(original, fixture.Field.Offset); Marshal.Copy(original, 0, storage, 64);
                    Assert.That(native(storage, 2), Is.EqualTo(initial));
                    Assert.That(method.Invoke(null, [list, after]), Is.SameAs(before));
                    Assert.That(field.GetValue(list), Is.SameAs(write ? after : before));
                    Assert.That(size.GetValue(list), Is.EqualTo(2)); Assert.That(version.GetValue(list), Is.EqualTo(17));
                    var expected = original.ToArray(); if (write) BitConverter.GetBytes(2L).CopyTo(expected, fixture.Field.Offset);
                    var actual = new byte[64]; Marshal.Copy(storage, actual, 0, 64); Assert.That(actual, Is.EqualTo(expected));
                }
                Assert.That(Assert.Throws<TargetInvocationException>(() => method.Invoke(null, [null, Array.CreateInstance(element, 0)]))!.InnerException,
                    Is.TypeOf<NullReferenceException>());
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void APrivateElementInAnotherScopeCannotBeNamedByTheFrameworkHelper(bool write)
    {
        var fixture = new Fixture(true, write);
        Assert.That(() => IlGenerator.GenerateIl(fixture.Context, fixture.Method),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("inaccessible field storage"));
    }

    private sealed class Fixture
    {
        internal readonly AssemblyDefinition Assembly;
        internal readonly MethodAnalysisContext Context;
        internal readonly MethodDefinition Method;
        internal readonly ConcreteGenericFieldAnalysisContext Field;

        internal Fixture(bool unrelated, bool write)
        {
            var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
            var outer = new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly, "Tests", "Outer", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var hidden = outer.InjectNestedType("Hidden", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate);
            var listDeclaration = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.Collections.Generic.List`1")!;
            var list = new GenericInstanceTypeAnalysisContext(listDeclaration, [hidden]);
            Field = new ConcreteGenericFieldAnalysisContext(listDeclaration.Fields.Single(field => field.Name == "_items"), list);
            Assembly = new AssemblyDefinition("NestedFrameworkFields" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
            var module = new ModuleDefinition("NestedFrameworkFields.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); Assembly.Modules.Add(module);
            FrameworkReferenceFieldEmitter.Prepare(module);
            var emittedOuter = new TypeDefinition("Tests", "Outer", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(emittedOuter); outer.PutExtraData("AsmResolverType", emittedOuter);
            var emittedHidden = new TypeDefinition("", "Hidden", A.TypeAttributes.NestedPrivate, module.CorLibTypeFactory.Object.Type); emittedOuter.NestedTypes.Add(emittedHidden); hidden.PutExtraData("AsmResolverType", emittedHidden);
            var caller = unrelated ? new TypeDefinition("Tests", "Other", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type) : emittedOuter;
            if (unrelated) module.TopLevelTypes.Add(caller);
            var receiver = new LocalVariable("receiver", new Register(null, "rcx"), list) { ParameterIndex = 0 };
            var value = new LocalVariable("value", new Register(null, "rdx"), Field.FieldType) { ParameterIndex = 1 };
            var prior = new LocalVariable("prior", new Register(null, "rax"), Field.FieldType);
            var access = new FieldReference(Field, receiver, Field.Offset);
            Context = new InjectedMethodAnalysisContext(outer, "Run", Field.FieldType, MethodAttributes.Private | MethodAttributes.Static, [list, Field.FieldType])
            {
                Locals = [receiver, value, prior], ParameterLocals = [receiver, value],
                ControlFlowGraph = new ISILControlFlowGraph(write
                    ? [new Instruction(0, OpCode.Move, prior, access), new Instruction(1, OpCode.Move, access, value), new Instruction(2, OpCode.Return, prior)]
                    : [new Instruction(0, OpCode.Move, prior, access), new Instruction(1, OpCode.Return, prior)]),
            };
            Method = new MethodDefinition("Run", A.MethodAttributes.Private | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(Field.FieldType.ToTypeSignature(), [list.ToTypeSignature(), Field.FieldType.ToTypeSignature()])); caller.Methods.Add(Method);
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeField(IntPtr receiver, long value);
}
