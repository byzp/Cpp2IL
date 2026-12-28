using System;
using System.Collections.Generic;
using System.IO;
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
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using LibCpp2IL;
using LibCpp2IL.BinaryStructures;
using LibCpp2IL.PE;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeGenericPropertyFieldReadsTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2022Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        // The small image strips these unused closed getters. Install three
        // synthetic registrations in this test's in-memory PE/model, then run
        // the production registration, byte, field and method-contract proofs.
        Install("System.Collections.Generic.List`1+Enumerator", "get_Current", 1, "488B4110C3");
        Install("System.Collections.Generic.Dictionary`2+Enumerator", "get_Current", 2, "0F104210488BC10F1101C3");
        Install("System.Collections.Generic.KeyValuePair`2", "get_Value", 2, "488B4108C3");

        void Install(string typeName, string methodName, int count, string hex)
        {
            var method = app.AssembliesByName["mscorlib"].GetTypeByFullName(typeName)!.Methods.Single(method => method.Name == methodName);
            var seed = app.ConcreteGenericMethodsByRef.Values.First(candidate => candidate.TypeGenericParameters.Count == count
                && candidate.MethodGenericParameters.Count == 0 && candidate.TypeGenericParameters.All(type => ReferenceEquals(type, app.SystemTypes.SystemObjectType)));
            var index = app.Metadata.genericMethodTables.First(table => ReferenceEquals(app.Binary.GetRegisteredGenericMethod(table.GenericMethodIndex), seed.MethodRef)).GenericMethodIndex;
            var spec = (Il2CppMethodSpec)typeof(object).GetMethod("MemberwiseClone", BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(app.Metadata.GetMethodSpec(index), null)!;
            spec.methodDefinitionIndex = method.Definition!.MethodIndex;
            var pe = (PE)app.Binary; var bytes = Convert.FromHexString(hex);
            var raw = (byte[])typeof(PE).GetField("raw", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(pe)!;
            var used = app.Binary.ConcreteGenericMethods.Values.SelectMany(value => value).Select(value => value.GenericVariantPtr).ToHashSet();
            var address = app.MethodsByAddress.Keys.First(address => address != 0 && !used.Contains(address)
                && pe.GetRuntimeFunctionRange(address) is { } range && range.Start == address && range.End - address >= (ulong)bytes.Length
                && pe.IsExceptionHandlerFree(address) && pe.TryReadReadOnlyUnrelocatedBytes(address, bytes.Length + 32, out _));
            bytes.CopyTo(raw, checked((int)pe.MapVirtualAddressToRaw(address)));
            var registration = new Cpp2IlMethodRef(spec) { GenericVariantPtr = address };
            app.Binary.ConcreteGenericMethods[method.Definition] = [registration];
            app.ConcreteGenericMethodsByRef.Add(registration, new ConcreteGenericMethodAnalysisContext(registration, app));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ClosedGettersPreserveNativeCurrentCopiesAndReferenceIdentityThroughCSharp(bool dictionary)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires an x64 host.");
        var plan = Plan(dictionary);
        var assembly = new AssemblyDefinition("GenericGetter" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("GenericGetter.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var whole = Emit("Whole", false, false);
        Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, whole), Is.Not.Null);
        if (dictionary) Emit("Value", true, false);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        using var wholeCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(dictionary ? "0F104210488BC10F1101C3" : "488B4110C3"));
        using var valueCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488B4118C3"));
        var nativeWhole = Marshal.GetDelegateForFunctionPointer<NativeGet>(wholeCpu.Address);
        var nativeValue = Marshal.GetDelegateForFunctionPointer<NativeGet>(valueCpu.Address);
        var input = Marshal.AllocHGlobal(64); var output = Marshal.AllocHGlobal(64);
        try
        {
            foreach (var binary in new[] { image, Recompile(image) })
            {
                var calls = System.Reflection.Assembly.Load(binary).GetType("Tests.Calls")!;
                object?[] values = [null, new object(), new string('x', 3), new string('x', 3)];
                foreach (var first in Enumerable.Range(0, values.Length))
                foreach (var second in Enumerable.Range(0, values.Length))
                {
                    object enumerator = dictionary ? new Dictionary<object, object>().GetEnumerator() : new List<object>().GetEnumerator();
                    var current = dictionary ? (object)new KeyValuePair<object?, object?>(values[first], values[second]) : values[first];
                    enumerator.GetType().GetField("_current", BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(enumerator, current);
                    var seed = Enumerable.Range(0, 64).Select(index => (byte)(index * 19 + 3)).ToArray();
                    Marshal.Copy(seed, 0, input, seed.Length); Marshal.Copy(seed, 0, output, seed.Length);
                    Marshal.WriteInt64(input, 16, first); Marshal.WriteInt64(input, 24, second);
                    GC.Collect(2, GCCollectionMode.Forced, true, true);
                    var actual = calls.GetMethod("Whole")!.Invoke(null, [enumerator]);
                    if (dictionary)
                    {
                        Assert.That(nativeWhole(output, input), Is.EqualTo(output));
                        var pair = (KeyValuePair<object?, object?>)actual!;
                        Assert.That(pair.Key, Is.SameAs(values[Marshal.ReadInt32(output)]));
                        Assert.That(pair.Value, Is.SameAs(values[Marshal.ReadInt32(output, 8)]));
                        var projected = calls.GetMethod("Value")!.Invoke(null, [enumerator]);
                        Assert.That(projected, Is.SameAs(values[(int)nativeValue(input, 0)]));
                        var after = new byte[64]; Marshal.Copy(output, after, 0, after.Length);
                        BitConverter.GetBytes((long)first).CopyTo(seed, 0); BitConverter.GetBytes((long)second).CopyTo(seed, 8);
                        Assert.That(after, Is.EqualTo(seed));
                    }
                    else Assert.That(actual, Is.SameAs(values[(int)nativeWhole(input, 0)]));
                    GC.KeepAlive(values); GC.KeepAlive(enumerator);
                }
            }
        }
        finally { Marshal.FreeHGlobal(input); Marshal.FreeHGlobal(output); }

        MethodDefinition Emit(string name, bool projection, bool address)
        {
            var receiver = new LocalVariable("enumerator", new Register(null, "enumerator"), new ByRefTypeAnalysisContext(plan.Enumerator)) { ParameterIndex = 0 };
            var resultType = projection ? app.SystemTypes.SystemObjectType : plan.Current.FieldType;
            var result = new LocalVariable("result", new Register(null, "result"), address ? new ByRefTypeAnalysisContext(resultType) : resultType);
            FieldAnalysisContext field = projection ? NativeScalarFieldAccessAnalysisContext.CreateSlice(plan.Current, new MemoryOperand { WidthBits = 64 }, 8) : plan.Current;
            IOperand source = new FieldReference(field, receiver, field.Offset); if (address) source = new AddressOf(source);
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, name, result.Type!, MethodAttributes.Public | MethodAttributes.Static,
                [receiver.Type!]) { Locals = [receiver, result], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph(
                    [new Instruction(0, OpCode.Move, result, source), new Instruction(1, OpCode.Return, result)]) };
            var emitted = new MethodDefinition(name, A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(result.Type!.ToTypeSignature(), [receiver.Type!.ToTypeSignature()])); owner.Methods.Add(emitted);
            var baseGetter = plan.Enumerator.GenericType.Methods.Single(method => method.Name == "get_Current");
            var resolved = RuntimeGenericMethodResolution.Resolve(baseGetter, plan.Enumerator.GenericArguments.ToArray(), [], true);
            Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, emitted), Is.Not.Null,
                "initialized=" + app.HasFinishedInitializing + "; resolved=" + resolved?.FullNameWithSignature + " @" + resolved?.UnderlyingPointer.ToString("X")
                + "; property=" + string.Join(';', plan.Enumerator.GenericType.Properties.Select(property => property.Name + ":" + property.Getter?.Name)));
            IlGenerator.GenerateIlDirect(context, emitted);
            Assert.That(context.AnalysisWarnings, Is.Empty); Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
            return emitted;
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void GetterCopiesCannotExposeMutablePrivateStorage(bool projection)
    {
        var plan = Plan(true);
        var receiver = new LocalVariable("enumerator", new Register(null, "enumerator"), new ByRefTypeAnalysisContext(plan.Enumerator)) { ParameterIndex = 0 };
        FieldAnalysisContext field = projection ? NativeScalarFieldAccessAnalysisContext.CreateSlice(plan.Current, new MemoryOperand { WidthBits = 64 }, 8) : plan.Current;
        var resultType = new ByRefTypeAnalysisContext(projection ? app.SystemTypes.SystemObjectType : plan.Current.FieldType);
        var result = new LocalVariable("result", new Register(null, "result"), resultType);
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Address", resultType, MethodAttributes.Public | MethodAttributes.Static,
            [receiver.Type!]) { Locals = [receiver, result], ParameterLocals = [receiver], ControlFlowGraph = new ISILControlFlowGraph(
                [new Instruction(0, OpCode.Move, result, new AddressOf(new FieldReference(field, receiver, field.Offset))), new Instruction(1, OpCode.Return, result)]) };
        var module = new ModuleDefinition("Address.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var emitted = new MethodDefinition("Address", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(resultType.ToTypeSignature(), [receiver.Type!.ToTypeSignature()])); owner.Methods.Add(emitted);
        Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, emitted), Is.Not.Null);
        Assert.Throws<DecompilerException>(() => IlGenerator.GenerateIlDirect(context, emitted));
    }

    [TestCase("overridable")]
    [TestCase("synchronized")]
    [TestCase("wrong field offset")]
    public void OnlyTheExactClosedGetterContractCanForwardAFieldRead(string reason)
    {
        var plan = Plan(true);
        var module = new ModuleDefinition("Contract.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var caller = new MethodDefinition("Call", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)); owner.Methods.Add(caller);
        var getter = plan.Enumerator.GenericType.Methods.Single(method => method.Name == "get_Current");
        Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, caller), Is.Not.Null);
        var attributes = getter.OverrideAttributes; var implementation = getter.OverrideImplAttributes; var offset = plan.Current.OverrideOffset;
        try
        {
            if (reason == "overridable") getter.Attributes &= ~MethodAttributes.Final;
            if (reason == "synchronized") getter.ImplAttributes |= MethodImplAttributes.Synchronized;
            if (reason == "wrong field offset") plan.Current.OverrideOffset = 8;
            Assert.That(NativePropertyFieldReads.FindGetter(plan.Current, caller), Is.Null);
        }
        finally { getter.OverrideAttributes = attributes; getter.OverrideImplAttributes = implementation; plan.Current.OverrideOffset = offset; }
    }

    private NativeCollectionEnumeratorInitialization.Initialization Plan(bool dictionary)
    {
        var definition = app.AssembliesByName["mscorlib"].GetTypeByFullName(dictionary
            ? "System.Collections.Generic.Dictionary`2+Enumerator" : "System.Collections.Generic.List`1+Enumerator")!;
        var type = new GenericInstanceTypeAnalysisContext(definition, dictionary
            ? [app.SystemTypes.SystemObjectType, app.SystemTypes.SystemObjectType] : [app.SystemTypes.SystemObjectType]);
        var plan = NativeCollectionEnumeratorInitialization.Layout(type); Assert.That(plan, Is.Not.Null); return plan!;
    }

    private static byte[] Recompile(byte[] binary)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("GenericGetter.dll", false, ".NETCoreApp,Version=v10.0"); resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("GenericGetter.dll", new MemoryStream(binary));
        var source = new CSharpDecompiler(pe, resolver, new DecompilerSettings { ThrowOnAssemblyResolveErrors = false }).DecompileWholeModuleAsString();
        Assert.That(source, Does.Contain(".Current").And.Not.Contain("_current").And.Not.Contain("_dictionary"));
        var compilation = CSharpCompilation.Create("GenericGetterSource" + Guid.NewGuid().ToString("N"), [CSharpSyntaxTree.ParseText(source)],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll", "System.Collections.dll" }.Select(file => MetadataReference.CreateFromFile(Path.Combine(runtime, file))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true));
        using var output = new MemoryStream(); var result = compilation.Emit(output);
        Assert.That(result.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, result.Diagnostics)); return output.ToArray();
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate nint NativeGet(nint first, nint second);
}
