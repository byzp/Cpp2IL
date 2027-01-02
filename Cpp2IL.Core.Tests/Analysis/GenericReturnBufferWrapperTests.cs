using System;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using R = System.Reflection;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericReturnBufferWrapperTests
{
    [TestCase(false, false, 1)]
    [TestCase(false, true, 1)]
    [TestCase(true, false, 1)]
    [TestCase(true, true, 1)]
    [TestCase(false, false, 2)]
    [TestCase(false, true, 2)]
    [TestCase(true, false, 2)]
    [TestCase(true, true, 2)]
    public void GenericOwnersKeepNativeBufferWritesWhenTheirValueApiIsRecompiled(bool instance, bool genericMethod, int arity)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native x64 execution");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("GenericBuffer" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("GenericBuffer.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(value); vector.PutExtraData("AsmResolverType", value);
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        foreach (var field in fields)
        {
            var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var context = app.AssembliesByName["Assembly-CSharp"].InjectType("Tests", "Calls`" + arity,
            app.SystemTypes.SystemObjectType, R.TypeAttributes.Public);
        var owner = new TypeDefinition("Tests", context.Name, A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner); context.PutExtraData("AsmResolverType", owner);
        for (var index = 0; index < arity; index++)
        {
            var name = "T" + index;
            var constraints = index == 0 ? R.GenericParameterAttributes.ReferenceTypeConstraint : R.GenericParameterAttributes.None;
            context.GenericParameters.Add(new GenericParameterTypeAnalysisContext(name, index,
                LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, constraints, context));
            owner.GenericParameters.Add(new GenericParameter(name, (A.GenericParameterAttributes)constraints));
        }
        var target = context.InjectMethodContext("Get", vector, R.MethodAttributes.Public
            | (instance ? 0 : R.MethodAttributes.Static), app.SystemTypes.SystemInt32Type);
        if (genericMethod)
            target.GenericParameters.Add(new GenericParameterTypeAnalysisContext("U", 0,
                LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR, R.GenericParameterAttributes.ReferenceTypeConstraint, target));
        var signature = instance
            ? MethodSignature.CreateInstance(value.ToTypeSignature(), genericMethod ? 1 : 0, [module.CorLibTypeFactory.Int32])
            : MethodSignature.CreateStatic(value.ToTypeSignature(), genericMethod ? 1 : 0, [module.CorLibTypeFactory.Int32]);
        var method = new MethodDefinition("Get", A.MethodAttributes.Public | (instance ? 0 : A.MethodAttributes.Static), signature);
        if (genericMethod) method.GenericParameters.Add(new GenericParameter("U", A.GenericParameterAttributes.ReferenceTypeConstraint));
        owner.Methods.Add(method); target.PutExtraData("AsmResolverMethod", method);
        var bytes = Convert.FromHexString(instance
            ? "448901c7410400000040c74108000040404889c8c3"
            : "8911c7410400000040c74108000040404889c8c3");
        NativeReturnBufferMethodTests.Lift(target, bytes); IlGenerator.GenerateIl(target, method);
        Assert.That(target.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(target.AnalysisWarnings, Is.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeReturnBufferMethodTests.Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(bytes);
        var nativeStatic = instance ? null : Marshal.GetDelegateForFunctionPointer<StaticEntry>(cpu.Address);
        var nativeInstance = instance ? Marshal.GetDelegateForFunctionPointer<InstanceEntry>(cpu.Address) : null;
        var storage = Marshal.AllocHGlobal(12);
        try
        {
            foreach (var binary in new[] { image, rebuilt })
            {
                var loaded = R.Assembly.Load(binary);
                var typeArguments = arity == 1 ? new[] { typeof(string) } : new[] { typeof(string), typeof(int) };
                var closed = loaded.GetType("Tests.Calls`" + arity)!.MakeGenericType(typeArguments);
                var receiver = instance ? System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(closed) : null;
                var entry = closed.GetMethod("Get")!;
                if (genericMethod) entry = entry.MakeGenericMethod(typeof(object));
                foreach (var seed in new[] { 0, -1, int.MinValue, int.MaxValue, 0x3f800000, 0x7fc01234 })
                {
                    var address = instance ? nativeInstance!(storage, IntPtr.Zero, seed) : nativeStatic!(storage, seed);
                    Assert.That(address, Is.EqualTo(storage));
                    var actual = entry.Invoke(receiver, [seed])!;
                    for (var index = 0; index < fields.Length; index++)
                        Assert.That(BitConverter.SingleToInt32Bits((float)actual.GetType().GetField(fields[index].Name)!.GetValue(actual)!),
                            Is.EqualTo(Marshal.ReadInt32(storage, index * 4)), fields[index].Name);
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    private delegate IntPtr StaticEntry(IntPtr buffer, int seed);
    private delegate IntPtr InstanceEntry(IntPtr buffer, IntPtr receiver, int seed);
}
