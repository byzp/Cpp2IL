using System;
using System.IO;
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
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;
using Native = Iced.Intel;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarFloatingBitwiseBufferTests
{
    [TestCase(false, true)]
    [TestCase(true, true)]
    [TestCase(false, false)]
    [TestCase(true, false)]
    public void BitwiseResultsKeepEveryUnwrittenBufferByteAndOriginalBit(bool wide, bool complete)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires Linux x64 native execution.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var fields = vector.Fields.Where(field => !field.IsStatic).OrderBy(field => field.Offset).ToArray();
        var assembly = new AssemblyDefinition("FloatingBuffer" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FloatingBuffer.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", IlAttributes.TypeAttributes.Public | IlAttributes.TypeAttributes.SequentialLayout | IlAttributes.TypeAttributes.Sealed,
            new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType")); module.TopLevelTypes.Add(value);
        vector.PutExtraData("AsmResolverType", value);
        foreach (var field in fields)
        {
            var member = new FieldDefinition(field.Name, IlAttributes.FieldAttributes.Public, module.CorLibTypeFactory.Single);
            value.Fields.Add(member); field.PutExtraData("AsmResolverField", member);
        }
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var signature = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", vector,
            Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, [scalar, scalar]);
        var definition = new MethodDefinition("Run", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(value.ToTypeSignature(), [signature, signature])); owner.Methods.Add(definition); context.PutExtraData("AsmResolverMethod", definition);
        var program = Convert.FromHexString((wide ? "660f54caf20f1109" : "0f54caf30f1109c7410400000000")
            + (complete ? "c7410800000000" : "") + "4889c8c3");
        NativeReturnBufferMethodTests.Lift(context, program);
        IlGenerator.GenerateIl(context, definition);
        if (complete) Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        else Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Has.Some.Contains("unproven buffer initialization"));
        Assert.That(context.AnalysisWarnings, Is.Empty);
        var helper = NativeReturnBufferMethods.GetDefinition(context);
        var seeded = new MethodDefinition("Seeded", IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [value.ToTypeSignature().MakeByReferenceType(), signature, signature])); owner.Methods.Add(seeded);
        seeded.CilMethodBody = new CilMethodBody();
        seeded.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); seeded.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        seeded.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_2); seeded.CilMethodBody.Instructions.Add(CilOpCodes.Call, helper);
        seeded.CilMethodBody.Instructions.Add(CilOpCodes.Pop); seeded.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(Reflection.Assembly.Load).ToArray();
        // SysV XMM0/XMM1 -> Windows XMM1/XMM2; the existing bridge supplies RCX.
        using var cpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("0f28d10f28c8").Concat(program).ToArray());
        var nativeSingle = wide ? null : Marshal.GetDelegateForFunctionPointer<Single>(cpu.Address);
        var nativeDouble = wide ? Marshal.GetDelegateForFunctionPointer<Double>(cpu.Address) : null;
        ulong[] bits = wide ? [0, 0x8000000000000000, 1, 0x3ff0000000000000, 0xbff0000000000000, 0x7fefffffffffffff,
                0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0x7ff0123456789abc]
            : [0, 0x80000000, 1, 0x3f800000, 0xbf800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345];
        var memory = Marshal.AllocHGlobal(16);
        try
        {
            foreach (var numerator in bits) foreach (var denominator in bits)
            {
                int[] seed = [0x12345678, unchecked((int)0x7fc54321), unchecked((int)0xff800000)];
                for (var index = 0; index < 3; index++) Marshal.WriteInt32(memory, index * 4, seed[index]);
                object first = wide ? BitConverter.Int64BitsToDouble(unchecked((long)numerator)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)numerator));
                object second = wide ? BitConverter.Int64BitsToDouble(unchecked((long)denominator)) : (object)BitConverter.Int32BitsToSingle(unchecked((int)denominator));
                if (wide) nativeDouble!((double)first, (double)second, memory); else nativeSingle!((float)first, (float)second, memory);
                foreach (var image in images)
                {
                    var type = image.GetType("Tests.Value")!; var calls = image.GetType("Tests.Calls")!;
                    var buffer = Activator.CreateInstance(type)!;
                    for (var index = 0; index < 3; index++) type.GetField(fields[index].Name)!.SetValue(buffer, BitConverter.Int32BitsToSingle(seed[index]));
                    object[] arguments = [buffer, first, second]; calls.GetMethod("Seeded")!.Invoke(null, arguments);
                    Check(arguments[0]);
                    if (complete) Check(calls.GetMethod("Run")!.Invoke(null, [first, second])!);
                    void Check(object result)
                    {
                        for (var index = 0; index < 3; index++)
                            Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField(fields[index].Name)!.GetValue(result)!), Is.EqualTo(Marshal.ReadInt32(memory, index * 4)));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void Single(float first, float second, IntPtr buffer);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate void Double(double first, double second, IntPtr buffer);
}
