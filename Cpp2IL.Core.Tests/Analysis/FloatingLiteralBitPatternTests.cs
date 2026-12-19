using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using IlAttributes = AsmResolver.PE.DotNet.Metadata.Tables;
using Reflection = System.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

public class FloatingLiteralBitPatternTests
{
    private ApplicationAnalysisContext app = null!;

    [OneTimeSetUp]
    public void Setup()
    {
        app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void LiteralBitsAndDivisionMatchNativeCodeAndUnmodifiedRecompiledCSharp(bool wide, bool divide)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires an x64 Linux or Windows CPU.");
        ulong[] bits = wide ? [0, 0x8000000000000000, 1, 0x8000000000000001, 0x3ff0000000000000, 0x7fefffffffffffff,
                0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0xfff8123456789abc, 0x7ff0123456789abc, 0xfff0123456789abc]
            : [0, 0x80000000, 1, 0x80000001, 0x3f800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc12345, 0xffc12345, 0x7f812345, 0xff812345];
        var assembly = new AssemblyDefinition("FloatingLiteralBits" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("FloatingLiteralBits.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Calls", IlAttributes.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var scalar = wide ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
        var signature = wide ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        foreach (var value in bits)
        {
            var literal = wide ? (IOperand)new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)value)))
                : new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)value)));
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, Name(value), scalar,
                Reflection.MethodAttributes.Public | Reflection.MethodAttributes.Static, divide ? [scalar] : []);
            if (divide)
            {
                var first = new LocalVariable("first", new Register(null, "xmm0"), scalar) { ParameterIndex = 0 };
                var result = new LocalVariable("result", new Register(null, "xmm0", 1), scalar);
                context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Divide, result, first, literal), new Instruction(1, OpCode.Return, result)]);
                context.ParameterLocals.Add(first);
            }
            else context.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return, literal)]);
            var method = new MethodDefinition(Name(value), IlAttributes.MethodAttributes.Public | IlAttributes.MethodAttributes.Static,
                MethodSignature.CreateStatic(signature, divide ? [signature] : [])); owner.Methods.Add(method);
            IlGenerator.GenerateIl(context, method);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        }
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var images = new[] { binary, NativeReturnBufferMethodTests.Recompile(binary) }.Select(Reflection.Assembly.Load).ToArray();
        foreach (var value in bits)
        {
            var program = new List<byte>();
            program.AddRange(Convert.FromHexString(wide ? "48b8" : "b8"));
            program.AddRange(wide ? BitConverter.GetBytes(value) : BitConverter.GetBytes(unchecked((uint)value)));
            program.AddRange(Convert.FromHexString(wide ? divide ? "66480f6ec8f20f5ec1" : "66480f6ec0" : divide ? "660f6ec8f30f5ec1" : "660f6ec0"));
            program.Add(0xc3);
            using var cpu = new X86PointerMemoryTests.NativeProgram(program.ToArray());
            foreach (var image in images)
            {
                var method = image.GetType("Tests.Calls")!.GetMethod(Name(value))!;
                if (!divide)
                {
                    var expected = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits(Marshal.GetDelegateForFunctionPointer<DoubleReturn>(cpu.Address)()))
                        : unchecked((uint)BitConverter.SingleToInt32Bits(Marshal.GetDelegateForFunctionPointer<SingleReturn>(cpu.Address)()));
                    Assert.That(expected, Is.EqualTo(value), "native fixture must preserve every literal bit");
                    Assert.That(Bits(method.Invoke(null, null)!), Is.EqualTo(expected), $"{wide}/{value:X16}/{image.GetName().Name}");
                }
                else
                {
                    foreach (var input in bits)
                    {
                        object argument = wide ? BitConverter.Int64BitsToDouble(unchecked((long)input))
                            : (object)BitConverter.Int32BitsToSingle(unchecked((int)input));
                        var expected = wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits(Marshal.GetDelegateForFunctionPointer<DoubleDivision>(cpu.Address)((double)argument)))
                            : unchecked((uint)BitConverter.SingleToInt32Bits(Marshal.GetDelegateForFunctionPointer<SingleDivision>(cpu.Address)((float)argument)));
                        Assert.That(Bits(method.Invoke(null, [argument])!), Is.EqualTo(expected), $"{wide}/{value:X16}/{input:X16}/{image.GetName().Name}");
                    }
                }
            }
        }
        ulong Bits(object result) => wide ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result)) : unchecked((uint)BitConverter.SingleToInt32Bits((float)result));
        static string Name(ulong value) => "Run" + value.ToString("X16");
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float SingleReturn();
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double DoubleReturn();
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate float SingleDivision(float value);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate double DoubleDivision(double value);
}
