using System;
using System.Runtime.InteropServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Isil;

public unsafe class X86PointerDifferenceTests
{
    private const string Delta = "48 8b c1 48 2b c2 c3";
    // The IFix index calculation uses a signed high product and truncation by 12.
    private const string Index12 = "48 8b c1 48 2b c2 4c 8b c0 48 b8 ab aa aa aa aa aa aa 2a 49 f7 e8 48 d1 fa 48 8b c2 48 c1 ea 3f 48 03 c2 c3";

    [TestCase("System.Byte")]
    [TestCase("System.Int32")]
    [TestCase("System.Int64")]
    public void PointerDifferencesAndIFixIndicesMatchNativeCpuAndUnchangedCSharp(string elementName)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native pointer comparison requires x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var pointer = new PointerTypeAnalysisContext(app.AssembliesByName["mscorlib"].GetTypeByFullName(elementName)!);
        var types = X86PointerMemoryTests.Compile(app, [("Delta", Delta), ("Index12", Index12)], app.SystemTypes.SystemInt64Type, pointer, pointer, recoverIntegerSlices: true);
        foreach (var (name, code) in new[] { ("Delta", Delta), ("Index12", Index12) })
        {
            using var program = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString(code.Replace(" ", "")));
            var native = Marshal.GetDelegateForFunctionPointer<Difference>(program.Address);
            foreach (var type in types)
            {
                var recovered = type.GetMethod(name)!;
                var parameters = recovered.GetParameters();
                foreach (var left in Addresses)
                foreach (var right in Addresses)
                {
                    var bytes = unchecked((long)(left - right));
                    var expected = name == "Delta" ? bytes : bytes / 12;
                    Assert.That(native((void*)left, (void*)right, 0), Is.EqualTo(expected));
                    Assert.That(recovered.Invoke(null, [System.Reflection.Pointer.Box((void*)left, parameters[0].ParameterType),
                        System.Reflection.Pointer.Box((void*)right, parameters[1].ParameterType), 0L]),
                        Is.EqualTo(expected), $"{elementName}/{name}/{left:X}/{right:X}");
                }
            }
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AByteDifferenceReceivesTheNativeIntegerWidthBeforeFurtherUse(bool bits32)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var original = app.Binary.is32Bit;
        try
        {
            app.Binary.is32Bit = bits32;
            var pointer = new PointerTypeAnalysisContext(app.SystemTypes.SystemByteType);
            var left = new LocalVariable("left", new Register(null, "left"), pointer) { ParameterIndex = 0 };
            var right = new LocalVariable("right", new Register(null, "right"), pointer) { ParameterIndex = 1 };
            var bytes = new LocalVariable("bytes", new Register(null, "bytes"));
            var difference = new Instruction(0, OpCode.Subtract, bytes, left, right);
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Difference", app.SystemTypes.SystemVoidType,
                System.Reflection.MethodAttributes.Static, [pointer, pointer])
            { Locals = [left, right, bytes], ParameterLocals = [left, right], ControlFlowGraph = new ISILControlFlowGraph([difference, new Instruction(1, OpCode.Return)]) };
            LocalVariables.ResolveTypesAndFields(context);
            Assert.That(bytes.Type, Is.SameAs(bits32 ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemInt64Type));
        }
        finally { app.Binary.is32Bit = original; }
    }

    private static readonly ulong[] Addresses = [0, 1, 11, 12, 13, uint.MaxValue, 1UL << 32, 0x123456789abcdef0, 1UL << 63, ulong.MaxValue];
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long Difference(void* left, void* right, long unused);
}
