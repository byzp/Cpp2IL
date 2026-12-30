using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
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
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public unsafe class SimdScalarVectorLaneTests
{
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private delegate int NativeCompare(IntPtr left, IntPtr right);

    [TestCase(32, false)]
    [TestCase(32, true)]
    [TestCase(64, false)]
    [TestCase(64, true)]
    [TestCase(32, false, true)]
    [TestCase(32, true, true)]
    [TestCase(64, false, true)]
    [TestCase(64, true, true)]
    [TestCase(32, false, false, true)]
    [TestCase(32, true, false, true)]
    [TestCase(64, false, false, true)]
    [TestCase(64, true, false, true)]
    public void FloatingComparisonsConsumeOnlyTheLowLaneOfCompleteRegisterValues(int width, bool unordered, bool integerCarrier = false, bool stackOperand = false)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var values = width == 32
            ? new ulong[] { 0, 0x80000000, 1, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC12345, 0x7F812345, uint.MaxValue }
            : new ulong[] { 0, 0x8000000000000000, 1, 0x3FF0000000000000, 0xBFF0000000000000,
                0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8123456789ABC, 0x7FF0123456789ABC, ulong.MaxValue };
        var storage = Marshal.AllocHGlobal(48);
        try
        {
            for (var condition = 0; condition < 16; condition++)
            {
                // Both full vector stores keep the complete register values
                // live, as in a wide field copy followed by a scalar compare.
                var prefix = stackOperand ? "4883EC280F1001488B0248894424200F1101"
                    : integerCarrier ? "F30F7E01F30F7E0A660FD601660FD60A" : "0F10010F100A0F11010F110A";
                var program = Convert.FromHexString(prefix + (width == 64 ? "66" : "")
                    + (unordered ? "0F2E" : "0F2F") + (stackOperand ? "442420" : "C1")
                    + "0F" + (0x90 + condition).ToString("X2") + "C00FB6C0" + (stackOperand ? "4883C428" : "") + "C3");
                var image = CompileProgram(app, program, integerResult: true);
                using var cpu = new X86PointerMemoryTests.NativeProgram(program);
                var native = Marshal.GetDelegateForFunctionPointer<NativeCompare>(cpu.Address);
                foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var loaded = Assembly.Load(binary); var pointer = loaded.GetType("Tests.Value")!.MakePointerType();
                    var method = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    foreach (var left in values)
                    foreach (var right in values)
                    {
                        var before = Enumerable.Range(0, 48).Select(index => (byte)(index * 37 + condition)).ToArray();
                        BitConverter.GetBytes(left).CopyTo(before, 0); BitConverter.GetBytes(right).CopyTo(before, 16);
                        if (width == 32)
                        {
                            BitConverter.GetBytes(0x7F812345u).CopyTo(before, 4);
                            BitConverter.GetBytes(0xFFC54321u).CopyTo(before, 20);
                        }
                        Marshal.Copy(before, 0, storage, before.Length);
                        var expected = native(storage, storage + 16);
                        var actual = method.Invoke(null, [Pointer.Box((void*)storage, pointer), Pointer.Box((void*)(storage + 16), pointer)]);
                        Assert.That(actual, Is.EqualTo(expected), $"{width}, unordered={unordered}, cc={condition}, {left:X16}, {right:X16}");
                        var after = new byte[48]; Marshal.Copy(storage, after, 0, after.Length);
                        Assert.That(after, Is.EqualTo(before), "The comparison and identical wide copies must preserve every byte.");
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(storage); }
    }

    [TestCase("0f1102")]
    [TestCase("f30f58c1")]
    [TestCase("0f10010fc6c0e40f11024883c428c3", true)]
    public void ScalarCallReturnsCannotRestoreClobberedLanes(string suffix, bool skipDefinition = false)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var prefix = Convert.FromHexString("4883ec280f10010f100a0fc6c0e4");
        var program = prefix.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - prefix.Length - 5))
            .Concat(Convert.FromHexString(skipDefinition ? "eb03" + suffix : suffix + "4883c428c3")).ToArray();
        try
        {
            Assert.That(() => CompileProgram(app, program, "System.Single"), Throws.TypeOf<DecompilerException>());
        }
        finally { app.MethodsByAddress.Remove(256); }
    }

    [TestCase(32, false)]
    [TestCase(32, true)]
    [TestCase(64, false)]
    [TestCase(64, true)]
    public void IndependentZeroVectorBranchesKeepEveryFloatingComparisonCondition(int width, bool unordered)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var values = width == 32 ? new ulong[] { 0, 0x80000000, 1, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC12345, 0x7F812345 }
            : new ulong[] { 0, 0x8000000000000000, 1, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8123456789ABC, 0x7FF0123456789ABC };
        var memory = Marshal.AllocHGlobal(48);
        try
        {
            for (var condition = 0; condition < 16; condition++)
            {
                var program = Convert.FromHexString("0F10010F1101837A0C0075050F57C9EB030F57C9" + (width == 64 ? "66" : "")
                    + (unordered ? "0F2EC1" : "0F2FC1") + "0F" + (0x90 + condition).ToString("X2") + "C00FB6C0C3");
                var image = CompileProgram(app, program, integerResult: true);
                using var cpu = new X86PointerMemoryTests.NativeProgram(program);
                var native = Marshal.GetDelegateForFunctionPointer<NativeCompare>(cpu.Address);
                foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var assembly = Assembly.Load(binary); var pointer = assembly.GetType("Tests.Value")!.MakePointerType();
                    var run = assembly.GetType("Tests.Calls")!.GetMethod("Run")!;
                    foreach (var value in values) foreach (var branch in new[] { 0, 1 })
                    {
                        var before = Enumerable.Range(0, 48).Select(index => (byte)(index * 37 + condition)).ToArray();
                        BitConverter.GetBytes(value).CopyTo(before, 0); BitConverter.GetBytes(branch).CopyTo(before, 28);
                        Marshal.Copy(before, 0, memory, before.Length);
                        var expected = native(memory, memory + 16);
                        Assert.That(run.Invoke(null, [Pointer.Box((void*)memory, pointer), Pointer.Box((void*)(memory + 16), pointer)]), Is.EqualTo(expected));
                        var after = new byte[48]; Marshal.Copy(memory, after, 0, after.Length);
                        Assert.That(after, Is.EqualTo(before));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase(32, false)]
    [TestCase(32, true)]
    [TestCase(64, false)]
    [TestCase(64, true)]
    [TestCase(32, false, false)]
    [TestCase(64, true, false)]
    public void ChainedZeroVectorBranchesKeepNativeFlags(int width, bool unordered, bool uniform = true)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var values = width == 32 ? new ulong[] { 0, 0x80000000, 1, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC12345, 0x7F812345 }
            : new ulong[] { 0, 0x8000000000000000, 1, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8123456789ABC, 0x7FF0123456789ABC };
        var memory = Marshal.AllocHGlobal(48);
        try
        {
            for (var condition = 0; condition < 16; condition++)
            {
                var program = new List<byte>(Convert.FromHexString("0F10010F57D2"));
                for (var level = 0; level < 12; level++)
                    program.AddRange(Convert.FromHexString("F642" + level.ToString("X2") + "0174050F28" + (uniform ? "CA" : "C8") + "EB030F57C90F28D1"));
                program.AddRange(Convert.FromHexString((width == 64 ? "66" : "") + (unordered ? "0F2EC2" : "0F2FC2")
                    + "0F" + (0x90 + condition).ToString("X2") + "C00FB6C0C3"));
                var image = CompileProgram(app, program.ToArray(), integerResult: true);
                using var cpu = new X86PointerMemoryTests.NativeProgram(program.ToArray());
                var native = Marshal.GetDelegateForFunctionPointer<NativeCompare>(cpu.Address);
                foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var loaded = Assembly.Load(binary); var pointer = loaded.GetType("Tests.Value")!.MakePointerType();
                    var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    foreach (var value in values) foreach (var pattern in new[] { 0, 1, 2, 3 })
                    {
                        var before = Enumerable.Range(0, 48).Select(index => (byte)(index * 37 + condition)).ToArray();
                        BitConverter.GetBytes(value).CopyTo(before, 0);
                        for (var level = 0; level < 12; level++)
                            before[16 + level] = (byte)(pattern < 2 ? pattern : (level + pattern) & 1);
                        Marshal.Copy(before, 0, memory, before.Length);
                        var expected = native(memory, memory + 16);
                        Assert.That(run.Invoke(null, [Pointer.Box((void*)memory, pointer), Pointer.Box((void*)(memory + 16), pointer)]), Is.EqualTo(expected));
                        var after = new byte[48]; Marshal.Copy(memory, after, 0, after.Length);
                        Assert.That(after, Is.EqualTo(before));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase(32, true)]
    [TestCase(64, true)]
    [TestCase(32, false)]
    [TestCase(64, false)]
    public void CyclicVectorCopiesKeepTheirExternalSeedAndNativeFlags(int width, bool uniform)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var values = width == 32 ? new ulong[] { 0, 0x80000000, 1, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC12345, 0x7F812345 }
            : new ulong[] { 0, 0x8000000000000000, 1, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8123456789ABC, 0x7FF0123456789ABC };
        var memory = Marshal.AllocHGlobal(48);
        try
        {
            for (var condition = 0; condition < 16; condition++)
            {
                static byte[] MoveVector(int destination, int source)
                {
                    var bytes = new List<byte>(); var rex = 0x40 | (destination >= 8 ? 4 : 0) | (source >= 8 ? 1 : 0);
                    if (rex != 0x40) bytes.Add((byte)rex);
                    bytes.AddRange([0x0F, 0x28, (byte)(0xC0 | (destination & 7) << 3 | source & 7)]);
                    return bytes.ToArray();
                }
                var bytes = new List<byte>(Convert.FromHexString("0F1001"));
                for (var register = 1; register <= 13; register++)
                {
                    if (!uniform && register == 1) bytes.AddRange(MoveVector(1, 0));
                    else
                    {
                        if (register >= 8) bytes.Add(0x45);
                        bytes.AddRange([0x0F, 0x57, (byte)(0xC0 | (register & 7) << 3 | register & 7)]);
                    }
                }
                var loop = new List<byte>(MoveVector(14, 1));
                for (var register = 1; register < 13; register++) loop.AddRange(MoveVector(register, register + 1));
                loop.AddRange(MoveVector(13, 14)); loop.AddRange(Convert.FromHexString("83E801"));
                loop.AddRange([0x75, unchecked((byte)(-loop.Count - 2))]);
                bytes.AddRange(Convert.FromHexString("8B420C85C07E")); bytes.Add((byte)loop.Count); bytes.AddRange(loop);
                bytes.AddRange(Convert.FromHexString((width == 64 ? "66" : "") + "0F2EC10F"
                    + (0x90 + condition).ToString("X2") + "C00FB6C0C3"));
                var program = bytes.ToArray();
                var image = CompileProgram(app, program, integerResult: true);
                using var cpu = new X86PointerMemoryTests.NativeProgram(program);
                var native = Marshal.GetDelegateForFunctionPointer<NativeCompare>(cpu.Address);
                foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var loaded = Assembly.Load(binary); var pointer = loaded.GetType("Tests.Value")!.MakePointerType();
                    var run = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    foreach (var value in values) foreach (var iterations in new[] { 0, 1, 2, 7, 13, 26 })
                    {
                        var before = Enumerable.Range(0, 48).Select(index => (byte)(index * 37 + condition)).ToArray();
                        BitConverter.GetBytes(value).CopyTo(before, 0); BitConverter.GetBytes(iterations).CopyTo(before, 28);
                        Marshal.Copy(before, 0, memory, before.Length);
                        var expected = native(memory, memory + 16);
                        Assert.That(run.Invoke(null, [Pointer.Box((void*)memory, pointer), Pointer.Box((void*)(memory + 16), pointer)]), Is.EqualTo(expected));
                        var after = new byte[48]; Marshal.Copy(memory, after, 0, after.Length); Assert.That(after, Is.EqualTo(before));
                    }
                }
            }
        }
        finally { Marshal.FreeHGlobal(memory); }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void FloatingCallArgumentsConsumeRawLowBitsAndSingleReturnsReseedOnlyTheLowLane(bool doubleArgument)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var prefix = Convert.FromHexString("4883ec280f10010fc6c0b1");
        var program = prefix.Concat(new byte[] { 0xe8 }).Concat(BitConverter.GetBytes(256 - prefix.Length - 5))
            .Concat(Convert.FromHexString("4883c428c3")).ToArray();
        var helper = Convert.FromHexString(doubleArgument ? "66480f7ec0c3" : "f30f58c0c3");
        try
        {
            var image = CompileProgram(app, program, doubleArgument ? "System.Double" : "System.Single");
            using var cpu = new X86PointerMemoryTests.NativeProgram(program
                .Concat(Enumerable.Repeat((byte)0xcc, 256 - program.Length)).Concat(helper).ToArray());
            var nativeFloat = doubleArgument ? null : Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
            var nativeBits = doubleArgument ? Marshal.GetDelegateForFunctionPointer<ComputeBits>(cpu.Address) : null;
            var storage = Marshal.AllocHGlobal(32);
            try
            {
                foreach (var binary in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
                {
                    var loaded = System.Reflection.Assembly.Load(binary);
                    var pointer = loaded.GetType("Tests.Value")!.MakePointerType();
                    var method = loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                    foreach (var first in new uint[] { 0, 0x80000000, 0x3f800000, 0x7f800000, 0x7fc12345, 0x7f812345, uint.MaxValue })
                    foreach (var second in new uint[] { 0, 0x80000000, 0xfff00000, 0x7ff00000, 0x7ff81234, 0x7ff01234, uint.MaxValue })
                    {
                        uint[] input = [second, first, 0x12345678, 0x87654321];
                        for (var index = 0; index < input.Length; index++)
                            Marshal.WriteInt32(storage, index * 4, unchecked((int)input[index]));
                        var expected = doubleArgument ? nativeBits!(storage, storage + 16)
                            : BitConverter.SingleToInt32Bits(nativeFloat!(storage, storage + 16));
                        var actual = method.Invoke(null, [System.Reflection.Pointer.Box((void*)storage, pointer),
                            System.Reflection.Pointer.Box((void*)(storage + 16), pointer)])!;
                        Assert.That(doubleArgument ? (long)actual : BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(expected));
                        for (var index = 0; index < input.Length; index++)
                            Assert.That(unchecked((uint)Marshal.ReadInt32(storage, index * 4)), Is.EqualTo(input[index]));
                    }
                }
            }
            finally { Marshal.FreeHGlobal(storage); }
        }
        finally { app.MethodsByAddress.Remove(256); }
    }

    [TestCase("0f10010fc6c1e40f1102c3")]
    [TestCase("0f100a0fc6c1e40f1102c3")]
    [TestCase("f30f10090f2f0a73030f10010f10120fc6c2e40f1102c3")]
    public void UndefinedVectorInputsCannotBecomeRecoveredStores(string program)
    {
        var app=TestGameLoader.LoadSimple2019Game();new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        Assert.That(()=>CompileProgram(app,Convert.FromHexString(program)),Throws.TypeOf<DecompilerException>());
    }

    [TestCase(0)] [TestCase(1)] [TestCase(2)] [TestCase(3)]
    [TestCase(4)] [TestCase(5)] [TestCase(6)] [TestCase(7)]
    [TestCase(8)] [TestCase(9)] [TestCase(10)] [TestCase(11)]
    [TestCase(12)] [TestCase(13)] [TestCase(14)] [TestCase(15)]
    public void FloatingComparisonFlagsControlConditionalVectorWrites(int condition)
        => ScalarOperationsPreserveTheirOtherThreeLanes("f30f5cc10f2fc1"+(0x70+condition).ToString("X2")+"03");

    [TestCase("f30f58c1")]
    [TestCase("f30f5cc1")]
    [TestCase("f30f59c1")]
    [TestCase("f30f5ec1")]
    [TestCase("f30f10c1")]
    [TestCase("f30f1002")]
    public void ScalarOperationsPreserveTheirOtherThreeLanes(string operation)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64.");
        var app=TestGameLoader.LoadSimple2019Game();new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var program=Convert.FromHexString("0f10010f100a0fc6c9e4"+operation+"0f1102c3");
        var image=CompileProgram(app,program);
        using var cpu=new X86PointerMemoryTests.NativeProgram(program);
        var native=Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);
        var storage=Marshal.AllocHGlobal(64);
        try
        {
            foreach(var binary in new[]{image,NativeScalarStackStorageTests.Recompile(image)})
            {
                var loaded=System.Reflection.Assembly.Load(binary);var pointer=loaded.GetType("Tests.Value")!.MakePointerType();
                var method=loaded.GetType("Tests.Calls")!.GetMethod("Run")!;
                foreach(var first in new uint[]{0,0x80000000,0x3f800000,0xbf800000,0x7f800000,0xff800000,0x7fc12345,0x7f812345,0xffffffff})
                foreach(var second in new uint[]{0,0x80000000,0x40000000,0x7f800000,0x7fc54321,0xff812345})
                {
                    uint[] input=[first,0x12345678,0x7f812345,0x80000000,second,0x87654321,0x7fc12345,0xabcdef01];
                    for(var index=0;index<input.Length;index++)Marshal.WriteInt32(storage,index*4,unchecked((int)input[index]));
                    var expected=native(storage,storage+16);var bytes=new byte[32];Marshal.Copy(storage,bytes,0,32);
                    for(var index=0;index<input.Length;index++)Marshal.WriteInt32(storage,index*4,unchecked((int)input[index]));
                    var actual=(float)method.Invoke(null,[System.Reflection.Pointer.Box((void*)storage,pointer),System.Reflection.Pointer.Box((void*)(storage+16),pointer)])!;
                    var observed=new byte[32];Marshal.Copy(storage,observed,0,32);
                    Assert.That(observed,Is.EqualTo(bytes),$"{operation} {first:X8} {second:X8}");
                    Assert.That(BitConverter.SingleToInt32Bits(actual),Is.EqualTo(BitConverter.SingleToInt32Bits(expected)));
                }
            }
        }
        finally{Marshal.FreeHGlobal(storage);}
    }

    private static byte[] CompileProgram(ApplicationAnalysisContext app,byte[] program,string? floatingCall=null,bool integerResult=false)
    {
        var color=app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Color")!;
        var assembly=new AssemblyDefinition("ScalarLanes"+Guid.NewGuid().ToString("N"),new Version(1,0,0,0));
        var module=new ModuleDefinition("ScalarLanes.dll",new AssemblyReference("mscorlib",new Version(4,0,0,0)));assembly.Modules.Add(module);
        var value=new TypeDefinition("Tests","Value",A.TypeAttributes.Public|A.TypeAttributes.Sealed|A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","ValueType"));module.TopLevelTypes.Add(value);color.PutExtraData("AsmResolverType",value);
        foreach(var field in color.Fields.Where(field=>!field.IsStatic))
        {
            var definition=new FieldDefinition(field.Name,A.FieldAttributes.Public,field.FieldType.ToTypeSignature());
            value.Fields.Add(definition);field.PutExtraData("AsmResolverField",definition);
        }
        var pointer=new PointerTypeAnalysisContext(color);
        var result = integerResult ? app.SystemTypes.SystemInt32Type
            : floatingCall == "System.Double" ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemSingleType;
        var owner=new TypeDefinition("Tests","Calls",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type);module.TopLevelTypes.Add(owner);
        if (floatingCall != null)
        {
            var parameter = floatingCall == "System.Double" ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemSingleType;
            var helper = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Observe", result,
                MethodAttributes.Public | MethodAttributes.Static, [parameter]);
            app.MethodsByAddress[256] = [helper];
            var observer = new MethodDefinition("Observe", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(result.ToTypeSignature(), [parameter.ToTypeSignature()]));
            owner.Methods.Add(observer); helper.PutExtraData("AsmResolverMethod", observer);
            observer.CilMethodBody = new CilMethodBody();
            if (floatingCall == "System.Double")
            {
                observer.CilMethodBody.Instructions.Add(CilOpCodes.Ldarga, observer.Parameters[0]);
                observer.CilMethodBody.Instructions.Add(CilOpCodes.Ldind_I8);
            }
            else
            {
                observer.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                observer.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                observer.CilMethodBody.Instructions.Add(CilOpCodes.Add);
                observer.CilMethodBody.Instructions.Add(CilOpCodes.Conv_R4);
            }
            observer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var context=new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Run",result,
            MethodAttributes.Public|MethodAttributes.Static,[pointer,pointer]);
        context.RawBytes = new BinarySlice(program);
        var decoder=Iced.Intel.Decoder.Create(64,new Iced.Intel.ByteArrayCodeReader(program));
        var native=new List<Iced.Intel.Instruction>();while(decoder.IP<(ulong)program.Length)native.Add(decoder.Decode());
        var set=new X86InstructionSet();context.ControlFlowGraph=new ISILControlFlowGraph(set.ConvertMethodInstructions(context,native));
        context.ParameterOperands=set.GetParameterOperandsFromMethod(context);StackAnalyzer.Analyze(context);context.DominatorInfo=new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context);LocalVariables.CreateAll(context);IntegerSliceRecovery.Run(context.ControlFlowGraph);FlagConditionRecovery.Run(context);
        DeadCodeEliminator.Run(context);MetadataResolver.ResolveAll(context);LocalVariables.ResolveTypesAndFields(context);SsaSimplifier.Run(context);IntegerStorageRecovery.Run(context);DeadCodeEliminator.Run(context);
        // Production repeats simplification after typed storage recovery.
        SsaSimplifier.Run(context);
        SsaForm.Remove(context);Simplifier.Simplify(context);DeadCodeEliminator.Run(context);
        var method=new MethodDefinition("Run",A.MethodAttributes.Public|A.MethodAttributes.Static,
            MethodSignature.CreateStatic(result.ToTypeSignature(),[pointer.ToTypeSignature(),pointer.ToTypeSignature()]));
        owner.Methods.Add(method);IlGenerator.GenerateIl(context,method);
        Assert.That(context.AnalysisWarnings,Is.Empty);Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"),Is.Null.Or.Empty);
        return MetadataInitializationFlagRecoveryTests.Serialize(assembly);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void EveryShuffleSelectorPreservesFourLanesAndTheScalarReturn(bool sameSource)
    {
        if (!OperatingSystem.IsLinux() || RuntimeInformation.ProcessArchitecture != Architecture.X64)
            Assert.Ignore("Requires native Linux x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var color = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Color")!;
        var assembly = new AssemblyDefinition("VectorLanes" + Guid.NewGuid().ToString("N"), new Version(1,0,0,0));
        var module = new ModuleDefinition("VectorLanes.dll", new AssemblyReference("mscorlib", new Version(4,0,0,0)));
        assembly.Modules.Add(module);
        var value = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(value); color.PutExtraData("AsmResolverType", value);
        foreach (var field in color.Fields.Where(field => !field.IsStatic))
        {
            var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            value.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var pointer = new PointerTypeAnalysisContext(color);
        var programs = new List<byte[]>();
        for (var selector=0; selector<256; selector++)
        {
            var program = Convert.FromHexString("0f10010f100a0fc6" + (sameSource ? "c0" : "c1") + selector.ToString("X2") + "0f1102c3");
            programs.Add(program);
            var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run"+selector, app.SystemTypes.SystemSingleType,
                MethodAttributes.Public | MethodAttributes.Static, [pointer, pointer]);
            var decoder=Iced.Intel.Decoder.Create(64,new Iced.Intel.ByteArrayCodeReader(program));
            var native=new List<Iced.Intel.Instruction>(); while(decoder.IP<(ulong)program.Length) native.Add(decoder.Decode());
            var set=new X86InstructionSet();context.ControlFlowGraph=new ISILControlFlowGraph(set.ConvertMethodInstructions(context,native));
            context.ParameterOperands=set.GetParameterOperandsFromMethod(context);
            StackAnalyzer.Analyze(context);context.DominatorInfo=new DominatorInfo(context.ControlFlowGraph);
            SsaForm.Build(context);LocalVariables.CreateAll(context);IntegerSliceRecovery.Run(context.ControlFlowGraph);
            FlagConditionRecovery.Run(context);DeadCodeEliminator.Run(context);LocalVariables.ResolveTypesAndFields(context);
            SsaSimplifier.Run(context);IntegerStorageRecovery.Run(context);DeadCodeEliminator.Run(context);
            SsaForm.Remove(context);Simplifier.Simplify(context);DeadCodeEliminator.Run(context);
            var method=new MethodDefinition("Run"+selector,A.MethodAttributes.Public|A.MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Single,[pointer.ToTypeSignature(),pointer.ToTypeSignature()]));
            owner.Methods.Add(method);IlGenerator.GenerateIl(context,method);
            Assert.That(context.AnalysisWarnings,Is.Empty);Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"),Is.Null.Or.Empty);
        }
        var image=MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var binaries=new[]{image,NativeScalarStackStorageTests.Recompile(image)};
        var storage=Marshal.AllocHGlobal(64);
        try
        {
            foreach(var binary in binaries)
            {
                var loaded=System.Reflection.Assembly.Load(binary);var calls=loaded.GetType("Tests.Calls")!;
                var runtimePointer=loaded.GetType("Tests.Value")!.MakePointerType();
                for(var selector=0;selector<256;selector++)
                {
                    using var cpu=new X86PointerMemoryTests.NativeProgram(programs[selector]);
                    var native=Marshal.GetDelegateForFunctionPointer<Compute>(cpu.Address);var method=calls.GetMethod("Run"+selector)!;
                    foreach(var first in new uint[]{0,0x80000000,0x3f800000,0x7f800000,0x7fc12345,0x7f812345,0xffffffff})
                    {
                        uint[] input=[first,first^0x55aa55aa,0x10203040,0xffc12345,0x7fc54321,0x12345678,0x80000000,0x3f800000];
                        for(var index=0;index<input.Length;index++)Marshal.WriteInt32(storage,index*4,unchecked((int)input[index]));
                        var expected=native(storage,storage+16);var bytes=new byte[32];Marshal.Copy(storage,bytes,0,32);
                        for(var index=0;index<input.Length;index++)Marshal.WriteInt32(storage,index*4,unchecked((int)input[index]));
                        var actual=(float)method.Invoke(null,[System.Reflection.Pointer.Box((void*)storage,runtimePointer),System.Reflection.Pointer.Box((void*)(storage+16),runtimePointer)])!;
                        var observed=new byte[32];Marshal.Copy(storage,observed,0,32);
                        Assert.That(observed,Is.EqualTo(bytes),$"selector {selector:X2}");
                        Assert.That(BitConverter.SingleToInt32Bits(actual),Is.EqualTo(BitConverter.SingleToInt32Bits(expected)),$"selector {selector:X2}");
                    }
                }
            }
        }
        finally{Marshal.FreeHGlobal(storage);}
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate float Compute(IntPtr first,IntPtr second);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate long ComputeBits(IntPtr first,IntPtr second);
}
