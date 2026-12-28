using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Runtime.ExceptionServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReferenceValueCopyTests
{
    [TestCase(false)]
    [TestCase(true)]
    public unsafe void ACompleteManagedCopyDoesNotBecomeAStoreToItsFirstField(bool sourceByRef)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            Assert.Ignore("Requires native x64 execution.");
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var vector = app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("WholeCopy" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("WholeCopy.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var model = new TypeDefinition("Tests", "Vector", A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(model);
        vector.PutExtraData("AsmResolverType", model);
        foreach (var field in vector.Fields.Where(field => !field.IsStatic))
        {
            var emitted = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
            model.Fields.Add(emitted);
            field.PutExtraData("AsmResolverField", emitted);
        }
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var reference = new ByRefTypeAnalysisContext(vector);
        var sourceType = sourceByRef ? (TypeAnalysisContext)reference : vector;
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Copy", vector,
            MethodAttributes.Public | MethodAttributes.Static, [sourceType]);
        var definition = new MethodDefinition("Copy", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(vector.ToTypeSignature(), [sourceType.ToTypeSignature()]));
        owner.Methods.Add(definition);
        context.PutExtraData("AsmResolverMethod", definition);
        var program = Hex("8b4208f20f1002f20f11018941084889c8c3");
        Lift(context, program, 0);
        IlGenerator.GenerateIl(context, definition);
        Assert.That(context.AnalysisWarnings, Is.Empty);
        Assert.That(NativeReturnBufferMethods.GetDefinition(context).CilMethodBody!.Instructions
            .Count(instruction => instruction.OpCode == AsmResolver.PE.DotNet.Cil.CilOpCodes.Stobj), Is.EqualTo(1),
            string.Join(Environment.NewLine, context.ControlFlowGraph!.Instructions));
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(image);
        using var cpu = new X86PointerMemoryTests.NativeProgram(program);
        var native = Marshal.GetDelegateForFunctionPointer<NativeCopy>(cpu.Address);
        var patterns = new[] { 0, 1, int.MinValue, int.MaxValue, 0x3f800000, unchecked((int)0x7fc12345), unchecked((int)0xffc12345) };
        int* before = stackalloc int[4];
        int* after = stackalloc int[4];
        foreach (var bytes in new[] { image, rebuilt })
        {
            var run = Assembly.Load(bytes).GetType("Tests.Calls")!.GetMethod("Copy")!;
            var valueType = run.ReturnType;
            foreach (var first in patterns)
            foreach (var second in patterns)
            {
                var bits = new[] { first, second, first ^ second };
                for (var i = 0; i < 3; i++) { before[i] = bits[i]; after[i] = 0x5a5a5a5a; }
                before[3] = 0x12345678; after[3] = 0x76543210;
                native((byte*)after, (byte*)before, 0);
                for (var i = 0; i < 3; i++)
                {
                    Assert.That(after[i], Is.EqualTo(bits[i]));
                    Assert.That(before[i], Is.EqualTo(bits[i]));
                }
                Assert.That(before[3], Is.EqualTo(0x12345678));
                Assert.That(after[3], Is.EqualTo(0x76543210));
                var source = Activator.CreateInstance(valueType)!;
                var fields = new[] { "x", "y", "z" }.Select(name => valueType.GetField(name)!).ToArray();
                for (var i = 0; i < 3; i++) fields[i].SetValue(source, BitConverter.Int32BitsToSingle(bits[i]));
                object[] arguments = [source];
                var copied = run.Invoke(null, arguments)!;
                for (var i = 0; i < 3; i++)
                {
                    Assert.That(BitConverter.SingleToInt32Bits((float)fields[i].GetValue(copied)!), Is.EqualTo(bits[i]));
                    Assert.That(BitConverter.SingleToInt32Bits((float)fields[i].GetValue(arguments[0])!), Is.EqualTo(bits[i]));
                }
            }
        }
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]
    private unsafe delegate void NativeCopy(byte* destination, byte* source, long unused);

    [TestCase(0,false)] [TestCase(1,false)] [TestCase(2,false)] [TestCase(3,false)]
    [TestCase(0,true)] [TestCase(1,true)] [TestCase(2,true)] [TestCase(3,true)]
    public void ConstructorAndCompleteVectorCopyKeepReferencesAcrossCollection(int fieldIndex,bool zero)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !OperatingSystem.IsLinux())
            Assert.Ignore("Requires native x64 and a collection callback.");
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ParamsArray")!;
        var fields = value.Fields.Where(f => !f.IsStatic).ToArray();
        Assert.That(fields.Select(f => f.Offset), Is.EqualTo(new[] { 0, 8, 16, 24 }));
        var assembly = new AssemblyDefinition("ReferenceCopy" + Guid.NewGuid().ToString("N"), new Version(1,0,0,0));
        var module = new ModuleDefinition("ReferenceCopy.dll", new AsmResolver.DotNet.AssemblyReference("mscorlib",new Version(4,0,0,0))); assembly.Modules.Add(module);
        var data = new TypeDefinition("Tests","Data",A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","ValueType")); module.TopLevelTypes.Add(data);
        value.PutExtraData("AsmResolverType",data);
        for (var index=0;index<fields.Length;index++)
        {
            var emitted = new FieldDefinition(fields[index].Name, A.FieldAttributes.Public | A.FieldAttributes.InitOnly,
                index==3 ? module.CorLibTypeFactory.Object.MakeSzArrayType() : module.CorLibTypeFactory.Object);
            data.Fields.Add(emitted); fields[index].PutExtraData("AsmResolverField",emitted);
        }
        var owner = new TypeDefinition("Tests","Calls",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type);module.TopLevelTypes.Add(owner);
        var array = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType);
        var ctor = new InjectedMethodAnalysisContext(value,".ctor",app.SystemTypes.SystemVoidType,MethodAttributes.Public,[array]);
        var ctorDefinition = new MethodDefinition(".ctor",A.MethodAttributes.Public | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void,[module.CorLibTypeFactory.Object.MakeSzArrayType()]));data.Methods.Add(ctorDefinition);
        ctor.PutExtraData("AsmResolverMethod",ctorDefinition);
        // Every scalar load/store is a reference transfer. The array has three
        // elements in this native fixture; its fourth stored value is the array.
        var constructor = Hex("488b4220488901488b422848894108488b42304889411048895118c3");
        Lift(ctor,constructor,128);IlGenerator.GenerateIl(ctor,ctorDefinition);
        var gcType = app.AssembliesByName["mscorlib"].GetTypeByFullName("System.GC")!;
        var collect = new InjectedMethodAnalysisContext(gcType,"Collect",app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static,[]);
        // The fixture's metadata strips the parameterless overload. Reference
        // the real runtime API with its exact signature instead of depending
        // on an unrelated retained overload in that input.
        var collectDefinition=new MethodDefinition("Collect",A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        gcType.GetExtraData<TypeDefinition>("AsmResolverType")!.Methods.Add(collectDefinition);
        collect.PutExtraData("AsmResolverMethod",collectDefinition);
        app.MethodsByAddress[384]=[collect];
        var observe = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Observe",app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static,[value]);
        var observeDefinition = new MethodDefinition("Observe",A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object,[data.ToTypeSignature()]));owner.Methods.Add(observeDefinition);observe.PutExtraData("AsmResolverMethod",observeDefinition);
        var observer = Hex("534883ec204889cb").Concat(new byte[]{0xe8}).Concat(BitConverter.GetBytes(384-256-13))
            .Concat(Hex(fieldIndex==0 ? "488b03" : "488b43"+(fieldIndex*8).ToString("x2"))).Concat(Hex("4883c4205bc3")).ToArray();
        try { Lift(observe,observer,256);IlGenerator.GenerateIl(observe,observeDefinition); }
        finally { app.MethodsByAddress.Remove(384); }
        Assert.That(observeDefinition.CilMethodBody!.Instructions.Count(i=>i.Operand is IMethodDescriptor m && m.Name=="Collect"),Is.EqualTo(1));
        app.MethodsByAddress[128]=[ctor];app.MethodsByAddress[256]=[observe];
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Run",app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static,[array]);
        var method = new MethodDefinition("Run",A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object,[module.CorLibTypeFactory.Object.MakeSzArrayType()]));owner.Methods.Add(method);
        var head = Hex("534883ec604889cb0f57c00f114424200f11442430488bd3488d4c2420");
        var firstCall = head.Concat(new byte[]{0xe8}).Concat(BitConverter.GetBytes(128-head.Length-5)).ToArray();
        var copy = Hex("0f104424200f104c24300f294424400f294c2450488d4c2440");
        var beforeObserve = zero ? Hex("534883ec600f57c00f114424400f11442450488d4c2440") : firstCall.Concat(copy).ToArray();
        var program = beforeObserve.Concat(new byte[]{0xe8}).Concat(BitConverter.GetBytes(256-beforeObserve.Length-5)).Concat(Hex("4883c4605bc3")).ToArray();
        try { Lift(caller,program,0);IlGenerator.GenerateIl(caller,method); }
        finally { app.MethodsByAddress.Remove(128);app.MethodsByAddress.Remove(256); }
        foreach (var context in new[] {ctor,observe,caller})
        {
            Assert.That(context.AnalysisWarnings,Is.Empty);
            Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"),Is.Null.Or.Empty);
        }
        Assert.That(caller.ControlFlowGraph!.Instructions.Any(i=>i.Operands.OfType<MemoryOperand>().Any(m=>m.IsLocalStorage)),Is.False);
        var binary = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var rebuilt = NativeScalarStackStorageTests.Recompile(binary);
        var callbacks=0;
        Collect callback = () => {callbacks++;GC.Collect(GC.MaxGeneration,GCCollectionMode.Forced,true,true);};
        var callbackAddress=Marshal.GetFunctionPointerForDelegate(callback);
        var shim = Hex("4883ec2848b8").Concat(BitConverter.GetBytes(callbackAddress.ToInt64())).Concat(Hex("ffd04883c428c3")).ToArray();
        var machine=program.Concat(Enumerable.Repeat((byte)0x90,128-program.Length)).Concat(constructor)
            .Concat(Enumerable.Repeat((byte)0x90,256-128-constructor.Length)).Concat(observer)
            .Concat(Enumerable.Repeat((byte)0x90,384-256-observer.Length)).Concat(shim).ToArray();
        using var cpu=new X86PointerMemoryTests.NativeProgram(machine);var native=Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
        foreach (var image in new[]{binary,rebuilt})
        {
            var run=Assembly.Load(image).GetType("Tests.Calls")!.GetMethod("Run")!;
            for(var sample=0;sample<12;sample++)
            {
                object shared=new byte[128+sample];object[] input=[shared,new string((char)('a'+sample),32),sample%2==0?shared:new object()];
                var handles=input.Select(o=>GCHandle.Alloc(o)).ToArray();var storage=Marshal.AllocHGlobal(56);
                try
                {
                    for(var index=0;index<56;index++)Marshal.WriteByte(storage,index,0);
                    Marshal.WriteInt64(storage,24,3);
                    for(var index=0;index<3;index++)Marshal.WriteIntPtr(storage,32+index*8,GCHandle.ToIntPtr(handles[index]));
                    var saved=(object[])input.Clone();
                    var bytes=new byte[56];Marshal.Copy(storage,bytes,0,bytes.Length);
                    var callsBefore=callbacks;var token=native(storage);Assert.That(callbacks,Is.EqualTo(callsBefore+1));
                    var after=new byte[56];Marshal.Copy(storage,after,0,after.Length);Assert.That(after,Is.EqualTo(bytes));
                    var expected=zero ? null : fieldIndex==3 ? input : handles[fieldIndex].Target;
                    Assert.That(zero ? token==IntPtr.Zero : fieldIndex==3 ? token==storage : token==GCHandle.ToIntPtr(handles[fieldIndex]),Is.True);
                    var collections=GC.CollectionCount(GC.MaxGeneration);var actual=run.Invoke(null,[input]);
                    Assert.That(GC.CollectionCount(GC.MaxGeneration),Is.GreaterThan(collections));
                    Assert.That(actual,Is.SameAs(expected));
                    for(var index=0;index<input.Length;index++)Assert.That(input[index],Is.SameAs(saved[index]));
                }
                finally {Marshal.FreeHGlobal(storage);foreach(var handle in handles)handle.Free();}
            }
        }
        GC.KeepAlive(callback);
    }

    private static void Lift(MethodAnalysisContext context,byte[] program,ulong address)
    {
        context.RawBytes=new BinarySlice(program);
        var decoder=Iced.Intel.Decoder.Create(64,new Iced.Intel.ByteArrayCodeReader(program));decoder.IP=address;
        var native=new List<Iced.Intel.Instruction>();while(decoder.IP<address+(ulong)program.Length)native.Add(decoder.Decode());
        context.ControlFlowGraph=new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context,native));
        context.ParameterOperands=context.AppContext.InstructionSet.GetParameterOperandsFromMethod(context);
        StackAnalyzer.Analyze(context);context.DominatorInfo=new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context);LocalVariables.CreateAll(context);
        // Keep the same test executable usable with the preceding library:
        // that version's pipeline lacks this pass and must still fail on the
        // actual unsupported transfer, rather than on a missing test API.
        var recovery=typeof(MethodAnalysisContext).Assembly.GetType("Cpp2IL.Core.Analysis.NativeReferenceValueCopies")
            ?.GetMethod("Run",BindingFlags.NonPublic | BindingFlags.Static);
        try { recovery?.Invoke(null,[context]); }
        catch(TargetInvocationException error) when(error.InnerException!=null)
        {ExceptionDispatchInfo.Capture(error.InnerException).Throw();}
        IntegerSliceRecovery.Run(context.ControlFlowGraph);FlagConditionRecovery.Run(context);DeadCodeEliminator.Run(context);
        MetadataResolver.ResolveAll(context);LocalVariables.ResolveTypesAndFields(context);SsaSimplifier.Run(context);
        IntegerStorageRecovery.Run(context);DeadCodeEliminator.Run(context);SsaForm.Remove(context);CopyCoalescer.Run(context);Simplifier.Simplify(context);
        ArrayRecovery.Run(context);LocalVariables.TypeAddressedLocals(context);CallArgumentTrimmer.Run(context);
    }

    [TestCase("partial")] [TestCase("mixed")] [TestCase("changed source")]
    [TestCase("early read")] [TestCase("branch")] [TestCase("scalar lane")]
    [TestCase("misaligned")] [TestCase("aligned source")]
    public void UnprovenReferenceTransfersNeverBecomeRawReferenceBuffers(string kind)
    {
        var app=TestGameLoader.LoadSimple2019Game();new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value=app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ParamsArray")!;
        var fields=value.Fields.Where(f=>!f.IsStatic).ToArray();
        if(kind=="misaligned")fields[2].OverrideFieldType=app.SystemTypes.SystemBooleanType;
        var assembly=new AssemblyDefinition("RejectedReferenceCopy"+Guid.NewGuid().ToString("N"),new Version(1,0,0,0));
        var module=new ModuleDefinition("RejectedReferenceCopy.dll",new AsmResolver.DotNet.AssemblyReference("mscorlib",new Version(4,0,0,0)));assembly.Modules.Add(module);
        var data=new TypeDefinition("Tests","Data",A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","ValueType"));module.TopLevelTypes.Add(data);value.PutExtraData("AsmResolverType",data);
        for(var index=0;index<fields.Length;index++)
        {
            var signature=index==3 ? module.CorLibTypeFactory.Object.MakeSzArrayType()
                : kind=="misaligned" && index==2 ? (TypeSignature)module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Object;
            var field=new FieldDefinition(fields[index].Name,A.FieldAttributes.Public | A.FieldAttributes.InitOnly,signature);
            data.Fields.Add(field);fields[index].PutExtraData("AsmResolverField",field);
        }
        var owner=new TypeDefinition("Tests","Calls",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type);module.TopLevelTypes.Add(owner);
        var target=new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Observe",app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static,[value]);
        var targetDefinition=new MethodDefinition("Observe",A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object,[data.ToTypeSignature()]));owner.Methods.Add(targetDefinition);target.PutExtraData("AsmResolverMethod",targetDefinition);
        Lift(target,Hex("488b01c3"),128);IlGenerator.GenerateIl(target,targetDefinition);app.MethodsByAddress[128]=[target];
        var transfer=kind switch
        {
            "partial"=>"0f10010f29442420",
            "mixed"=>"0f10010f104a100f294424200f294c2430",
            "changed source"=>"0f100148c701000000000f1049100f294424200f294c2430",
            "early read"=>"0f10010f1049100f29442420488b5424200f294c2430",
            "branch"=>"0f1001eb000f1049100f294424200f294c2430",
            "scalar lane"=>"f30f10010f294424200f1049100f294c2430",
            "misaligned"=>"0f57c00f114424200f11442430",
            _=>"0f28010f2849100f294424200f294c2430",
        };
        var head=Hex("534883ec40"+transfer+"488d4c2420");
        var program=head.Concat(new byte[]{0xe8}).Concat(BitConverter.GetBytes(128-head.Length-5)).Concat(Hex("4883c4405bc3")).ToArray();
        var context=new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Run",app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static,[value,value]);
        var method=new MethodDefinition("Run",A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object,[data.ToTypeSignature(),data.ToTypeSignature()]));owner.Methods.Add(method);
        try
        {
            var error=Assert.Throws<DecompilerException>(()=>{Lift(context,program,0);IlGenerator.GenerateIl(context,method);});
            Assert.That(error!.Message,Does.Contain("native").IgnoreCase);
        }
        finally {app.MethodsByAddress.Remove(128);if(kind=="misaligned")fields[2].OverrideFieldType=null;}
    }

    [Test]
    public void PaddedSequentialReferenceStructZeroInitRecoversCleanInitobj()
    {
        var app=TestGameLoader.LoadSimple2019Game();new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var value=app.AssembliesByName["mscorlib"].GetTypeByFullName("System.ParamsArray")!;
        var fields=value.Fields.Where(f=>!f.IsStatic).ToArray();
        fields[2].OverrideFieldType=app.SystemTypes.SystemBooleanType;
        var assembly=new AssemblyDefinition("PaddedReferenceCopy"+Guid.NewGuid().ToString("N"),new Version(1,0,0,0));
        var module=new ModuleDefinition("PaddedReferenceCopy.dll",new AsmResolver.DotNet.AssemblyReference("mscorlib",new Version(4,0,0,0)));assembly.Modules.Add(module);
        var data=new TypeDefinition("Tests","Data",A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","ValueType"));module.TopLevelTypes.Add(data);value.PutExtraData("AsmResolverType",data);
        for(var index=0;index<fields.Length;index++)
        {
            var signature=index==3 ? module.CorLibTypeFactory.Object.MakeSzArrayType()
                : index==2 ? (TypeSignature)module.CorLibTypeFactory.Boolean : module.CorLibTypeFactory.Object;
            var field=new FieldDefinition(fields[index].Name,A.FieldAttributes.Public | A.FieldAttributes.InitOnly,signature);
            data.Fields.Add(field);fields[index].PutExtraData("AsmResolverField",field);
        }
        var owner=new TypeDefinition("Tests","Calls",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type);module.TopLevelTypes.Add(owner);
        var target=new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Observe",app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static,[value]);
        var targetDefinition=new MethodDefinition("Observe",A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object,[data.ToTypeSignature()]));owner.Methods.Add(targetDefinition);target.PutExtraData("AsmResolverMethod",targetDefinition);
        Lift(target,Hex("488b01c3"),128);IlGenerator.GenerateIl(target,targetDefinition);app.MethodsByAddress[128]=[target];
        var head=Hex("534883ec400f57c00f114424200f11442430488d4c2420");
        var program=head.Concat(new byte[]{0xe8}).Concat(BitConverter.GetBytes(128-head.Length-5)).Concat(Hex("4883c4405bc3")).ToArray();
        var context=new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType,"Run",app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Static,[value,value]);
        var method=new MethodDefinition("Run",A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Object,[data.ToTypeSignature(),data.ToTypeSignature()]));owner.Methods.Add(method);
        try
        {
            Lift(context,program,0);
            IlGenerator.GenerateIl(context,method);
            Assert.That(method.CilMethodBody!.Instructions.Any(i=>i.OpCode.Code==AsmResolver.PE.DotNet.Cil.CilCode.Initobj),Is.True);
        }
        finally {app.MethodsByAddress.Remove(128);fields[2].OverrideFieldType=null;}
    }
    private static byte[] Hex(string s)=>Convert.FromHexString(s);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate IntPtr NativeRun(IntPtr input);
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate void Collect();
}
