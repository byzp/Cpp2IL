using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeReferenceScalarFieldTests
{
    [TestCase(false,null)] [TestCase(true,null)]
    [TestCase(false,"missing getter")] [TestCase(false,"unproven getter")] [TestCase(true,"write")]
    [TestCase(false,"read ordinary")] [TestCase(true,"write ordinary")]
    [TestCase(false,"read ordinary float")] [TestCase(true,"write ordinary float")] [TestCase(false,"increment ordinary")]
    [TestCase(false,"read root")] [TestCase(true,"write root")] [TestCase(false,"read readonly root")] [TestCase(false,"increment root")]
    public void NestedScalarAccessUsesManagedFieldsInsideReferenceStorage(bool write,string? privateAccess)
    {
        if (RuntimeInformation.ProcessArchitecture!=Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app=TestGameLoader.LoadSimple2019Game();new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        // Borrow a known 16-byte value definition for this synthetic native
        // layout. CLR managed layout can put the reference before the integer.
        var inner=app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Plane")!;
        var old=inner.Fields.ToArray();inner.Fields.Clear();
        var ordinary=privateAccess?.Contains("ordinary")==true;var floating=privateAccess?.EndsWith("float")==true;var increment=privateAccess?.StartsWith("increment")==true;
        var rootPrivate=privateAccess?.Contains("root")==true;var readonlyRoot=privateAccess?.Contains("readonly")==true;
        var idType=floating ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemInt32Type;
        var id=new InjectedFieldAnalysisContext(privateAccess==null || ordinary || rootPrivate ? "Id" : "<Id>k__BackingField",idType,
            privateAccess==null || rootPrivate ? FieldAttributes.Public : FieldAttributes.Private,inner,0);
        var reference=new InjectedFieldAnalysisContext("Reference",app.SystemTypes.SystemObjectType,FieldAttributes.Public,inner,8);
        inner.Fields.Add(id);inner.Fields.Add(reference);
        var assembly=new AssemblyDefinition("ReferenceScalar"+Guid.NewGuid().ToString("N"),new Version(1,0,0,0));
        var module=new ModuleDefinition("ReferenceScalar.dll",new AsmResolver.DotNet.AssemblyReference("mscorlib",new Version(4,0,0,0)));assembly.Modules.Add(module);
        var emittedInner=new TypeDefinition("Tests","Inner",A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","ValueType"));module.TopLevelTypes.Add(emittedInner);inner.PutExtraData("AsmResolverType",emittedInner);
        var emittedId=new FieldDefinition(id.Name,(A.FieldAttributes)id.Attributes,floating ? module.CorLibTypeFactory.Single : module.CorLibTypeFactory.Int32);emittedInner.Fields.Add(emittedId);id.PutExtraData("AsmResolverField",emittedId);
        var emittedReference=new FieldDefinition("Reference",A.FieldAttributes.Public,module.CorLibTypeFactory.Object);emittedInner.Fields.Add(emittedReference);reference.PutExtraData("AsmResolverField",emittedReference);
        var holder=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Tests","Holder",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var valueAttributes=rootPrivate ? FieldAttributes.Private | (readonlyRoot ? FieldAttributes.InitOnly : 0) : FieldAttributes.Public;
        var valueField=new InjectedFieldAnalysisContext("Value",inner,valueAttributes,holder,16);holder.Fields.Add(valueField);
        var emittedHolder=new TypeDefinition("Tests","Holder",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type);module.TopLevelTypes.Add(emittedHolder);holder.PutExtraData("AsmResolverType",emittedHolder);
        var emittedValue=new FieldDefinition("Value",(A.FieldAttributes)valueAttributes,emittedInner.ToTypeSignature());emittedHolder.Fields.Add(emittedValue);valueField.PutExtraData("AsmResolverField",emittedValue);
        var context=new InjectedMethodAnalysisContext(holder,"Run",app.SystemTypes.SystemInt32Type,MethodAttributes.Public | MethodAttributes.Static,[holder,app.SystemTypes.SystemInt32Type]);
        var program=Convert.FromHexString(increment ? "ff41108b4110c3" : write ? "8951108b4110c3" : "8b4110c3");
        var decoder=Iced.Intel.Decoder.Create(64,new Iced.Intel.ByteArrayCodeReader(program));var native=new List<Iced.Intel.Instruction>();while(decoder.IP<(ulong)program.Length)native.Add(decoder.Decode());
        context.ControlFlowGraph=new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context,native));context.ParameterOperands=app.InstructionSet.GetParameterOperandsFromMethod(context);
        context.DominatorInfo=new DominatorInfo(context.ControlFlowGraph);SsaForm.Build(context);LocalVariables.CreateAll(context);MetadataResolver.ResolveAll(context);LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context);IntegerStorageRecovery.Run(context);DeadCodeEliminator.Run(context);SsaForm.Remove(context);Simplifier.Simplify(context);
        var emittedCaller=emittedHolder;
        if(rootPrivate){emittedCaller=new TypeDefinition("Tests","Calls",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type);module.TopLevelTypes.Add(emittedCaller);}
        var method=new MethodDefinition("Run",A.MethodAttributes.Public | A.MethodAttributes.Static,MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,[emittedHolder.ToTypeSignature(),module.CorLibTypeFactory.Int32]));emittedCaller.Methods.Add(method);
        InjectedPropertyAnalysisContext? unprovenProperty=null;
        if(privateAccess=="unproven getter")
        {
            var getter=new InjectedMethodAnalysisContext(inner,"get_Id",app.SystemTypes.SystemInt32Type,MethodAttributes.Public,[]);
            var declared=new MethodDefinition("get_Id",A.MethodAttributes.Public | A.MethodAttributes.SpecialName,MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32));
            emittedInner.Methods.Add(declared);getter.PutExtraData("AsmResolverMethod",declared);
            declared.CilMethodBody=new AsmResolver.DotNet.Code.Cil.CilMethodBody();
            declared.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldarg_0);
            declared.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldfld,emittedId);
            declared.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
            unprovenProperty=new InjectedPropertyAnalysisContext("Id",app.SystemTypes.SystemInt32Type,getter,null,PropertyAttributes.None,inner);
            inner.Properties.Add(unprovenProperty);
        }
        try
        {
            if(privateAccess!=null && !ordinary && !rootPrivate)
            {
                // A plausible managed accessor body does not prove that the
                // original native accessor has the same behavior.
                Assert.Throws<DecompilerException>(()=>IlGenerator.GenerateIl(context,method));
                return;
            }
            IlGenerator.GenerateIl(context,method);Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"),Is.Null.Or.Empty);Assert.That(context.AnalysisWarnings,Is.Empty);
            Assert.That(method.CilMethodBody!.Instructions.Any(i=>i.Operand is IFieldDescriptor f && f.Name=="Id")
                || ordinary && method.CilMethodBody.Instructions.Any(i=>i.Operand is IMethodDescriptor m && m.Name!.ToString().StartsWith("Cpp2IL_")),Is.True);
            var binary=MetadataInitializationFlagRecoveryTests.Serialize(assembly);var rebuilt=NativeScalarStackStorageTests.Recompile(binary);
            using var cpu=new X86PointerMemoryTests.NativeProgram(program);var runNative=Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
            foreach(var image in new[]{binary,rebuilt})
            {
                var loaded=Assembly.Load(image);var holderType=loaded.GetType("Tests.Holder")!;var innerType=loaded.GetType("Tests.Inner")!;
                var run=loaded.GetType(rootPrivate ? "Tests.Calls" : "Tests.Holder")!.GetMethod("Run")!;
                var reflectedValue=holderType.GetField("Value",BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!;
                Assert.That(reflectedValue.IsPrivate,Is.EqualTo(rootPrivate));Assert.That(reflectedValue.IsInitOnly,Is.EqualTo(readonlyRoot));
                foreach(var initial in (floating ? new[]{0,1,-1,int.MinValue,int.MaxValue,0x12345678,0x7fa00001,unchecked((int)0xffa00001)} : new[]{0,1,-1,int.MinValue,int.MaxValue,0x12345678}))
                foreach(var argument in (floating ? new[]{0,1,-1,int.MinValue,int.MaxValue,0x76543210,0x7fa00001,unchecked((int)0xffa00001)} : new[]{0,1,-1,int.MinValue,int.MaxValue,0x76543210}))
                {
                    var opaque=new object();var box=Activator.CreateInstance(innerType)!;var reflectedId=innerType.GetField("Id",BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!;
                    if(floating)reflectedId.SetValue(box,BitConverter.Int32BitsToSingle(initial));else reflectedId.SetValue(box,initial);
                    Assert.That(reflectedId.IsPrivate,Is.EqualTo(ordinary));innerType.GetField("Reference")!.SetValue(box,opaque);
                    var receiver=System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holderType);reflectedValue.SetValue(receiver,box);
                    var storage=Marshal.AllocHGlobal(40);
                    try
                    {
                        for(var index=0;index<40;index++)Marshal.WriteByte(storage,index,0x5a);Marshal.WriteInt32(storage,16,initial);
                        var expected=runNative(storage,argument);GC.Collect(GC.MaxGeneration,GCCollectionMode.Forced,true,true);
                        Assert.That(run.Invoke(null,[receiver,argument]),Is.EqualTo(expected));var result=reflectedValue.GetValue(receiver)!;
                        var resultBits=floating ? BitConverter.SingleToInt32Bits((float)reflectedId.GetValue(result)!) : (int)reflectedId.GetValue(result)!;
                        Assert.That(resultBits,Is.EqualTo(increment ? unchecked(initial+1) : write?argument:initial));Assert.That(innerType.GetField("Reference")!.GetValue(result),Is.SameAs(opaque));
                        for(var index=0;index<40;index++)if(index<16 || index>=20)Assert.That(Marshal.ReadByte(storage,index),Is.EqualTo(0x5a));
                    }
                    finally {Marshal.FreeHGlobal(storage);}
                }
                var error=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[null,0]));Assert.That(error!.InnerException,Is.TypeOf<NullReferenceException>());
            }
        }
        finally {inner.Fields.Clear();inner.Fields.AddRange(old);if(unprovenProperty!=null)inner.Properties.Remove(unprovenProperty);}
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate int NativeRun(IntPtr source,int value);
}
