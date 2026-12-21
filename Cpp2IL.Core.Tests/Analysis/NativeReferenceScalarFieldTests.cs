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
    [TestCase(false)] [TestCase(true)]
    public void NestedScalarAccessUsesManagedFieldsInsideReferenceStorage(bool write)
    {
        if (RuntimeInformation.ProcessArchitecture!=Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Requires native x64 execution.");
        var app=TestGameLoader.LoadSimple2019Game();new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        // Borrow a known 16-byte value definition for this synthetic native
        // layout. CLR managed layout can put the reference before the integer.
        var inner=app.AssembliesByName["UnityEngine.CoreModule"].GetTypeByFullName("UnityEngine.Vector4")!;
        var old=inner.Fields.ToArray();inner.Fields.Clear();
        var id=new InjectedFieldAnalysisContext("Id",app.SystemTypes.SystemInt32Type,FieldAttributes.Public,inner,0);
        var reference=new InjectedFieldAnalysisContext("Reference",app.SystemTypes.SystemObjectType,FieldAttributes.Public,inner,8);
        inner.Fields.Add(id);inner.Fields.Add(reference);
        var assembly=new AssemblyDefinition("ReferenceScalar"+Guid.NewGuid().ToString("N"),new Version(1,0,0,0));
        var module=new ModuleDefinition("ReferenceScalar.dll",new AsmResolver.DotNet.AssemblyReference("mscorlib",new Version(4,0,0,0)));assembly.Modules.Add(module);
        var emittedInner=new TypeDefinition("Tests","Inner",A.TypeAttributes.Public | A.TypeAttributes.SequentialLayout | A.TypeAttributes.Sealed,
            module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System","ValueType"));module.TopLevelTypes.Add(emittedInner);inner.PutExtraData("AsmResolverType",emittedInner);
        var emittedId=new FieldDefinition("Id",A.FieldAttributes.Public,module.CorLibTypeFactory.Int32);emittedInner.Fields.Add(emittedId);id.PutExtraData("AsmResolverField",emittedId);
        var emittedReference=new FieldDefinition("Reference",A.FieldAttributes.Public,module.CorLibTypeFactory.Object);emittedInner.Fields.Add(emittedReference);reference.PutExtraData("AsmResolverField",emittedReference);
        var holder=new InjectedTypeAnalysisContext(app.SystemTypes.SystemObjectType.DeclaringAssembly,"Tests","Holder",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var valueField=new InjectedFieldAnalysisContext("Value",inner,FieldAttributes.Public,holder,16);holder.Fields.Add(valueField);
        var emittedHolder=new TypeDefinition("Tests","Holder",A.TypeAttributes.Public,module.CorLibTypeFactory.Object.Type);module.TopLevelTypes.Add(emittedHolder);holder.PutExtraData("AsmResolverType",emittedHolder);
        var emittedValue=new FieldDefinition("Value",A.FieldAttributes.Public,emittedInner.ToTypeSignature());emittedHolder.Fields.Add(emittedValue);valueField.PutExtraData("AsmResolverField",emittedValue);
        var context=new InjectedMethodAnalysisContext(holder,"Run",app.SystemTypes.SystemInt32Type,MethodAttributes.Public | MethodAttributes.Static,[holder,app.SystemTypes.SystemInt32Type]);
        var program=Convert.FromHexString(write ? "8951108b4110c3" : "8b4110c3");
        var decoder=Iced.Intel.Decoder.Create(64,new Iced.Intel.ByteArrayCodeReader(program));var native=new List<Iced.Intel.Instruction>();while(decoder.IP<(ulong)program.Length)native.Add(decoder.Decode());
        context.ControlFlowGraph=new ISILControlFlowGraph(new X86InstructionSet().ConvertMethodInstructions(context,native));context.ParameterOperands=app.InstructionSet.GetParameterOperandsFromMethod(context);
        context.DominatorInfo=new DominatorInfo(context.ControlFlowGraph);SsaForm.Build(context);LocalVariables.CreateAll(context);MetadataResolver.ResolveAll(context);LocalVariables.ResolveTypesAndFields(context);
        SsaSimplifier.Run(context);IntegerStorageRecovery.Run(context);DeadCodeEliminator.Run(context);SsaForm.Remove(context);Simplifier.Simplify(context);
        var method=new MethodDefinition("Run",A.MethodAttributes.Public | A.MethodAttributes.Static,MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,[emittedHolder.ToTypeSignature(),module.CorLibTypeFactory.Int32]));emittedHolder.Methods.Add(method);
        try
        {
            IlGenerator.GenerateIl(context,method);Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"),Is.Null.Or.Empty);Assert.That(context.AnalysisWarnings,Is.Empty);
            Assert.That(method.CilMethodBody!.Instructions.Any(i=>i.Operand is IFieldDescriptor f && f.Name=="Id"),Is.True);
            var binary=MetadataInitializationFlagRecoveryTests.Serialize(assembly);var rebuilt=NativeScalarStackStorageTests.Recompile(binary);
            using var cpu=new X86PointerMemoryTests.NativeProgram(program);var runNative=Marshal.GetDelegateForFunctionPointer<NativeRun>(cpu.Address);
            foreach(var image in new[]{binary,rebuilt})
            {
                var loaded=Assembly.Load(image);var holderType=loaded.GetType("Tests.Holder")!;var innerType=loaded.GetType("Tests.Inner")!;var run=holderType.GetMethod("Run")!;
                foreach(var initial in new[]{0,1,-1,int.MinValue,int.MaxValue,0x12345678})
                foreach(var argument in new[]{0,1,-1,int.MinValue,int.MaxValue,0x76543210})
                {
                    var opaque=new object();var box=Activator.CreateInstance(innerType)!;innerType.GetField("Id")!.SetValue(box,initial);innerType.GetField("Reference")!.SetValue(box,opaque);
                    var receiver=System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holderType);holderType.GetField("Value")!.SetValue(receiver,box);
                    var storage=Marshal.AllocHGlobal(40);
                    try
                    {
                        for(var index=0;index<40;index++)Marshal.WriteByte(storage,index,0x5a);Marshal.WriteInt32(storage,16,initial);
                        var expected=runNative(storage,argument);GC.Collect(GC.MaxGeneration,GCCollectionMode.Forced,true,true);
                        Assert.That(run.Invoke(null,[receiver,argument]),Is.EqualTo(expected));var result=holderType.GetField("Value")!.GetValue(receiver)!;
                        Assert.That(innerType.GetField("Id")!.GetValue(result),Is.EqualTo(write?argument:initial));Assert.That(innerType.GetField("Reference")!.GetValue(result),Is.SameAs(opaque));
                        for(var index=0;index<40;index++)if(index<16 || index>=20)Assert.That(Marshal.ReadByte(storage,index),Is.EqualTo(0x5a));
                    }
                    finally {Marshal.FreeHGlobal(storage);}
                }
                var error=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[null,0]));Assert.That(error!.InnerException,Is.TypeOf<NullReferenceException>());
            }
        }
        finally {inner.Fields.Clear();inner.Fields.AddRange(old);}
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)]private delegate int NativeRun(IntPtr source,int value);
}
