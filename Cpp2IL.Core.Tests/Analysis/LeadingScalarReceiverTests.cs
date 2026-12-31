using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests.Analysis;

public class LeadingScalarReceiverTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void LeadingFieldRetainsItsFloatingBitsThroughReceiverCalls(bool mismatch)
    {
        var app = TestGameLoader.LoadSimple2019Game(); new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var source = app.AssembliesByName["UnityEngine.CoreModule"];
        var outer = source.GetTypeByFullName("UnityEngine.Vector3")!;
        var assembly = new AssemblyDefinition("LeadingReceiver" + Guid.NewGuid().ToString("N"), new Version(1,0,0,0));
        var module = new ModuleDefinition("LeadingReceiver.dll", new AssemblyReference("mscorlib", new Version(4,0,0,0))); assembly.Modules.Add(module);
        foreach (var type in new[] { outer })
        {
            var model = new TypeDefinition("UnityEngine", type.Name, A.TypeAttributes.Public | A.TypeAttributes.Sealed | A.TypeAttributes.SequentialLayout,
                module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "ValueType")); module.TopLevelTypes.Add(model); type.PutExtraData("AsmResolverType", model);
            foreach (var field in type.Fields.Where(field => !field.IsStatic))
            {
                var definition = new FieldDefinition(field.Name, A.FieldAttributes.Public, field.FieldType.ToTypeSignature());
                model.Fields.Add(definition); field.PutExtraData("AsmResolverField", definition);
            }
        }
        var reference = new ByRefTypeAnalysisContext(outer);
        var caller = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Run", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [reference]);
        var input = new LocalVariable("receiver", new Register(null,"rcx"), reference) { ParameterIndex=0 };
        var result = new LocalVariable("result", new Register(null,"rax"), app.SystemTypes.SystemInt32Type);
        var scalarType = mismatch ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemSingleType;
        var target = scalarType.Methods.Single(method => method.Name=="GetHashCode" && !method.IsStatic && method.Parameters.Count==0);
        caller.ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Call, target, result, input), new Instruction(1, OpCode.Return, result)]);
        var calls = new TypeDefinition("Tests","Calls", A.TypeAttributes.Public | A.TypeAttributes.Abstract | A.TypeAttributes.Sealed,module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(calls);
        var run = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,[reference.ToTypeSignature()])); calls.Methods.Add(run);
        if (mismatch)
        {
            Assert.That(Assert.Throws<DecompilerException>(()=>IlGenerator.GenerateIl(caller,run))!.Message, Does.Contain("exact scalar field address"));
            return;
        }
        IlGenerator.GenerateIl(caller,run); Assert.That(caller.GetExtraData<string[]>("IlGenerationIssues"),Is.Null.Or.Empty);
        var image = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        foreach (var bytes in new[] { image, NativeScalarStackStorageTests.Recompile(image) })
        {
            var loaded=System.Reflection.Assembly.Load(bytes); var type=loaded.GetType("UnityEngine.Vector3")!;
            foreach (var bits in new[] {0,int.MinValue,1,0x3F800000,0x7F800000,unchecked((int)0xFF800000),0x7FC01234,unchecked((int)0xFFC54321)})
            {
                var value=Activator.CreateInstance(type)!;var scalar=BitConverter.Int32BitsToSingle(bits);
                type.GetField("x")!.SetValue(value,scalar);type.GetField("y")!.SetValue(value,123.25f);
                object[] arguments=[value];Assert.That(loaded.GetType("Tests.Calls")!.GetMethod("Run")!.Invoke(null,arguments),Is.EqualTo(scalar.GetHashCode()));
                Assert.That(type.GetField("y")!.GetValue(arguments[0]),Is.EqualTo(123.25f));
                Assert.That(BitConverter.SingleToInt32Bits((float)type.GetField("x")!.GetValue(arguments[0])!),Is.EqualTo(bits));
            }
        }
    }
}
