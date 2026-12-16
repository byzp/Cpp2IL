using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

namespace Cpp2IL.Core.Tests.Analysis;

public class ParameterTypeProvenanceTests
{
    [TestCase(1)]
    [TestCase(2)]
    [TestCase(1, true)]
    [TestCase(2, true)]
    public void ReturningAReferenceAfterUnusedIntegerArgumentsKeepsItsSignatureTypeAndValue(int referenceIndex, bool instance = false)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var arguments = Enumerable.Repeat(app.SystemTypes.SystemInt64Type, referenceIndex)
            .Append(app.SystemTypes.SystemStringType).ToArray();
        var registers = new[] { new Register(null, "rcx"), new Register(null, "rdx"), new Register(null, "r8"), new Register(null, "r9") };
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Return", app.SystemTypes.SystemStringType,
            System.Reflection.MethodAttributes.Public | (instance ? 0 : System.Reflection.MethodAttributes.Static), arguments)
        {
            ParameterOperands = registers.Take(arguments.Length + (instance ? 2 : 1)).Cast<IOperand>().ToList(),
            ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return, registers[referenceIndex + (instance ? 1 : 0)])]),
        };
        context.DominatorInfo = new DominatorInfo(context.ControlFlowGraph);
        SsaForm.Build(context); LocalVariables.CreateAll(context); LocalVariables.ResolveTypesAndFields(context);
        var local = context.ParameterLocals.Single();
        Assert.That(local.ParameterIndex, Is.EqualTo(referenceIndex));
        Assert.That(local.Type, Is.SameAs(app.SystemTypes.SystemStringType));
        Assert.That(context.AnalysisWarnings, Is.Empty, "Unused receivers and parameters must not add warning calls to the recovered body");
        var assembly = new AssemblyDefinition("SparseParameters" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("Sparse.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module);
        var type = new TypeDefinition("Tests", "Sparse", TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(type);
        var parameterTypes = arguments.Select(argument => argument.FullName == "System.String" ? module.CorLibTypeFactory.String : module.CorLibTypeFactory.Int64).ToArray();
        var method = new MethodDefinition("Return", MethodAttributes.Public | (instance ? 0 : MethodAttributes.Static),
            instance ? MethodSignature.CreateInstance(module.CorLibTypeFactory.String, parameterTypes)
                : MethodSignature.CreateStatic(module.CorLibTypeFactory.String, parameterTypes));
        type.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        var bytes = MetadataInitializationFlagRecoveryTests.Serialize(assembly);
        var source = MetadataInitializationFlagRecoveryTests.Recompile([assembly], [bytes])[0];
        foreach (var image in new[] { bytes, source })
        {
            var loaded = System.Reflection.Assembly.Load(image).GetType("Tests.Sparse")!;
            var run = loaded.GetMethod("Return")!;
            var receiver = instance ? System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loaded) : null;
            var inputs = Enumerable.Repeat<object>(long.MinValue, referenceIndex).Append(null!).ToArray();
            foreach (var value in new[] { null, "", new string('q', 3) })
            {
                inputs[referenceIndex] = value!;
                Assert.That(run.Invoke(receiver, inputs), Is.SameAs(value));
            }
        }
    }

    [Test]
    public void AnUnindexedLocalDoesNotAcquireAnUnprovenArgumentType()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var local = new LocalVariable("unknown", new Register(null, "unknown"));
        var context = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Unknown", app.SystemTypes.SystemVoidType,
            System.Reflection.MethodAttributes.Public | System.Reflection.MethodAttributes.Static, [app.SystemTypes.SystemStringType])
        {
            ParameterLocals = [local], Locals = [local], ControlFlowGraph = new ISILControlFlowGraph([new Instruction(0, OpCode.Return)]),
        };
        LocalVariables.ResolveTypesAndFields(context);
        Assert.That(local.Type, Is.Null);
    }
}
