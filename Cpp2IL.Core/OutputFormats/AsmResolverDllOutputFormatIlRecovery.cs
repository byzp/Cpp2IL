using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Threading;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AssetRipper.CIL;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.OutputFormats;

public class AsmResolverDllOutputFormatIlRecovery : AsmResolverDllOutputFormat
{
    public override string OutputFormatId => "dll_il_recovery";

    public override string OutputFormatName => "DLL files with IL Recovery";

    public bool RecoverUnityMethods { get; set; }
    protected override bool StreamAssemblyOutput => true;

    protected override List<AssemblyDefinition> PrepareAssemblies(ApplicationAnalysisContext context)
    {
        //We're going to need key function addresses, so grab them. This way the logging is more consistent
        Logger.InfoNewline("Finding key function addresses...");
        var start = DateTime.Now;
        _ = context.GetOrCreateKeyFunctionAddresses();
        Logger.InfoNewline($"Key function addresses found in {DateTime.Now.Subtract(start).TotalMilliseconds}ms");

        IlGenerator.InjectHelpersType(context);
        MetadataInitializationFlagRecovery.Prepare(context);
        NativeEmptyStringGetterRecovery.Prepare(context);
        NativeStringDataRecovery.Prepare(context);

        FrameworkMethodAccessors.PrepareAssembly(context);

        var assemblies = base.PrepareAssemblies(context);
        NativeReturnBufferMethods.Prepare(context, method => !ShouldSkip(method));
        NativeScalarStackTypes.Prepare(context, method => !ShouldSkip(method));
        NativePropertyFieldReads.PrepareStorageHelpers(context);
        RecoveredMethodAccessors.Prepare(context);
        // The streamed writer collects the member tree before calling the
        // method-body callback. Its referenced helper members must exist then.
        foreach (var assembly in assemblies)
        {
            var module = assembly.ManifestModule!;
            var name = module.Name!.ToString();
            if (name.StartsWith("System.") || name is "System.dll" or "mscorlib.dll"
                || !RecoverUnityMethods && (name.StartsWith("UnityEngine.") || name.StartsWith("Unity."))) continue;
            _ = IntegerDivisionEmitter.GetMethod(module, false);
            NativeMemoryFillEmitter.Prepare(module);
            NativeSequenceEqualEmitter.Prepare(module);
            NativeSingleRoundingEmitter.Prepare(module);
            ExistingObjectConstructorEmitter.Prepare(module);
            FrameworkReferenceFieldEmitter.Prepare(module);
        }
        return assemblies;
    }

    private bool ShouldSkip(MethodDefinition method)
    {
        var name = method.DeclaringModule!.Name!.ToString();
        return !RecoverUnityMethods && (name.StartsWith("UnityEngine.") || name.StartsWith("Unity."))
            || name.StartsWith("System.") || name is "System" or "System.dll" || name.StartsWith("mscorlib");
    }

    protected override void FillMethodBody(MethodDefinition methodDefinition, MethodAnalysisContext methodContext)
    {
        try
        {
            FillMethodBodyCore(methodDefinition, methodContext);
        }
        finally
        {
            methodContext.ReleaseAnalysisData();
        }
    }

    private void FillMethodBodyCore(MethodDefinition methodDefinition, MethodAnalysisContext methodContext)
    {
        var module = methodDefinition.DeclaringModule!;
        var shouldSkip = ShouldSkip(methodDefinition);

        if (!methodDefinition.IsManagedMethodWithBody())
        {
            methodContext.PutExtraData("IlRecoveryStatus", "ExternalOrAbstract");
            return;
        }

        if (methodContext.DeclaringType?.DeclaringAssembly.Name == "__Generated"
            && methodContext.DeclaringType.IsInterface && !methodContext.IsStatic && methodContext.IsVirtual
            && methodContext.UnderlyingPointer == 0
            && methodDefinition.DeclaringType?.IsInterface == true && !methodDefinition.IsStatic && methodDefinition.IsVirtual)
        {
            methodDefinition.IsAbstract = true;
            methodDefinition.CilMethodBody = null;
            methodContext.PutExtraData("IlRecoveryStatus", "ExternalOrAbstract");
            return;
        }

        methodDefinition.CilMethodBody = new();
        var instructions = methodDefinition.CilMethodBody.Instructions;

        if (shouldSkip)
        {
            FillMethodBodyWithStub(methodDefinition);
            methodContext.PutExtraData("IlRecoveryStatus", "FrameworkStub");
            return;
        }

        try
        {
            Interlocked.Increment(ref TotalMethodCount);

            if (NativeStringDataRecovery.TryFill(methodContext, methodDefinition)
                || NativeEmptyStringGetterRecovery.TryFill(methodContext, methodDefinition)
                || NativeEmptyStringInitializationRecovery.TryFill(methodContext, methodDefinition))
            {
                methodContext.PutExtraData("IlRecoveryStatus", "Recovered");
                Interlocked.Increment(ref SuccessfulMethodCount);
            }
            else if (methodContext.UnderlyingPointer == 0
                && OpenGenericBodyResolution.TryCreateAnalysisContext(methodContext) is { } sharedContext)
            {
                try
                {
                    sharedContext.EnsureRawBytes();
                    sharedContext.Analyze(allowLargeMethods: true);
                    if (sharedContext.ConvertedIsil.Count == 0)
                    {
                        FillMethodBodyWithStub(methodDefinition);
                        methodContext.PutExtraData("IlRecoveryStatus", "NoRecoveredInstructions");
                    }
                    else
                    {
                        IlGenerator.GenerateIl(sharedContext, methodDefinition);
                        if (sharedContext.AnalysisWarnings.Count != 0)
                            methodContext.AnalysisWarnings.AddRange(sharedContext.AnalysisWarnings);
                        var issues = sharedContext.GetExtraData<string[]>("IlGenerationIssues");
                        if (issues is { Length: > 0 })
                            methodContext.PutExtraData("IlGenerationIssues", issues);
                        var partial = sharedContext.AnalysisWarnings.Count != 0 || issues is { Length: > 0 }
                            || methodDefinition.CilMethodBody!.Instructions.Any(i =>
                            i.Operand is IMethodDescriptor descriptor && descriptor.Name == "NoteDecompilerIssue");
                        methodContext.PutExtraData("IlRecoveryStatus", partial ? "Partial" : "Recovered");
                        Interlocked.Increment(ref SuccessfulMethodCount);
                    }
                }
                finally
                {
                    sharedContext.ReleaseAnalysisData();
                }
            }
            else
            {
                methodContext.Analyze(allowLargeMethods: true);
                if (methodContext.ConvertedIsil.Count == 0)
                {
                    FillMethodBodyWithStub(methodDefinition);
                    methodContext.PutExtraData("IlRecoveryStatus", "NoRecoveredInstructions");
                }
                else
                {
                    IlGenerator.GenerateIl(methodContext, methodDefinition);
                    var partial = methodContext.AnalysisWarnings.Count != 0 || methodContext.GetExtraData<string[]>("IlGenerationIssues") is { Length: > 0 }
                        || methodDefinition.CilMethodBody!.Instructions.Any(i =>
                        i.Operand is IMethodDescriptor descriptor && descriptor.Name == "NoteDecompilerIssue");
                    methodContext.PutExtraData("IlRecoveryStatus", partial ? "Partial" : "Recovered");
                    Interlocked.Increment(ref SuccessfulMethodCount);
                }
            }

            //WriteControlFlowGraph(methodContext, Path.Combine(Environment.CurrentDirectory, "Cpp2IL", "bin", "Debug", "net9.0", "cpp2il_out", "cfg"));

        }
        catch (Exception e) when (e is not OutOfMemoryException)
        {
            // Known analysis limitations (DecompilerException) get a one-line warning; anything
            // else is an unexpected bug and keeps its (collapsed) stack trace.
            var detail = e is DecompilerException ? e.Message : e.ToCollapsedString();

            if (detail.Length > 1000) // unbounded ldstrs can overflow the 24 bit #US heap offset space
                detail = detail[..1000] + "…";

            methodContext.PutExtraData("IlRecoveryStatus", "Failed: " + detail);

            if (e is DecompilerException)
                Logger.WarnNewline($"Skipping {methodContext.FullName}: {e.Message}");
            else
                Logger.ErrorNewline($"Decompiling {methodContext.FullName} failed: {detail}");
            
            methodDefinition.CilMethodBody = new();
            instructions = methodDefinition.CilMethodBody.Instructions;

            var factory = module.CorLibTypeFactory;
            var exceptionCtor = factory.CorLibScope
                .CreateTypeReference("System", "Exception")
                .CreateMemberReference(".ctor", MethodSignature.CreateInstance(factory.Void, [factory.String]));

            instructions.Add(CilOpCodes.Ldstr, detail);
            instructions.Add(CilOpCodes.Newobj, exceptionCtor);
            instructions.Add(CilOpCodes.Throw);
        }

    }

    public static void WriteControlFlowGraph(MethodAnalysisContext method, string outputPath)
    {
        var graph = method.ControlFlowGraph;

        var sb = new StringBuilder();
        var edges = new List<(int, int)>();

        sb.AppendLine("digraph ControlFlowGraph {");
        sb.AppendLine("    \"label\"=\"Control flow graph\"");

        // no instructions
        graph ??= new ISILControlFlowGraph([]);

        var methodText = $@"{CsFileUtils.GetKeyWordsForMethod(method)} {method.FullNameWithSignature}
parameter locals: {string.Join(", ", method.ParameterLocals)}
parameter operands: {string.Join(", ", method.ParameterOperands)}";

        foreach (var block in graph.Blocks)
        {
            if (block == graph.EntryBlock || block == graph.ExitBlock)
            {
                var isEntry = block == graph.EntryBlock;
                sb.AppendLine($"""
                               	{block.ID} [
                               		"color"="{(isEntry ? "green" : "red")}"
                               		"label"="{(isEntry ? $"Entry ({block.ID})\n{methodText}" : $"Exit ({block.ID})")}"
                               	]
                               """);
            }
            else
            {
                sb.AppendLine($"""
                               	{block.ID} [
                               		"shape"="box"
                               		"label"="{block.ToString().EscapeString().Replace("\\r", "")}"
                               	]
                               """);
            }

            edges.AddRange(block.Successors.Select(b => (block.ID, b.ID)));
        }

        foreach (var edge in edges)
            sb.AppendLine($"    {edge.Item1} -> {edge.Item2}");

        sb.AppendLine("}");

        var type = method.DeclaringType!;
        var assemblyName = MiscUtils.CleanPathElement(type.DeclaringAssembly.CleanAssemblyName);
        var typePath = Path.Combine(type.FullName.Split('.').Select(MiscUtils.CleanPathElement).ToArray());
        var directoryPath = Path.Combine(outputPath, assemblyName, typePath);

        var methodName = MiscUtils.CleanPathElement(method.Name + "_" + string.Join("_",
            method.Parameters.Select(p => MiscUtils.CleanPathElement(p.ParameterType.Name))));
        var path = Path.Combine(directoryPath, methodName) + ".dot";

        if (path.Length > 260)
        {
            path = path[..250];
            path += ".dot";
        }

        var directory = Path.GetDirectoryName(path)!;
        if (!Directory.Exists(directory))
            Directory.CreateDirectory(directory);

        File.WriteAllText(path, sb.ToString());
    }
}
