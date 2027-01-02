using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Xml.Linq;
using Cpp2IL.Core.Api;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.ProjectDecompiler;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

/// <summary>
/// Exports recovered IL as C# projects, together with the original managed assembly
/// graph needed to compile against Unity's framework rather than the host's framework.
/// </summary>
public class CsRecoveryOutputFormat : Cpp2IlOutputFormat
{
    public override string OutputFormatId => "cs-recovery";
    public override string OutputFormatName => "C# projects with IL recovery";
    public bool DeferSourceExport { get; set; }

    public override void DoOutput(ApplicationAnalysisContext context, string outputRoot)
    {
        var assembliesRoot = Path.Combine(outputRoot, "Assemblies");
        new AsmResolverDllOutputFormatIlRecovery { RecoverUnityMethods = true }.DoOutput(context, assembliesRoot);
        var unrecoveredMethods = 0;
        using (var report = new StreamWriter(Path.Combine(outputRoot, "il-recovery.tsv")))
        using (var diagnostics = new StreamWriter(Path.Combine(outputRoot, "il-generation.tsv")))
        {
            report.WriteLine("Assembly\tToken\tAddress\tStatus\tMethod");
            diagnostics.WriteLine("Assembly\tToken\tAddress\tMethod\tUnresolvedInstruction");
            foreach (var assembly in context.Assemblies)
            foreach (var method in assembly.Types.SelectMany(t => t.Methods).Where(m => m.Definition != null))
            {
                var status = method.GetExtraData<string>("IlRecoveryStatus") ?? "Unprocessed";
                if (status is not "Recovered" and not "ExternalOrAbstract" and not "FrameworkStub")
                    unrecoveredMethods++;
                report.WriteLine($"{assembly.Name}\t0x{method.Token:X8}\t0x{method.UnderlyingPointer:X}\t{status.Replace("\t", " ").Replace("\r", " ").Replace("\n", " ")}\t{method.FullNameWithSignature}");
                if (method.GetExtraData<string[]>("IlGenerationIssues") is { } issues)
                    foreach (var issue in issues)
                        diagnostics.WriteLine($"{assembly.Name}\t0x{method.Token:X8}\t0x{method.UnderlyingPointer:X}\t{method.FullNameWithSignature}\t{issue.Replace("\t", " ").Replace("\r", " ").Replace("\n", " ")}");
            }
        }
        if (unrecoveredMethods != 0)
            throw new InvalidOperationException($"Semantic recovery is incomplete for {unrecoveredMethods} methods. Original native addresses are in {outputRoot}/il-recovery.tsv. Partial IL is not equivalent to the original binary.");
        // The assembly graph is now on disk. Drop its context mappings before
        // loading it for decompilation, so large games do not retain both graphs.
        context.RemoveExtraData("AsmResolverRuntimeContext");
        foreach (var assembly in context.Assemblies)
        {
            assembly.RemoveExtraData("AsmResolverAssembly");
            foreach (var type in assembly.Types)
            {
                type.RemoveExtraData("AsmResolverType");
                foreach (var method in type.Methods)
                {
                    method.RemoveExtraData("AsmResolverMethod");
                    method.ReleaseAnalysisData();
                }
                foreach (var field in type.Fields)
                    field.RemoveExtraData("AsmResolverField");
                foreach (var property in type.Properties)
                    property.RemoveExtraData("AsmResolverProperty");
                foreach (var evt in type.Events)
                    evt.RemoveExtraData("AsmResolverEvent");
            }
        }
        GC.Collect();
        if (!DeferSourceExport)
            ExportAssemblies(assembliesRoot, Path.Combine(outputRoot, "CSharp"));
    }

    public static void ExportAssemblies(string assembliesRoot, string sourcesRoot)
    {
        assembliesRoot = Path.GetFullPath(assembliesRoot);
        sourcesRoot = Path.GetFullPath(sourcesRoot);
        Directory.CreateDirectory(sourcesRoot);
        var referencesRoot = Path.Combine(Path.GetDirectoryName(sourcesRoot)!, "References");
        CSharpMetadataRestorer.Restore(assembliesRoot, referencesRoot, preserveMethodBodies: true);
        var projects = new List<string>();
        var errors = new List<string>();
        using var sourceReport = new StreamWriter(Path.Combine(sourcesRoot, "source-recovery.tsv"));
        sourceReport.WriteLine("Assembly\tStatus\tDiagnosticOrLocation\tUnresolvedInstruction");
        var remainingErrors = 0;

        foreach (var assemblyPath in Directory.GetFiles(assembliesRoot, "*.dll").OrderBy(p => p, StringComparer.Ordinal))
        {
            var name = Path.GetFileNameWithoutExtension(assemblyPath);
            // Core framework definitions such as System.Object and System.TypedReference
            // are compiler/runtime primitives. Ship the recovered framework as references.
            if (IsFrameworkAssembly(name))
                continue;
            // These injected bridges retain CIL operations that C# cannot
            // express, including calls on existing constructor receivers and
            // addresses of compiler-named fields. Keep their exact DLL bodies
            // as references instead of decompiling them into recursive wrappers.
            if (name == "Cpp2IL.NativeReferences")
            {
                sourceReport.WriteLine($"{name}\tReferenceOnly\tPreserved injected CIL bridges in References/{name}.dll");
                continue;
            }

            Logger.InfoNewline($"Exporting C# project {name}...", "CsRecovery");
            var projectRoot = Path.Combine(sourcesRoot, name);
            Directory.CreateDirectory(projectRoot);
            var settings = CreateDecompilerSettings();
            var referencePath = Path.Combine(referencesRoot, Path.GetFileName(assemblyPath));
            var resolver = new UniversalAssemblyResolver(referencePath, false, ".NETFramework,Version=v4.7.2");
            resolver.AddSearchDirectory(referencesRoot);
            using var module = new PEFile(referencePath);
            var exporter = new ScopedProjectDecompiler(settings, resolver)
            {
                MaxDegreeOfParallelism = Math.Min(4, Environment.ProcessorCount),
            };
            exporter.DecompileProject(module, projectRoot);
            errors.AddRange(exporter.Errors.Select(e => e.ToString()));

            var projectPath = Path.Combine(projectRoot, name + ".csproj");
            WriteProject(projectPath, name, referencesRoot);
            projects.Add(name + "/" + name + ".csproj");
            remainingErrors += CSharpSourceRestorer.ValidateProject(projectRoot, referencesRoot, sourceReport);
        }

        new XDocument(new XElement("Solution", projects.Select(p => new XElement("Project", new XAttribute("Path", p)))))
            .Save(Path.Combine(sourcesRoot, "Recovered.slnx"));
        File.WriteAllLines(Path.Combine(sourcesRoot, "decompiler-errors.txt"), errors);
        new XDocument(new XElement("Project", new XAttribute("DefaultTargets", "Build"),
            new XElement("ItemGroup", projects.Select(p => new XElement("RecoveredProject", new XAttribute("Include", p)))),
            new XElement("Target", new XAttribute("Name", "Restore"),
                new XElement("MSBuild", new XAttribute("Projects", "@(RecoveredProject)"), new XAttribute("Targets", "Restore"))),
            new XElement("Target", new XAttribute("Name", "Build"),
                new XElement("MSBuild", new XAttribute("Projects", "@(RecoveredProject)"), new XAttribute("Targets", "Build"), new XAttribute("BuildInParallel", "true")))))
            .Save(Path.Combine(sourcesRoot, "Recovered.proj"));
        if (remainingErrors != 0)
            throw new InvalidOperationException($"Recovered C# still has {remainingErrors} compiler errors. See {sourcesRoot}/source-recovery.tsv.");
    }

    internal static DecompilerSettings CreateDecompilerSettings() => new()
    {
        UseSdkStyleProjectFormat = true,
        UseNestedDirectoriesForNamespaces = true,
        ThrowOnAssemblyResolveErrors = false,
        UsingDeclarations = false,
        // Recovered goto targets can use a cast local outside the condition
        // that assigned it. Pattern syntax would restrict that local's scope.
        PatternMatching = false,
        AlwaysUseGlobal = true,
        UsePrimaryConstructorSyntax = false,
        UsePrimaryConstructorSyntaxForNonRecordTypes = false,
        // A C# 14 field-backed getter emits a mutable backing field even when
        // the original getter-only property has an init-only field.
        FieldKeyword = false,
    };

    private sealed class ScopedProjectDecompiler(DecompilerSettings settings, IAssemblyResolver resolver)
        : WholeProjectDecompiler(settings, resolver, null, null, null)
    {
        protected override CSharpDecompiler CreateDecompiler(DecompilerTypeSystem typeSystem)
        {
            var decompiler = base.CreateDecompiler(typeSystem);
            // Recovered CIL already has explicit typed locals. Re-splitting those
            // locals can expand malformed native recovery trees without bound.
            for (var i = decompiler.ILTransforms.Count - 1; i >= 0; i--)
                if (decompiler.ILTransforms[i] is ICSharpCode.Decompiler.IL.Transforms.SplitVariables)
                    decompiler.ILTransforms[i] = new RecoveredVariableSplit();
                else if (decompiler.ILTransforms[i] is ICSharpCode.Decompiler.IL.Transforms.AssignVariableNames)
                    decompiler.ILTransforms[i] = new RecoveredVariableNames();
            for (var i = 0; i < decompiler.AstTransforms.Count; i++)
                if (decompiler.AstTransforms[i] is DeclareVariables)
                    decompiler.AstTransforms[i] = new ScopedVariableDeclarations();
                else if (decompiler.AstTransforms[i] is ReplaceMethodCallsWithOperators)
                    decompiler.AstTransforms[i] = new RecoveredOperatorCalls();
            decompiler.AstTransforms.Add(new RecoveredNativeIntegerOffsets());
            decompiler.AstTransforms.Add(new RecoveredRefLocalInitializers());
            decompiler.AstTransforms.Add(new RecoveredNullReferences());
            decompiler.AstTransforms.Add(new RecoveredOutParameterStorage());
            decompiler.AstTransforms.Add(new RecoveredTupleInitializers());
            decompiler.AstTransforms.Add(new RecoveredAutomaticPropertyAccess());
            decompiler.AstTransforms.Add(new RecoveredPrivateFieldAccess());
            decompiler.AstTransforms.Add(new RecoveredReadonlyFieldWrites());
            decompiler.AstTransforms.Add(new RecoveredConstructorFieldInitializers());
            decompiler.AstTransforms.Add(new RecoveredConstructorInitializers());
            decompiler.AstTransforms.Add(new RecoveredExplicitInterfaceCalls());
            decompiler.AstTransforms.Add(new RecoveredRefReturns());
            decompiler.AstTransforms.Add(new RecoveredNestedPrimitiveTypes());
            decompiler.AstTransforms.Add(new RecoveredReferenceArithmetic());
            decompiler.AstTransforms.Add(new RecoveredAssemblyTypeAliases());
            return decompiler;
        }
    }

    private sealed class RecoveredVariableNames : ICSharpCode.Decompiler.IL.Transforms.IILTransform
    {
        private readonly Dictionary<ITypeDefinition, bool> _largeTypes = new();

        public void Run(ICSharpCode.Decompiler.IL.ILFunction function, ICSharpCode.Decompiler.IL.Transforms.ILTransformContext context)
        {
            // AssignVariableNames scans every member of the declaring type for every
            // method. Generated hotfix bridges can contain tens of thousands of methods.
            var type = function.Method?.DeclaringTypeDefinition;
            if (type != null && !_largeTypes.TryGetValue(type, out _))
                _largeTypes[type] = type.Methods.Skip(500).Any();
            if (function.Warnings.Count == 0 && type != null && !_largeTypes[type])
            {
                new ICSharpCode.Decompiler.IL.Transforms.AssignVariableNames().Run(function, context);
                return;
            }
            var pending = new Stack<ICSharpCode.Decompiler.IL.ILInstruction>();
            pending.Push(function);
            var ordinal = 0;
            while (pending.Count != 0)
            {
                var instruction = pending.Pop();
                if (instruction is ICSharpCode.Decompiler.IL.ILFunction current)
                {
                    var parameterNames = current.Parameters.Select((parameter, index) =>
                        string.IsNullOrEmpty(parameter.Name) ? "P_" + index : parameter.Name).ToArray();
                    var reserved = new HashSet<string>(parameterNames);
                    foreach (var variable in current.Variables)
                    {
                        if (variable.Kind == ICSharpCode.Decompiler.IL.VariableKind.Parameter)
                        {
                            if (variable.Index is { } index && index >= 0 && index < current.Parameters.Count)
                                variable.Name = parameterNames[index];
                            if (current.Method?.AccessorKind is System.Reflection.MethodSemanticsAttributes.Setter
                                or System.Reflection.MethodSemanticsAttributes.Adder or System.Reflection.MethodSemanticsAttributes.Remover
                                && variable.Index == current.Parameters.Count - 1)
                                variable.Name = "value";
                            continue;
                        }
                        string name;
                        do name = "__cpp2ilLocal" + ordinal++; while (!reserved.Add(name));
                        variable.Name = name;
                        variable.HasGeneratedName = true;
                    }
                }
                foreach (var child in instruction.Children)
                    pending.Push(child);
            }
        }
    }

    private sealed class RecoveredVariableSplit : ICSharpCode.Decompiler.IL.Transforms.IILTransform
    {
        public void Run(ICSharpCode.Decompiler.IL.ILFunction function, ICSharpCode.Decompiler.IL.Transforms.ILTransformContext context)
        {
            if (function.Warnings.Count == 0)
                new ICSharpCode.Decompiler.IL.Transforms.SplitVariables().Run(function, context);
        }
    }

    private sealed class ScopedVariableDeclarations : IAstTransform
    {
        public void Run(AstNode root, TransformContext context)
        {
            // Locals from separate members cannot collide. Resolving all of them
            // together becomes quadratic for generated bridge types with thousands
            // of methods, so retain the original transform's rules within each member.
            if (root is EntityDeclaration and not TypeDeclaration)
            {
                new DeclareVariables().Run(root, context);
                return;
            }
            foreach (var child in root.Children.ToList())
                Run(child, context);
        }
    }

    internal static bool IsFrameworkAssembly(string name)
        => name is "mscorlib" or "netstandard" or "System" or "Microsoft.CSharp"
           || name.StartsWith("System.", StringComparison.Ordinal)
           || name.StartsWith("Mono.", StringComparison.Ordinal);

    private static void WriteProject(string projectPath, string name, string assembliesRoot)
    {
        var references = Directory.GetFiles(assembliesRoot, "*.dll")
            .Where(p => Path.GetFileNameWithoutExtension(p) != name)
            .OrderBy(p => p, StringComparer.Ordinal)
            .Select(p => new XElement("Reference", new XAttribute("Include", Path.GetFileNameWithoutExtension(p)),
                new XElement("HintPath", "../../References/" + Path.GetFileName(p)),
                new XElement("Aliases", "global," + CSharpAssemblyAliases.Name(Path.GetFileNameWithoutExtension(p))),
                new XElement("Private", "false")));
        new XDocument(new XElement("Project", new XAttribute("Sdk", "Microsoft.NET.Sdk"),
            new XElement("PropertyGroup",
                new XElement("TargetFramework", "net10.0"),
                new XElement("AssemblyName", name),
                new XElement("LangVersion", "latest"),
                new XElement("AllowUnsafeBlocks", "true"),
                new XElement("NoStdLib", "true"),
                new XElement("DisableImplicitFrameworkReferences", "true"),
                new XElement("GenerateAssemblyInfo", "false"),
                new XElement("GenerateTargetFrameworkAttribute", "false"),
                new XElement("EnableNETAnalyzers", "false"),
                new XElement("Nullable", "disable")),
            new XElement("ItemGroup", references)))
            .Save(projectPath);
    }
}
