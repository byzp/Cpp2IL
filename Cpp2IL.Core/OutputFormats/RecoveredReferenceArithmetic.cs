using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Utils;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// Synthesized byref arithmetic is CIL pointer arithmetic, independent of the
// overloads available in the original framework's Unsafe type. Use portable
// CIL helpers without changing any original framework method calls.
internal sealed class RecoveredReferenceArithmetic : IAstTransform
{
    // Attached only to a scalar storage read synthesized by our own transform.
    internal sealed class Reinterpretation { }
    private static readonly ConditionalWeakTable<ICompilation, HashSet<string>> PreparedApis = new();

    public void Run(AstNode root, TransformContext context)
    {
        if (context == null) return;
        // The reference DLL can be needed for a synthesized operation even
        // when no original type token made ILSpy load it into the type system.
        var helpers = PreparedApis.GetValue(context.TypeSystem, GetPreparedApis);
        var alias = CSharpAssemblyAliases.Name("Cpp2IL.NativeReferences");
        foreach (var call in root.DescendantsAndSelf.OfType<InvocationExpression>().ToArray())
        {
            if (call.Target is not MemberReferenceExpression { Target: TypeReferenceExpression target } member) continue;
            string name;
            if (call.Annotation<Reinterpretation>() != null && member.MemberName == "As"
                && member.TypeArguments.Count == 2 && call.Arguments.Count == 1)
                name = "Reinterpret";
            else if (target.Type.GetResolveResult() is not TypeResolveResult { Type.FullName: "System.Runtime.CompilerServices.Unsafe" }) continue;
            else if (IsSynthesizedCallArgument(call, member)) name = "Reinterpret";
            else if (call.GetResolveResult() is InvocationResolveResult invoked)
            {
                // Older generated IL imported the host CLR's intrinsic. It
                // cannot be referenced through an input framework's alias.
                // Match only that exact two-generic byref identity operation.
                if (invoked.Member is not IMethod method || method.Name != "As" || !method.IsStatic
                    || method.ParentModule?.AssemblyName != typeof(System.Runtime.CompilerServices.Unsafe).Assembly.GetName().Name
                    || method.MemberDefinition is not IMethod { TypeParameters.Count: 2,
                        ReturnType: ByReferenceType { ElementType: ITypeParameter { Index: 1 } },
                        Parameters: [ { Type: ByReferenceType { ElementType: ITypeParameter { Index: 0 } } } ] }
                    || member.TypeArguments.Count != 2 || call.Arguments.Count != 1) continue;
                name = "Reinterpret";
            }
            else if (member.MemberName == "As" && member.TypeArguments.Count == 2
                && call.Arguments.Count == 1 && call.Arguments.First() is DirectionExpression { FieldDirection: FieldDirection.Ref }
                && (call.Annotation<LdObj>() != null || call.Annotation<StObj>() != null))
                name = "Reinterpret";
            else if (member.MemberName is "Add" or "Subtract" or "AddByteOffset" && call.Arguments.Count == 2
                && call.Arguments.First() is DirectionExpression { FieldDirection: FieldDirection.Ref }
                && call.Annotation<BinaryNumericInstruction>() is { } binary
                && binary.Operator == (member.MemberName == "Subtract" ? BinaryNumericOperator.Sub : BinaryNumericOperator.Add))
            {
                name = member.MemberName;
                if (!helpers.Contains(name)) continue;
                var offset = call.Arguments.Last();
                if (offset.GetResolveResult()?.Type.FullName != "System.IntPtr"
                    && offset is not CastExpression { Type: ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveType { Keyword: "nint" } })
                    offset.ReplaceWith(new UncheckedExpression(new CastExpression(new ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveType("nint"), offset.Clone())));
            }
            else continue;
            if (!helpers.Contains(name)) continue;
            AstType storage = new MemberType(new SimpleType(alias), "Cpp2ILInjected") { IsDoubleColon = true };
            storage = new MemberType(storage, "NativeReferenceStorage");
            member.Target = new TypeReferenceExpression(storage);
            member.MemberName = name;
        }
    }

    // ILSpy adds an unbound Unsafe.As for a CIL call that consumes a differently
    // typed managed reference. The original call and both reference types prove
    // the conversion; a real Unsafe.As invocation must retain its own target.
    private static bool IsSynthesizedCallArgument(InvocationExpression call, MemberReferenceExpression member)
    {
        if (member.MemberName != "As" || member.TypeArguments.Count != 2 || call.Arguments.Count != 1
            || call.Annotation<ILInstruction>() != null || call.GetResolveResult() is InvocationResolveResult
            || call.Arguments.First() is not DirectionExpression { FieldDirection: FieldDirection.Ref } input
            || input.GetResolveResult()?.Type is not ByReferenceType source
            || !source.ElementType.Equals(member.TypeArguments.First().GetResolveResult()?.Type)
            || call.Parent is not DirectionExpression { FieldDirection: FieldDirection.Ref, Parent: InvocationExpression parent } direction
            || parent.Annotation<CallInstruction>() is not { } instruction
            || instruction.Method.Parameters.Count != parent.Arguments.Count) return false;
        var index = parent.Arguments.ToArray().ToList().IndexOf(direction);
        var nativeIndex = index + (instruction.Method.IsStatic ? 0 : 1);
        return index >= 0 && nativeIndex < instruction.Arguments.Count
            && instruction.Arguments[nativeIndex] is not CallInstruction { Method.Name: "As", Method.DeclaringType.FullName: "System.Runtime.CompilerServices.Unsafe" }
            && instruction.Method.Parameters[index].Type is ByReferenceType target
            && target.ElementType.Equals(member.TypeArguments.Last().GetResolveResult()?.Type);
    }

    private static HashSet<string> GetPreparedApis(ICompilation compilation)
    {
        var result = new HashSet<string>();
        if (compilation.MainModule.MetadataFile?.FileName is not { } file
            || Path.GetDirectoryName(file) is not { Length: > 0 } directory) return result;
        var path = Path.Combine(directory, "Cpp2IL.NativeReferences.dll");
        if (!File.Exists(path)) return result;
        var module = ModuleDefinition.FromFile(path);
        if (module.Assembly?.Name != "Cpp2IL.NativeReferences") return result;
        var storage = module.GetAllTypes().SingleOrDefault(type => type.FullName == "Cpp2ILInjected.NativeReferenceStorage" && type.IsPublic);
        if (storage == null) return result;
        foreach (var method in storage.Methods.Where(method => method.IsPublic && method.IsStatic && method.Signature != null))
        {
            var signature = method.Signature!;
            if (method.Name == "Reinterpret" && signature is { GenericParameterCount: 2,
                ReturnType: ByReferenceTypeSignature { BaseType: GenericParameterSignature { ParameterType: GenericParameterType.Method, Index: 1 } },
                ParameterTypes: [ByReferenceTypeSignature { BaseType: GenericParameterSignature { ParameterType: GenericParameterType.Method, Index: 0 } }] }
                || method.Name?.ToString() is "Add" or "Subtract" or "AddByteOffset" && signature is { GenericParameterCount: 1,
                    ReturnType: ByReferenceTypeSignature { BaseType: GenericParameterSignature { ParameterType: GenericParameterType.Method, Index: 0 } },
                    ParameterTypes: [ByReferenceTypeSignature { BaseType: GenericParameterSignature { ParameterType: GenericParameterType.Method, Index: 0 } },
                        CorLibTypeSignature { ElementType: ElementType.I }] }) result.Add(method.Name!);
        }
        return result;
    }
}
