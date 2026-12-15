using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Cpp2IL.Core.Logging;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Checks recovered C# against the game's assembly graph. Keeps valid code, makes
/// representable native conversions explicit, and guards only unsupported paths.
/// Every guard is reported with the original expression or body for further recovery.
/// </summary>
public static class CSharpSourceRestorer
{
    private const string GuardName = "global::Cpp2ILRecovered.RecoveryGuard";
    private const string GuardSource = """
        namespace Cpp2ILRecovered
        {
            internal static class RecoveryGuard
            {
                public static T Fail<T>(string message)
                {
                    throw new global::System.NotSupportedException(message);
                }
                public static ref T FailRef<T>(string message)
                {
                    throw new global::System.NotSupportedException(message);
                }
                public static unsafe TTo BitCast<TFrom, TTo>(TFrom value)
                    where TFrom : unmanaged where TTo : unmanaged
                {
                    if (sizeof(TFrom) != sizeof(TTo))
                        throw new global::System.NotSupportedException("Cpp2IL: incomplete native value; see source-recovery.tsv.");
                    return *(TTo*)&value;
                }
            }
        }
        """;

    public static int RestoreProject(string projectRoot, string referencesRoot, TextWriter report)
    {
        var name = Path.GetFileName(projectRoot);
        var references = Directory.GetFiles(referencesRoot, "*.dll")
            .Where(p => Path.GetFileNameWithoutExtension(p) != name)
            .Select(p => MetadataReference.CreateFromFile(p)).ToList();
        var helper = Path.Combine(projectRoot, "__Cpp2ILRecovery.cs");
        File.WriteAllText(helper, GuardSource);
        var trees = Directory.GetFiles(projectRoot, "*.cs", SearchOption.AllDirectories)
            .Where(p => !p.Contains(Path.DirectorySeparatorChar + "obj" + Path.DirectorySeparatorChar)
                        && !p.Contains(Path.DirectorySeparatorChar + "bin" + Path.DirectorySeparatorChar))
            .Select(p => (SyntaxTree)CSharpSyntaxTree.ParseText(File.ReadAllText(p), path: p)).ToList();

        for (var round = 0; round < 11; round++)
        {
            var compilation = CSharpCompilation.Create(name, trees, references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true,
                    assemblyIdentityComparer: DesktopAssemblyIdentityComparer.Default));
            var diagnostics = compilation.GetDiagnostics().Where(d => d.Severity == DiagnosticSeverity.Error).ToList();
            Logger.InfoNewline($"{name}: C# validation pass {round}: {diagnostics.Count} errors", "CsRecovery");
            if (diagnostics.Count == 0)
                return 0;
            if (round == 10)
            {
                WriteRemaining(diagnostics);
                return diagnostics.Count;
            }
            var changes = 0;
            var byTree = diagnostics.Where(d => d.Location.SourceTree != null)
                .GroupBy(d => d.Location.SourceTree!).ToDictionary(g => g.Key, g => g.ToList());
            var promotions = FindInaccessibleSourceTypes(compilation, diagnostics);
            foreach (var tree in trees.ToList())
            {
                byTree.TryGetValue(tree, out var errors);
                if (errors == null && !promotions.ContainsKey(tree))
                    continue;
                var root = tree.GetRoot();
                var model = compilation.GetSemanticModel(tree);
                var replacements = new Dictionary<SyntaxNode, SyntaxNode>();
                var actions = new Dictionary<SyntaxNode, (string Action, string Message, int Line)>();
                var failures = new HashSet<SyntaxNode>();
                if (promotions.TryGetValue(tree, out var exposedTypes))
                    foreach (var declaration in exposedTypes)
                    {
                        replacements[declaration] = declaration.WithModifiers(SyntaxFactory.TokenList(
                            declaration.Modifiers.Where(t => !t.IsKind(SyntaxKind.PublicKeyword) && !t.IsKind(SyntaxKind.PrivateKeyword)
                                && !t.IsKind(SyntaxKind.ProtectedKeyword) && !t.IsKind(SyntaxKind.InternalKeyword))
                                .Prepend(SyntaxFactory.Token(SyntaxKind.PublicKeyword).WithTrailingTrivia(SyntaxFactory.Space))));
                        actions[declaration] = ("ExposeType", "Type is required by an accessible CLR signature", declaration.GetLocation().GetLineSpan().StartLinePosition.Line + 1);
                    }
                foreach (var error in errors ?? [])
                {
                    var node = root.FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true);
                    if (error.Id == "CS0426" && node.AncestorsAndSelf().OfType<NameSyntax>().LastOrDefault() is QualifiedNameSyntax qualified
                        && !qualified.ToString().StartsWith("global::", StringComparison.Ordinal))
                    {
                        replacements[qualified] = SyntaxFactory.ParseName("global::" + qualified).WithTriviaFrom(qualified);
                        actions[qualified] = ("GlobalTypeName", error.GetMessage(), error.Location.GetLineSpan().StartLinePosition.Line + 1);
                        continue;
                    }
                    var ctorInitializer = node.AncestorsAndSelf().OfType<ConstructorInitializerSyntax>().FirstOrDefault();
                    if (ctorInitializer != null && error.Id is "CS7036" or "CS1729")
                    {
                        var info = model.GetSymbolInfo(ctorInitializer);
                        var candidates = info.CandidateSymbols.OfType<IMethodSymbol>()
                            .Concat(info.Symbol is IMethodSymbol resolved ? [resolved] : Array.Empty<IMethodSymbol>())
                            .Where(m => m.Parameters.Length > ctorInitializer.ArgumentList.Arguments.Count)
                            .OrderBy(m => m.Parameters.Length).ToList();
                        var constructor = ctorInitializer.Parent as ConstructorDeclarationSyntax;
                        var ownParameters = constructor == null ? [] : model.GetDeclaredSymbol(constructor)?.Parameters.ToList() ?? [];
                        var candidate = candidates.FirstOrDefault();
                        if (candidate != null)
                        {
                            var arguments = ctorInitializer.ArgumentList.Arguments;
                            foreach (var parameter in candidate.Parameters.Skip(arguments.Count))
                            {
                                var matching = ownParameters.FirstOrDefault(p => p.Name == parameter.Name
                                    && SymbolEqualityComparer.Default.Equals(p.Type, parameter.Type));
                                var argumentExpression = matching != null ? SyntaxFactory.IdentifierName("@" + matching.Name)
                                    : SyntaxFactory.ParseExpression($"{GuardName}.{(parameter.RefKind == RefKind.None ? "Fail" : "FailRef")}<{parameter.Type.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat)}>({Literal("Cpp2IL: missing recovered constructor argument " + parameter.Name)})");
                                var argument = SyntaxFactory.Argument(argumentExpression);
                                if (parameter.RefKind != RefKind.None)
                                    argument = argument.WithRefKindKeyword(SyntaxFactory.Token(parameter.RefKind == RefKind.Out ? SyntaxKind.OutKeyword : SyntaxKind.RefKeyword));
                                arguments = arguments.Add(argument);
                            }
                            replacements[ctorInitializer] = ctorInitializer.WithArgumentList(ctorInitializer.ArgumentList.WithArguments(arguments));
                            actions[ctorInitializer] = ("ConstructorArguments", error.GetMessage(), error.Location.GetLineSpan().StartLinePosition.Line + 1);
                            continue;
                        }
                    }
                    var owner = node.AncestorsAndSelf().FirstOrDefault(n => n is BaseMethodDeclarationSyntax
                        or AccessorDeclarationSyntax or PropertyDeclarationSyntax or IndexerDeclarationSyntax);
                    var body = owner == null ? null : Body(owner);
                    var arrow = owner == null ? null : Arrow(owner);
                    var initializer = node.AncestorsAndSelf().OfType<EqualsValueClauseSyntax>().FirstOrDefault();
                    var fieldInitializer = initializer?.Parent is VariableDeclaratorSyntax { Parent.Parent: FieldDeclarationSyntax }
                        or PropertyDeclarationSyntax;
                    var inBody = body != null && body.FullSpan.Contains(error.Location.SourceSpan)
                        || arrow != null && arrow.FullSpan.Contains(error.Location.SourceSpan) || ctorInitializer != null;
                    if (error.Id == "CS0106" && owner is MethodDeclarationSyntax { ExplicitInterfaceSpecifier: not null } explicitMethod)
                    {
                        replacements[explicitMethod] = explicitMethod.WithModifiers(SyntaxFactory.TokenList(explicitMethod.Modifiers.Where(t => !t.IsKind(SyntaxKind.VirtualKeyword))));
                        actions[explicitMethod] = ("ExplicitInterface", error.GetMessage(), error.Location.GetLineSpan().StartLinePosition.Line + 1);
                        continue;
                    }
                    if (!inBody && !fieldInitializer && error.Id is not "CS0177" and not "CS0221")
                        continue;
                    var message = error.Id + ": " + error.GetMessage();
                    var expression = fieldInitializer ? initializer!.Value
                        : node.AncestorsAndSelf().OfType<ExpressionSyntax>().FirstOrDefault(IsValueExpression);
                    if (error.Id == "CS0221" && initializer != null)
                        expression = initializer.Value;
                    if (error.Id == "CS0027" && ctorInitializer != null
                        && node.AncestorsAndSelf().OfType<ArgumentSyntax>().FirstOrDefault() is { } ctorArgument)
                    {
                        var targetInfo = model.GetSymbolInfo(ctorInitializer);
                        var target = targetInfo.Symbol as IMethodSymbol ?? targetInfo.CandidateSymbols.OfType<IMethodSymbol>().FirstOrDefault();
                        var currentConstructor = ctorInitializer.Parent is ConstructorDeclarationSyntax ctor ? model.GetDeclaredSymbol(ctor) : null;
                        var position = ctorInitializer.ArgumentList.Arguments.IndexOf(ctorArgument);
                        var parameter = target != null && position >= 0 && position < target.Parameters.Length ? target.Parameters[position] : null;
                        var matching = parameter == null ? null : currentConstructor?.Parameters.FirstOrDefault(p => p.Name == parameter.Name
                            && SymbolEqualityComparer.Default.Equals(p.Type, parameter.Type));
                        if (matching != null)
                        {
                            replacements[ctorArgument.Expression] = SyntaxFactory.IdentifierName("@" + matching.Name).WithTriviaFrom(ctorArgument.Expression);
                            actions[ctorArgument.Expression] = ("ConstructorParameter", error.GetMessage(), error.Location.GetLineSpan().StartLinePosition.Line + 1);
                            continue;
                        }
                        expression = ctorArgument.Expression;
                    }
                    ITypeSymbol? type = null;
                    if (expression != null)
                    {
                        type = model.GetTypeInfo(expression).ConvertedType ?? model.GetTypeInfo(expression).Type;
                        if (type?.TypeKind == TypeKind.Error) type = null;
                        if (fieldInitializer && initializer!.Parent is VariableDeclaratorSyntax variable)
                            type = (model.GetDeclaredSymbol(variable) as IFieldSymbol)?.Type ?? type;
                        if (fieldInitializer && initializer!.Parent is PropertyDeclarationSyntax propertyDeclaration)
                            type = model.GetDeclaredSymbol(propertyDeclaration)?.Type ?? type;
                        if (type == null && expression.Parent is ReturnStatementSyntax)
                            type = (model.GetEnclosingSymbol(expression.SpanStart) as IMethodSymbol)?.ReturnType;
                        if (type == null && expression.Parent is EqualsValueClauseSyntax { Parent: VariableDeclaratorSyntax { Parent: VariableDeclarationSyntax declaration } })
                            type = model.GetTypeInfo(declaration.Type).Type;
                        if (type == null && expression.Parent is IfStatementSyntax or WhileStatementSyntax or ForStatementSyntax)
                            type = compilation.GetSpecialType(SpecialType.System_Boolean);
                    }
                    if (expression != null && error.Id == "CS0221")
                    {
                        expression = expression.AncestorsAndSelf().OfType<CastExpressionSyntax>().FirstOrDefault() ?? expression;
                        replacements[expression] = SyntaxFactory.CheckedExpression(SyntaxKind.UncheckedExpression,
                            expression.WithoutTrivia()).WithTriviaFrom(expression);
                        Record("Unchecked", expression);
                        continue;
                    }
                    if (error.Id == "CS0030" && expression is CastExpressionSyntax handleCast
                        && model.GetTypeInfo(handleCast.Type).Type?.ToDisplayString() == "System.RuntimeTypeHandle"
                        && model.GetTypeInfo(handleCast.Expression).Type?.ToDisplayString() == "System.Type")
                    {
                        replacements[expression] = SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression,
                            SyntaxFactory.ParenthesizedExpression(handleCast.Expression.WithoutTrivia()), SyntaxFactory.IdentifierName("TypeHandle")).WithTriviaFrom(expression);
                        Record("TypeHandle", expression);
                        continue;
                    }
                    if (error.Id is "CS0122" or "CS1061" or "CS0117" && expression is MemberAccessExpressionSyntax member
                        && model.GetTypeInfo(member.Expression).Type is { } receiverType)
                    {
                        var memberName = member.Name.Identifier.ValueText;
                        var propertyName = memberName.EndsWith("__BackingField", StringComparison.Ordinal)
                            ? memberName[..^"__BackingField".Length] : memberName.TrimStart('_');
                        if (propertyName.Length != 0)
                            propertyName = char.ToUpperInvariant(propertyName[0]) + propertyName[1..];
                        var property = receiverType.GetMembers().OfType<IPropertySymbol>().FirstOrDefault(p => p.Name == propertyName && p.GetMethod != null
                            && p.DeclaredAccessibility != Accessibility.Private);
                        if (property != null)
                        {
                            var receiver = property.IsStatic ? SyntaxFactory.ParseExpression(receiverType.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat)) : member.Expression;
                            replacements[expression] = member.WithExpression(receiver).WithName(SyntaxFactory.IdentifierName(property.Name));
                            Record("BackingProperty", expression);
                            continue;
                        }
                    }
                    if ((round < 4 || fieldInitializer || ctorInitializer != null) && expression != null && type != null
                        && type.TypeKind != TypeKind.Error && !type.IsRefLikeType && type is not IPointerTypeSymbol
                        && type.SpecialType != SpecialType.System_Void && !expression.ContainsDiagnostics)
                    {
                        var typeName = type.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat);
                        if (error.Id is "CS0266" or "CS0029" or "CS1503")
                        {
                            var actual = model.GetTypeInfo(expression).Type;
                            if (actual != null)
                            {
                                var conversion = compilation.ClassifyConversion(actual, type);
                                if (conversion.Exists && !conversion.IsUserDefined
                                    && (conversion.IsReference || conversion.IsNumeric || conversion.IsEnumeration || conversion.IsUnboxing))
                                {
                                    replacements[expression] = SyntaxFactory.CastExpression(SyntaxFactory.ParseTypeName(typeName),
                                        SyntaxFactory.ParenthesizedExpression(expression.WithoutTrivia())).WithTriviaFrom(expression);
                                    Record("Cast", expression);
                                    continue;
                                }
                            }
                        }
                        // IL2CPP stores packed value types as primitive bit patterns.
                        // Reinterpret only unmanaged types, with a size check at runtime.
                        if (error.Id == "CS0030" && expression is CastExpressionSyntax cast && type.IsUnmanagedType)
                        {
                            var from = model.GetTypeInfo(cast.Expression).Type;
                            if (from is { IsUnmanagedType: true } && from.TypeKind != TypeKind.Error)
                            {
                                var fromName = from.ToDisplayString(SymbolDisplayFormat.FullyQualifiedFormat);
                                replacements[expression] = SyntaxFactory.ParseExpression(
                                    $"{GuardName}.BitCast<{fromName}, {typeName}>({cast.Expression.WithoutTrivia()})").WithTriviaFrom(expression);
                                Record("BitCast", expression);
                                continue;
                            }
                        }
                        replacements[expression] = SyntaxFactory.ParseExpression(
                            $"{GuardName}.Fail<{typeName}>({Literal("Cpp2IL: " + message + "; see source-recovery.tsv.")})").WithTriviaFrom(expression);
                        Record("GuardExpression", expression);
                        continue;
                    }
                    if (expression?.Parent is ExpressionStatementSyntax statement)
                    {
                        replacements[statement] = SyntaxFactory.ParseStatement(
                            $"throw new global::System.NotSupportedException({Literal("Cpp2IL: " + message + "; see source-recovery.tsv.")});").WithTriviaFrom(statement);
                        Record("GuardStatement", statement);
                        continue;
                    }
                    if (owner != null && (inBody || error.Id == "CS0177"))
                    {
                        failures.Add(owner);
                        Record("GuardBody", owner);
                    }

                    void Record(string action, SyntaxNode original)
                    {
                        var line = error.Location.GetLineSpan().StartLinePosition.Line + 1;
                        actions[original] = (action, message, line);
                    }
                }
                foreach (var owner in failures)
                    replacements[owner] = WithFailureBody(owner);
                var selected = replacements.Keys.Where(n => !n.Ancestors().Any(replacements.ContainsKey)).ToList();
                if (selected.Count == 0) continue;
                foreach (var original in selected)
                {
                    var action = actions[original];
                    report.WriteLine($"{name}\t{RelativeFileName(projectRoot, tree.FilePath)}\t{action.Line}\t{action.Action}\t{Escape(action.Message)}\t{Escape(original.ToFullString())}");
                }
                root = root.ReplaceNodes(selected, (old, _) => replacements[old]);
                changes += selected.Count;
                // Whole-tree whitespace normalization is quadratic on the large
                // static array initializers generated by some IL2CPP applications.
                var text = root.ToFullString();
                File.WriteAllText(tree.FilePath, text);
                trees[trees.IndexOf(tree)] = CSharpSyntaxTree.ParseText(text, path: tree.FilePath);
            }
            report.Flush();
            if (changes == 0)
            {
                WriteRemaining(diagnostics);
                return diagnostics.Count;
            }
        }
        throw new InvalidOperationException("C# validation did not converge.");

        void WriteRemaining(List<Diagnostic> diagnostics)
        {
            foreach (var error in diagnostics)
                report.WriteLine($"{name}\tRemaining\t{Escape(error.ToString())}");
            report.Flush();
        }
    }

    private static string Escape(string text) => text.Replace("\\", "\\\\").Replace("\t", "\\t").Replace("\r", "\\r").Replace("\n", "\\n");
    private static string Literal(string text) => SyntaxFactory.LiteralExpression(SyntaxKind.StringLiteralExpression, SyntaxFactory.Literal(text)).ToFullString();
    private static string RelativeFileName(string root, string file)
        => Path.GetFullPath(file)[(Path.GetFullPath(root).TrimEnd(Path.DirectorySeparatorChar).Length + 1)..];

    private static bool IsValueExpression(ExpressionSyntax expression)
    {
        if (expression.Parent is TypeSyntax)
            return false;
        SyntaxNode position = expression;
        while (position.Parent is TypeSyntax parent)
            position = parent;
        return position.Parent switch
        {
            CastExpressionSyntax cast => cast.Expression == position,
            VariableDeclarationSyntax declaration => declaration.Type != position,
            DeclarationExpressionSyntax declaration => declaration.Type != position,
            ObjectCreationExpressionSyntax creation => creation.Type != position,
            ArrayCreationExpressionSyntax creation => creation.Type != position,
            StackAllocArrayCreationExpressionSyntax creation => creation.Type != position,
            MemberAccessExpressionSyntax member => member.Expression == position,
            ParameterSyntax or TypeArgumentListSyntax or QualifiedNameSyntax or AliasQualifiedNameSyntax
                or TypeOfExpressionSyntax or SizeOfExpressionSyntax or DefaultExpressionSyntax or TupleElementSyntax
                or TypePatternSyntax or DeclarationPatternSyntax or CatchDeclarationSyntax => false,
            _ => true
        };
    }

    private static Dictionary<SyntaxTree, HashSet<TypeDeclarationSyntax>> FindInaccessibleSourceTypes(CSharpCompilation compilation, List<Diagnostic> errors)
    {
        var result = new Dictionary<SyntaxTree, HashSet<TypeDeclarationSyntax>>();
        var visited = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
        foreach (var error in errors.Where(e => e.Id is "CS0050" or "CS0051" or "CS0052" or "CS0060" or "CS0061" or "CS0703"))
        {
            if (error.Location.SourceTree is not { } tree) continue;
            var model = compilation.GetSemanticModel(tree);
            var node = tree.GetRoot().FindNode(error.Location.SourceSpan, getInnermostNodeForTie: true);
            var declaration = node.AncestorsAndSelf().OfType<MemberDeclarationSyntax>().FirstOrDefault();
            switch (declaration)
            {
                case FieldDeclarationSyntax field:
                    Expose(model.GetTypeInfo(field.Declaration.Type).Type);
                    break;
                case BaseMethodDeclarationSyntax method when model.GetDeclaredSymbol(method) is IMethodSymbol symbol:
                    Expose(symbol.ReturnType);
                    foreach (var parameter in symbol.Parameters) Expose(parameter.Type);
                    foreach (var constraint in symbol.TypeParameters.SelectMany(p => p.ConstraintTypes)) Expose(constraint);
                    break;
                case TypeDeclarationSyntax type when model.GetDeclaredSymbol(type) is INamedTypeSymbol symbol:
                    Expose(symbol.BaseType);
                    foreach (var implemented in symbol.Interfaces) Expose(implemented);
                    foreach (var constraint in symbol.TypeParameters.SelectMany(p => p.ConstraintTypes)) Expose(constraint);
                    break;
            }
        }
        return result;

        void Expose(ITypeSymbol? type)
        {
            if (type == null || !visited.Add(type)) return;
            if (type is IArrayTypeSymbol array) { Expose(array.ElementType); return; }
            if (type is IPointerTypeSymbol pointer) { Expose(pointer.PointedAtType); return; }
            if (type is not INamedTypeSymbol named) return;
            foreach (var argument in named.TypeArguments) Expose(argument);
            Expose(named.ContainingType);
            if (named.DeclaredAccessibility == Accessibility.Public) return;
            foreach (var reference in named.OriginalDefinition.DeclaringSyntaxReferences)
                if (reference.GetSyntax() is TypeDeclarationSyntax declaration)
                {
                    if (!result.TryGetValue(reference.SyntaxTree, out var declarations))
                        result[reference.SyntaxTree] = declarations = [];
                    declarations.Add(declaration);
                }
        }
    }
    private static BlockSyntax? Body(SyntaxNode node) => node switch { BaseMethodDeclarationSyntax m => m.Body, AccessorDeclarationSyntax a => a.Body, _ => null };
    private static ArrowExpressionClauseSyntax? Arrow(SyntaxNode node) => node switch
    {
        BaseMethodDeclarationSyntax m => m.ExpressionBody, AccessorDeclarationSyntax a => a.ExpressionBody,
        PropertyDeclarationSyntax p => p.ExpressionBody, IndexerDeclarationSyntax p => p.ExpressionBody, _ => null
    };
    private static SyntaxNode WithFailureBody(SyntaxNode node)
    {
        var body = SyntaxFactory.Block(SyntaxFactory.ParseStatement(
            "throw new global::System.NotSupportedException(\"Cpp2IL: recovered body is incomplete; see source-recovery.tsv.\");"));
        return node switch
        {
            MethodDeclarationSyntax m => m.WithBody(body).WithExpressionBody(null).WithSemicolonToken(default),
            ConstructorDeclarationSyntax m => m.WithBody(body).WithExpressionBody(null).WithSemicolonToken(default),
            DestructorDeclarationSyntax m => m.WithBody(body).WithExpressionBody(null).WithSemicolonToken(default),
            OperatorDeclarationSyntax m => m.WithBody(body).WithExpressionBody(null).WithSemicolonToken(default),
            ConversionOperatorDeclarationSyntax m => m.WithBody(body).WithExpressionBody(null).WithSemicolonToken(default),
            AccessorDeclarationSyntax a => a.WithBody(body).WithExpressionBody(null).WithSemicolonToken(default),
            PropertyDeclarationSyntax p => p.WithExpressionBody(null).WithSemicolonToken(default).WithAccessorList(SyntaxFactory.AccessorList(
                SyntaxFactory.SingletonList(SyntaxFactory.AccessorDeclaration(SyntaxKind.GetAccessorDeclaration).WithBody(body)))),
            IndexerDeclarationSyntax p => p.WithExpressionBody(null).WithSemicolonToken(default).WithAccessorList(SyntaxFactory.AccessorList(
                SyntaxFactory.SingletonList(SyntaxFactory.AccessorDeclaration(SyntaxKind.GetAccessorDeclaration).WithBody(body)))),
            _ => node
        };
    }
}
