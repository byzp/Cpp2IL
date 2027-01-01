using System;
using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// A recovered constructor can initialize metadata before calling this/base.
// Execute that same prelude while evaluating its initializer, retaining the
// original constructor call and post-call body. The separate nested helper has
// no cctor and does not initialize its enclosing type merely by being called.
internal sealed class RecoveredConstructorInitializers : IAstTransform
{
    public void Run(AstNode root, TransformContext context)
    {
        foreach (var constructor in root.DescendantsAndSelf.OfType<ConstructorDeclaration>().ToArray())
        {
            if (constructor.Parent is not TypeDeclaration { ClassType: ClassType.Class } owner
                || constructor.Body == null || constructor.Initializer != null
                || constructor.GetSymbol() is not IMethod ownMethod
                || constructor.Parameters.Any(parameter => parameter.ParameterModifier == ReferenceKind.Out || parameter.Type == null || string.IsNullOrEmpty(parameter.Name))
                || HasInstanceInitializers(owner)) continue;
            var statements = constructor.Body.Statements.ToArray();
            var matches = statements.Select((statement, index) => (statement, index)).Where(pair =>
                pair.statement is ExpressionStatement { Expression: InvocationExpression call }
                && call.GetSymbol() is IMethod { IsConstructor: true, IsStatic: false } candidateCtor
                && Receiver(call, candidateCtor, ownMethod, out _)).ToArray();
            if (matches is not [var match] || match.statement is not ExpressionStatement { Expression: InvocationExpression invocation }
                || invocation.GetSymbol() is not IMethod called || invocation.Target is not MemberReferenceExpression member
                || called.Parameters.Count != invocation.Arguments.Count) continue;
            if (!Receiver(invocation, called, ownMethod, out var isThis)) continue;
            if (isThis ? !SameType(called.DeclaringType, ownMethod.DeclaringType) || WouldCycle(owner, ownMethod, called)
                : !ownMethod.DeclaringType.DirectBaseTypes.Any(type => SameType(type, called.DeclaringType))) continue;
            if (constructor.Body.Descendants.OfType<InvocationExpression>().Count(call => call.GetSymbol() is IMethod { IsConstructor: true } candidateCtor
                && Receiver(call, candidateCtor, ownMethod, out _)) != 1) continue;
            var parameters = new HashSet<string>(constructor.Parameters.Select(parameter => parameter.Name!));
            var locals = new HashSet<string>();
            var prefix = statements.Take(match.index).ToArray();
            var labels = new HashSet<string>(prefix.SelectMany(statement => statement.DescendantsAndSelf.OfType<LabelStatement>()).Select(label => label.Label).OfType<string>());
            if (prefix.Any(statement => !Prelude(statement, parameters, locals, labels))) continue;
            var suffix = statements.Skip(match.index + 1).ToArray();
            if (suffix.SelectMany(statement => statement.DescendantsAndSelf.OfType<IdentifierExpression>()).Any(identifier => locals.Contains(identifier.Identifier))) continue;
            if (suffix.SelectMany(statement => statement.DescendantsAndSelf.OfType<GotoStatement>()).Any(jump => jump.Label is { } label && labels.Contains(label))) continue;
            var arguments = invocation.Arguments.ToArray();
            if (arguments.Any(argument => argument.DescendantsAndSelf.Any(node => node is ThisReferenceExpression or BaseReferenceExpression))) continue;
            if (arguments.Length > 0 && (called.Parameters[0].Type.Kind == TypeKind.ByReference
                    || !Argument(arguments[0], parameters, locals))
                || arguments.Skip(1).Any(argument => !Argument(argument, parameters, new HashSet<string>()))) continue;

            var names = new HashSet<string>(owner.Members.OfType<EntityDeclaration>().Select(entity => entity.Name));
            names.UnionWith(owner.TypeParameters.Select(parameter => parameter.Name));
            names.UnionWith(parameters);
            names.UnionWith(locals);
            names.Add(owner.Name);
            var ordinal = 0; string helperName;
            do helperName = "Cpp2ILConstructorPrelude_" + ordinal++; while (!names.Add(helperName));
            var helper = new TypeDeclaration
            {
                Name = helperName, ClassType = ClassType.Class,
                Modifiers = Modifiers.Private | Modifiers.Static | (constructor.Modifiers & Modifiers.Unsafe),
            };
            var prepare = new MethodDeclaration
            {
                Name = "Prepare", Modifiers = Modifiers.Public | Modifiers.Static,
                Body = new BlockStatement(),
            };
            foreach (var parameter in constructor.Parameters) prepare.Parameters.Add(parameter.Clone());
            foreach (var statement in prefix) prepare.Body.Statements.Add(statement.Clone());
            var prepareCall = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression(helperName), "Prepare"));
            foreach (var parameter in constructor.Parameters) prepareCall.Arguments.Add(ParameterValue(parameter));
            if (arguments.Length != 0)
            {
                prepare.ReturnType = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(called.Parameters[0].Type);
                prepare.Body.Statements.Add(new ReturnStatement(arguments[0].Clone()));
                var initializer = new ConstructorInitializer { ConstructorInitializerType = isThis ? ConstructorInitializerType.This : ConstructorInitializerType.Base };
                initializer.Arguments.Add(prepareCall);
                foreach (var argument in arguments.Skip(1)) initializer.Arguments.Add(argument.Clone());
                constructor.Initializer = initializer;
                constructor.Body = new BlockStatement(suffix.Select(statement => statement.Clone()));
            }
            else
            {
                var marker = new TypeDeclaration { Name = "Marker", ClassType = ClassType.Struct, Modifiers = Modifiers.Public };
                helper.Members.Add(marker);
                prepare.ReturnType = new SimpleType("Marker");
                prepare.Body.Statements.Add(new ReturnStatement(new DefaultValueExpression(new SimpleType("Marker"))));
                var chain = new ConstructorDeclaration
                {
                    Name = constructor.Name, Modifiers = Modifiers.Private | (constructor.Modifiers & Modifiers.Unsafe),
                    Initializer = new ConstructorInitializer { ConstructorInitializerType = isThis ? ConstructorInitializerType.This : ConstructorInitializerType.Base },
                    Body = new BlockStatement(suffix.Select(statement => statement.Clone())),
                };
                foreach (var parameter in constructor.Parameters) chain.Parameters.Add(parameter.Clone());
                var markerName = "__cpp2ilPrelude";
                while (parameters.Contains(markerName)) markerName += "_";
                chain.Parameters.Add(new ParameterDeclaration { Type = new MemberType(new SimpleType(helperName), "Marker"), Name = markerName });
                var initializer = new ConstructorInitializer { ConstructorInitializerType = ConstructorInitializerType.This };
                foreach (var parameter in constructor.Parameters) initializer.Arguments.Add(ParameterValue(parameter));
                initializer.Arguments.Add(prepareCall);
                constructor.Initializer = initializer; constructor.Body = new BlockStatement();
                owner.Members.Add(chain);
            }
            helper.Members.Add(prepare); owner.Members.Add(helper);
        }
    }

    private static Expression ParameterValue(ParameterDeclaration parameter) => parameter.ParameterModifier is ReferenceKind.Ref or ReferenceKind.In
        ? new DirectionExpression(parameter.ParameterModifier == ReferenceKind.In ? FieldDirection.In : FieldDirection.Ref, new IdentifierExpression(parameter.Name!)) : new IdentifierExpression(parameter.Name!);

    private static bool Receiver(InvocationExpression invocation, IMethod called, IMethod own, out bool isThis)
    {
        isThis = false;
        if (invocation.Target is not MemberReferenceExpression member) return false;
        var target = Strip(member.Target);
        if (target is ThisReferenceExpression) { isThis = true; return true; }
        if (target is BaseReferenceExpression) return true;
        // A native call can retain an explicit, non-faulting upcast of this.
        // Bind only the exact direct base, including its original type arguments.
        return target is CastExpression cast && Strip(cast.Expression) is ThisReferenceExpression
            && !UserDefined(cast) && cast.GetResolveResult() is { Type: var type }
            && SameType(type, called.DeclaringType)
            && own.DeclaringType.DirectBaseTypes.Any(parent => SameType(parent, type));

        static Expression Strip(Expression expression)
        {
            while (expression is ParenthesizedExpression parentheses) expression = parentheses.Expression;
            return expression;
        }
    }

    private static bool HasInstanceInitializers(TypeDeclaration owner) => owner.Members.Any(member => member switch
    {
        FieldDeclaration field when (field.Modifiers & (Modifiers.Static | Modifiers.Const)) == 0 => field.Variables.Any(variable => variable.Initializer != null),
        PropertyDeclaration property when (property.Modifiers & Modifiers.Static) == 0 => property.Initializer != null,
        EventDeclaration @event when (@event.Modifiers & Modifiers.Static) == 0 => @event.Variables.Any(variable => variable.Initializer != null),
        _ => false,
    });

    internal static bool Prelude(Statement statement, HashSet<string> parameters, HashSet<string> locals, HashSet<string> labels)
    {
        switch (statement)
        {
            case BlockStatement block:
                return block.Statements.All(child => Prelude(child, parameters, locals, labels));
            case VariableDeclarationStatement declaration:
                if (!Integral(declaration.Type)) return false;
                foreach (var variable in declaration.Variables)
                {
                    if (variable.Initializer != null && !Expression(variable.Initializer, parameters, locals)) return false;
                    if (parameters.Contains(variable.Name) || !locals.Add(variable.Name)) return false;
                }
                return true;
            case IfElseStatement branch:
                return Expression(branch.Condition, parameters, locals) && Prelude(branch.TrueStatement, parameters, locals, labels)
                    && (branch.FalseStatement == null || Prelude(branch.FalseStatement, parameters, locals, labels));
            case ExpressionStatement { Expression: AssignmentExpression assignment }:
                return (assignment.Left is IdentifierExpression identifier && locals.Contains(identifier.Identifier) || Flag(assignment.Left))
                    && Expression(assignment.Right, parameters, locals);
            case ExpressionStatement { Expression: InvocationExpression call }:
                if (call.GetSymbol() is not IMethod { IsStatic: true } method) return false;
                if (method.DeclaringType.FullName == "System.Threading.Thread" && method.Name == "MemoryBarrier" && call.Arguments.Count == 0) return true;
                // The decompiler synthesizes typeof(T).TypeHandle for ldtoken
                // without a property annotation. typeof always yields System.Type.
                return method.DeclaringType.FullName == "System.Runtime.CompilerServices.RuntimeHelpers" && method.Name == "RunClassConstructor"
                    && method.ReturnType.FullName == "System.Void" && method.Parameters is [var parameter]
                    && parameter.Type.FullName == "System.RuntimeTypeHandle" && call.Arguments.Count == 1
                    && call.Arguments.Single() is MemberReferenceExpression { Target: TypeOfExpression, MemberName: "TypeHandle", TypeArguments.Count: 0 };
            case LabelStatement label: return label.Label is { } name && labels.Contains(name);
            case GotoStatement jump: return jump.Label is { } target && labels.Contains(target);
            case EmptyStatement: return true;
            default: return false;
        }
    }

    private static bool Expression(Expression? expression, HashSet<string> parameters, HashSet<string> locals)
    {
        if (expression == null || UserDefined(expression)) return false;
        if (Flag(expression)) return true;
        return expression switch
        {
            IdentifierExpression identifier => locals.Contains(identifier.Identifier) || parameters.Contains(identifier.Identifier),
            PrimitiveExpression primitive => primitive.Value is bool or char or byte or sbyte or short or ushort or int or uint or long or ulong,
            ParenthesizedExpression parentheses => Expression(parentheses.Expression, parameters, locals),
            CastExpression cast => Integral(cast.Type) && Expression(cast.Expression, parameters, locals),
            BinaryOperatorExpression binary => Expression(binary.Left, parameters, locals) && Expression(binary.Right, parameters, locals),
            UnaryOperatorExpression { Operator: UnaryOperatorType.Not or UnaryOperatorType.BitNot or UnaryOperatorType.Minus or UnaryOperatorType.Plus } unary
                => Expression(unary.Expression, parameters, locals),
            _ => false,
        };
    }

    private static bool Argument(Expression? argument, HashSet<string> parameters, HashSet<string> locals) => argument != null && !UserDefined(argument) && argument switch
    {
        IdentifierExpression identifier => parameters.Contains(identifier.Identifier) || locals.Contains(identifier.Identifier),
        PrimitiveExpression or NullReferenceExpression or DefaultValueExpression or TypeOfExpression => true,
        ParenthesizedExpression parentheses => Argument(parentheses.Expression, parameters, locals),
        CastExpression cast => Argument(cast.Expression, parameters, locals),
        DirectionExpression { Expression: IdentifierExpression identifier } => parameters.Contains(identifier.Identifier),
        _ => false,
    };

    private static bool UserDefined(Expression expression) => expression.GetSymbol() is IMethod
        || expression.GetResolveResult() is ConversionResolveResult { Conversion.IsUserDefined: true };

    private static bool Flag(Expression? expression) => expression != null && expression.GetSymbol() is IField { IsStatic: true, Type.FullName: "System.Byte" } field
        && field.DeclaringType.Namespace == "Cpp2ILInjected" && field.DeclaringType.Name.StartsWith("MetadataInitializationFlags", StringComparison.Ordinal)
        && field.Name.StartsWith("Flag_", StringComparison.Ordinal) && field.DeclaringType.GetDefinition()?.ParentModule?.AssemblyName == "Cpp2IL.NativeState"
        && expression is MemberReferenceExpression { Target: TypeReferenceExpression };

    private static bool Integral(AstType type) => type is PrimitiveType primitive && primitive.Keyword is "bool" or "byte" or "sbyte" or "char"
        or "short" or "ushort" or "int" or "uint" or "long" or "ulong" or "nint" or "nuint";

    private static bool SameType(IType left, IType right) => left.Equals(right) || left.GetDefinition() is { } definition && definition == right.GetDefinition()
        && left.TypeArguments.Count == right.TypeArguments.Count && left.TypeArguments.Zip(right.TypeArguments, SameType).All(same => same);

    private static bool WouldCycle(TypeDeclaration owner, IMethod own, IMethod target)
    {
        var pending = new Stack<IMethod>(); pending.Push(target); var seen = new HashSet<IMethod>();
        while (pending.Count != 0)
        {
            var current = pending.Pop();
            if (Equals(current.MemberDefinition, own.MemberDefinition)) return true;
            if (!seen.Add(current)) continue;
            foreach (var constructor in owner.Members.OfType<ConstructorDeclaration>())
            {
                if (constructor.GetSymbol() is not IMethod method || !Equals(method.MemberDefinition, current.MemberDefinition)) continue;
                if (constructor.Initializer != null && constructor.Initializer.ConstructorInitializerType == ConstructorInitializerType.This
                    && constructor.Initializer.GetSymbol() is IMethod chained) pending.Push(chained);
                foreach (var call in constructor.Body?.Descendants.OfType<InvocationExpression>() ?? [])
                    if (call.Target is MemberReferenceExpression { Target: ThisReferenceExpression } && call.GetSymbol() is IMethod { IsConstructor: true } chainedCall) pending.Push(chainedCall);
            }
        }
        return false;
    }
}
