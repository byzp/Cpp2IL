using System;
using System.Collections.Generic;
using System.Linq;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2IL.Core.OutputFormats;

// C# executes instance field initializers before the base constructor. Keep
// independent recovered field preparations there, including their original
// metadata guards and allocation failures, rather than moving the base call.
internal sealed class RecoveredConstructorFieldInitializers : IAstTransform
{
    private sealed record FieldPlan(IField Field, BlockStatement Body);
    private sealed record ConstructorPlan(ConstructorDeclaration Constructor, InvocationExpression Call, Statement[] Tail, List<FieldPlan> Fields);

    public void Run(AstNode root, TransformContext context)
    {
        foreach (var owner in root.DescendantsAndSelf.OfType<TypeDeclaration>().Where(type => type.ClassType == ClassType.Class).ToArray())
        {
            var declarations = owner.Members.OfType<FieldDeclaration>().Where(field => (field.Modifiers & (Modifiers.Static | Modifiers.Const)) == 0).ToArray();
            if (declarations.Any(field => field.Variables.Any(variable => variable.Initializer != null))
                || owner.Members.OfType<PropertyDeclaration>().Any(property => (property.Modifiers & Modifiers.Static) == 0 && property.Initializer != null)
                || owner.Members.OfType<EventDeclaration>().Any(@event => (@event.Modifiers & Modifiers.Static) == 0 && @event.Variables.Any(variable => variable.Initializer != null))) continue;
            var constructors = owner.Members.OfType<ConstructorDeclaration>().Where(constructor => (constructor.Modifiers & Modifiers.Static) == 0).ToArray();
            var plans = constructors.Select(constructor => Plan(constructor)).ToArray();
            if (plans.Length == 0 || plans.Any(plan => plan == null)) continue;
            var first = plans[0]!;
            if (first.Fields.Count == 0 || plans.Any(plan => !SameFields(first.Fields, plan!.Fields))) continue;
            var fields = declarations.SelectMany(declaration => declaration.Variables.Select(variable =>
                (Variable: variable, Field: (variable.GetSymbol() ?? declaration.GetSymbol()) as IField))).ToArray();
            var selected = fields.Where(pair => pair.Field is { } field && first.Fields.Any(plan => Equals(plan.Field.MemberDefinition, field.MemberDefinition))).ToArray();
            if (selected.Length != first.Fields.Count || selected.Where((pair, index) =>
                    !Equals(pair.Field!.MemberDefinition, first.Fields[index].Field.MemberDefinition)).Any()) continue;
            var names = new HashSet<string>(owner.Members.OfType<EntityDeclaration>().Select(member => member.Name));
            names.UnionWith(fields.Select(pair => pair.Variable.Name));
            names.UnionWith(owner.Members.OfType<EventDeclaration>().SelectMany(@event => @event.Variables.Select(variable => variable.Name)));
            names.UnionWith(owner.Ancestors.OfType<TypeDeclaration>().Append(owner).SelectMany(type => type.TypeParameters.Select(parameter => parameter.Name))); names.Add(owner.Name);
            var ordinal = 0; string helperName;
            do helperName = "Cpp2ILConstructorFields_" + ordinal++; while (!names.Add(helperName));
            var helper = new TypeDeclaration { Name = helperName, ClassType = ClassType.Class, Modifiers = Modifiers.Private | Modifiers.Static };
            for (var index = 0; index < first.Fields.Count; index++)
            {
                var method = new MethodDeclaration
                {
                    Name = "Initialize_" + index, Modifiers = Modifiers.Public | Modifiers.Static,
                    ReturnType = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(first.Fields[index].Field.Type),
                    Body = (BlockStatement)first.Fields[index].Body.Clone(),
                };
                helper.Members.Add(method);
                selected[index].Variable.Initializer = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression(helperName), method.Name));
            }
            foreach (var plan in plans)
            {
                var initializer = new ConstructorInitializer { ConstructorInitializerType = ConstructorInitializerType.Base };
                foreach (var argument in plan!.Call.Arguments) initializer.Arguments.Add(argument.Clone());
                plan.Constructor.Initializer = initializer;
                plan.Constructor.Body = new BlockStatement(plan.Tail.Select(statement => statement.Clone()));
            }
            owner.Members.Add(helper);
        }
    }

    private static ConstructorPlan? Plan(ConstructorDeclaration constructor)
    {
        if (constructor.Initializer != null || constructor.Body == null || constructor.GetSymbol() is not IMethod method
            || constructor.Body.Descendants.OfType<InvocationExpression>().Count(call => call.GetSymbol() is IMethod { IsConstructor: true }) != 1) return null;
        var statements = constructor.Body.Statements.ToArray();
        var failure = statements.LastOrDefault() as ThrowStatement;
        if (failure != null && !NullFailure(failure)) return null;
        var plans = new List<FieldPlan>(); var preparation = new List<Statement>();
        var reserved = new HashSet<string>(constructor.Ancestors.OfType<TypeDeclaration>()
            .SelectMany(type => type.TypeParameters.Select(parameter => parameter.Name).Append(type.Name)));
        var preparedLocals = new HashSet<string>();
        InvocationExpression? baseCall = null; Statement[]? tail = null;
        if (!Collect(statements, preparation, false) || baseCall == null || tail == null) return null;
        return new(constructor, baseCall, tail, plans);

        bool Collect(Statement[] body, List<Statement> prefix, bool guarded)
        {
            for (var index = 0; index < body.Length; index++)
            {
                var statement = body[index];
                if (statement is IfElseStatement branch && NonNullVariable(branch.Condition) is { } local)
                {
                    var success = branch.TrueStatement is BlockStatement block ? block.Statements.ToArray() : [branch.TrueStatement];
                    if (failure == null || branch.FalseStatement != null || success.Length == 0 || !Assignment(success[0], method, out var field, out var value)
                        || value is not IdentifierExpression identifier || identifier.Identifier != local
                        || body.Skip(index + 1).Any(statement => statement is not EmptyStatement && !ReferenceEquals(statement, failure))
                        || !Prepare(prefix, local)) return false;
                    var helper = new BlockStatement(prefix.Select(statement => statement.Clone()));
                    foreach (var variable in helper.Descendants.OfType<VariableInitializer>()) preparedLocals.Add(variable.Name);
                    helper.Statements.Add(new IfElseStatement(new BinaryOperatorExpression(new IdentifierExpression(local), BinaryOperatorType.Equality,
                        new NullReferenceExpression()), failure.Clone()));
                    helper.Statements.Add(new ReturnStatement(value.Clone()));
                    plans.Add(new(field!, Normalize(helper, reserved)));
                    return Collect(success.Skip(1).ToArray(), [], true);
                }
                if (Assignment(statement, method, out var assigned, out var expression))
                {
                    if (!IndependentValue(expression)
                        || !Prepare(prefix, null)) return false;
                    var helper = new BlockStatement(prefix.Select(statement => statement.Clone())); helper.Statements.Add(new ReturnStatement(expression.Clone()));
                    foreach (var variable in helper.Descendants.OfType<VariableInitializer>()) preparedLocals.Add(variable.Name);
                    plans.Add(new(assigned!, Normalize(helper, reserved))); prefix = []; continue;
                }
                if (BitAssignment(statement, method, out var bitField, out var bitStore))
                {
                    if (!Prepare(prefix, null)) return false;
                    var helper = new BlockStatement(prefix.Select(item => item.Clone()));
                    var bitLocal = "__cpp2ilScalarField";
                    while (reserved.Contains(bitLocal) || helper.Descendants.OfType<VariableInitializer>().Any(variable => variable.Name == bitLocal)) bitLocal += "_";
                    var type = new TypeSystemAstBuilder { AlwaysUseGlobal = true }.ConvertType(bitField!.Type);
                    helper.Statements.Add(new VariableDeclarationStatement(type.Clone(), bitLocal, new DefaultValueExpression(type.Clone())));
                    var store = (AssignmentExpression)bitStore!.Clone();
                    ((DirectionExpression)((InvocationExpression)store.Left).Arguments.Single()).Expression = new IdentifierExpression(bitLocal);
                    helper.Statements.Add(new ExpressionStatement(store)); helper.Statements.Add(new ReturnStatement(new IdentifierExpression(bitLocal)));
                    foreach (var variable in helper.Descendants.OfType<VariableInitializer>()) preparedLocals.Add(variable.Name);
                    plans.Add(new(bitField, Normalize(helper, reserved))); prefix = []; continue;
                }
                if (statement is ExpressionStatement { Expression: InvocationExpression call } && call.GetSymbol() is IMethod { IsConstructor: true } target)
                {
                    if (prefix.Count != 0 || call.Target is not MemberReferenceExpression { Target: BaseReferenceExpression }
                        || !method.DeclaringType.DirectBaseTypes.Any(type => SameType(type, target.DeclaringType))
                        || target.Parameters.Count != call.Arguments.Count
                        || call.Arguments.SelectMany(argument => argument.DescendantsAndSelf).Any(node => node is ThisReferenceExpression or BaseReferenceExpression
                            || node is IdentifierExpression identifier && preparedLocals.Contains(identifier.Identifier)
                            || node is IdentifierExpression member && member.GetSymbol() is IMember { IsStatic: false })) return false;
                    baseCall = call; tail = body.Skip(index + 1).ToArray();
                    // Falling out of the successful allocation branch still
                    // reaches the original outer failure unless it terminates.
                    if (guarded && tail.LastOrDefault() is not ReturnStatement and not ThrowStatement)
                        tail = tail.Append(failure!).ToArray();
                    return !tail.SelectMany(statement => statement.DescendantsAndSelf).OfType<IdentifierExpression>()
                        .Any(identifier => preparedLocals.Contains(identifier.Identifier));
                }
                prefix.Add(statement);
            }
            return false;
        }
    }

    private static bool Prepare(IEnumerable<Statement> statements, string? returnedLocal)
    {
        var locals = new HashSet<string>(); var parameters = new HashSet<string>(); var labels = new HashSet<string>(); var allocation = false;
        foreach (var statement in statements)
        {
            if (statement is VariableDeclarationStatement { Variables.Count: 1 } declaration && declaration.Variables.Single() is { } variable
                && variable.Initializer is ObjectCreateExpression creation && ListConstructor(creation))
            {
                if (!locals.Add(variable.Name)) return false;
                if (returnedLocal == variable.Name) allocation = true;
                continue;
            }
            if (!RecoveredConstructorInitializers.Prelude(statement, parameters, locals, labels)) return false;
            foreach (var call in statement.DescendantsAndSelf.OfType<InvocationExpression>())
                if (call.GetSymbol() is IMethod { Name: "RunClassConstructor" } && call.Arguments.SingleOrDefault() is
                    MemberReferenceExpression { Target: TypeOfExpression type } && !ListType(type.Type.GetResolveResult().Type)) return false;
        }
        return returnedLocal == null || allocation;
    }

    private static bool ListConstructor(ObjectCreateExpression expression) => expression.GetSymbol() is IMethod { IsConstructor: true, Parameters.Count: 0 } method
        && ListType(method.DeclaringType) && expression.Arguments.Count == 0;

    private static bool ListType(IType type) => type.GetDefinition() is { ReflectionName: "System.Collections.Generic.List`1", ParentModule.AssemblyName: "mscorlib" or "System.Private.CoreLib" or "System.Runtime" };

    private static bool NullFailure(ThrowStatement statement) => statement.Expression is ObjectCreateExpression creation
        && creation.GetSymbol() is IMethod { IsConstructor: true, Parameters.Count: 0, DeclaringType.FullName: "System.NullReferenceException" } method
        && method.DeclaringType.GetDefinition()?.ParentModule?.AssemblyName is "mscorlib" or "System.Private.CoreLib" or "System.Runtime";

    private static string? NonNullVariable(Expression expression) => expression is BinaryOperatorExpression { Operator: BinaryOperatorType.InEquality,
        Left: IdentifierExpression identifier, Right: NullReferenceExpression } ? identifier.Identifier : null;

    private static bool Assignment(Statement statement, IMethod constructor, out IField? field, out Expression value)
    {
        field = null; value = null!;
        if (statement is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } assignment }
            || assignment.Left is not IdentifierExpression and not MemberReferenceExpression { Target: ThisReferenceExpression }
            || assignment.Left.GetSymbol() is not IField { IsStatic: false } found
            || !SameType(found.DeclaringType, constructor.DeclaringType)) return false;
        field = found; value = assignment.Right; return true;
    }

    private static bool IndependentValue(Expression expression)
    {
        if (expression.GetSymbol() is IMethod || expression.GetResolveResult() is ConversionResolveResult { Conversion.IsUserDefined: true }) return false;
        return expression switch
        {
            PrimitiveExpression or NullReferenceExpression or DefaultValueExpression => true,
            IdentifierExpression or MemberReferenceExpression { Target: TypeReferenceExpression } => expression.GetSymbol() is IField { IsConst: true },
            ParenthesizedExpression parentheses => IndependentValue(parentheses.Expression),
            UncheckedExpression uncheckedExpression => IndependentValue(uncheckedExpression.Expression),
            CastExpression cast => (ScalarWidth(cast.Type.GetResolveResult().Type) != 0 || cast.Type.GetResolveResult().Type.Kind == TypeKind.Enum)
                && IndependentValue(cast.Expression),
            UnaryOperatorExpression { Operator: UnaryOperatorType.Not or UnaryOperatorType.BitNot or UnaryOperatorType.Minus or UnaryOperatorType.Plus } unary
                => IndependentValue(unary.Expression),
            _ => false,
        };
    }

    private static bool BitAssignment(Statement statement, IMethod constructor, out IField? field, out AssignmentExpression? store)
    {
        field = null; store = null;
        if (statement is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } assignment }
            || assignment.Left is not InvocationExpression { Target: MemberReferenceExpression { MemberName: "As", TypeArguments.Count: 2 } member, Arguments.Count: 1 } call
            || call.Arguments.Single() is not DirectionExpression { FieldDirection: FieldDirection.Ref } input
            || input.Expression is not IdentifierExpression and not MemberReferenceExpression { Target: ThisReferenceExpression }
            || input.Expression.GetSymbol() is not IField { IsStatic: false, IsVolatile: false } found
            || !SameType(found.DeclaringType, constructor.DeclaringType) || !IndependentValue(assignment.Right)) return false;
        var source = member.TypeArguments.First().GetResolveResult().Type;
        var destination = member.TypeArguments.Last().GetResolveResult().Type;
        if (!SameType(source, found.Type) || ScalarWidth(source) == 0 || ScalarWidth(source) != ScalarWidth(destination)) return false;
        if (call.GetResolveResult() is InvocationResolveResult invoked)
        {
            if (invoked.Member is not IMethod { IsStatic: true, Name: "As", DeclaringType.FullName: "System.Runtime.CompilerServices.Unsafe" } method
                || method.ParentModule?.AssemblyName is not ("mscorlib" or "System.Private.CoreLib" or "System.Runtime" or "System.Runtime.CompilerServices.Unsafe")
                || method.MemberDefinition is not IMethod { TypeParameters.Count: 2,
                    ReturnType: ByReferenceType { ElementType: ITypeParameter { Index: 1 } },
                    Parameters: [ { Type: ByReferenceType { ElementType: ITypeParameter { Index: 0 } } } ] }) return false;
        }
        else if (call.Annotation<CallInstruction>() != null || assignment.Annotation<StObj>() is not { Target: LdFlda address } native
            || !Equals(address.Field.MemberDefinition, found.MemberDefinition) || !SameType(native.Type, destination)) return false;
        field = found; store = assignment; return true;
    }

    // A full-width primitive store can be returned by value without preserving
    // any bytes from the existing object. Partial stores require that object.
    private static int ScalarWidth(IType type) => type.IsReferenceType == false
        && type.GetDefinition()?.ParentModule?.AssemblyName is "mscorlib" or "System.Private.CoreLib" or "System.Runtime"
        ? type.GetDefinition()?.KnownTypeCode switch
    {
        KnownTypeCode.SByte or KnownTypeCode.Byte => 1,
        KnownTypeCode.Int16 or KnownTypeCode.UInt16 or KnownTypeCode.Char => 2,
        KnownTypeCode.Int32 or KnownTypeCode.UInt32 or KnownTypeCode.Single => 4,
        KnownTypeCode.Int64 or KnownTypeCode.UInt64 or KnownTypeCode.Double => 8,
        _ => 0,
    } : 0;

    private static BlockStatement Normalize(BlockStatement body, HashSet<string> reserved)
    {
        var locals = body.Descendants.OfType<VariableInitializer>().Select(variable => variable.Name).Distinct().ToArray();
        var names = new Dictionary<string, string>(); var taken = new HashSet<string>(reserved);
        var ordinal = 0;
        foreach (var local in locals)
        {
            string canonical;
            do canonical = "__cpp2ilFieldValue" + ordinal++; while (!taken.Add(canonical));
            names.Add(local, canonical);
        }
        foreach (var identifier in body.Descendants.OfType<IdentifierExpression>())
            if (names.TryGetValue(identifier.Identifier, out var name)) identifier.Identifier = name;
        foreach (var variable in body.Descendants.OfType<VariableInitializer>()) variable.Name = names[variable.Name];
        return body;
    }

    private static bool SameFields(List<FieldPlan> first, List<FieldPlan> second) => first.Count == second.Count
        && first.Zip(second, (a, b) => Equals(a.Field.MemberDefinition, b.Field.MemberDefinition) && SameBody(a.Body, b.Body)).All(equal => equal)
        && first.Select(plan => plan.Field.MemberDefinition).Distinct().Count() == first.Count;

    private static bool SameBody(BlockStatement a, BlockStatement b)
    {
        if (a.ToString() != b.ToString()) return false;
        var left = a.DescendantsAndSelf.ToArray(); var right = b.DescendantsAndSelf.ToArray();
        if (left.Length != right.Length) return false;
        return left.Zip(right, (x, y) =>
        {
            var first = x.GetSymbol(); var second = y.GetSymbol();
            if (first is IMember member)
                return second is IMember other && Equals(member.MemberDefinition, other.MemberDefinition)
                    && SameType(member.DeclaringType, other.DeclaringType);
            if (second is IMember) return false;
            return x is not AstType type || y is AstType otherType && SameType(type.GetResolveResult().Type, otherType.GetResolveResult().Type);
        }).All(equal => equal);
    }

    private static bool SameType(IType a, IType b) => a.Equals(b) || a.GetDefinition() is { } definition && definition == b.GetDefinition()
        && a.TypeArguments.Count == b.TypeArguments.Count && a.TypeArguments.Zip(b.TypeArguments, SameType).All(equal => equal);
}
