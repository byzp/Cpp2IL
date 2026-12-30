using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Tests.Analysis;

public class NestedPrivateMethodAccessorTests
{
    [TestCase("outer", true)]
    [TestCase("sibling", true)]
    [TestCase("descendant", false)]
    [TestCase("owner", false)]
    public void StaticForwardingPreservesNestedVisibilityAndNativeArithmetic(string relation, bool needsAccessor)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        var name = "NestedMethods" + Guid.NewGuid().ToString("N");
        var assembly = app.InjectAssembly(name, new Version(1, 0, 0, 0));
        var outer = assembly.InjectType("Tests", "Outer", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var owner = outer.InjectNestedType("Inner", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate);
        var caller = relation switch
        {
            "outer" => outer,
            "sibling" => outer.InjectNestedType("Sibling", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate),
            "descendant" => owner.InjectNestedType("Child", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate),
            _ => owner,
        };
        var target = owner.InjectMethodContext("Compute", app.SystemTypes.SystemInt64Type, MethodAttributes.Private | MethodAttributes.Static, app.SystemTypes.SystemInt64Type);
        var context = caller.InjectMethodContext("Run", app.SystemTypes.SystemInt64Type, MethodAttributes.Private | MethodAttributes.Static, app.SystemTypes.SystemInt64Type);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app);
        var original = target.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        original.CilMethodBody = new CilMethodBody();
        var il = original.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I8, 3L); il.Add(CilOpCodes.Mul);
        il.Add(CilOpCodes.Ldc_I8, 11L); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Ret);
        RecoveredMethodAccessors.Prepare(app);
        var method = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        var parameter = new LocalVariable("value", new Register(null, "rcx"), app.SystemTypes.SystemInt64Type) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "rax"), app.SystemTypes.SystemInt64Type);
        var call = new Instruction(1, OpCode.Call, target, result, parameter);
        context.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(2, OpCode.Return, result)]);
        IlGenerator.GenerateIl(context, method);
        Assert.That(context.GetExtraData<string[]>("IlGenerationIssues"), Is.Null.Or.Empty);
        Assert.That(method.CilMethodBody!.Instructions.Any(instruction => instruction.Operand is IMethodDescriptor descriptor
            && descriptor.Name!.ToString().StartsWith("Cpp2IL_InvokeMethod_", StringComparison.Ordinal)), Is.EqualTo(needsAccessor));
        var directory = Path.Combine(Path.GetTempPath(), name);
        try
        {
            AsmResolverDllOutputFormat.WriteAssemblyImages([assembly.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")!], directory, releaseMethodBodies: true);
            var image = File.ReadAllBytes(Path.Combine(directory, name + ".dll"));
            var rebuilt = PrivateFieldStorageTests.Recompile(directory, name, [], escapeIdentifiers: true);
            using var native = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488D04494883C00BC3"));
            var execute = Marshal.GetDelegateForFunctionPointer<NativeArithmetic>(native.Address);
            foreach (var bytes in new[] { image, rebuilt })
            {
                var loaded = Assembly.Load(bytes);
                var ownerType = loaded.GetType(owner.FullName)!;
                Assert.That(ownerType.IsNestedPrivate, Is.True);
                Assert.That(ownerType.GetMethod("Compute", BindingFlags.Static | BindingFlags.NonPublic)!.IsPrivate, Is.True);
                var run = loaded.GetType(caller.FullName)!.GetMethod("Run", BindingFlags.Static | BindingFlags.NonPublic)!;
                foreach (var value in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL })
                    Assert.That(run.Invoke(null, [value]), Is.EqualTo(execute(value)));
            }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    [TestCase("unrelated")]
    [TestCase("crossAssembly")]
    [TestCase("hiddenAncestor")]
    public void ForwardingRefusesTypesOutsideTheCallersAccessibleScope(string kind)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var assembly = app.InjectAssembly("HiddenMethods", new Version(1, 0, 0, 0));
        var outer = assembly.InjectType("Tests", "Outer", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var hidden = outer.InjectNestedType("Hidden", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate);
        var owner = kind == "hiddenAncestor" ? hidden.InjectNestedType("Visible", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPublic) : hidden;
        var callers = kind == "crossAssembly" ? app.InjectAssembly("HiddenCallers", new Version(1, 0, 0, 0)) : assembly;
        var caller = callers.InjectType("Tests", "Caller", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var target = owner.InjectMethodContext("Compute", app.SystemTypes.SystemInt32Type, MethodAttributes.Private | MethodAttributes.Static);
        var context = caller.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static);
        new AsmResolverDllOutputFormatEmpty().BuildAssemblies(app); RecoveredMethodAccessors.Prepare(app);
        var method = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
        Assert.That(() => RecoveredMethodAccessors.GetDescriptor(target, method, false),
            Throws.TypeOf<DecompilerException>().With.Message.Contains("prepared owner-side accessor"));
    }

    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeArithmetic(long value);
}
