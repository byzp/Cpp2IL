using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Utils;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class CSharpNumericFrameworkCallsTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void RuntimeBridgeKeepsFormattingParametersAndDirectNullInfoBehavior(bool doubleValue)
    {
        var (module, storage, method) = Fixture(doubleValue);
        var report = new List<string>();
        CSharpNumericFrameworkCalls.Restore([module], storage, report);
        Assert.That(report, Has.Count.EqualTo(1));
        CSharpNumericFrameworkCalls.Restore([module], storage, report);
        Assert.That(report, Has.Count.EqualTo(1), "restoration is idempotent");
        var body = method.CilMethodBody!.Instructions;
        Assert.That(body[0].OpCode, Is.EqualTo(CilOpCodes.Call));
        Assert.That(body[1].OpCode, Is.EqualTo(CilOpCodes.Nop));
        Assert.That(body.Where(instruction => instruction.Operand is IMethodDescriptor member && member.DeclaringType?.FullName == "System.Number"), Is.Empty);
        var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
        try
        {
            var reference = loader.LoadFromStream(new MemoryStream(Image(storage)));
            loader.Resolving += (_, name) => name.Name == reference.GetName().Name ? reference : null;
            var application = loader.LoadFromStream(new MemoryStream(Image(module)));
            var run = application.GetType("Tests.Calls")!.GetMethod("Run")!;
            foreach (var info in new[] { CultureInfo.InvariantCulture.NumberFormat, CultureInfo.GetCultureInfo("de-DE").NumberFormat })
            foreach (var format in new[] { null, "G", "R", "E4", "F3", "N2", "P1", "X" })
            foreach (var value in new[] { 0.0, -0.0, 1.25, 16777215.0, double.NaN, double.PositiveInfinity, -1234567.875 })
            {
                object scalar = doubleValue ? value : (object)(float)value;
                object? expected = null; Exception? expectedError = null;
                try { expected = doubleValue ? ((double)scalar).ToString(format, info) : ((float)scalar).ToString(format, info); }
                catch (Exception error) { expectedError = error; }
                object? actual = null; Exception? actualError = null;
                try { actual = run.Invoke(null, [scalar, format, info]); }
                catch (TargetInvocationException error) { actualError = error.InnerException; }
                Assert.That(actualError?.GetType(), Is.EqualTo(expectedError?.GetType()));
                Assert.That(actual, Is.EqualTo(expected));
            }
            var nullInfo = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [doubleValue ? 1.25 : (object)1.25f, null, null]));
            Assert.That(nullInfo!.InnerException, Is.TypeOf<NullReferenceException>(), "a direct Number call must not acquire another provider");
        }
        finally { loader.Unload(); }
    }

    [TestCase("different owner")]
    [TestCase("different signature")]
    [TestCase("unsupported numeric call")]
    [TestCase("incoming constructor edge")]
    [TestCase("escaped type token")]
    [TestCase("foreign format info")]
    [TestCase("foreign initializer")]
    public void UnprovedNumericUsesLeaveTheWholeMethodUntouched(string mutation)
    {
        var (module, storage, method) = Fixture(false);
        var body = method.CilMethodBody!.Instructions;
        var format = (MemberReference)body[5].Operand!;
        switch (mutation)
        {
            case "different owner": format.Parent = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "User", "Number"); break;
            case "different signature": format.Signature = MethodSignature.CreateStatic(module.CorLibTypeFactory.String, [module.CorLibTypeFactory.Single]); break;
            case "unsupported numeric call": format.Name = "ParseSingle"; break;
            case "incoming constructor edge": body.Insert(0, new CilInstruction(CilOpCodes.Br, body[1].CreateLabel())); break;
            case "escaped type token": body[1].OpCode = CilOpCodes.Nop; body[1].Operand = null; break;
            case "foreign format info": format.Signature = MethodSignature.CreateStatic(module.CorLibTypeFactory.String,
                [module.CorLibTypeFactory.Single, module.CorLibTypeFactory.String,
                    new TypeReference(module, module, "System.Globalization", "NumberFormatInfo").ToTypeSignature(false)]); break;
            case "foreign initializer": ((MemberReference)body[1].Operand!).Parent = new TypeReference(module, module, "System.Runtime.CompilerServices", "RuntimeHelpers"); break;
        }
        body.CalculateOffsets();
        var before = string.Join("\n", body.Select(instruction => instruction.ToString()));
        var report = new List<string>();
        CSharpNumericFrameworkCalls.Restore([module], storage, report);
        Assert.That(report, Is.Empty); Assert.That(storage.GetAllTypes().Count(), Is.EqualTo(1));
        Assert.That(string.Join("\n", body.Select(instruction => instruction.ToString())), Is.EqualTo(before));
    }

    private static (ModuleDefinition Module, ModuleDefinition Storage, MethodDefinition Method) Fixture(bool doubleValue)
    {
        var module = Module("NumericCalls"); var storage = Module("System.NumericBridges");
        var owner = new TypeDefinition("Tests", "Calls", A.TypeAttributes.Public, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var value = doubleValue ? module.CorLibTypeFactory.Double : module.CorLibTypeFactory.Single;
        var info = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Globalization", "NumberFormatInfo").ToTypeSignature(false);
        var method = new MethodDefinition("Run", A.MethodAttributes.Public | A.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.String, [value, module.CorLibTypeFactory.String, info])); owner.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody { ComputeMaxStackOnBuild = true };
        var number = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Number");
        var initialize = module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "RuntimeHelpers")
            .CreateMemberReference("RunClassConstructor", MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                [module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
        var format = number.CreateMemberReference(doubleValue ? "FormatDouble" : "FormatSingle", MethodSignature.CreateStatic(module.CorLibTypeFactory.String,
            [value, module.CorLibTypeFactory.String, info]));
        var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldtoken, number); il.Add(CilOpCodes.Call, initialize); il.Add(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Call, format); il.Add(CilOpCodes.Ret); il.CalculateOffsets();
        return (module, storage, method);
    }

    private static ModuleDefinition Module(string prefix)
    {
        var name = prefix + Guid.NewGuid().ToString("N"); var assembly = new AssemblyDefinition(name, new Version(1, 0, 0, 0));
        var module = new ModuleDefinition(name + ".dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0))); assembly.Modules.Add(module); return module;
    }
    private static byte[] Image(ModuleDefinition module) { using var output = new MemoryStream(); module.Assembly!.WriteManifest(output); return output.ToArray(); }
}
