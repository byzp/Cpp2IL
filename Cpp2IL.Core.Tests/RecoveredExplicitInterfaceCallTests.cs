using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Metadata;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace Cpp2IL.Core.Tests;

public class RecoveredExplicitInterfaceCallTests
{
    [Test]
    public void DirectCallsKeepTheOriginalBodyDespiteDerivedInterfaceReimplementation()
    {
        var original = Fixture();
        var source = Decompile(original);
        Assert.That(source, Does.Contain("Cpp2ILExplicitImplementation_"));
        var rebuilt = Compile(source);
        foreach (var bytes in new[] { original, rebuilt })
        {
            var assembly = Assembly.Load(bytes);
            var owner = assembly.GetType("Tests.Item")!;
            var type = assembly.GetType("Tests.Derived")!;
            var contract = assembly.GetType("Tests.IProbe")!;
            var instance = Activator.CreateInstance(type)!;
            var flags = BindingFlags.Instance | BindingFlags.NonPublic;
            var direct = owner.GetMethod("DirectValue")!;
            Assert.That(direct.Invoke(instance, null), Is.EqualTo(1));
            Assert.That(contract.GetProperty("Value")!.GetValue(instance), Is.EqualTo(900));
            Assert.That(direct.Invoke(instance, null), Is.EqualTo(2));
            Assert.That(owner.GetField("Trace")!.GetValue(null), Is.EqualTo(11));
            var touchBridge = new DynamicMethod("Touch", typeof(int), [typeof(object), typeof(int).MakeByRefType()], typeof(RecoveredExplicitInterfaceCallTests).Module, true);
            var touchIl = touchBridge.GetILGenerator();
            touchIl.Emit(OpCodes.Ldarg_0); touchIl.Emit(OpCodes.Castclass, owner); touchIl.Emit(OpCodes.Ldarg_1);
            touchIl.Emit(OpCodes.Call, owner.GetMethod("DirectTouch")!); touchIl.Emit(OpCodes.Ret);
            var touch = (Touch)touchBridge.CreateDelegate(typeof(Touch));
            var value = 7;
            Assert.That(touch(instance, ref value), Is.EqualTo(2));
            Assert.That(value, Is.EqualTo(9));
            Assert.That(owner.GetField("Trace")!.GetValue(null), Is.EqualTo(112));
            value = -7;
            Assert.Throws<InvalidOperationException>(() => touch(instance, ref value), "failure");
            Assert.That(value, Is.EqualTo(-5));
            Assert.That(owner.GetField("Trace")!.GetValue(null), Is.EqualTo(1122));
            Assert.That(owner.GetField("Published")!.GetValue(null), Is.SameAs(instance));
            Assert.That(owner.GetMethods(flags).Count(method => method.Name.EndsWith("IProbe.get_Value")), Is.EqualTo(1));
            Assert.That(owner.GetMethods(flags).Count(method => method.Name.EndsWith("IProbe.Touch")), Is.EqualTo(1));
            var bridge = new DynamicMethod("NullDirect", typeof(int), [owner], typeof(RecoveredExplicitInterfaceCallTests).Module, true);
            var il = bridge.GetILGenerator(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, owner.GetMethod("DirectConstant")!); il.Emit(OpCodes.Ret);
            Assert.That(bridge.Invoke(null, [null]), Is.EqualTo(42));
        }
    }

    private delegate int Touch(object receiver, ref int value);

    [Test]
    public void CallerIdentityInAnImplementationIsNotChangedByMovingItsBody()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public interface IProbe { string Read(); }
                public class Item : IProbe {
                    private string Capture([System.Runtime.CompilerServices.CallerMemberName] string name = null) => name;
                    string IProbe.Read() => Capture();
                    public string Direct() => "";
                }
            }
            """));
        var owner = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        var implementation = owner.Methods.Single(method => method.Name!.ToString().EndsWith("IProbe.Read"));
        var callerName = implementation.CilMethodBody!.Instructions.Single(instruction => instruction.OpCode == CilOpCodes.Ldstr).Operand;
        var direct = owner.Methods.Single(method => method.Name == "Direct");
        direct.CilMethodBody = new CilMethodBody();
        direct.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        direct.CilMethodBody.Instructions.Add(CilOpCodes.Call, implementation);
        direct.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        using var stream = new MemoryStream(); module.Write(stream);
        Assert.That(Decompile(stream.ToArray()), Does.Not.Contain("Cpp2ILExplicitImplementation_"));
        var type = Assembly.Load(stream.ToArray()).GetType("Tests.Item")!;
        Assert.That(type.GetMethod("Direct")!.Invoke(Activator.CreateInstance(type), null), Is.EqualTo(callerName));
    }

    [Test]
    public void SynchronizedImplementationsKeepTheirMethodEntryLock()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public interface IProbe { int Read(); }
                public class Item : IProbe {
                    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.Synchronized)]
                    int IProbe.Read() => System.Threading.Monitor.IsEntered(this) ? 42 : 0;
                    public int Direct() => 0;
                }
            }
            """));
        var owner = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        var implementation = owner.Methods.Single(method => method.Name!.ToString().EndsWith("IProbe.Read"));
        var direct = owner.Methods.Single(method => method.Name == "Direct");
        direct.CilMethodBody = new CilMethodBody();
        direct.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        direct.CilMethodBody.Instructions.Add(CilOpCodes.Call, implementation);
        direct.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        using var stream = new MemoryStream(); module.Write(stream);
        var source = Decompile(stream.ToArray());
        Assert.That(source, Does.Not.Contain("Cpp2ILExplicitImplementation_"));
        var type = Assembly.Load(stream.ToArray()).GetType("Tests.Item")!;
        Assert.That(type.GetMethod("Direct")!.Invoke(Activator.CreateInstance(type), null), Is.EqualTo(42),
            "Moving this body would bypass the original method's synchronized entry.");
    }

    [Test]
    public void AnotherReceiverKeepsItsUnprovenDirectCall()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public interface IProbe { int Value { get; } }
                public class Item : IProbe {
                    int IProbe.Value => 42;
                    public static int Read(Item receiver) => 0;
                }
            }
            """));
        var owner = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        var getter = owner.Methods.Single(method => method.Name!.ToString().EndsWith("IProbe.get_Value"));
        var reader = owner.Methods.Single(method => method.Name == "Read");
        reader.CilMethodBody = new CilMethodBody();
        reader.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        reader.CilMethodBody.Instructions.Add(CilOpCodes.Call, getter);
        reader.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        using var stream = new MemoryStream(); module.Write(stream);
        var source = Decompile(stream.ToArray());
        Assert.That(source, Does.Not.Contain("Cpp2ILExplicitImplementation_"));
        var runtime = Assembly.Load(stream.ToArray());
        Assert.That(runtime.GetType("Tests.Item")!.GetMethod("Read")!.Invoke(null, [null]), Is.EqualTo(42),
            "The original direct call permits null; ordinary C# receiver calls would add a null check.");
    }

    private static byte[] Fixture()
    {
        var module = ModuleDefinition.FromBytes(Compile("""
            namespace Tests {
                public interface IProbe { int Value { get; } int Touch(ref int value); int Constant(); }
                public class Item : IProbe {
                    public static int Trace;
                    public static object Published;
                    private int state;
                    int IProbe.Value { get { Trace = Trace * 10 + 1; return ++state; } }
                    int IProbe.Touch(ref int value) {
                        Trace = Trace * 10 + 2; value += state; Published = this;
                        if (value < 0) throw new System.InvalidOperationException("failure");
                        return state;
                    }
                    int IProbe.Constant() => 42;
                    public int DirectValue() => 0;
                    public int DirectTouch(ref int value) => 0;
                    public int DirectConstant() => 0;
                }
                public class Derived : Item, IProbe {
                    int IProbe.Value => 900;
                    int IProbe.Touch(ref int value) { value = 900; return 900; }
                    int IProbe.Constant() => 900;
                }
            }
            """));
        var owner = module.GetAllTypes().Single(type => type.FullName == "Tests.Item");
        foreach (var (name, target) in new[] { ("DirectValue", "get_Value"), ("DirectTouch", "Touch"), ("DirectConstant", "Constant") })
        {
            var method = owner.Methods.Single(method => method.Name == name);
            var implementation = owner.Methods.Single(method => method.Name!.ToString().EndsWith("IProbe." + target));
            method.CilMethodBody = new CilMethodBody();
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            if (name == "DirectTouch") method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Call, implementation);
            method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        // The recovered input predates this compiler-owned module marker.
        foreach (var attribute in module.CustomAttributes.Where(attribute => attribute.Constructor?.DeclaringType?.FullName == "System.Runtime.CompilerServices.RefSafetyRulesAttribute").ToArray())
            module.CustomAttributes.Remove(attribute);
        using var stream = new MemoryStream(); module.Write(stream); return stream.ToArray();
    }

    private static string Decompile(byte[] image)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        var resolver = new UniversalAssemblyResolver("ExplicitInterface.dll", false, ".NETCoreApp,Version=v10.0");
        resolver.AddSearchDirectory(runtime);
        using var pe = new PEFile("ExplicitInterface.dll", new MemoryStream(image));
        var decompiler = new CSharpDecompiler(pe, resolver, CsRecoveryOutputFormat.CreateDecompilerSettings());
        decompiler.AstTransforms.Add(new RecoveredExplicitInterfaceCalls());
        decompiler.AstTransforms.Add(new EscapeInvalidIdentifiers());
        return decompiler.DecompileWholeModuleAsString();
    }

    private static byte[] Compile(string source)
    {
        var runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        // Match the older managed input format, without newer compiler-owned
        // module metadata that cannot be spelled in a C# source file.
        var tree = CSharpSyntaxTree.ParseText(source, new CSharpParseOptions(Microsoft.CodeAnalysis.CSharp.LanguageVersion.CSharp10));
        var compilation = CSharpCompilation.Create("ExplicitInterface" + Guid.NewGuid().ToString("N"), [tree],
            new[] { "System.Private.CoreLib.dll", "System.Runtime.dll" }.Select(name => MetadataReference.CreateFromFile(Path.Combine(runtime, name))),
            new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
        using var stream = new MemoryStream(); var emit = compilation.Emit(stream);
        Assert.That(emit.Success, Is.True, source + Environment.NewLine + string.Join(Environment.NewLine, emit.Diagnostics));
        return stream.ToArray();
    }
}
