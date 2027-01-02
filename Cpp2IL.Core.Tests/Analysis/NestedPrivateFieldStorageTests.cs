using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
using Cpp2IL.Core.Tests.Isil;

namespace Cpp2IL.Core.Tests.Analysis;

public class NestedPrivateFieldStorageTests
{
    [TestCase("outer", "Storage", true)]
    [TestCase("sibling", "Storage", true)]
    [TestCase("descendant", "Storage", false)]
    [TestCase("inner", "Storage", false)]
    [TestCase("outer", "<saved>5__1", true)]
    [TestCase("sibling", "<saved>5__1", true)]
    public void NestedPrivateStorageUsesItsExactOwnerThroughStreamingAndSource(string relation, string fieldName, bool needsAccessor)
    {
        if (RuntimeInformation.ProcessArchitecture != Architecture.X64 || !(OperatingSystem.IsLinux() || OperatingSystem.IsWindows()))
            Assert.Ignore("Native comparison requires x64.");
        var app = TestGameLoader.LoadSimple2019Game();
        var name = "NestedStorage" + Guid.NewGuid().ToString("N");
        var assembly = app.InjectAssembly(name, new Version(1, 0, 0, 0));
        var outer = assembly.InjectType("Tests", "Outer", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var inner = outer.InjectNestedType("Inner", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate);
        var holder = relation == "inner" ? outer : inner;
        var caller = relation switch
        {
            "outer" => outer,
            "sibling" => outer.InjectNestedType("Sibling", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate),
            "descendant" => inner.InjectNestedType("Child", app.SystemTypes.SystemObjectType, TypeAttributes.NestedPrivate),
            _ => inner,
        };
        var field = new InjectedFieldAnalysisContext(fieldName, app.SystemTypes.SystemInt64Type, FieldAttributes.Private, holder, 16);
        holder.Fields.Add(field);
        var read = new NativeMethod(caller, "Read", [holder], "488B4110C3").Initialize();
        var write = new NativeMethod(caller, "Write", [holder, app.SystemTypes.SystemInt64Type], "48895110488B4110C3").Initialize();
        caller.Methods.Add(read); caller.Methods.Add(write);
        var directory = Path.Combine(Path.GetTempPath(), name);
        try
        {
            new Output(name).DoOutput(app, directory);
            var definition = read.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            Assert.That(NativePropertyFieldReads.IsPrivateOutsideOwner(field, definition), Is.EqualTo(needsAccessor));
            foreach (var method in new[] { read, write }) Assert.That(method.GetExtraData<string>("IlRecoveryStatus"), Is.EqualTo("Recovered"));
            var original = File.ReadAllBytes(Path.Combine(directory, name + ".dll"));
            var source = PrivateFieldStorageTests.Recompile(directory, name, [], escapeIdentifiers: true);
            using var readCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("488B4110C3"));
            using var writeCpu = new X86PointerMemoryTests.NativeProgram(Convert.FromHexString("48895110488B4110C3"));
            var nativeRead = Marshal.GetDelegateForFunctionPointer<NativeAccess>(readCpu.Address);
            var nativeWrite = Marshal.GetDelegateForFunctionPointer<NativeAccess>(writeCpu.Address);
            var memory = Marshal.AllocHGlobal(40);
            try
            {
                foreach (var image in new[] { original, source })
                {
                    var loader = new AssemblyLoadContext(Guid.NewGuid().ToString("N"), true);
                    try
                    {
                        PrivateFieldStorageTests.LoadReferenceHelpers(loader, directory);
                        var loaded = loader.LoadFromStream(new MemoryStream(image));
                        var type = loaded.GetType(holder.FullName)!; var calls = loaded.GetType(caller.FullName)!;
                        var storage = type.GetFields(BindingFlags.Instance | BindingFlags.NonPublic).Single();
                        Assert.That(storage.IsPrivate, Is.True);
                        if (holder != outer) Assert.That(type.IsNestedPrivate, Is.True);
                        var instance = RuntimeHelpers.GetUninitializedObject(type);
                        var get = calls.GetMethod("Read", BindingFlags.NonPublic | BindingFlags.Static)!;
                        var set = calls.GetMethod("Write", BindingFlags.NonPublic | BindingFlags.Static)!;
                        foreach (var value in new[] { 0L, 1L, -1L, long.MinValue, long.MaxValue, 0x123456789abcdefL })
                        {
                            Marshal.WriteInt64(memory, 0, 0x10203040L); Marshal.WriteInt64(memory, 16, value); Marshal.WriteInt64(memory, 24, 0x50607080L);
                            storage.SetValue(instance, value);
                            Assert.That(get.Invoke(null, [instance]), Is.EqualTo(nativeRead(memory, 0)));
                            Assert.That(set.Invoke(null, [instance, ~value]), Is.EqualTo(nativeWrite(memory, ~value)));
                            Assert.That(storage.GetValue(instance), Is.EqualTo(Marshal.ReadInt64(memory, 16)));
                            Assert.That(Marshal.ReadInt64(memory, 0), Is.EqualTo(0x10203040L));
                            Assert.That(Marshal.ReadInt64(memory, 24), Is.EqualTo(0x50607080L));
                        }
                        Assert.That(Assert.Throws<TargetInvocationException>(() => get.Invoke(null, [null]))!.InnerException, Is.TypeOf<NullReferenceException>());
                        Assert.That(Assert.Throws<TargetInvocationException>(() => set.Invoke(null, [null, 1L]))!.InnerException, Is.TypeOf<NullReferenceException>());
                    }
                    finally { loader.Unload(); }
                }
            }
            finally { Marshal.FreeHGlobal(memory); }
        }
        finally { if (Directory.Exists(directory)) Directory.Delete(directory, true); }
    }

    private sealed class NativeMethod(TypeAnalysisContext owner, string name, TypeAnalysisContext[] parameters, string bytes)
        : InjectedMethodAnalysisContext(owner, name, owner.AppContext.SystemTypes.SystemInt64Type, MethodAttributes.Private | MethodAttributes.Static, parameters)
    {
        public override ulong UnderlyingPointer => 0x1000;
        public NativeMethod Initialize() { RawBytes = new BinarySlice(Convert.FromHexString(bytes)); return this; }
    }

    private sealed class Output(string name) : AsmResolverDllOutputFormatIlRecovery
    {
        protected override List<AssemblyDefinition> PrepareAssemblies(ApplicationAnalysisContext app)
            => base.PrepareAssemblies(app).Where(assembly => assembly.Name == name || assembly.Name == "System.Cpp2IL.FrameworkMethods"
                || assembly.Name == "Cpp2IL.NativeReferences").ToList();
    }
    [UnmanagedFunctionPointer(CallingConvention.Cdecl)] private delegate long NativeAccess(IntPtr owner, long value);
}
