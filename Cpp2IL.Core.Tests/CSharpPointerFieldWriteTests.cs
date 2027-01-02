using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Utils;
using A = AsmResolver.PE.DotNet.Metadata.Tables;

namespace Cpp2IL.Core.Tests;

public class CSharpPointerFieldWriteTests
{
    [TestCase("ordinary name")]
    [TestCase("readonly field")]
    [TestCase("static field")]
    [TestCase("volatile store")]
    [TestCase("wrong parameter")]
    [TestCase("wrong receiver")]
    [TestCase("class receiver")]
    [TestCase("local storage")]
    [TestCase("open pointer")]
    [TestCase("initializer")]
    [TestCase("synchronized")]
    [TestCase("bridge initializer")]
    [TestCase("bridge side effect")]
    [TestCase("synchronized bridge")]
    public void UnsupportedStoresKeepTheirOriginalBodies(string kind)
    {
        var core = new AssemblyReference(ModuleDefinition.FromFile(typeof(object).Assembly.Location).Assembly!);
        var module = new ModuleDefinition("PointerWriters.dll", core);
        new AssemblyDefinition("PointerWriters", new Version(1, 0)).Modules.Add(module);
        var storage = new ModuleDefinition("Cpp2IL.NativeReferences.dll", core);
        new AssemblyDefinition("Cpp2IL.NativeReferences", new Version(1, 0)).Modules.Add(storage);
        var owner = new TypeDefinition("Tests", "Value", A.TypeAttributes.Public | A.TypeAttributes.Sealed,
            kind == "class receiver" ? module.CorLibTypeFactory.Object.Type : core.CreateTypeReference("System", "ValueType"));
        module.TopLevelTypes.Add(owner);
        var pointer = kind == "open pointer" ? new GenericParameterSignature(GenericParameterType.Type, 0).MakePointerType()
            : module.CorLibTypeFactory.Byte.MakePointerType();
        if (kind == "open pointer") owner.GenericParameters.Add(new GenericParameter("T"));
        var field = new FieldDefinition("Pointer", A.FieldAttributes.Private, pointer);
        if (kind == "readonly field") field.IsInitOnly = true;
        if (kind == "static field") field.IsStatic = true;
        owner.Fields.Add(field);
        var method = new MethodDefinition(kind == "ordinary name" ? "Write" : "Cpp2IL_WritePrivateField_04000001_UInt32",
            A.MethodAttributes.Public | A.MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                [kind == "wrong receiver" ? module.CorLibTypeFactory.Int64.MakeByReferenceType() : owner.ToTypeSignature().MakeByReferenceType(),
                    kind == "wrong parameter" ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.UInt32]));
        owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody();
        var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldflda, field); il.Add(CilOpCodes.Ldarg_1);
        if (kind == "volatile store") il.Add(CilOpCodes.Volatile);
        il.Add(CilOpCodes.Stind_I4); il.Add(CilOpCodes.Ret);
        if (kind == "local storage") method.CilMethodBody.LocalVariables.Add(new CilLocalVariable(module.CorLibTypeFactory.Int32));
        if (kind == "synchronized") method.ImplAttributes |= A.MethodImplAttributes.Synchronized;
        if (kind == "initializer")
        {
            var initializer = new MethodDefinition(".cctor", A.MethodAttributes.Private | A.MethodAttributes.Static | A.MethodAttributes.SpecialName
                | A.MethodAttributes.RuntimeSpecialName, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
            owner.Methods.Add(initializer); initializer.CilMethodBody = new CilMethodBody(); initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        if (kind is "bridge initializer" or "bridge side effect" or "synchronized bridge")
        {
            var helper = new TypeDefinition("Cpp2ILInjected", "NativePointerFieldWrites", A.TypeAttributes.Public | A.TypeAttributes.Abstract
                | A.TypeAttributes.Sealed | A.TypeAttributes.BeforeFieldInit, storage.CorLibTypeFactory.Object.Type);
            storage.TopLevelTypes.Add(helper);
            var bridge = new MethodDefinition("Write_0", A.MethodAttributes.Public | A.MethodAttributes.Static,
                MethodSignature.CreateStatic(storage.CorLibTypeFactory.Void,
                    [storage.DefaultImporter.ImportTypeSignature(pointer.MakeByReferenceType()), storage.CorLibTypeFactory.UInt32]));
            helper.Methods.Add(bridge); bridge.CilMethodBody = new CilMethodBody();
            bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
            bridge.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I4); bridge.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            if (kind == "bridge initializer")
            {
                var initializer = new MethodDefinition(".cctor", A.MethodAttributes.Private | A.MethodAttributes.Static
                    | A.MethodAttributes.SpecialName | A.MethodAttributes.RuntimeSpecialName,
                    MethodSignature.CreateStatic(storage.CorLibTypeFactory.Void));
                helper.Methods.Add(initializer); initializer.CilMethodBody = new CilMethodBody(); initializer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            }
            if (kind == "bridge side effect") bridge.CilMethodBody.Instructions.Insert(0, new CilInstruction(CilOpCodes.Break));
            if (kind == "synchronized bridge") bridge.ImplAttributes |= A.MethodImplAttributes.Synchronized;
        }
        using var before = new MemoryStream(); module.Write(before);
        using var storageBefore = new MemoryStream(); storage.Write(storageBefore);
        var report = new List<string>(); CSharpPointerFieldWrites.Restore([module, storage], storage, report);
        using var after = new MemoryStream(); module.Write(after);
        Assert.That(after.ToArray(), Is.EqualTo(before.ToArray()));
        Assert.That(report, Is.Empty);
        using var storageAfter = new MemoryStream(); storage.Write(storageAfter);
        Assert.That(storageAfter.ToArray(), Is.EqualTo(storageBefore.ToArray()));
    }
}
