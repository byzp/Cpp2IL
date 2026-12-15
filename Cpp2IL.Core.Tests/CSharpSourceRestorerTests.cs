using System;
using System.IO;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests;

public class CSharpSourceRestorerTests
{
    [Test]
    public void ValidationReportsUnsupportedCodeWithoutChangingBehavior()
    {
        var root = Path.Combine(Path.GetTempPath(), "cpp2il-validation-" + Guid.NewGuid().ToString("N"));
        var sources = Path.Combine(root, "Test");
        var references = Path.Combine(root, "References");
        Directory.CreateDirectory(sources);
        Directory.CreateDirectory(references);
        try
        {
            File.Copy(typeof(object).Assembly.Location, Path.Combine(references, "System.Private.CoreLib.dll"));
            const string source = "public class Methods { public static int Broken() { return (int)\"unrecovered\"; } public static int Valid() { return 7; } }";
            var path = Path.Combine(sources, "Methods.cs");
            File.WriteAllText(path, source);
            using var report = new StringWriter();
            Assert.That(CSharpSourceRestorer.ValidateProject(sources, references, report), Is.GreaterThan(0));
            Assert.That(File.ReadAllText(path), Is.EqualTo(source));
            Assert.That(Directory.GetFiles(sources, "*.cs"), Has.Length.EqualTo(1));
            Assert.That(report.ToString(), Does.Contain("CS0030").And.Contain("Unrecovered"));
            const string warningSource = "namespace Cpp2ILInjected { public static class Cpp2ILHelpers { public static void NoteDecompilerIssue(string message) {} } } public class Methods { public static int Broken() { Cpp2ILInjected.Cpp2ILHelpers.NoteDecompilerIssue(\"lost instruction\"); return 7; } }";
            File.WriteAllText(path, warningSource);
            using var semanticReport = new StringWriter();
            Assert.That(CSharpSourceRestorer.ValidateProject(sources, references, semanticReport), Is.EqualTo(1));
            Assert.That(semanticReport.ToString(), Does.Contain("SemanticFailure").And.Contain("lost instruction"));
            Assert.That(File.ReadAllText(path), Is.EqualTo(warningSource));
        }
        finally
        {
            Directory.Delete(root, true);
        }
    }
}
