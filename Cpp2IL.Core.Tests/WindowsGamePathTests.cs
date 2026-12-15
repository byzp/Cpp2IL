using System;
using System.IO;
using System.Text;

namespace Cpp2IL.Core.Tests;

public class WindowsGamePathTests
{
    [TestCase(null)]
    [TestCase("launcher.v2")]
    [TestCase("launcher.v2.exe")]
    public void ResolvesGameInDirectoryContainingDataSuffix(string? executableName)
    {
        var root = Path.Combine(Path.GetTempPath(), "Cpp2IL_Data_" + Guid.NewGuid());
        var data = Path.Combine(root, "launcher.v2_Data");
        var metadata = Path.Combine(data, "il2cpp_data", "Metadata", "global-metadata.dat");
        Directory.CreateDirectory(Path.GetDirectoryName(metadata)!);
        try
        {
            File.WriteAllBytes(metadata, []);
            File.WriteAllBytes(Path.Combine(root, "GameAssembly.dll"), []);
            File.WriteAllBytes(Path.Combine(root, "launcher.v2.exe"), []);
            File.WriteAllBytes(Path.Combine(data, "data.unity3d"), Encoding.ASCII.GetBytes("UnityFS\0\0\0\0\x08" + "5.x.x\0" + "2021.3.45f2c1\0"));

            var args = new Cpp2IlRuntimeArgs();
            Program.ResolvePathsFromCommandLine(root, executableName, ref args);

            Assert.That(args.Valid, Is.True);
            Assert.That(args.PathToMetadata, Is.EqualTo(metadata));
            Assert.That(args.PathToAssembly, Is.EqualTo(Path.Combine(root, "GameAssembly.dll")));
            Assert.That(args.UnityVersion.Major, Is.EqualTo(2021));
        }
        finally
        {
            Directory.Delete(root, true);
        }
    }
}
