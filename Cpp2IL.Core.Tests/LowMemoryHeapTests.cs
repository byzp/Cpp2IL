using System;
using System.Diagnostics;
using System.IO;
using System.Reflection;
using Cpp2IL;

namespace Cpp2IL.Core.Tests;

public class LowMemoryHeapTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void HeapBudgetAppliesToRuntimeAndPreservesExplicitLimits(bool configured)
    {
        var childCase = Environment.GetEnvironmentVariable("CPP2IL_GC_POLICY_CHILD");
        if (childCase != null && childCase != (configured ? "configured" : "default")) return;
        if (childCase == null)
        {
            var info = new ProcessStartInfo(Environment.ProcessPath!) { RedirectStandardOutput = true, RedirectStandardError = true };
            // An apphost already selects this assembly; the dotnet host needs
            // its path explicitly. Both runners execute the same child checks.
            if (string.Equals(Path.GetFileNameWithoutExtension(Environment.ProcessPath), "dotnet", StringComparison.OrdinalIgnoreCase))
                info.ArgumentList.Add(Assembly.GetExecutingAssembly().Location);
            info.ArgumentList.Add("--progress"); info.ArgumentList.Add("off");
            info.ArgumentList.Add("--filter"); info.ArgumentList.Add("FullyQualifiedName~HeapBudgetAppliesToRuntimeAndPreservesExplicitLimits");
            info.Environment["CPP2IL_GC_POLICY_CHILD"] = configured ? "configured" : "default";
            foreach (var variable in new[] { "DOTNET_GCHeapHardLimit", "COMPlus_GCHeapHardLimit", "DOTNET_GCHeapHardLimitPercent", "COMPlus_GCHeapHardLimitPercent" })
                info.Environment.Remove(variable);
            if (configured) info.Environment["DOTNET_GCHeapHardLimit"] = "0x100000000";
            using var process = Process.Start(info)!;
            var output = process.StandardOutput.ReadToEndAsync(); var error = process.StandardError.ReadToEndAsync();
            Assert.That(process.WaitForExit(60000), Is.True);
            Assert.That(process.ExitCode, Is.Zero, output.GetAwaiter().GetResult() + error.GetAwaiter().GetResult());
            return;
        }
        var before = (ulong)GC.GetGCMemoryInfo().TotalAvailableMemoryBytes;
        var budget = Program.ConfigureLowMemoryHeap();
        var after = (ulong)GC.GetGCMemoryInfo().TotalAvailableMemoryBytes;
        if (configured)
        {
            Assert.That(after, Is.EqualTo(before));
            Assert.That(budget, Is.EqualTo(before));
            Assert.That(after, Is.LessThanOrEqualTo(4UL * 1024 * 1024 * 1024));
        }
        else
        {
            Assert.That(budget, Is.LessThanOrEqualTo(8UL * 1024 * 1024 * 1024));
            Assert.That(budget, Is.LessThanOrEqualTo(before / 2));
            Assert.That(after, Is.LessThanOrEqualTo(budget));
            Assert.That(after, Is.GreaterThan(0));
        }
    }
}
