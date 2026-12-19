using System;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Utils;
using Iced.Intel;

namespace Cpp2IL.Core.Tests.Isil;

public class X86ConstantEffectiveAddressTests
{
    [TestCase("4531c9458d41ff", 0xffffffffUL)]
    [TestCase("4531c94d8d41ff", ulong.MaxValue)]
    [TestCase("49b9ffffffffffffffff4d8d4101", 0UL)]
    [TestCase("49b9ffffffffffffffff458d4101", 0UL)]
    [TestCase("41b9010000004d8d4101", 2UL)]
    [TestCase("49b988776655443322114d8d4101", 0x1122334455667789UL)]
    [TestCase("49b98877665544332211458d4101", 0x55667789UL)]
    [TestCase("41b9000000804f8d0ccd00000080", 0x380000000UL)]
    [TestCase("41b900000080674f8d0ccd00000080", 0x80000000UL)]
    [TestCase("41b90000008049f7d94983c1014d8d4100", 0xffffffff80000001UL, false)]
    [TestCase("eb01904531c9458d41ff", 0xffffffffUL)]
    public void CompleteNativeDefinitionsPreserveAddressWidthAndWraparound(string hex, ulong expected, bool admitted = true)
    {
        var native = X86Utils.Iterate(Convert.FromHexString(hex), 0, false).ToArray();
        var result = X86ConstantEffectiveAddresses.Find(native, false);
        if (!admitted) { Assert.That(result, Is.Empty); return; }
        Assert.That(result[native.Length - 1], Is.EqualTo(expected));
    }

    [TestCase("458d41ff")]
    [TestCase("4530c9458d41ff")]
    [TestCase("6641b90000458d41ff")]
    [TestCase("4531c9e800000000458d41ff")]
    [TestCase("4531c9488b01458d41ff")]
    [TestCase("4531c9488901458d41ff")]
    [TestCase("4531c9660f5ec1458d41ff")]
    [TestCase("4531c9450f45c8458d41ff")]
    [TestCase("4531c9458d41ffffe0")]
    [TestCase("75034531c9458d41ff")]
    [TestCase("4c8d0d00000000458d41ff")]
    public void MissingPartialClobberedOrBypassedDefinitionsCannotBecomeConstants(string hex)
    {
        var native = X86Utils.Iterate(Convert.FromHexString(hex), 0, false).ToArray();
        Assert.That(X86ConstantEffectiveAddresses.Find(native, false), Is.Empty);
    }

    [TestCase(0UL)]
    [TestCase(3UL)]
    public void LoaderWrittenOrMutableProducerAndConsumerBytesKeepTheOriginalCalculation(ulong rejected)
    {
        var native = X86Utils.Iterate(Convert.FromHexString("4531c9458d41ff"), 0, false).ToArray();
        Assert.That(X86ConstantEffectiveAddresses.Find(native, false, instruction => instruction.IP != rejected), Is.Empty);
    }
}
