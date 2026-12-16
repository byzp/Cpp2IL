using System;

namespace Cpp2ILInjected
{
    // This IL is embedded in Core and copied into recovered assemblies. It
    // uses only the original corlib's integer operations and exception types.
    public static class IntegerDivision
    {
        public static ulong DivideUnsigned(ulong low, ulong high, ulong divisor, int width)
        {
            unchecked
            {
                ulong mask = Mask(width);
                low &= mask;
                high &= mask;
                divisor &= mask;
                if (divisor == 0) throw new DivideByZeroException();
                if (high >= divisor) throw new OverflowException();
                ulong quotient = 0;
                ulong remainder = high;
                for (int bit = width - 1; bit >= 0; bit--)
                {
                    ulong carry = remainder >> (width - 1);
                    remainder = ((remainder << 1) | ((low >> bit) & 1)) & mask;
                    if (carry != 0 || remainder >= divisor)
                    {
                        remainder = (remainder - divisor) & mask;
                        quotient |= 1UL << bit;
                    }
                }
                return quotient;
            }
        }

        public static ulong DivideSigned(ulong low, ulong high, ulong divisor, int width)
        {
            unchecked
            {
                ulong mask = Mask(width);
                low &= mask;
                high &= mask;
                divisor &= mask;
                ulong sign = 1UL << (width - 1);
                bool negativeDividend = (high & sign) != 0;
                bool negativeDivisor = (divisor & sign) != 0;
                if (negativeDividend)
                {
                    low = (0UL - low) & mask;
                    high = (~high + (low == 0 ? 1UL : 0UL)) & mask;
                }
                if (negativeDivisor) divisor = (0UL - divisor) & mask;
                ulong quotient = DivideUnsigned(low, high, divisor, width);
                bool negative = negativeDividend != negativeDivisor;
                if (quotient > (negative ? sign : sign - 1)) throw new OverflowException();
                return negative ? (0UL - quotient) & mask : quotient;
            }
        }

        private static ulong Mask(int width)
        {
            if (width != 8 && width != 16 && width != 32 && width != 64)
                throw new ArgumentOutOfRangeException(nameof(width));
            return width == 64 ? ulong.MaxValue : (1UL << width) - 1;
        }
    }
}
