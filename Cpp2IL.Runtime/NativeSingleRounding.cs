using System;

namespace Cpp2ILInjected
{
    // Preserve the native single-precision add/subtract before floor/ceil.
    // Math.Round differs immediately beside a half-integer and at signed zero.
    public static class NativeSingleRounding
    {
        public static double RoundDouble(double value)
        {
            double integral = Math.Truncate(value);
            double fraction = value - integral;
            if (value >= 0.0)
            {
                if (fraction == 0.5)
                    return ((long)integral & 1) == 0 ? integral : integral + 1.0;
                return Math.Floor(value + 0.5);
            }
            if (fraction == -0.5)
                return ((long)integral & 1) == 0 ? integral : integral - 1.0;
            return Math.Ceiling(value - 0.5);
        }

        public static int RoundToInt(float value)
        {
            System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof(Math).TypeHandle);
            double rounded = RoundDouble((double)value);
            return rounded >= int.MinValue && rounded < 2147483648.0 ? (int)rounded : int.MinValue;
        }

        public static float Round(float value)
        {
            double integral = Math.Truncate((double)value);
            double fraction = (double)value - integral;
            if (value >= 0f)
            {
                if (fraction == 0.5)
                {
                    float rounded = (float)integral;
                    return ((long)integral & 1) == 0 ? rounded : (float)(rounded + 1f);
                }
                float shifted = (float)(value + 0.5f);
                return (float)Math.Floor((double)shifted);
            }
            if (fraction == -0.5)
            {
                float rounded = (float)integral;
                return ((long)integral & 1) == 0 ? rounded : (float)(rounded - 1f);
            }
            float lowered = (float)(value - 0.5f);
            return (float)Math.Ceiling((double)lowered);
        }
    }
}
