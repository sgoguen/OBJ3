// What the pure interpreter needs from outside: files and transcendental functions.
#nullable disable
using System;
using System.IO;
using System.Numerics;
using System.Text;

namespace Obj3;

public static class Host
{
    // Floats cross the boundary as sign, mantissa and exponent.
    static double ToDouble(SpecFloat f) => f switch
    {
        S754_zero z => z.Sy ? -0.0 : 0.0,
        S754_infinity i => i.Sy ? double.NegativeInfinity : double.PositiveInfinity,
        S754_finite x => (x.Sy ? -1 : 1) * Math.ScaleB((double)x.Mx, (int)x.Ex),
        _ => double.NaN,
    };

    static SpecFloat OfDouble(double x)
    {
        bool neg = double.IsNegative(x);
        if (double.IsNaN(x)) return S754_nan.I;
        if (double.IsInfinity(x)) return new S754_infinity(neg);
        if (x == 0) return new S754_zero(neg);
        long bits = BitConverter.DoubleToInt64Bits(x), m = bits & 0xFFFFFFFFFFFFFL;
        int e = (int)(bits >> 52) & 0x7FF;
        // subnormal numbers have fewer mantissa bits
        return new S754_finite(neg, e == 0 ? m : m | 1L << 52, (e == 0 ? 1 : e) - 1075);
    }

    static Func<SpecFloat, SpecFloat> On(Func<double, double> f) => x => OfDouble(f(ToDouble(x)));

    public static readonly FloatExt Floats = new(On(Math.Exp), On(Math.Log), On(Math.Sin), On(Math.Cos), On(Math.Atan));

    public static TopState InitialState() => Core.init_top(Core.table_map(Floats), long.MaxValue);

    // The interpreter's strings hold one byte per char.
    public static string FromUtf8(string s) => Encoding.Latin1.GetString(Encoding.UTF8.GetBytes(s));
    public static string ToUtf8(string s) => Encoding.UTF8.GetString(Encoding.Latin1.GetBytes(s));
}
