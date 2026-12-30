// The constants that ExtractCSharp.v maps to C#. This file is trusted.
#nullable disable
using System;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Text;

namespace Obj3;

public static class Rt
{
    public static T Absurd<T>() => throw new InvalidOperationException("unreachable");
    static Comparison Order(int c) => c == 0 ? Comparison.Eq : c < 0 ? Comparison.Lt : Comparison.Gt;

    // Only a shortcut in front of reflexive tests; see Core/Basic.v.
    public static bool PhysEq(Term a, Term b) => ReferenceEquals(a, b);

    // How many steps a trace records: 20000 as in Core/Rewrite.v, unless the host sets less.
    public static BigInteger RecordMax = 20000;

    // nat, as long
    public static long NatAdd(long n, long m) => n + m;
    public static long NatPred(long n) => Math.Max(0, n - 1);
    public static long NatSub(long n, long m) => Math.Max(0, n - m);
    public static long NatMul(long n, long m) => n * m;
    public static long NatMax(long n, long m) => Math.Max(n, m);
    public static long NatMin(long n, long m) => Math.Min(n, m);
    public static bool NatEqb(long n, long m) => n == m;
    public static bool NatLeb(long n, long m) => n <= m;
    public static bool NatLtb(long n, long m) => n < m;
    public static Comparison NatCompare(long n, long m) => Order(n.CompareTo(m));
    public static long NatDiv2(long n) => n / 2;

    // positive
    public static BigInteger PosAdd(BigInteger n, BigInteger m) => n + m;
    public static BigInteger PosSucc(BigInteger n) => n + 1;
    public static BigInteger PosPred(BigInteger n) => BigInteger.Max(1, n - 1);
    public static BigInteger PosSub(BigInteger n, BigInteger m) => BigInteger.Max(1, n - m);
    public static BigInteger PosMul(BigInteger n, BigInteger m) => n * m;
    public static BigInteger PosMin(BigInteger n, BigInteger m) => BigInteger.Min(n, m);
    public static BigInteger PosMax(BigInteger n, BigInteger m) => BigInteger.Max(n, m);
    public static Comparison PosCompare(BigInteger n, BigInteger m) => Order(n.CompareTo(m));
    public static Comparison PosCompareCont(Comparison c, BigInteger n, BigInteger m) => n == m ? c : PosCompare(n, m);
    public static bool PosEqb(BigInteger n, BigInteger m) => n == m;

    // N
    public static BigInteger NAdd(BigInteger n, BigInteger m) => n + m;
    public static BigInteger NSucc(BigInteger n) => n + 1;
    public static BigInteger NPred(BigInteger n) => BigInteger.Max(0, n - 1);
    public static BigInteger NSub(BigInteger n, BigInteger m) => BigInteger.Max(0, n - m);
    public static BigInteger NMul(BigInteger n, BigInteger m) => n * m;
    public static BigInteger NMin(BigInteger n, BigInteger m) => BigInteger.Min(n, m);
    public static BigInteger NMax(BigInteger n, BigInteger m) => BigInteger.Max(n, m);
    public static BigInteger NDiv(BigInteger n, BigInteger m) => m.IsZero ? 0 : n / m;
    public static BigInteger NModulo(BigInteger n, BigInteger m) => m.IsZero ? n : n % m;
    public static Prod<BigInteger, BigInteger> NDivEucl(BigInteger n, BigInteger m) => new(NDiv(n, m), NModulo(n, m));
    public static bool NEqb(BigInteger n, BigInteger m) => n == m;
    public static bool NLeb(BigInteger n, BigInteger m) => n <= m;
    public static bool NLtb(BigInteger n, BigInteger m) => n < m;
    public static Comparison NCompare(BigInteger n, BigInteger m) => Order(n.CompareTo(m));
    public static BigInteger NShiftl(BigInteger n, BigInteger m) => n << (int)m;
    public static BigInteger NShiftr(BigInteger n, BigInteger m) => n >> (int)m;
    public static BigInteger NGcd(BigInteger n, BigInteger m) => BigInteger.GreatestCommonDivisor(n, m);
    public static BigInteger NOfNat(long n) => n;
    public static long NToNat(BigInteger n) => (long)n;

    // Z; division rounds down
    public static BigInteger ZAdd(BigInteger n, BigInteger m) => n + m;
    public static BigInteger ZSucc(BigInteger n) => n + 1;
    public static BigInteger ZPred(BigInteger n) => n - 1;
    public static BigInteger ZSub(BigInteger n, BigInteger m) => n - m;
    public static BigInteger ZMul(BigInteger n, BigInteger m) => n * m;
    public static BigInteger ZOpp(BigInteger n) => -n;
    public static BigInteger ZAbs(BigInteger n) => BigInteger.Abs(n);
    public static BigInteger ZMin(BigInteger n, BigInteger m) => BigInteger.Min(n, m);
    public static BigInteger ZMax(BigInteger n, BigInteger m) => BigInteger.Max(n, m);
    public static BigInteger ZDiv(BigInteger n, BigInteger m)
    {
        if (m.IsZero) return 0;
        BigInteger q = BigInteger.DivRem(n, m, out BigInteger r);
        return !r.IsZero && r.Sign != m.Sign ? q - 1 : q;
    }
    public static BigInteger ZModulo(BigInteger n, BigInteger m) => n - m * ZDiv(n, m);
    public static bool ZEqb(BigInteger n, BigInteger m) => n == m;
    public static bool ZLeb(BigInteger n, BigInteger m) => n <= m;
    public static bool ZLtb(BigInteger n, BigInteger m) => n < m;
    public static Comparison ZCompare(BigInteger n, BigInteger m) => Order(n.CompareTo(m));
    public static BigInteger ZOfN(BigInteger n) => n;
    public static BigInteger ZAbsN(BigInteger n) => BigInteger.Abs(n);
    public static BigInteger ZShiftl(BigInteger n, BigInteger m) => n << (int)m;
    public static BigInteger ZShiftr(BigInteger n, BigInteger m) => n >> (int)m;
    public static BigInteger ZGcd(BigInteger n, BigInteger m) => BigInteger.GreatestCommonDivisor(n, m);
    public static BigInteger ZOfNat(long n) => n;
    public static long ZToNat(BigInteger n) => n.Sign < 0 ? 0 : (long)n;

    // lists
    public static long Length<A>(List<A> l)
    {
        long n = 0;
        while (l.Tag == ListTag.Cons) { n++; l = Unsafe.As<Cons<A>>(l).Tail; }
        return n;
    }

    // characters and strings: a char holds one byte, 0 to 255
    public static bool CharEqb(char a, char b) => a == b;
    public static BigInteger NOfChar(char c) => (int)c;
    public static char CharOfBits(bool b0, bool b1, bool b2, bool b3, bool b4, bool b5, bool b6, bool b7) =>
        (char)((b0 ? 1 : 0) | (b1 ? 2 : 0) | (b2 ? 4 : 0) | (b3 ? 8 : 0) | (b4 ? 16 : 0) | (b5 ? 32 : 0) | (b6 ? 64 : 0) | (b7 ? 128 : 0));
    public static bool StrEqb(string a, string b) => a == b;
    public static Comparison StrCompare(string a, string b) => Order(string.CompareOrdinal(a, b));
    public static long StrLength(string s) => s.Length;
    public static string StrAppend(string a, string b) => a + b;
    public static string StrConcat(string sep, List<string> l)
    {
        var sb = new StringBuilder();
        for (bool first = true; l is Cons<string> c; l = c.Tail, first = false)
        {
            if (!first) sb.Append(sep);
            sb.Append(c.Head);
        }
        return sb.ToString();
    }
    public static bool StrPrefix(string a, string b) => b.StartsWith(a, StringComparison.Ordinal);
    public static Option<char> StrGet(long n, string s) => n < s.Length ? new Some<char>(s[(int)n]) : None<char>.I;
    public static string StrSubstring(long n, long m, string s) =>
        n >= s.Length ? "" : s.Substring((int)n, (int)Math.Min(m, s.Length - n));
    public static List<char> CharsOfStr(string s)
    {
        List<char> l = Nil<char>.I;
        for (int i = s.Length - 1; i >= 0; i--) l = new Cons<char>(s[i], l);
        return l;
    }
    public static string StrOfChars(List<char> l)
    {
        var sb = new StringBuilder();
        for (; l is Cons<char> c; l = c.Tail) sb.Append(c.Head);
        return sb.ToString();
    }
}
