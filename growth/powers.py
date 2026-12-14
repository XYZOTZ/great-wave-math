import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from gmpy2 import bit_test, invert, mpz, powmod


def v2(n):
    return (n & -n).bit_length() - 1


def block_exponent(y, n, start):
    # y ≡ 1 (mod 56)，指数从 6 的倍数中选。每次平方确定下一位。
    if n < 3 or y % 56 != 1:
        raise ValueError("起始余数应当模 56 余 1")
    mask = (mpz(1) << n) - 1
    value, factor, index = mpz(1), mpz(3**6) & mask, mpz(0)
    for b in range(3, n):
        if bit_test(value, b) != bit_test(y, b):
            value = value * factor & mask
            index = index.bit_set(b - 3)
        factor = factor * factor & mask
    period = 6 << (n - 3)
    return int(start + (6*index - start) % period)


def denominator_exponent(cells):
    return max(m + 3 + (3 if j == 1 else v2(j)) for j, (m, _) in enumerate(cells, 1))


def prescribe(cells, start):
    if not cells or start < 0 or any(m < 0 or not 0 <= q < 7 << m for m, q in cells):
        raise ValueError("需要非空的合法区间和非负起点")
    i = denominator_exponent(cells)
    m, q = cells[0]
    lower = mpz(q) << (i - m)
    y = lower + (1 - lower) % 56
    for j, (m, q) in enumerate(cells[1:], 2):
        # 用 y + M*z 代替 y。二次及更高次项均被新模数整除。
        old = mpz(7) << (i*(j-1))
        new = old << i
        e = v2(j)
        stride = old << e
        lower = mpz(q) << (i*j - m)
        t = powmod(y, j, new)
        target = lower + (t - lower) % stride
        modulus = mpz(1) << (i - e)
        slope = (j >> e) * powmod(y, j-1, modulus)
        z = (target - t) // stride * invert(slope, modulus) % modulus
        y += old * z
    return block_exponent(y, i*len(cells), start), i


def read_powers(a, i, d):
    # 只使用最后的指数与分母，从头计算每个幂的有符号余差。
    top = mpz(7) << (i*d)
    y = powmod(3, a, top)
    value = mpz(1)
    for j in range(1, d+1):
        value = value * y % top
        modulus = mpz(7) << (i*j)
        r = value % modulus
        if 2*r > modulus:
            r -= modulus
        yield int(r)


def encode(pattern):
    # 正整数表示高于最近的 7 的倍数，负整数表示低于它，绝对值是最后合格档位。
    if not pattern or 0 in pattern:
        raise ValueError("请使用非零的有符号档位")
    cells = [(abs(k)+1, 1 if k > 0 else (7 << (abs(k)+1))-2) for k in pattern]
    i = denominator_exponent(cells)
    start = i + max(map(abs, pattern))
    a, i = prescribe(cells, start)
    if not start <= a < start + (3 << (i*len(cells)-2)):
        raise ArithmeticError("指数不在指定周期内")
    return a, i


def decode(a, i, d):
    result = []
    for j, r in enumerate(read_powers(a, i, d), 1):
        k = i*j - abs(r).bit_length()
        if k < 1 or not 1 << (i*j-k-1) < abs(r) < 1 << (i*j-k):
            raise ArithmeticError((j, "余差不在指定的精度区间内"))
        result.append(k if r > 0 else -k)
    return result


def check():
    # 穷举四种取值组成的短序列。

    tested = 0
    for d in range(1, 5):
        for sample in product([-3, -1, 1, 3], repeat=d):
            a, i = encode(sample)
            if tuple(decode(a, i, d)) != sample:
                raise ArithmeticError(sample)
            tested += 1
    print(f"全部 {tested} 组有符号档位均能还原。")

    # 小范围独立枚举整个周期，检查所有整数区间及每种组合的出现次数。
    for i, d in [(6, 2), (6, 3)]:
        period = 3 << (i*d-2)
        counts = Counter()
        y, top = 1, 7 << (i*d)
        for _ in range(period):
            counts[tuple((pow(y, j, 7 << (i*j)) >> (i*j)) for j in range(1, d+1))] += 1
            y = 3*y % top
        if len(counts) != 7**d:
            raise ArithmeticError((i, d, len(counts)))
        sizes = [1 << (i-3)] + [1 << (i-v2(j)) for j in range(2, d+1)]
        lo = prod(Fraction(n//7, n) for n in sizes)
        hi = prod(Fraction((n+6)//7, n) for n in sizes)
        if min(counts.values()) < period*lo or max(counts.values()) > period*hi:
            raise ArithmeticError((i, d, "计数超出上下界"))
        for q in counts:
            a, h = prescribe([(0, t) for t in q], period+11)
            if h != i or not period+11 <= a < 2*period+11:
                raise ArithmeticError((q, "整周期"))
            back = tuple(pow(3, a*j, 7 << (i*j)) >> (i*j) for j in range(1, d+1))
            if back != q:
                raise ArithmeticError((q, back))
        print(f"完整枚举 {period} 个指数，{7**d} 组整数区间全部出现。")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("digits", type=int, nargs="*", help="分别指定各次幂的有符号档位")
    parser.add_argument("--check", action="store_true", help="运行完整的小范围检查")
    args = parser.parse_args()
    if args.check:
        check()
        return
    pattern = args.digits or [8, -9, 2, -7, 3]
    a, i = encode(pattern)
    if decode(a, i, len(pattern)) != pattern:
        raise ArithmeticError("未能还原")
    print(f"x = 3^{mpz(a).digits()} / 2^{i}")
    for j, r in enumerate(read_powers(a, i, len(pattern)), 1):
        print(f"第 {j} 次幂，余差 {mpz(r).digits()} / 2^{i*j}，最后合格档位 {abs(pattern[j-1])}")


if __name__ == "__main__":
    main()
