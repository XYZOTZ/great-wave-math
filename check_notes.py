from bisect import bisect_left
from fractions import Fraction
from itertools import product
from math import comb, floor, gcd


def atan_reciprocal(q, terms):
    return sum(Fraction((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(terms))


def apery(terms):
    return sum(Fraction(5 * (-1) ** (i - 1), 2 * i ** 3 * comb(2 * i, i))
               for i in range(1, terms + 1))


# Machin 公式和 Apéry 级数。相邻的交错部分和分别给出上下界。
PI = (16 * atan_reciprocal(5, 20) - 4 * atan_reciprocal(239, 21),
      16 * atan_reciprocal(5, 21) - 4 * atan_reciprocal(239, 20))
ZETA3 = apery(30), apery(31)


def block(bounds, base, length, start=0):
    lo, hi = (floor(x * base ** (start + length)) for x in bounds)
    assert lo == hi
    return lo % (base ** length)


def minimum(x, y, modulus, limit, shift=None):
    # 按余数排序。对每个 a 最多排除一个 c，故向两边各检查两个候选即可。
    values = sorted(((-c * y) % modulus, c) for c in range(-limit, limit + 1))
    best = (limit + 1, 0, 0, 0)
    for a in range(-limit, limit + 1):
        pos = bisect_left(values, (a * x % modulus, -limit))
        for delta in (-2, -1, 0, 1):
            residue, c = values[(pos + delta) % len(values)]
            if (not a and not c) or (shift is not None and a + c * shift == 0):
                continue
            rem = (a * x - residue + modulus // 2) % modulus - modulus // 2
            cost = max(abs(a), abs(c), abs(rem))
            if cost < best[0]:
                best = cost, a, c, rem
    assert best[0] <= limit
    return best


def check_digits():
    for length, expected in [(3, 7), (6, 58), (9, 551)]:
        x, y = block(PI, 10, length), block(ZETA3, 10, length)
        result = minimum(x, y, 10 ** length, expected)
        print("decimal", length, x, y, result)
        assert result[0] == expected
    assert 551 * x - 203 * y == 37 * 10 ** 9 + 494
    for g, first, other in [(1, 7, 23276), (4, 1286, 1286)]:
        x, y = block(PI, 7, 12), block(PI, 7, 12, g)
        all_pairs = minimum(x, y, 7 ** 12, first)
        non_copy = minimum(x, y, 7 ** 12, other, 7 ** g)
        print("base 7", g, x, y, all_pairs, non_copy)
        assert (all_pairs[0], non_copy[0]) == (first, other)
    gaps = [1, 2, 4, 8, 16, 32]
    assert 2 * 14 + sum(min(g, 14) for g in gaps) == 71


def check_tensors():
    for d, q, lam in product(range(2, 6), [2, 17, 128], [1, 2]):
        h = q + 2 * lam * (d - 1) ** 2
        exps = [h * i - lam * i ** 2 for i in range(d)]
        for i, j, k in product(range(d), repeat=3):
            z = exps[i] + exps[j] - 2 * exps[k]
            assert -2 * exps[-1] <= z
            if i == j == k:
                assert z == 0
            else:
                assert z >= q or z <= -lam

    cases = []
    for m, d, modulus in product(range(2, 6), (2, 3), (7, 14, 21, 49)):
        x = 32 * modulus
        width = d ** (m - 1)
        cases.append((m, d, modulus, x, (2 * x ** width).bit_length()))
    cases.append((3, 3, 49, 1666, 100))
    for m, d, modulus, x, b in cases:
        den = 1 << b
        worst = 0
        for indices in product(range(d), repeat=m):
            i = sum(v * d ** j for j, v in enumerate(indices[:-1]))
            k = sum(indices[-1] * d ** j for j in range(m - 1))
            v, rem = divmod(den, x ** k)
            numerator = x ** i * v + rem
            if i == k:
                assert len(set(indices)) == 1 and numerator == den
            else:
                multiple = x ** (i - k) if i > k else 0
                assert multiple % modulus == 0
                worst = max(worst, abs(numerator - multiple * den))
        assert x * worst * 2 <= 3 * den
        if (m, d, modulus) == (3, 3, 49):
            expected = {(1568, 97): 757036, (1666, 100): 643212}
            error = Fraction(worst, den)
            assert round(error * 10**9) == expected[x, b]
            print("tensor", m, d, modulus, "x", x, "b", b, "maximum error", float(error))
    print("24 exponent tests and", len(cases), "dyadic constructions passed")


def check_collision():
    # 在给定同余类内取一个实例如实检查。
    classes = [(4, (1, 0, 1, 0)), (5, (1, 0, 2, 2)), (49, (1, 2, 1, 2))]
    step = 4 * 5 * 49
    offsets = [next(z for z in range(step) if all(z % m == c[i] for m, c in classes))
               for i in range(4)]
    t = 10000
    u, v, p, q = [start + (offset - start) % step for start, offset in
                   zip([t, t // 10, 3 * t ** 3, 3 * t ** 3 // 10], offsets)]
    for j in range(100):
        a = p + step * j
        x, y = u * a - v * q, u * q + v * a + v * q
        d = u * u + u * v + v * v
        e = a * a + a * q + q * q
        f = (x - y) * d
        r, s = (e + f) // 2, (e - f) // 2
        common = gcd(x * y, (x + y) * (e * e - f * f))
        for prime in (2, 5, 7):
            while common % prime == 0:
                common //= prime
        if common != 1:
            continue
        assert r > s > 0 and x > y > 0
        assert r * r + y ** 3 == s * s + x ** 3
        assert gcd(x, y) == gcd(r, y) == gcd(s, x) == 1
        assert all(z % 7 == 0 and z % 49 != 0 for z in (r, s))
        assert x % 5 == y % 5 == 2
        print("collision", (u, v, a, q), "sum", r * r + y ** 3)
        return
    raise AssertionError("No admissible example in this box")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    check_digits()
    check_tensors()
    check_collision()
