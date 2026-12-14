from bisect import bisect_left
from fractions import Fraction
from itertools import combinations_with_replacement, product


def radius(v):
    return max(abs(v[0]), abs(v[1]))


def value(v):
    return Fraction(2) ** v[0] * Fraction(3) ** v[1]


def admissible(v, k):
    x = value(v)
    return x >= 2**k and abs(x - 7 * round(x / 7)) <= Fraction(1, 2**k)


def candidates(k, limit):
    # x 和 1/x 都来自非对角线。选取 x 较大的一侧，其分子、分母是不同的素数幂。
    for p, q in [(2, 3), (3, 2)]:
        powers = [p**i for i in range(limit + 1)]
        den = 1
        for j in range(1, limit + 1):
            den *= q
            tolerance = den >> k
            if tolerance == 0:
                continue
            start = bisect_left(powers, den << k)
            if start > limit:
                break
            mod = 7 * den
            high = mod - tolerance
            residue = powers[start] % mod
            for i in range(start, limit + 1):
                if residue <= tolerance or residue >= high:
                    yield (i, -j) if p == 2 else (-j, i)
                residue *= p
                if residue >= mod:
                    residue -= mod
                if residue >= mod:
                    residue -= mod


def best_pair(vectors):
    # 三人取值为 x、y、1/(xy) 和各自的倒数。允许前两人使用同一张表。
    found = None
    for u, v in combinations_with_replacement(sorted(vectors), 2):
        w = (u[0] + v[0], u[1] + v[1])
        if w in vectors:
            choice = (max(radius(u), radius(v), radius(w)), u, v)
            if found is None or choice < found:
                found = choice
    return found


def check_entries(k, b, u, v):
    x, y = value(u), value(v)
    factors = (x, y, 1 / (x * y))
    for i, j, s in product(range(2), repeat=3):
        entry = factors[0]**i * factors[1]**j * factors[2]**s
        assert 6**b % entry.denominator == 0
        if i == j == s:
            assert entry == 1
        else:
            assert abs(entry - 7 * round(entry / 7)) <= Fraction(1, 2**k)


def solve(k):
    if k < 1:
        raise ValueError("精度位数必须是正整数")
    limit = 8
    while True:
        vectors = set(candidates(k, limit))
        triple = best_pair(vectors)
        if triple is not None:
            b, u, v = triple
            _, single = min((radius(t), t) for t in vectors)
            assert admissible(single, k)
            check_entries(k, b, u, v)
            return radius(single), single, b, u, v
        limit *= 2


def check_small():
    # 在小范围逐项检查所有有符号的指数对，包括分子或分母为 1 的情形。
    for k in range(1, 9):
        grid = product(range(-20, 21), repeat=2)
        assert {v for v in grid if admissible(v, k)} == set(candidates(k, 20))


def check_transition(results):
    # 直接做整数除法，保留比值的两个方向。三个比值相乘为 1 等价于指数之和为零。
    cap = 420
    sets = {k: set() for k in (8, 9, 10)}
    for i, j in product(range(1, cap+1), repeat=2):
        num, den = sorted((2**i, 3**j), reverse=True)
        residue = num % (7*den)
        gap = min(residue, 7*den - residue)
        for k, vectors in sets.items():
            if den << k <= num and gap << k <= den:
                vectors.update(((i, -j), (-i, j)))
    for k, vectors in sets.items():
        best = min(max(radius(u), radius(v), radius(w))
                   for u, v in product(vectors, repeat=2)
                   if (w := (-u[0]-v[0], -u[1]-v[1])) in vectors)
        assert min(map(radius, vectors)) == results[k][0]
        assert best == results[k][2]


def check_restricted(k):
    # 两个约分分母都固定为 2^k。通过模幂检查构造，避免展开数百万位的分子。
    q = 2**k
    if k == 1:
        check_entries(1, 6, (-1, 3), (-1, 3))
        return 6
    a = 3 * 2**(2*k-3)
    assert a >= 2*k
    assert pow(3, a, 7*q) == 1
    assert pow(3, 2*a, 7*q*q) == 1
    return 2*a


def check_near(k):
    q = 2**k
    two = check_restricted(k)
    if k == 1:
        return two, two
    den = 1
    d = 0
    while den < q:
        den *= 3
        d += 1
    assert q <= den < 3*q
    order = 2 * (den // 3)
    a, c = 2 * order, (den-2) * order
    assert c >= a >= 4*d
    assert pow(2, a, 7*den) == pow(2, c, 7*den) == 1
    assert pow(2, a+c, 7*den*den) == 1
    assert a+c == 2 * 3**(2*d-1)
    return two, min(two, a+c)


if __name__ == "__main__":
    check_small()
    results = {}
    print("k  b2  vector  b3  first  second  fixed-denominator b3")
    for k in range(1, 13):
        results[k] = solve(k)
        fixed, relaxed = check_near(k)
        assert results[k][2] <= relaxed <= fixed
        print(k, *results[k], fixed, flush=True)
    check_transition(results)
    changes = [(k, fixed, relaxed) for k in range(2, 101)
               for fixed, relaxed in [check_near(k)] if relaxed < fixed]
    print("k, fixed, up to four times the minimum (strict improvements through k=100)")
    for row in changes:
        print(*row)
    print("All checks passed.")
