from collections import Counter
from fractions import Fraction
from itertools import product


def weights(n, d):
    base = n * (d - 1) + 1
    return [i + base * i * i for i in range(d)]


def check_sums(n, d):
    w = weights(n, d)
    # 相同的和只计算一次，保留每种和出现的次数。
    counts = Counter({0: 1})
    for _ in range(n):
        new = Counter()
        for s, count in counts.items():
            for weight in w:
                new[s + weight] += count
        counts = new
    assert sum(counts.values()) == d ** n
    assert all(counts[n * v] == 1 for v in w)
    return len(counts)


def check_dyadic(n, d, modulus, p, q):
    w = weights(n, d)
    x = modulus * q
    top = n * w[-1]
    bits = x.bit_length() * (top + 1)
    den = 1 << bits
    for labels in product(range(d), repeat=n + 1):
        i = sum(w[z] for z in labels[:-1])
        j = n * w[labels[-1]]
        assert (i == j) == (len(set(labels)) == 1)
        coeff, correction = divmod(den, x ** j)
        value = x ** i * coeff + correction
        if i == j:
            assert value == den
        else:
            adjust = x ** (i - j) if i > j else 0
            assert adjust % modulus == 0
            assert q * abs(value - den * adjust) <= p * den


def check_six():
    # 三个参与方，每方标签为 0、1。共同分母可取 6^12。
    x = Fraction(729, 4)
    for i, j, k in product(range(2), repeat=3):
        z = x ** i * x ** j * x ** (-2 * k)
        assert (6 ** 12) % z.denominator == 0
        if i == j == k:
            assert z == 1
        else:
            assert abs(z - 7 * round(z / 7)) <= Fraction(1, 4)
    print("base 6, modulus 7: 8 entries, exact diagonal, error at most 1/4")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    for n, d, m in product(range(1, 5), range(2, 5), (3, 7, 12)):
        check_dyadic(n, d, m, 1, 10)
    print("36 exact dyadic constructions checked")
    n, d = 9, 7
    distinct = check_sums(n, d)
    old = d ** n
    new = n * weights(n, d)[-1] + 1
    print("10 parties, 7 labels:", old, "prefixes,", distinct, "distinct sums")
    print("sufficient denominator exponents for X=700:", old * 10, new * 10)
    check_six()
