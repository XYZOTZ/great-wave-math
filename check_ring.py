from math import isqrt
from functools import reduce
from operator import xor
from sys import argv

P = 2027
Q = 1013
TOTAL = (1 << P) - 1
R = {i * i % P for i in range(1, P)}
N = {2 * i % P for i in R}


def mask(sites):
    return sum(1 << i for i in sites)


def rotate(m, k):
    k %= P
    return ((m << k) & TOTAL) | (m >> (P - k))


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = (v & -v).bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


# 系数依次为 0, 1, w, w+1，其中 w²=w+1。按系数做长除法。
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def monic(a):
    inverse = (0, 1, 3, 2)[a[-1]]
    return [MUL[inverse][c] for c in a]


def remainder(a, b):
    out = a.copy()
    while len(out) >= len(b):
        factor = MUL[out[-1]]
        start = len(out) - len(b)
        for i, c in enumerate(b):
            out[start + i] ^= factor[c]
        while out and out[-1] == 0:
            out.pop()
    return out


def trap_polynomial():
    phi = [1] * P
    target = [2] + [int(i in R) for i in range(1, max(R) + 1)]
    a, b = phi, target
    while b:
        b = monic(b)
        a, b = b, remainder(a, b)
    assert not remainder(phi, a) and not remainder(target, a)
    assert len(a) == Q + 1
    assert [a.count(i) for i in range(4)] == [236, 264, 257, 257]
    return a


def check():
    assert all(n > 1 and all(n % j for j in range(2, isqrt(n) + 1)) for n in (P, Q))
    assert pow(2, Q, P) == P - 1 and pow(2, 2, P) != 1
    assert R.isdisjoint(N) and R | N == set(range(1, P))
    cycle = [1, mask(R), mask(N)]
    for i, row in enumerate(cycle):
        assert reduce(xor, (rotate(row, k) for k in R)) == cycle[(i + 1) % 3]
    # 平移与更新可交换。上面三条恒等式给出了全部观测行。
    rows = [rotate(cycle[t % 3], t) for t in range(3 * P + 1)]
    assert rows[3 * P] == 1
    assert rank(rows[:P]) == P
    assert rank([TOTAL] + rows[:P - 1]) == P
    for period in (3, P):
        diffs = [rows[t] ^ rows[t + period] for t in range(P)]
        assert all(x.bit_count() % 2 == 0 for x in diffs)
        assert rank(diffs) == P - 1
    print("time: rank 2027, even-board observations 2026, period 6081")

    def spatial(sites):
        return [rotate(item, i) for i in sites for item in cycle[:2]]

    assert cycle[0] ^ cycle[1] ^ cycle[2] == TOTAL
    # 非零步长只有平方与非平方两类，乘 2 交换平方和非平方。
    for step in (1, 2):
        assert rank([TOTAL] + spatial([step * i % P for i in range(Q)])) == P
    poly = trap_polynomial()
    support = [i for i, c in enumerate(poly) if c]
    assert len(support) == 778 and 5 not in support
    assert rank([TOTAL] + spatial(support)) == 1555
    bad = [i for i in range(Q + 1) if i != 5]
    assert set(support) <= set(bad)
    records = [TOTAL] + spatial(bad)
    assert rank(records) == P - 2
    assert rank(records + [1 << 5, 1 << 1014]) == P
    print("space: 1013 equally spaced sites suffice; 778 sites give rank 1554 on even boards")
    print("bad 1013 sites: rank 2024 on even boards, 4 boards per feasible record")
    if "--sites" in argv:
        print(",".join(map(str, support)))
    if "--lean" in argv:
        a = mask(i for i, c in enumerate(poly) if c & 1)
        b = mask(i for i, c in enumerate(poly) if c & 2)
        print(f"example : Ring2027.trapLiteral = ({hex(a)}, {hex(b)}) := by rfl")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    check()
