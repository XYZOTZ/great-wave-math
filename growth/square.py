import argparse
from itertools import count

from gmpy2 import mpz, invert


def root_two(s, i):
    # 取模 4 余 1 的根。已知模 2^n 的根（平方多一位）后，精度可增到 2n-1。
    r = mpz(1)
    n = 2
    while n < i:
        shift = min(i-n, n-1)
        mask = (mpz(1) << shift) - 1
        t = ((s-r*r) >> (n+1)) * invert(r, mask+1) & mask
        r += t << n
        n += shift
    return int(r)


def root_three(s, i):
    r = mpz(1)
    n = 1
    b = mpz(3)
    while n < i:
        shift = min(i-n, n)
        step = b if shift == n else mpz(3)**shift
        t = ((s - r*r)//b) * invert(2*r, step) % step
        r += t*b
        b *= step
        n += shift
    return int(r)


def residues(q, i, d, s, inv7):
    if q == 2:
        if s % 8 != 1 or s % 7 not in (1,2,4):
            return
        r = root_two(s, i)
        if r % 8 == 5:
            r = d-r
        a = {1: 0, 2: 1, 4: 2}[s % 7]
        if a % 2 != int(r % 8 == 3):
            a += 3
        r7 = pow(3, a, 7)
        yield r + ((r7-r)*inv7 % 7)*d
    else:
        if s % 3 != 1 or s % 7 != pow(4, ((s-1)//3) % 3, 7):
            return
        r7 = pow(2, ((s-1)//3) % 3, 7)
        r = root_three(s, i)
        for x in (r, d-r):
            yield x + ((r7-x)*inv7 % 7)*d


def representative(q, i, s, r):
    # 固定模 6 的指数后，逐次增加一个 q 进制位，使平方达到指定余差。
    p, d = 5-q, q**i
    a = next(n for n in range(6) if (p**n - r) % (7*q*q) == 0)
    step = 6
    top = mpz(d*d)
    now = mpz(p**(2*a))
    factor = mpz(p**(2*step))
    b = 4 if q == 2 else 2
    m = q**b
    for _ in range(b, 2*i):
        m *= q
        for digit in range(q):
            if (now-s) % m == 0:
                a += digit*step
                break
            now = now*factor % top
        else:
            raise ArithmeticError((q, i, s, "指数无法提升"))
        step *= q
        factor = pow(factor, q, top)
    if a < 4096:
        a += (4096-a+step-1)//step * step
    if (pow(p, a, 7*d)-r) % (7*d) or (pow(p, 2*a, 7*d*d)-s) % (7*d*d):
        raise ArithmeticError((q, i, s, "模幂不一致"))
    return a


def search(q):
    for i in count(1):
        d = q**i
        if d > 3**644:
            return
        cap = (d*d) >> 2027
        if cap == 0:
            continue
        inv7 = pow(d, -1, 7)
        for v in range(1, cap+1):
            for s in (v, -v):
                for r in residues(q, i, d, s, inv7):
                    if 2*r > 7*d:
                        r -= 7*d
                    if 256*abs(r) <= d < 512*abs(r):
                        a = representative(q, i, s, r)
                        yield q, i, s, r, a


def check_roots(q, i):
    # 直接枚举底数的完整周期，逐项核对小规模时所有可能的根。
    d = q**i
    m = 7*d*d
    inv7 = pow(d, -1, 7)
    by_power = set()
    z = 1
    while True:
        by_power.add((z*z % m, z % (7*d)))
        z = z * (5-q) % m
        if z == 1:
            break
    by_root = {(s, r) for s in range(m) for r in residues(q, i, d, s, inv7)}
    if by_root != by_power:
        raise ArithmeticError((q, i, by_root ^ by_power))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--exponents", action="store_true", help="输出每行的一个完整分子指数")
    args = parser.parse_args()
    check_roots(2, 5)
    check_roots(3, 3)
    rows = list(search(2)) + list(search(3))
    expected = [(2, 1020, 2361), (2, 1020, 3417), (3, 644, -8564),
                (3, 644, -13040), (3, 644, -17246)]
    if [row[:3] for row in rows] != expected:
        raise ArithmeticError("枚举清单有差异")
    print("分母  原数方向  平方余差分子  平方最后合格档位")
    for q, i, s, r, a in rows:
        k = (q**(2*i)//abs(s)).bit_length()-1
        print(f"{q}^{i}  {'偏大' if r > 0 else '偏小'}  {s}  {k}")
        if args.exponents:
            print(f"a = {a}")


if __name__ == "__main__":
    main()
