import argparse
import csv
from collections import defaultdict
from pathlib import Path

from gmpy2 import bit_scan1, gcd, mpq, mpz, remove

from verify import FIELDS, fraction, nearest, require


def strip(n):
    two = bit_scan1(n)
    rest, three = remove(n >> two, 3)
    return n // rest, two, three


def point(i, j):
    a, b, p = fraction(i, j)
    n, rem = nearest(a, b)
    require(n > 0 and rem != 0, (i, j))
    sign = 1 if p == 2 else -1
    return (sign*i, -sign*j), a, b, n, abs(rem)


def base(entry):
    (i, j), a, b, n, rem = entry
    scale, two, three = strip(n)
    key = (i-two, j-three, n//scale)
    return key, scale, mpq(a, b*scale), mpq(b*scale, rem)


def normalize(row):
    i, j, s, t = row[6:]
    u, v, w = point(i, j), point(s, t), point(i+s, j+t)
    # 三个较大的比值中，最大的是另外两个的乘积。
    if (u[0][0] > 0) != (v[0][0] > 0):
        if (u[0][0] > 0) == (w[0][0] > 0):
            u, w = w, u
        else:
            v, w = w, v
    require(tuple(a+b for a, b in zip(u[0], v[0])) == w[0], row)
    (ku, f, x, a), (kv, g, y, b) = sorted((base(u), base(v)), key=lambda z: z[0])
    _, _, zden, label, rem = w
    common = gcd(f*g, label)
    d = f*g // common
    key = ku, kv, label//common, d
    return key, (x, y, a, b, mpq(zden*f*g, rem), d)


def least_smooth(target):
    # 对每个 3 的幂，仅使用满足下限所需的最小的 2 的幂。
    n = -((-target.numerator) // target.denominator)
    best = mpz(1) << (n-1).bit_length()
    t = mpz(1)
    while t < best:
        best = min(best, t << ((n-1)//t).bit_length())
        t *= 3
    return best


def divisors(d):
    scale, two, three = strip(d)
    require(scale == d, d)
    for i in range(two+1):
        for j in range(three+1):
            yield (mpz(3)**j) << i


def fits(data, k, exact):
    x, y, a, b, c, d = data
    q = mpz(1) << k
    lower_x = max(mpq(1), q/x)
    lower_y = max(mpq(1), q/y)
    if not exact:
        return (q*lower_x <= a and q*lower_y <= b
                and q*max(lower_x*lower_y, d) <= c and q*q*d <= a*b)
    # 若 d 整除两个乘数的乘积，则总能把 d 的素因子分给这两个乘数。
    for u in divisors(d):
        v = d//u
        i = u*least_smooth(lower_x/u)
        j = v*least_smooth(lower_y/v)
        if q*i <= a and q*j <= b and q*i*j <= c:
            return True
    return False


def last(data, k, exact):
    require(fits(data, k, exact), k)
    while fits(data, k+1, exact):
        k += 1
    return k


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path, nargs="?", default=Path(__file__).with_name("witnesses.csv"))
    args = parser.parse_args()
    groups = defaultdict(list)
    profiles = {}
    with args.source.open(encoding="utf-8") as stream:
        reader = csv.reader(stream)
        require(next(reader) == FIELDS, "列名不同")
        for line in reader:
            row = tuple(map(int, line))
            key, values = normalize(row)
            groups[key].append(row[0])
            profiles.setdefault(key, values)
    print("最优档位  最优解数  D  放宽后的最高档  实际最高档")
    for key, levels in groups.items():
        data = profiles[key]
        d = data[-1]
        k = max(levels)
        top = last(data, k, False)
        end = last(data, k, True)
        require(end <= top <= end+1, k)
        print(",".join(map(str, sorted(set(levels)))), len(levels), d, top, end)
    print(f"{sum(map(len, groups.values()))} 组最优解，共 {len(groups)} 个解族。")


if __name__ == "__main__":
    main()
