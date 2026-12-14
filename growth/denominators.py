import argparse
from heapq import merge
from math import isqrt

from growth.square import representative, residues


def first_power(p, lower):
    # 区间 [p^left,p^right] 内二分，比较全部使用整数。
    if p == 2:
        return (lower-1).bit_length()
    left, right = -1, lower.bit_length()
    while right-left > 1:
        mid = (right+left)//2
        if p**mid < lower:
            left = mid
        else:
            right = mid
    return right


def allowed_roots(q, d, k, l):
    # 针对给定分母，返回一个合格的原数余差和平方余差。
    step = (14 if q == 2 else 7)*d
    mod = 56 if q == 2 else 63
    residues = [pow(5-q, j, mod) for j in range(6)]
    low, high = (d >> (k+1))+1, d >> k
    lower, upper = ((d*d) >> (l+1))+1, (d*d) >> l
    limit = (high*high+upper)//step
    for m in range(-limit, limit+1):
        if m == 0:
            continue
        base = m*step
        for start, stop in ((lower, upper), (-upper, -lower)):
            bottom = max(low*low, base + start)
            top = min(high*high, base + stop)
            if bottom > top:
                continue
            left, right = isqrt(bottom-1)+1, isqrt(top)
            for sign in (1, -1):
                for t in residues:
                    u = left + (sign*t-left) % mod
                    if u <= right:
                        return sign*u, u*u-base
    return None


def prime_powers(q, lower, upper):
    i = first_power(q, lower)
    d = q**i
    while d <= upper:
        yield d, q, i
        d *= q
        i += 1


def small_square(q, i, d, k, l):
    # 平方远比原数精确时，逐个解 s 对应的平方同余更快。
    inv7 = pow(d, -1, 7)
    for v in range(((d*d) >> (l+1))+1, ((d*d) >> l)+1):
        for s in (v, -v):
            for r in residues(q, i, d, s, inv7):
                if 2*r > 7*d:
                    r -= 7*d
                if (abs(r) << k) <= d < (abs(r) << (k+1)):
                    return r, s
    return None


def candidates(k, l):
    f = 1 << min(2*k, l)
    z = 1 << abs(l-2*k)
    cutoff = 32*f if l <= 3*k else 1 << (l-k+6)
    floor = max(1 << k, isqrt((1 << l)-1)+1)
    seq = []
    for q, w in ((2, 14), (3, 7)):
        lower = max(floor, (w*f*z+z)//(z+1))
        seq.append(prime_powers(q, lower, cutoff))
    return merge(*seq)


def solve(k, l):
    if k < 1 or l < 1:
        raise ValueError("两个档位均须为正整数")
    p = 1 << k
    if l <= k-4:
        return 2, k, 1, 1-14*p*(1 << (k-l-4))
    if l == 2*k:
        return 2, k, 1, 1
    if l == 2*k+1:
        for d, _, i in prime_powers(3, isqrt(2*p*p)+1, 16*p-1):
            r = 1 << ((d//p).bit_length()-1)
            if 2*(r*p)**2 <= d*d:
                return 3, i, r, r*r
        return 2, k+4, 9, 81

    for d, q, i in candidates(k, l):
        step = (14 if q == 2 else 7)*d
        if l > 3*k and (d >> k)**2 > step*((d*d) >> l):
            pair = small_square(q, i, d, k, l)
        else:
            pair = allowed_roots(q, d, k, l)
        if pair is not None:
            return q, i, *pair
    raise ArithmeticError("没有命中已证明的分母上界")


def example(q, i, r, s):
    d = q**i
    if i < (3 if q == 2 else 2):
        a = 6*d*d
    else:
        a = representative(q, i, s, r)
        if a <= d.bit_length():
            a += 6*d*d
    if (pow(5-q, a, 7*d)-r) % (7*d) or (pow(5-q, 2*a, 7*d*d)-s) % (7*d*d):
        raise ArithmeticError("分子指数与目标余差不符")
    return a


def last(d, r):
    if not r:
        raise ArithmeticError("余差为零")
    return (d//abs(r)).bit_length()-1


def verify(k, l, q, i, r, s):
    d = q**i
    if last(d, r) != k or last(d*d, s) != l:
        raise ArithmeticError((k, l, r, s))
    if i < (3 if q == 2 else 2):
        if (r, s) != (1, 1):
            raise ArithmeticError("小分母的余差应为 1")
        return
    mod = 56 if q == 2 else 63
    if r % mod not in {pow(5-q, j, mod) for j in range(6)}:
        raise ArithmeticError("原数余差不符合乘法阶限制")
    if (r*r-s) % ((14 if q == 2 else 7)*d):
        raise ArithmeticError("平方同余条件不成立")


def brute(limit):
    # 逐一遍历分子在模 7D² 下的整个周期，不使用候选分母公式。
    best = {}
    for q in (2, 3):
        d = q
        while d <= limit:
            a, b = 7*d, 7*d*d
            z = 1
            while True:
                r = z % a
                if r < d or r > 6*d:
                    k = last(d, min(r, a-r))
                    s = z*z % b
                    l = last(d*d, min(s, b-s))
                    if 1 <= k <= 4 and 1 <= l <= 12:
                        best[k, l] = min(d, best.get((k, l), d))
                z = (5-q)*z % b
                if z == 1:
                    break
            d *= q
    return best


def check():
    limit = 4096
    best = brute(limit)
    small = 0
    for (k, l), d in sorted(best.items()):
        q, i, r, s = solve(k, l)
        if q**i != d:
            raise ArithmeticError((k, l, q**i, d))
        verify(k, l, q, i, r, s)
        example(q, i, r, s)
        small += 1
    if small != 48:
        raise ArithmeticError("小范围枚举不完整")
    print(f"完整周期与分母公式在 {small} 组目标上完全一致。")
    cases = 0
    for k in range(1, 101):
        for l in range(1, 3*k+1):
            if l > k-4 and l not in (2*k, 2*k+1) and len(list(candidates(k, l))) > 4:
                raise ArithmeticError("超出分母个数上界")
            verify(k, l, *solve(k, l))
            cases += 1
    print(f"另有 {cases} 组解通过余差与同余检查。")
    q, i, r, s = solve(8, 2027)
    if (q, i) != (3, 644) or s not in (-13040, -17246):
        raise ArithmeticError("第 2027 档结果不一致")
    verify(8, 2027, q, i, r, s)
    example(q, i, r, s)
    print("第 8 档与第 2027 档的最小分母和具体分子通过检查。")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("k", type=int, nargs="?", default=8, help="原数的最后合格档位")
    parser.add_argument("l", type=int, nargs="?", help="平方的最后合格档位")
    parser.add_argument("--check", action="store_true", help="完整枚举小范围，并核对前 100 档构造")
    parser.add_argument("--example", action="store_true", help="输出实际分子指数，采用十六进制")
    args = parser.parse_args()
    if args.check:
        check()
        return
    k = args.k
    if k < 1 or (args.l is not None and args.l < 1):
        parser.error("两个档位均须为正整数")
    targets = [args.l] if args.l is not None else range(max(k, 2*k-2), min(3*k, 2*k+3)+1)
    print("原数  平方  最小分母")
    for l in targets:
        q, i, r, s = solve(k, l)
        verify(k, l, q, i, r, s)
        print(f"{k}  {l}  {q}^{i}")
        if args.example:
            print(f"x = {5-q}^({example(q, i, r, s):#x}) / {q}^{i}")


if __name__ == "__main__":
    main()
