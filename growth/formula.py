from growth.denominators import first_power, solve


def closed(k, l):
    # 两倍处和两倍加一处另用原文的直接公式。
    if min(k, l) < 1 or l in (2*k, 2*k+1):
        raise ValueError("请使用一般档位")
    p = 1 << k
    if l <= k-4:
        return p
    f = 1 << min(2*k, l)
    z = 1 << abs(2*k-l)
    lower = max(p, (7*f*z+z)//(1+z))
    return min((32 if k-l in (1, 3) else 16)*f, 3**first_power(3, lower))


def log_lower(p, q):
    if not q <= p <= 2*q:
        raise ValueError("需要 1 ≤ p/q ≤ 2")
    a, b = p-q, p+q
    w = (a << 700)//b
    numerator, denominator = a*a, b*b
    total = 0
    for j in range(240):
        total += w//(2*j+1)
        w = w*numerator//denominator
    return 2*total


LOG_TWO = log_lower(2, 1)


def fractional_bounds(m, p, q):
    # 只需和整数比较，可略去 log₂ 值中的整数部分。
    v = log_lower(p, q)
    left = m*v
    right = m*(v+2048)
    whole = left//(LOG_TWO+2048)
    return left-whole*(LOG_TWO+2048), right-whole*LOG_TWO


def check_logs():
    large = 272172537384851364719494866843189963698107005929007765530348149589117825493666931109656324
    small = 10781274
    for m, limit, scale, gap in ((large, 311, 10**88, 500), (small, 32, 10**7, 50)):
        left, right = fractional_bounds(m, 3, 2)
        near_zero = right*scale < LOG_TWO
        near_one = left*scale > (LOG_TWO+2048)*(scale-1) and right*scale < LOG_TWO*(scale+1)
        if not (near_zero or near_one):
            raise ArithmeticError(("log₂ 3", m))
        for d in range(limit+1):
            p, q = (7, 4) if d == 0 else (7 << d, (4 << d)+4)
            left, right = fractional_bounds(m, p, q)
            if left*gap <= LOG_TWO+2048 or right*gap >= LOG_TWO*(gap-1):
                raise ArithmeticError((m, d))
        print(f"整数 {m} 的 {limit+2} 条对数界成立。")


def check():
    check_logs()
    differences = []
    count = 0
    for k in range(1, 259):
        for l in range(max(1, k-3), 3*k-2):
            if l in (2*k, 2*k+1) or min(2*k, l) >= 256:
                continue
            q, i, _, _ = solve(k, l)
            d = closed(k, l)
            if d != q**i:
                differences.append((k, l, d, q**i))
            count += 1
    print(f"检查了 {count} 组有限区间内的目标。")
    if differences != [(2, 3, 81, 128), (3, 2, 27, 81)]:
        raise ArithmeticError(differences)
    print("例外（原数，平方，公式结果，实际结果）", differences)
    q, i, _, _ = solve(165, 493)
    if closed(165, 493) != 3**210 or (q, i) != (2, 334):
        raise ArithmeticError("第 493 档的反例不符")
    print("越过范围一档的反例成立。")


if __name__ == "__main__":
    check()
