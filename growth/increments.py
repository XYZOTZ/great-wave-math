from argparse import ArgumentParser
from fractions import Fraction

from growth.constant import bounds
from growth.formula import LOG_TWO, log_lower


def intervals(a, b):
    # 每个坐标以 1/scale 为单位。最靠近 0 的部分按二倍缩放求出等比和。
    d = 2**a * 3**b
    n = d.bit_length()
    scale = (1 << n)*3**b
    bottom = scale//(2*d)
    cuts = {bottom, 2*bottom, scale}
    powers = [3**j for j in range(b+1)]
    for power in powers:
        x = 2*scale//power
        while x > bottom:
            if x < scale:
                cuts.add(x)
            x //= 2
    out = []
    previous = bottom
    for x in sorted(cuts)[1:]:
        # 低于 -1 的值在两档中都不能用，统一记作 -2。
        capacity = [(2*scale//(x*p)).bit_length()-2 for p in powers]
        out.append((x-previous, x <= 2*bottom, capacity))
        previous = x
    return scale, out


def summary(a, left, right):
    # 按第一个比值使用几个因子 3 分配。分别计算本档和放宽一档后的允许范围。
    first = loose_first = -1
    ma = mb = ab = la = lb = lab = -1
    for j, (x, y) in enumerate(zip(left, right, strict=True)):
        if x < -1:
            break
        if y < -1 or x+y < a-2:
            continue
        if loose_first < 0:
            loose_first, la = j, x+1
        lb, lab = y+1, max(lab, x+y+2)
        if x >= 0 and y >= 0 and x+y >= a:
            if first < 0:
                first, ma = j, x
            mb, ab = y, max(ab, x+y)
    if first < 0:
        return None
    return (max(0, a-mb)-max(0, a-lb), first-loose_first, ma-a, la-a, ab-a, lab-a)


def local(a, b, last):
    d = 2**a * 3**b
    scale, rows = intervals(a, b)
    columns = [(dy, sv, caps[::-1]) for dy, sv, caps in rows]
    n = 2*d.bit_length()+last+1
    unit = 9 << n
    # 四行依次是正的单个 2 指数、正的单个 3 指数、负的单个 2 指数、负的乘积 2 指数。
    counts = [[0]*(last+2) for _ in range(4)]
    total = 0
    for dx, su, left in rows:
        for dy, sv, right in columns:
            hit = summary(a, left, right)
            if hit is None:
                continue
            p2, p3, e0, e1, f0, f1 = hit
            area = (dx*dy) << (su+sv)
            total += area
            counts[0][min(last+1, p2)] += area*unit
            counts[1][min(last+1, p3)] += area*unit
            for row, low, high, shifts in ((counts[2], e0, e1, int(su)),
                                           (counts[3], f0, f1, su+sv)):
                if high <= low or (shifts and low < 0):
                    raise ArithmeticError((a, b, low, high, shifts))
                weight = (area*unit//3**shifts) << shifts
                tail = area*unit
                for j in range(2, last+2):
                    value = (weight >> max(0, low+j-1)) if high-low >= j else 0
                    row[j-1] += tail-value
                    tail = value
                    if not tail:
                        break
                row[last+1] += tail
    # 用除数给出的独立面积公式核对积分范围。
    previous = exact = 0
    for s in sorted(2**i * 3**j for i in range(a+1) for j in range(b+1)):
        exact += (s-previous)*(d//s)
        previous = s
    if total*d*d != exact*scale*scale or any(sum(row) != total*unit for row in counts):
        raise ArithmeticError((a, b, "面积不符"))
    phi = d
    if a:
        phi -= phi//2
    if b:
        phi -= phi//3
    normal = Fraction(phi, 9*d*scale*scale*unit)
    return total*unit*normal, [[c*normal for c in row] for row in counts]


def face_weights(t, restricted):
    if restricted:
        product = t*t/3
        negative = 1-t*t
        neg_product = (1-t)**2
        single_three = 2*t/3
    else:
        product = Fraction(1, 6)+t/3+t*t/18
        negative = (1-t)*(3-t)/6
        neg_product = (1-t)**2/6
        single_three = 4*t/9
    return [(1-product-negative)/2, single_three/2,
            (negative-neg_product)/2, neg_product/2, (product+1-single_three)/2]


def integrate(bits, last):
    total = Fraction()
    mass = [[Fraction()]*(last+2) for _ in range(4)]
    for a in range(bits+1):
        b = 0
        while 2**a*3**b <= 1 << bits:
            area, data = local(a, b, last)
            total += area
            for row, new in zip(mass, data, strict=True):
                for j, x in enumerate(new):
                    row[j] += x
            b += 1
    mass.append([total]+[Fraction()]*(last+1))
    return total, mass


def estimates(bits, last):
    total, mass = integrate(bits, last)
    low, high = bounds()
    log_three = LOG_TWO + log_lower(3, 2)
    t = Fraction(LOG_TWO, log_three + 4096)
    upper = Fraction(LOG_TWO + 2048, log_three)
    error = 10*(upper-t)
    for restricted in (False, True):
        weights = face_weights(t, restricted)
        for j in range(last+2):
            part = sum(row[j]*weight for row, weight in zip(mass, weights, strict=True))
            lower = max(Fraction(), part/high-error)/8
            ceiling = min(Fraction(1), (part+high-total)/low+error)/8
            yield restricted, j, lower, ceiling


def check():
    # u,v 逐个取 m/16，紧条件与松条件下都直接列出所有 I,J。
    smooth = [(2**i*3**j, i, j) for i in range(6) for j in range(4) if 2**i*3**j <= 32]
    total = 0
    for d, a, b in smooth:
        pairs = [(i, j, x, y, x+z) for i, x, y in smooth for j, z, _ in smooth if i*j % d == 0]
        for u in range(1, 17):
            left = [(32//(u*3**i)).bit_length()-2 for i in range(b+1)]
            for v in range(1, 17):
                right = [(32//(v*3**(b-i))).bit_length()-2 for i in range(b+1)]
                hit = summary(a, left, right)
                for w in (0, 1, 3):
                    costs = []
                    for scale in (1, 2):
                        allowed = [(x, y, -x, -s, s) for i, j, x, y, s in pairs
                                   if i*u <= 16*scale and j*v <= 16*scale and i*j <= (scale*d << w)]
                        if allowed:
                            costs.append([min(row) for row in zip(*allowed, strict=True)])
                        else:
                            break
                    if (hit is None) != (not costs):
                        raise ArithmeticError((d, u, v, w, "可行性不符"))
                    if hit is not None:
                        i, j, e0, e1, f0, f1 = hit
                        pred = [i, j, min(e1, w+1)-min(e0, w), min(f1, w+1)-min(f0, w), 0]
                        tight, loose = costs
                        if [x-y for x, y in zip(tight, loose, strict=True)] != pred:
                            raise ArithmeticError((d, u, v, w, "最小值不符"))
                    total += 1
    print(f"直接枚举与因子分配公式在 {total} 组参数上完全一致。")


def main():
    parser = ArgumentParser()
    parser.add_argument("--bits", type=int, default=24, help="计入不超过 2 的这个次幂的因子")
    parser.add_argument("--last", type=int, default=5, help="分别列出从零到这个数的增量")
    parser.add_argument("--check", action="store_true", help="与小范围整数穷举比较")
    args = parser.parse_args()
    if args.check:
        check()
        return
    if args.bits < 0 or args.last < 1:
        parser.error("需要非负的计算范围和正的最大增量")
    scale = 10**10
    for restricted, j, lower, upper in estimates(args.bits, args.last):
        if j == 0:
            print("限制分母" if restricted else "普通预算")
        label = str(j) if j <= args.last else "所有更大固定增量的比例之和"
        print(f"{label}  {int(lower*scale)} / {scale}  到  {int(upper*scale)+1} / {scale}")


if __name__ == "__main__":
    main()
