from fractions import Fraction


def tail(p, limit):
    # 两个独立编号里 p 的指数之和大于 limit 的概率。
    return Fraction(p + (limit+1)*(p-1), p**(limit+2))


def bounds(a_max=65, b_max=43):
    # 只用整数累加。所有项的分母都整除 9·(2^a_max·3^b_max)^3。
    cap = 2**a_max * 3**b_max
    total = 0
    for a in range(a_max+1):
        for b in range(b_max+1):
            d = 2**a * 3**b
            phi = d
            if a:
                phi -= phi//2
            if b:
                phi -= phi//3
            previous = 0
            gap = 0
            for s in sorted(2**i * 3**j for i in range(a+1) for j in range(b+1)):
                gap += (s-previous) * (d//s)
                previous = s
            total += phi * gap * (cap//d)**3
    lower = Fraction(total, 9*cap**3)
    return lower, lower + tail(2,a_max) + tail(3,b_max)


if __name__ == "__main__":
    low, high = bounds()
    places = 16
    unit = 10**places
    print(f"严格下界为 {int(low*unit)} / {unit}")
    print(f"严格上界为 {int(high*unit)+1} / {unit}")
