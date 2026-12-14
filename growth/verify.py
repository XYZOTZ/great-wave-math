import argparse
import csv
from collections import defaultdict
from itertools import groupby
from pathlib import Path

from gmpy2 import mpz


FIELDS = "k b2 i j b3 classes i1 j1 i2 j2".split()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def collect(files):
    # 各次穷举的范围可以重叠。同一精度一旦有解，最小值和全部并列解都应该一致。
    found = {}
    empty = defaultdict(int)
    for file in files:
        with file.open(encoding="utf-8") as stream:
            groups = groupby(csv.DictReader(stream, delimiter=" "), key=lambda r: int(r["k"]))
            for k, group in groups:
                rows = list(group)
                cap = int(rows[0]["cap"])
                if int(rows[0]["b3"]) == 0:
                    empty[k] = max(empty[k], cap)
                    continue
                values = sorted(tuple(int(row[key]) for key in FIELDS) for row in rows)
                require(values[0][4] <= cap, (file, k, cap))
                require(k not in found or found[k] == values, (file, k, "两次结果不同"))
                found[k] = values
    for k, rows in found.items():
        require(empty[k] < rows[0][4], (k, "无解范围与结果矛盾"))
    return [row for k in sorted(found) for row in found[k]]


def fraction(i, j):
    a, b = mpz(1) << i, mpz(3) ** j
    return (a, b, 2) if a > b else (b, a, 3)


def nearest(a, b):
    n, r = divmod(a, 7*b)
    if 2*r > 7*b:
        return n+1, r-7*b
    return n, r


def precision(i, j):
    a, b, _ = fraction(i, j)
    _, r = nearest(a, b)
    return min(a//b, b//abs(r)).bit_length()-1


def check_rows(rows):
    by_k = {k: list(group) for k, group in groupby(rows, key=lambda row: row[0])}
    require(rows and rows == sorted(set(rows)), "记录须有序且不能重复")
    require(list(by_k) == list(range(1, max(by_k)+1)), "精度不连续")
    prev2, prev3 = 0, 0
    for k, group in by_k.items():
        _, b2, i, j, b3, count = group[0][:6]
        require(min(i, j) > 0 and max(i, j) == b2 and precision(i, j) >= k, (k, i, j))
        require(prev2 <= b2 <= b3 and prev3 <= b3 and len(group) == count, (k, b2, b3, count))
        prev2, prev3 = b2, b3
        for row in group:
            u, v = row[6:8], row[8:]
            w = (u[0]+v[0], u[1]+v[1])
            require(row[:6] == group[0][:6] and u <= v and min(*u, *v) > 0, row)
            require(max(w) == b3 and all(precision(*p) >= k for p in (u, v, w)), row)
    return by_k


def check_moves(data):
    for k in (17, 20):
        if k+1 not in data:
            continue
        row = data[k][0]
        i, j, s, t = row[6:]
        for point in ((i, j), (i+s, j+t)):
            a, b, p = fraction(*point)
            n, _ = nearest(a, b)
            require(p == 3 and n % 2 == 0 and a >= b << (k+2), point)
        require(precision(s, t) >= k+1 and i+s >= j+t, row)
        require(all(min(precision(u, v), precision(w, z), precision(u+w, v+z)) == k
                    for *_, u, v, w, z in data[k]), k)
        require(any(r[6:] == (i+1, j, s, t) and r[4] == row[4]+1 for r in data[k+1]), k)
    if 26 not in data:
        return
    i, j, s, t = 1702945, 1933699, 3630297, 2128493
    a, b, p = fraction(i, j)
    c, d, q = fraction(s, t)
    n, r = nearest(a, b)
    m, z = nearest(c, d)
    require((p, q) == (3, 2) and n % 2 != 0 and m % 3 != 0, "第 26 档的倍数")
    require(b//(abs(r) << 26) == d//(abs(z) << 26) == 9, "第 26 档的放大倍数")
    family = {(i-u, j+v, s+u, t-v) for u in range(4) for v in range(3) if 2**u * 3**v <= 9}
    require(family == {r[6:] for r in data[26]}, "第 26 档的七种最优解")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("summaries", nargs="*", type=Path, help="可选的 triples 输出文件")
    parser.add_argument("--write", type=Path, help="把合并的计算结果写入新的 CSV 文件")
    parser.add_argument("--through", type=int, help="只比较从第 1 档到指定档位的结果")
    args = parser.parse_args()
    if args.through is not None:
        require(args.through > 0 and not args.write, "指定最高档位仅用于核对公开记录")
    source = Path(__file__).with_name("witnesses.csv")
    if args.write:
        require(args.summaries, "写入新结果需要 triples 输出文件")
        rows = collect(args.summaries)
    else:
        with source.open(encoding="utf-8") as stream:
            reader = csv.reader(stream)
            require(next(reader) == FIELDS, "列名不同")
            rows = [tuple(map(int, row)) for row in reader]
        if args.through is not None:
            rows = [row for row in rows if row[0] <= args.through]
            require(rows and rows[-1][0] == args.through, "超出了公开记录的范围")
        if args.summaries:
            require(rows == collect(args.summaries), "穷举结果与公开记录不同")
    data = check_rows(rows)
    check_moves(data)
    if args.write:
        with args.write.open("x", newline="", encoding="utf-8") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(rows)
    print(f"第 1 至 {max(data)} 档的两人解与 {len(rows)} 组三人解均通过整数复核。")


if __name__ == "__main__":
    main()
