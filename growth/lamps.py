from functools import reduce
from operator import xor

from check_ring import P, R, N, mask, rotate
from growth.powers import encode, decode


def recover(rows, readings):
    # 每行记录一条关于初始灯态的方程。最右边的额外一位存放观测值。
    pivots = {}
    for row, bit in zip(rows, readings, strict=True):
        v = row | (bit << P)
        while v & ((1 << P)-1):
            j = (v & -v).bit_length()-1
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    if len(pivots) != P:
        raise ArithmeticError("观测未能确定开局")
    board = 0
    for j in reversed(range(P)):
        v = pivots[j]
        bit = ((v >> P) + (v & board).bit_count()) % 2
        board |= bit << j
    return board


def main():
    cycle = (1, mask(R), mask(N))
    rows = [rotate(cycle[t % 3], t) for t in range(P)]
    board = mask(R)
    state = board
    readings = []
    for _ in range(P):
        readings.append(state & 1)
        # 直接按平方距离更新整座环城，再逆时针移动一格。
        state = reduce(xor, (rotate(state, -r-1) for r in R))
    a, i = encode([8 if bit else -8 for bit in readings])
    powers = decode(a, i, P)
    observed = [int(k > 0) for k in powers]
    if any(abs(k) != 8 for k in powers) or observed != readings or recover(rows, observed) != board:
        raise ArithmeticError("环灯还原错误")
    print(f"分母为 2^{i}，指数 a 的二进制长度为 {a.bit_length()} 位。")
    print(f"前 {P} 拍中有 {sum(observed)} 拍亮灯。全部符号、精度与 {P} 盏灯的开局一致。")


if __name__ == "__main__":
    main()
