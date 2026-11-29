"""Integer lower bound for the nearest-neighbor isolation density."""

from array import array
from fractions import Fraction


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def dickman_grid(mesh, scale):
    low = array("q", [scale]) * (mesh + 1)
    high = array("q", [scale]) * (mesh + 1)
    for i in range(mesh + 1, 4 * mesh + 1):
        low.append(max(0, low[-1] - ceil_div(high[i - 1 - mesh], i - 1)))
        high.append(high[-1] - low[i - mesh] // i)
    return low, high


def certify():
    mesh = 2**17
    scale = 2**52
    intervals = 256
    last_height = 23
    low, high = dickman_grid(mesh, scale)
    # 2 log(2) - 1, using the positive expansion of 2 atanh(1/3).
    log_factor = 4 * sum(Fraction(1, (2 * j + 1) * 3**(2 * j + 1))
                         for j in range(5)) - 1
    kept = low[-1] * log_factor.numerator // log_factor.denominator
    lost = 0
    for h in range(4, last_height + 1):
        denominator = intervals * h * (h + 1)
        for j in range(intervals):
            right = intervals * h + j + 1
            level = 4 * mesh * (denominator - right) // denominator
            lost += ceil_div(high[level], (intervals * h + j) * 2**(h - 1))
    first_tail = last_height + 1
    lost += ceil_div(scale, first_tail * 2**(first_tail - 2))
    proven = Fraction(kept - lost, scale)
    assert proven > Fraction(1, 3200)
    print("Certified lower bound", proven, "> 1/3200")


if __name__ == "__main__":
    certify()
