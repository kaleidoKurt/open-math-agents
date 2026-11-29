"""Certify the two-tag adjacent divisibility bound using exact rationals."""

from fractions import Fraction as Q


def log_bounds(x):
    """Enclose log(x) on [1,2] using the positive atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lower = 2 * sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(8))
    remainder = 2 * z**17 / (17 * (1 - z*z))
    return lower, lower + remainder


def dickman_lower(x):
    """Use rho(x) = 1-log(x) + integral_2^x log(t-1)/t dt."""
    assert 2 <= x <= 3
    lower = 1 - log_bounds(Q(2))[1] - log_bounds(x / 2)[1]
    step = (x - 2) / 100
    for k in range(100):
        left = 2 + k * step
        lower += step * log_bounds(left - 1)[0] / (left + step)
    return lower


def tail_upper(first_band):
    upper = sum(
        log_bounds(Q(j + 1, j))[1] / 2 ** (j - 1)
        for j in range(first_band, 40)
    )
    return upper + Q(1, 40 * 2**38)


def verify():
    left, right = (Q(".075"), Q(".079")), (Q(".083"), Q(".087"))
    assert left[0] < left[1] < right[0] < right[1]
    assert left[1] + right[1] + Q(1, 3) < Q(1, 2)
    assert (1 / left[1]) // 1 == 12 and (1 / right[1]) // 1 == 11
    assert (Q("1.001") / 2)**2 / (left[0] * right[0]) < 41

    tag_mass = log_bounds(left[1] / left[0])[0] * log_bounds(right[1] / right[0])[0]
    residual = 3 * (1 - left[0] - right[0])
    assert residual == Q("2.526")
    smooth = dickman_lower(residual)
    failure = tail_upper(3) + Q(1, 2**11) + Q(1, 2**10)
    neighbor_gain = tag_mass * (smooth - failure) / 41
    coefficient = neighbor_gain - Q(30, 2**28)
    assert coefficient > Q("0.000000034")
    print("Lower bound for rho(2.526):", float(smooth))
    print("Upper bound for failures including the two tags:", float(failure))
    print("Lower bound for the coefficient of rho(29):", float(coefficient))


if __name__ == "__main__":
    verify()
