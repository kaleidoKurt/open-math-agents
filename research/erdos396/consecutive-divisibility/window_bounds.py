"""Rational checks for the three-site and eighteen-site cutoff bounds."""

from fractions import Fraction as F
from math import ceil, prod


def dickman_lower(argument, mesh=10000, scale=10**15):
    index = ceil(argument * mesh)
    values = [scale] * (mesh + 1)
    window = (mesh - 1) * scale
    for j in range(mesh + 1, index + 1):
        value = window // (j - 1)
        values.append(value)
        window += value - values[j - mesh + 1]
    return F(values[index], scale)


def failure_upper(cutoff):
    band = 1 // cutoff
    total = F(1, 24 * 2**22)
    for h in range(band + 1, 24):
        log_upper = sum(F((-1)**(k + 1), k * h**k) for k in range(1, 8))
        total += log_upper / 2**(h - 1)
    # The partially included band contributes log((band + 1) * cutoff).
    excess = (band + 1) * cutoff - 1
    log_upper = sum((-1)**(k + 1) * excess**k / k for k in range(1, 8))
    return total + log_upper / 2**(band - 1)


def check():
    bins = [(F(5499, 100000), F(5500, 100000)),
            (F(5549, 100000), F(5550, 100000)),
            (F(5614, 100000), F(5615, 100000))]
    lo = sum(left for left, _ in bins)
    hi = sum(right for _, right in bins)
    heights = [1 // left for left, _ in bins]
    assert heights == [18, 18, 17] == [1 // right for _, right in bins]
    assert lo == F('.16662') and hi == F('.16665') < F(1, 6)
    assert 19 * bins[0][0] > 1
    mass = prod((right-left)/right for left, right in bins)
    own_tags = sum(F(1, 2**(h-1)) for h in heights)
    assert own_tags == F(1, 32768)
    smooth = dickman_lower(3*(1-lo))
    budget = smooth - failure_upper(F(1, 3)) - own_tags
    assert budget > F('.0104')
    center_error = F(81, 2**79)
    for count, exponent, certified in [(1, F('.171'), F('6.69e-18')),
                                        (16, F('.1075'), F('1.09e-17'))]:
        loss = count * failure_upper(exponent)
        gap = budget - loss
        lower = mass * gap / 216 - center_error
        assert gap > F(1, 10000)
        assert lower > certified > F(1, 10**18)
        print(f'{count} extra site(s), cutoff {float(exponent):.4f}: '
              f'gap > {float(gap):.9f}, density / rho(80) > {float(lower):.6g}')
    print(f'Dickman lower {float(smooth):.9f}, budget lower {float(budget):.9f}')


if __name__ == '__main__':
    check()
