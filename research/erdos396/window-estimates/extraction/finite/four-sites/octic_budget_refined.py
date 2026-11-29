"""Rational certificate for the three restored carry levels on the octic family."""

from fractions import Fraction as F
from math import comb, gcd, isqrt


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def log_bounds(ratio):
    z = (ratio - 1) / (ratio + 1)
    assert 0 <= z <= F(1, 17)
    partial = 2 * sum(z**j / j for j in range(1, 14, 2))
    return partial, partial + 2 * z**15 / (15 * (1 - z*z))


# V(T) = ((73T² - 7093)² - 109*180²)².
A = [-7093, 0, 73]
base = multiply(A, A)
base[0] -= 109 * 180**2
V = multiply(base, base)
assert len(V) == 9 and all(V[j] == 0 for j in (1, 3, 5, 7))

for r in (-13, -11, -7, -5, 5, 7, 11, 13):
    root_square = F(7093 + 180*r, 73)
    for d in (2, 4, 6):
        # The coefficient of h^d in V(T+h), reduced using T^2=root_square.
        constant = sum(
            F(comb(i, d) * V[i]) * root_square**((i - d)//2)
            for i in range(d, 9, 2)
        )
        assert constant != 0

# Each mid-point lies off all transition values, so the cell weights are exact.
thresholds = (F(2, 3), F(4, 5), F(6, 7))
lower_loss, upper_loss = F(), F()
for h in range(8, 61):
    left, right = F(8, h + 1), F(8, h)
    cuts = sorted({left, right, *(d for d in thresholds if left < d < right)})
    for low, high in zip(cuts, cuts[1:]):
        midpoint = (low + high) / 2
        extra = sum(midpoint < threshold for threshold in thresholds)
        mass = (F(8, 16 * 2**extra) + F(6, 128)) / 2**(h - 8)
        ln_low, ln_high = log_bounds(high / low)
        lower_loss += mass * ln_low
        upper_loss += mass * ln_high

# The unscaled weight 8/16+6/128 is below one. Bound the geometric tail.
upper_loss += F(1, 61 * 2**52)
assert 1 - upper_loss > F(90841460950, 10**11)
assert 1 - lower_loss < F(90841460952, 10**11)
_, upper_harmonic_loss = log_bounds(F(100, 97))
assert 1 - upper_loss - 24 * upper_harmonic_loss > F(17739, 100000)
print("All 24 even derivative residues are nonzero.")
print("The refined lower-bound expression lies in (0.90841460950, 0.90841460952).")
print("The upper-cutoff corollary exceeds 0.17739.")


def a_of(t):
    a, remainder = divmod(73*t*t - 7093, 180)
    assert remainder == 0
    return a


base_t, step = 1309211, 3991680
assert (base_t % 51840, base_t % 7, base_t % 11) == (13211, 1, 2)
assert step == 51840 * 7 * 11
offsets = (-13, -11, -7, -5, 5, 7, 11, 13)
contents = [
    gcd(*(a_of(13211 + 51840*k) - r for k in range(3))) for r in offsets
]
assert contents == [36, 2, 6, 4, 18, 16, 12, 2]
assert (a_of(base_t) + 11) % 14 == (a_of(base_t) - 13) % 22 == 0
print("The fixed divisors on the CRT refinement give the sharper deterministic cutoff.")

# Two independent checks that even a simple prime on either quartic can fail.
for t, p, i in ((142309, 157976209, 1), (1283291, 10232255191, 3)):
    a = a_of(t)
    m = (a*a - 109) // 12
    n = (m*m - 73) // 24 + i
    quartic_value = m - 7 if i == 1 else m + 1
    assert t % 51840 in (12709, 13211, 38629, 39131)
    assert t < p < (a + 13) // 2 and quartic_value % p == 0
    assert quartic_value % (p*p) != 0
    assert p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))
    while n:
        n, digit = divmod(n, p)
        assert 2 * digit < p
print("Both stated quartic prime defects have valuation one and zero carries.")
