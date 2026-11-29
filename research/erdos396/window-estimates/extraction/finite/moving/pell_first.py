"""Verify the obstruction at the first endpoint in minho1511's board note 347178."""
from math import gcd, isqrt, prod


lucas = {
    14158277405161461907: (2, {2: 1, 3: 1, 2359712900860243651: 1}),
    2359712900860243651: (2, {2: 1, 3: 4, 5: 2, 582645160706233: 1}),
    582645160706233: (15, {2: 3, 3: 1, 13: 1, 31: 1, 60240401231: 1}),
    60240401231: (17, {2: 1, 5: 1, 49639: 1, 121357: 1}),
    49639: (3, {2: 1, 3: 1, 8273: 1}),
    8273: (3, {2: 4, 11: 1, 47: 1}),
    121357: (5, {2: 2, 3: 2, 3371: 1}),
    3371: (2, {2: 1, 5: 1, 337: 1}),
}


def verify_prime(q):
    if q <= 337:
        assert q >= 2 and all(q % k for k in range(2, isqrt(q) + 1))
        return
    base, factors = lucas[q]
    assert prod(r**e for r, e in factors.items()) == q-1
    assert pow(base, q-1, q) == 1
    for r in factors:
        verify_prime(r)
        assert gcd(pow(base, (q-1)//r, q)-1, q) == 1


if __name__ == '__main__':
    y, z = 21, 13
    for _ in range(2):
        y, z = 577*y+816*z, 408*y+577*z
    assert y*y-2*z*z == 103 and (z*z-77) % 4 == 0
    x = (z*z-77)//4
    assert (x*x+23) % 24 == 0
    n = (x*x+23)//24
    p = 14158277405161461907
    verify_prime(p)
    assert n == 307925883428033326598047373
    assert n-5 == p*21748824 and p > 21748824 and p > 19
    assert n % p == 5 and p > 10 and p*p > 2*n
    assert (2*n)//p-2*(n//p) == 0
    print('iteration 2, offset 5, certified prime', p, 'demand 1, supply 0')
