from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from random import Random


def prime(n):
    if n < 2:
        return False
    return all(n % k for k in range(2, isqrt(n) + 1))


ds = (13969, 14401, 23041, -551, -479, -1559, -1991)
assert [q for q in range(2, isqrt(13969) + 1) if 13969 % q == 0] == [61]
assert prime(61) and prime(229) and prime(ds[1]) and prime(ds[2])
assert 19*29 == abs(ds[3]) and 11*181 == abs(ds[6])
assert all(prime(k) for k in (19,29,479,1559,11,181))


def phase(b, a, c0, c1, c3):
    q = a**3
    x = pow(b, -1, q)
    return (c0 * x + a*a*(c1*x + c3*pow(x, 3, q))) % q


rng = Random(727)
counts = {}
for d in ds:
    seen = set()
    checked = 0
    for attempt in range(15000):
        b = rng.randint(1, 45)
        a = isqrt(abs(d)*b*b) + rng.randint(-100, 100)
        if a <= 1 or gcd(a,b) != 1:
            continue
        n = a*a + d*b*b
        norm = a*a - d*b*b
        divisors = [k for k in (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 20, 28, 32, 36, 44, 52, 64, 100) if norm % k == 0]
        for mag in divisors:
            kappa = mag if norm > 0 else -mag
            p = norm // kappa
            if (a,b,kappa) in seen or p <= 3 or gcd(2*d*a*b*kappa,p) != 1 or not prime(p):
                continue
            seen.add((a,b,kappa))
            r = -n * pow(2*a*b,-1,p*p) % (p*p)
            assert (r*r-d) % (p*p) == 0
            for A,B in ((1,0),(-8*d,0),(-8*d,864),(-24*d,-1728),(-8*d,35424),(17,-11)):
                f = phase(b,a,-d*A*kappa**2,-2*B*d*kappa,A*kappa**2)
                w = d*(A+B*p)*n
                error = -F(w,a*b*p*p)+F(d*A*kappa**2,a**3*b)+F(B*d*kappa,a*b)
                lhs = F(2*d*(A+B*p)*r,p*p)
                assert (lhs - F(f,a**3) - error).denominator == 1, (d,a,b,kappa,p,A,B)
                checked += 1
        if len(seen) >= 250:
            break
    counts[d] = (len(seen),checked)

print('norm representatives and rational identities', counts)

shift_checks = 0
for ell, m, step in product((101, 103, 109), (4, 6, 9, 10, 15, 25), (1, 3, 7)):
    a = ell*m
    if gcd(a,step) != 1:
        continue
    hi = (1, 2, 5, 3, 4)
    s = [step*m*h for h in hi[:3]]+[step*ell*h for h in hi[3:]]
    offsets = [(sum(x for i,x in enumerate(s) if (mask >> i) & 1),(-1)**(5-mask.bit_count())) for mask in range(32)]
    coeffs = (-14401*17*16, 2*11*14401*4, 17*16)
    for b in range(1,400):
        if any(gcd(a, b+j) != 1 for j,_ in offsets):
            continue
        diff = sum(sign*phase(b+j,a,*coeffs) for j,sign in offsets)
        partial = 0
        for mask in range(8):
            j = sum(s[i] for i in range(3) if (mask >> i) & 1)
            partial += (-1)**(3-mask.bit_count())*2*pow(pow(b+j,-1,ell),3,ell)
        target = coeffs[0]*step*step*hi[3]*hi[4]*partial
        assert diff % (m**3) == 0
        assert (diff-ell*ell*target) % (ell**3) == 0
        shift_checks += 1
print('five-difference identities', shift_checks)
