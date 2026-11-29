"""Certify each even phase by full integer monic division and reciprocal division."""
from math import comb, gcd
from pathlib import Path
from fractions import Fraction
import runpy

from quotients import quotient_table, divisors, phi

other = Path(__file__).resolve().with_name("signs.py")
lib = runpy.run_path(str(other))
families = {
    165: [12, 38, 12, 4, 4, 4, 2],
    195: [36, 22, 14, 4, 4, 4, 2],
    1155: [70, 24, 22, 36, 4, 4, 34, 34, 6, 6, 4, 6, 4, 4, 2],
}


def polynomial_power(p, k):
    out = [1]
    while k:
        if k % 2:
            out = lib["multiply"](out, p)
        k //= 2
        if k:
            p = lib["multiply"](p, p)
    return out


for g, levels in families.items():
    rows = list(zip(divisors(g)[1:], levels, strict=True))
    for h,k in rows:
        H = lib["cyclo"](2*h)
        assert k % 2 == 0 and k*phi(h) <= g
        Q,R = lib["divide"]([1]+[0]*(g-1)+[1], polynomial_power(H,k))
        q = sum((-1)**j * v for j,v in enumerate(Q))
        rem = sum((-1)**j * v for j,v in enumerate(R))
        val = sum((-1)**j * v for j,v in enumerate(H))
        assert val % 2 == 1 and q * val**k + rem == 0
        r = q % 8
        assert quotient_table(g,h,8,-1,limit=k)[k] == r
        assert all(2*(q * u**k % 8)>8 for u in [1,3,5,7])
        assert 1 <= len(R)-1 < k*phi(h)
        print(g, h, k, r, k*phi(h)-(len(R)-1), R[-1])
        if g == h == 1155:
            assert len(H)-1 == 480 and len(Q)-1 == 195 and len(R)-1 == 959
            assert q == 47 and R[-1] == 263
            def tail(f):
                return Fraction(sum(abs(a)*8**j for j,a in enumerate(f[:-1])),
                                8**(len(f)-1))
            eh, er = tail(H), tail(R)
            assert eh < Fraction(1, 7)
            assert (263-er)/(1+eh)**2 > 178
            assert (263+er)/(1-eh)**2 < 394
    # The one even row has raw cofactor divisible by 8. Its cubic remainder
    # is g(X+1)-binom(g,2)(X+1)^2, whose leading coefficient is negative.
    _, rem = lib["divide"]([1]+[0]*(g-1)+[1], [1,3,3,1])
    assert rem == [g-comb(g,2),g-2*comb(g,2),-comb(g,2)]

for q in [3,5,7,11,13]:
    for g in families:
        if g % q:
            continue
        table = quotient_table(g,q,8,-1)
        assert all(Q == 0 for k,Q in table.items() if k<q)
        if q in table:
            assert table[q] == -comb(g//q,q-1) % 8
        if q+1 in table:
            assert table[q+1] == q*comb(g//q,q) % 8

for M in [2,4,8,16,32,64,3,9,27,81,5,25,7,49,11,121]:
    for c in range(M):
        actual = all(2*(c*u*u % M)>M for u in range(1,M) if gcd(u,M)==1)
        common = gcd(c,M)
        m = M//common
        assert actual == (m in [3,4,8] and 2*(c//common % m)>m)
