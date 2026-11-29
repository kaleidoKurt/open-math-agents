"""Integer checks for two four-site quartic pullbacks of Land's family."""

from collections import Counter
from math import gcd, isqrt, prod


MOD = 840
UNITS = [p for p in range(MOD) if gcd(p, MOD) == 1]
ROOTS = (1, -1, 29, -29, 41, -41)


def residues(factor):
    return Counter((factor*pow(p, -1, MOD))**2 % MOD for p in UNITS)


def bad(factor, negative, primes=UNITS):
    # negative means that the complementary quadratic is smaller.
    def adverse(z):
        return (0 < 2*z < MOD or (z == 0 and not negative)
                or (2*z == MOD and negative))

    return sum(adverse((factor*pow(p, -1, MOD))**2 % MOD) for p in primes)


def pencil(d, ell, a0):
    den = 4*ell**2
    a_period = den*MOD
    for a in (a0, a0+a_period, a0+11*a_period):
        m, rem = divmod(a*a-4*ell**4-d, den)
        assert rem == 0 and m%MOD == 391
        n, rem = divmod(m*m-2521, MOD)
        assert rem == 0
        for i,r in [(1,41),(2,29),(3,1)]:
            assert MOD*(n+i) == (m-r)*(m+r)
        f_plus, f_minus = m+2*ell**2+a, m+2*ell**2-a
        assert MOD*(n+(2521-d)//MOD) == f_plus*f_minus
    return m, f_plus, f_minus


def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))


def carries(n,p):
    value = 0
    q = p
    while q <= 2*n:
        value += 2*(n%q) >= q
        q *= p
    return value


def examples():
    n = 19595744230267607
    facts = [
        [2,2,2,3,13,229,307,19469,45887],
        [89,163,59263,22792949],
        [2,5,29,101,717317,932677],
        [3,3,7,19,59,179,631,1063,2311],
    ]
    exponents = Counter()
    for i,row in enumerate(facts,1):
        assert prod(row) == n+i and all(prime(p) for p in row)
        exponents.update(row)
    assert all(2*v<=carries(n,p) for p,v in exponents.items())
    for t,expected in [(2,1491427997473263),(4,n),(312,591194013595749500225383)]:
        a=57883+272160*t
        m=(a*a-4*9**4+839)//324
        assert (m*m-2521)//840 == expected
    a,p,n=602203,559642621,1491427997473263
    assert prime(p) and p*p>a**3 and n+2 == 2664965*p and 2*(n+2)<p*p
    assert carries(n+2,p)==0
    a,p,n=84971803,795881264987,591194013595749500225383
    assert prime(p) and p*p>a**3 and (n+4)%p==0 and carries(n+4,p)>0


if __name__ == '__main__':
    for d,a in [(-839,57883),(2521,19243)]:
        m,f,g = pencil(d,9,a)
        assert bad(f,True) == bad(g,False) == 0
        print(f'D={d}: new residues {f%MOD}, {g%MOD}; '
              f'cofactor squares {dict(residues(f))}, {dict(residues(g))}')
    costs = [bad(391+c, c>0) for c in ROOTS]
    assert costs == [0,64,0,64,32,0]
    possible = [m for m in range(MOD) if m*m % MOD == 1]
    assert len(possible) == 32
    assert min(sum(bad(m+c,c>0,[1]) for c in ROOTS) for m in possible) == 2
    for c in (-1,-29,41):
        delta = 4*9**4 - 839 - 4*9**2*c
        assert delta % MOD and isqrt(delta)**2 != delta
    m,f,g = pencil(-839,3,4981)
    assert (bad(f,True),bad(g,False)) == (0,32)
    old_high = {
        1: {616:96,784:96},
        -1: {60:64,540:64,660:64},
        29: {0:192},
        41: {144:32,456:32,576:32,624:32,744:32,816:32},
    }
    assert all(residues(m+c) == row for c,row in old_high.items())
    assert residues(f) == {700:192} and residues(g) == old_high[41]
    assert (f%MOD,g%MOD) == (350,468)
    print('Verified every old and new signed top residue for the ell=3 family.')
    assert (4*3**4-839+4*3**2*29, 4*3**4-839+4*3**2*41) == (23**2,31**2)
    print('Each possible old residue has at least two adverse signs at prime class 1.')
    print('The second pencil splits m-29 and m-41 into linear products.')
    examples()
    print('Verified the full four-square endpoint and two opposite large-prime examples.')
