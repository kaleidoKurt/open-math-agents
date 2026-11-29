"""Check the residual width-four comparison by complete prime valuations."""
from collections import Counter
from fractions import Fraction
from cubic_density import log_upper
from cubic_sample import factorial_valuation, factors, passes


def analytic_bound():
    def tail(start):
        s = sum(Fraction(1,2**(j-1))*log_upper(j+1,j) for j in range(start,41))
        return s + Fraction(1,41*2**39)
    triple = 9*tail(6) + log_upper(6,5)/8 + log_upper(10,9)/4 + log_upper(2,1)/4
    assert 1-triple-tail(3) > Fraction(580578, 1000000)


def sample(start,stop):
    hist = [0,0,0]
    remaining = [0,0,0]
    for t in range(start,stop):
        m = 83+120*t
        n = (m**3-49*m)//120-2
        demand = Counter(p for i in range(1,4) for p in factors(n+i))
        if not passes(n,demand,2):
            continue
        q = n+4
        extra = Counter(factors(q))
        demand.update(extra)
        if not passes(n,{p:v for p,v in demand.items() if p <= m},2):
            continue
        large = {p:v for p,v in extra.items() if p > m}
        assert sum(large.values()) <= 2
        bad = 0
        for p,v in large.items():
            assert 2*q < p**3
            second = 2*(q % (p*p)) >= p*p
            supply = factorial_valuation(2*q,p)-2*factorial_valuation(q,p)
            assert supply == int(second)
            bad += v > supply
        assert (bad == 0) == passes(n,demand,2)
        hist[bad] += 1
        remaining[sum(large.values())] += 1
    return hist, remaining


if __name__ == "__main__":
    analytic_bound()
    for lo in (0,8192):
        print(lo,sample(lo,lo+8192),flush=True)
