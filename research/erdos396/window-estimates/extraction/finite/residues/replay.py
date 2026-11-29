"""Cross-check all small actual bad sites and reported width-19 positive classes."""
from pathlib import Path
from runpy import run_path

local = run_path(str(Path(__file__).with_name("local.py")))


def carries(x, p):
    count = incoming = 0
    while x:
        x, digit = divmod(x,p)
        incoming = int(2*digit+incoming >= p)
        count += incoming
    return count


def valuations(limit,p):
    values = [0]*(limit+1)
    for j in range(p,limit+1,p):
        values[j] = 1+values[j//p]
    return values


allowed = {
    3: (27,[(4,13)]),
    5: (25,[(4,12)]),
    7: (49,[(0,24),(40,48)]),
    11: (121,[(0,7),(11,18),(22,29),(33,40),(44,51),(55,60),(74,120)]),
    13: (13,[(6,6)]),
    17: (17,[(2,8)]),
    19: (19,[(0,9)]),
    23: (23,[(0,11),(19,22)]),
    29: (29,[(0,14),(19,28)]),
    31: (31,[(0,15),(19,30)]),
}
limit = 25000
for L in (7,18,19):
    total = 0
    for p in local["primes"](2*L-3):
        K,bad = local["prime_census"](L,p)
        q = p**K
        v = valuations(limit,p)
        k = [carries(n,p) for n in range(limit+1)]
        assert all(local["kappa"](n,p)==k[n] for n in range(limit+1))
        demand = sum(v[:L])
        for n in range(L,limit+1):
            demand += v[n]-v[n-L]
            if k[n] >= demand and any(k[j]<v[j] for j in range(n-L+1,n+1)):
                total += 1
                assert n%q in bad
        if L == 19 and p != 2:
            h, spans = allowed[p]
            expected = {x for a,b in spans for x in range(a,b+1)}
            assert set(range(h))-{r%h for r in bad} == expected
    print("L",L,"through",limit,"actual prime-local counterexamples audited",total)
