"""Exact periodic obstruction for the width-19 factorial square in the eleven-row Pell family."""
from collections import Counter
from itertools import combinations, count
from math import factorial, gcd, isqrt, lcm, prod
from fractions import Fraction


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def local_obstructions(d):
    extra = factorial(2 * d) // factorial(d - 1)
    rows = []
    for p in range(3, 2 * d, 2):
        if not prime(p):
            continue
        e = 1 + next(t for t in count() if extra % p ** (t + 1))
        q = p**e
        possible = {((2*j+1) * pow(2, -1, q)) % q for j in range(d)}
        possible = {a for a in possible if a % p < d}
        u, v = 1, 0
        bad = []
        for t in count():
            if (2 + 49*v*v) % q in possible:
                bad.append(t)
            # Multiply by (5 + sqrt(24))^2 in (Z/q)[sqrt(24)].
            u, v = (49*u + 240*v) % q, (10*u + 49*v) % q
            if (u, v) == (1, 0):
                break
        rows.append((p, e, t+1, bad))
    return rows


def first_protective_class(rows):
    forbidden = {}
    for m in count(1):
        candidates = set(range(m))
        for p, _, period, bad in rows:
            h = gcd(period, m)
            key = (p, h)
            if key not in forbidden:
                forbidden[key] = {r % h for r in bad}
            candidates = {r for r in candidates if r % h not in forbidden[key]}
            if not candidates:
                break
        if candidates:
            return m, sorted(candidates)


def permitted_fraction(rows):
    active = [(period,bad) for _,_,period,bad in rows if bad]
    period = lcm(*(t for t,_ in active))

    def count_terms(k, residue, modulus):
        if k == len(active):
            return period // modulus
        t, excluded = active[k]
        g = gcd(t, modulus)
        step = t // g
        inv = pow(modulus // g, -1, step)
        total = count_terms(k+1, residue, modulus)
        for r in excluded:
            if (r-residue) % g == 0:
                m = ((r-residue)//g * inv) % step
                total -= count_terms(k+1, residue + modulus*m, modulus*step)
        return total

    return Fraction(count_terms(0,0,1), period)


def check_density_independently(rows):
    active = []
    for p, exponent, period, bad in rows:
        q = p**exponent
        a, b = 2, 4902 % q
        direct = []
        for r in range(period):
            if a % p < 19 and any((2*a-2*j-1) % q == 0 for j in range(19)):
                direct.append(r)
            a, b = b, (9602*b-a-9400) % q
        assert (a,b) == (2,4902 % q) and direct == bad
        if direct:
            active.append((period,direct))
    shared = lcm(*(gcd(s,t) for (s,_),(t,_) in combinations(active,2)))
    assert shared == 693
    weights = []
    for period, bad in active:
        common = gcd(period, shared)
        size = period // common
        counts = Counter(r % common for r in bad)
        weights.append([Fraction(size-counts[r],size) for r in range(common)])
    assert all(gcd(s//gcd(s,shared),t//gcd(t,shared)) == 1
               for (s,_),(t,_) in combinations(active,2))
    return sum(prod(row[r % len(row)] for row in weights) for r in range(shared)) / shared


def pell_pair(r, modulus):
    """Return U_(2r), V_(2r) by binary powering."""
    def multiply(x, y):
        return ((x[0]*y[0]+24*x[1]*y[1]) % modulus,
                (x[0]*y[1]+x[1]*y[0]) % modulus)
    value, power = (1,0), (49,10)
    while r:
        if r % 2:
            value = multiply(value,power)
        power = multiply(power,power)
        r //= 2
    return value


def check_shifted_digit_permutations(rows):
    """Check two freely varying digits on every excluded width-19 class."""
    def order(x,p):
        assert x
        return next(k for k in count() if x % p**(k+1))

    checked = 0
    for p,e,period,bad in rows:
        if not bad:
            continue
        q = p**e
        step_order = order(pell_pair(period,p**(e+4))[1],p)
        assert step_order >= e
        for b in bad:
            u,v = pell_pair(b,q)
            n = (2+49*v*v) % q
            j = next(j for j in range(19) if (2*n-2*j-1) % q == 0)
            assert (24*j+13) % q and (2*j-3) % q
            pivot_order = order((2*u*v) % q,p)
            base = order(49,p) + pivot_order + step_order
            for h in (1,p):
                fixed = base + order(h,p)
                modulus = p**(fixed+2)
                words = set()
                for t in range(p*p):
                    _,w = pell_pair(b+period*(3+h*t),modulus)
                    words.add(((2+49*w*w-19) % modulus) // p**fixed)
                assert words == set(range(p*p))
                checked += 1
    return checked


def check_first_index():
    # A second recurrence computes U_126 directly from U_0 and U_1.
    prev, current = 1, 5
    for _ in range(125):
        prev, current = current, 10*current-prev
    x = 7*current
    n, rem = divmod(x*x-1, 24)
    assert rem == 0
    q, rem = divmod(x+19, 26)
    assert rem == 0 and (n-15) % q == 0
    factors = {2:3, 3:7, 7:1, 11:2, 13:1, 17:2, 19:2, 41:2, 43:2, 83:2,
               251:2, 587:2, 881:2, 971:2, 1259:2, 24571:2, 35153:2,
               846721:2, 965361347:2, 2633178057049:2}
    assert all(prime(p) for p in factors)
    assert q-1 == prod(p**e for p,e in factors.items())
    assert pow(35,q-1,q) == 1
    assert all(pow(35,(q-1)//p,q) != 1 for p in factors)
    # The order is q-1. Hence the unit group has at least q-1 elements and q is prime.
    assert q**2 <= 2*n < q**3
    assert all(2*(n%power) < power for power in (q,q*q))
    return q


def main():
    d = 19
    rows = local_obstructions(d)
    for p, e, period, bad in rows:
        print(p, e, period, len(bad))
    print("Union bound on the excluded fraction:", sum(Fraction(len(bad), T) for _,_,T,bad in rows))
    print("Joint index period:", lcm(*(T for _,_,T,_ in rows)))
    fraction = permitted_fraction(rows)
    assert check_density_independently(rows) == fraction == Fraction(26829245698909,32857631007201)
    print("Exact permitted fraction:", fraction)
    print("First modulus with protective residues:", first_protective_class(rows))
    print("Restricted Pell digit permutations checked:", check_shifted_digit_permutations(rows))
    print("Zero-carry prime at index 63, offset 15:", check_first_index())


if __name__ == "__main__":
    main()
