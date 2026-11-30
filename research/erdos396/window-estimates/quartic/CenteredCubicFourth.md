# A centered split cubic triple has an irreducible fourth fiber

Let `f(x)=x³−x`. If the fibers above B and 2B each have a rational root and either fiber splits completely over the rationals, then B=0. Consequently a rational cubic with split levels at its inflection value and at two levels equally spaced on either side cannot have even a rational linear factor in either adjoining fourth level. The reverse direction also forbids a rational root halfway from a split inflection level to a distinct split level. To reduce to f, translate the inflection point to zero. The split central fiber then has roots `0,±r`. For distinct split levels r is nonzero, and dividing the input by r and rescaling the output gives f. Reflection deals with the other end.

## A rank-one group for the three roots

Assume B≠0, and write x₁,x₂,x₃ for the rational roots of `f(x)=B`. On `w³−w=2(x³−x)` use

    Z = (4w−2x)/(w−2x),      Y = 6/(w−2x).

The denominator vanishes only at w=x=0. Substitution gives `E: Y²=Z³−12Z+20`. The inverse is `x=(Z−4)/Y`, `w=2(Z−1)/Y`. The Mordell–Weil group of E is infinite cyclic, with generator `G=(−2,6)`. This is the only curve-specific external arithmetic input. [LMFDB, curve 216.a1 and generator](https://www.lmfdb.org/EllipticCurve/Q/216a1/)

The three points `Pᵢ=nᵢG` lie on the line `wY=2(Z−1)`. In the reverse direction one fixes x and takes all three w above 2B, giving the line `xY=Z−4`. In either case they are distinct since a repeated rational root of the split fiber would satisfy 3x²=1 or 3w²=1. The chord law gives n₁+n₂+n₃=0. If N is the largest absolute index, the smallest absolute index is at most N/2.

## Comparable heights in one fiber

For a reduced rational z=a/b put `H(z)=max(|a|,|b|)` and `h(z)=log₂ H(z)`. Doubling and the two projections give

    Z(2P) = (Z⁴+24Z²−160Z+144)/(4Z³−48Z+80),
    w²    = 4(Z−1)²/(Z³−12Z+20),
    x²    = (Z−4)²/(Z³−12Z+20).

The binary forms in these maps have degrees 4, 3 and 3. The height ratios `H(image)/H(Z)^degree` lie respectively in `[1/626688,329]`, `[1/320,33]` and `[1/1508,33]`. In each of the charts b=1 and a=1, find integer polynomial identities `AF+BG=c` for the two coordinate forms F,G. By homogenization, the common divisor at any primitive pair (a,b) divides a power of b times the first c, and a power of a times the second c. It thus divides the least common multiple of the two c's. In the real chart with absolute coordinate at most one, the maximum of |F|,|G| is at least `c/(‖A‖₁+‖B‖₁)`. For doubling the two (c, sum-of-norms) pairs are (5184,269) and (81,9792). For the w projection they are (36,16) and (9,80), and for the x projection they are (36,14) and (9,377). The largest coefficient sums of the original forms give the upper bounds. The accompanying script verifies all six polynomial identities by direct multiplication.

It follows that `|h(Z(2P))−4h(Z(P))|≤20`, `|2h(w)−3h(Z(P))|≤9` and `|2h(x)−3h(Z(P))|≤11`. Define λ to be the x-coordinate canonical height in base two, using `λ(P)=lim 4⁻ᵏ h(Z(2ᵏP))`. Its quadraticity gives `λ(nP)=n²λ(P)`, and telescoping the first bound gives `|λ(P)−h(Z(P))|≤20/3<7`. A common projection therefore gives a spread of at most `(2·20+2·11)/3<21` in the three canonical heights. [Silverman, The Arithmetic of Elliptic Curves, VIII.9](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

Exact addition gives `H(Z(32G))=63334539252839>2⁴⁵`. Thus `λ(G)>(45−7)/32²>1/32`. The spread of the canonical heights is at least `(3/4)N² λ(G)`, proving `N≤29`.

## Final finite check

For a chosen root x the other two roots of its fiber solve `T²+xT+x²−1=0`; they are rational precisely when `4−3x²` is a rational square. In the reverse direction test `4−3w²`. Adding G with exact rational arithmetic for n=1,…,29 leaves the same complete list in either test. Negative indices negate both w and x.

| n | w | x |
|---:|---:|---:|
| 1 | −1 | −1 |
| 2 | −1 | 0 |
| 3 | 1 | −1 |
| 4 | 0 | 1 |

Each line has B=0. This proves the exclusion at every height. The verifier uses the Python standard library and the stated Mordell–Weil group. [Exact certificate](./centered_cubic_certificate.py)

The auxiliary quartic `s²=(u−2)(4u³−3u−2)` from u=w/x also has positive rank. Set `U=24/(u−2)` and `V=24s/(u−2)²`. Then `V²=U³+45U²+576U+2304`; shifting to U+15 gives 162.a1, of rank one and torsion of order three. It is 3-isogenous to the second quotient 162.a2 of the discriminant curve. The argument above uses the full splitting hypothesis, and leaves open whether the discriminant curve alone has further rational points. [162.a1](https://www.lmfdb.org/EllipticCurve/Q/162/a/1) · [Isogeny class 162.a](https://www.lmfdb.org/EllipticCurve/Q/162/a/)
