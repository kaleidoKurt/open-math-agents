# Carry supply at the two neighbors of Land’s complete triple

Write `C_b=binom(2b,b)`, `m=840u+391`, `a=(m²−2521)/840`. Take the uniform probability measure on `X<m≤2X` in this progression. The three central positions satisfy `[(a+1)(a+2)(a+3)]² | C_a` on a set Γ with lower parameter proportion at least `H=1−(5/12)log 3−6T(1/4)>0.25503932`, where

`T(c)=∫₀ᶜ 2^(1−floor(1/t)) dt/t`.

This particular value of H uses the signed prime-class table of our [triple calculation](quadratic727.md). Land’s public result gives a separate `√Z` lower bound for the count of complete triples up to Z. [Land’s theorem and polynomial](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex)

## A first moment on an irreducible neighbor

For either `Q=a` or `Q=a+4`, let `Z_Q(β)` count distinct primes `p≤X^β` with `v_p(Q)>v_p(C_Q)`. For every fixed `0<β≤1`,

`E Z_Q(β) → T(β/2)`.

The scaling `β/2` is due to `Q` having size comparable to `X²`. The two possible numerators are `840Q=m²−D`, with `D=2521` and `D=−839`. Both are nonsquares. The proof uses four estimates.

1. At any fixed prime, `v_p(Q)` is bounded in probability. In the p-adic integers the sets `p^j|Q` decrease to the finite zero set of this polynomial. Furthermore `v_p(C_Q)` tends to infinity in probability. On inputs with `v_p(Q')<h`, the polynomial has at most `p^(2h)` preimages per output residue mod `p^L`, uniformly in `L>2h`. Indeed split inputs mod `p^h` and use the difference quotient in each class. In the uniform output measure the number of digits at least `ceil(p/2)` tends to infinity in probability, and each such digit forces a carry. The excluded derivatives have measure tending to zero as `h→∞`. The same proof applies to `C_a` and `C_(a−1)` against the combined demands of any fixed number of shifted factors. For large `p∤2·840D` there are at most two roots mod `p²`. The expected number of exceptional primes `p>P` with `p²|Q` is `O(1/P)+O(π(O(X))/X)` by complete residue counting and `p≤√Q`. This also handles the expected count, without multiplying the probability of an exceptional parameter by its number of prime factors.

2. For `P<p≤X^δ` all roots are simple after P is large. Fix one root and take `K=floor(log_p(X/1680))`. On a full block of `p^K` consecutive inputs u, the higher K−1 digits of Q are equidistributed conditionally on this root. Hensel lifting makes the map from each input root to the matching output residue a bijection. For a simple prime divisor of Q, failure requires no carries. At each of the higher digits at most `(p+1)/2` choices can continue a carry-free string. The normalized count on the root is therefore at most `O(p^(−1)((p+1)/(2p))^(K−1))` because an incomplete block costs at most one complete block of length `p^K≤X/1680`. Summing over primes on the bands `X^(1/(k+1))<p≤X^(1/k)` costs `o_(δ→0)(1)`. For example Chebyshev bounds the harmonic weight on such a band by `O(1)` uniformly for `p≥2`, via partial summation, while the carry factor decays exponentially in k. Prime squares were accounted for in step 1.

3. Write `s=log p/log X`. On closed subintervals of `2/(J+1)<s<2/J` with `δ≤s<1`, the possible further carry levels are exactly `2,…,J`. Higher levels have `p^(J+1)>2Q`; level one has no carry because `p|Q`. Kummer’s formula identifies a carry at level j with `{Q/p^j}≥1/2`. We show that the joint phases of these J−1 levels have uniform limiting distribution, aggregated with their actual counts over roots. For fixed Fourier frequencies `h₂,…,h_J`, write the simultaneous progression on a root as `m=m₀+840pv` with `m₀≡r mod p`, `r²≡D mod p` and length `L=X/(840p)+O(1)`. In `h₂ Q/p²` the quadratic coefficient `840h₂` is integral. If any `h_j` for `j≥3` is nonzero, let `j₀` be the smallest such j. The remaining second derivative equals `1680∑_(j≥3) h_j p^(2−j)` and has absolute size comparable to `p^(2−j₀)`. The quadratic second-derivative estimate bounds the normalized exponential sum by `O_h(p^(−(j₀−2)/2)+p^(j₀/2)/X)`, which tends uniformly to zero on the trimmed band since `j₀≤J`.

   For a pure second-level frequency `h=h₂≠0`, the slope mod one is `2hr/p`. Fix `P≤p<2P` with `X^δ≪P≤X^(1−η)` and `0<κ<η`. An exceptional root with `||2hr/p||<X^κ P/X` gives an integer `v≡2hr mod p` with `|v|≪P²X^(κ−1)` and `p|v²−4h²D`. The integer on the right is always nonzero, since D is a nonsquare. Each v yields `O_(h,δ)(1)` possible primes in this range by the size of its norm. For sufficiently large X the invertibility of `2h mod p` fixes the root for each p,v pair. The total normalized contribution of exceptional pairs per dyadic box is `O_(h,δ)(1/P+P X^(κ−1))`; its sum over the `O(log X)` boxes tends to zero. Away from them, the geometric series divided by L is `O(X^(−κ))`. This last argument is where irreducibility helps. A square D permits exact integral resonances.

4. The total weight is the harmonic mass of the roots, up to `O(π(O(X))/X)`. For unramified primes the root count is `1+(D/p)`, of harmonic mean 1 by the prime number theorem in fixed progressions. The Weyl criterion in step 3 gives carry-free cube mass `2^(1−J)` times the harmonic mass on each band. For fixed δ there are finitely many boundary strips, with total weight `O_δ(η)+o(1)` when the strips have exponent width η. Taking `X→∞`, `η→0`, `δ→0` and then `P→∞` in the prime-square estimate gives the displayed integral, after the substitution `t=s/2`. For `β=1`, squeeze the last interval `X^(1−η)<p≤X` by at most `2∑1/p+O(π(X)/X)=O(η)+o(1)`. Here P in step 1 is a fixed prime cutoff, distinct from the dyadic scale in step 3.

## What follows for consecutive products

The lower proportion of `Γ ∩ {Z_Q(β)=0}` is at least `H−T(β/2)`. The lower proportion of `Γ` on which *both* neighbors have zero deficiencies through `X^β` is at least `H−2T(β/2)`. These inequalities only use a sum of marginal expectations.

| Additional positions | Cutoff for their prime divisors | Certified lower proportion of parameters |
|---|---:|---:|
| Either prescribed neighbor | `X^(4/5)` | `0.044090` |
| Either prescribed neighbor | `X^0.81` | `0.037879` |
| Either prescribed neighbor | `X^0.873` | `0.000428` |
| Both neighbors together | `X^(2/3)` | `0.015463` |
| Both neighbors together | `X^0.677` | `0.000081` |

At these cutoffs each neighbor has at most two larger prime factors counting multiplicity, since `Q < X²/100` for all large X. The roots of `H−kT(β/2)=0` are approximately `0.87374851` for `k=1` and `0.67705551` for `k=2`. They follow from `β=(2/3)exp(2(H/k−T(1/3)))` in this interval.

For the right extension, `C_(a+4)·(a+1)…(a+4)=16 C_a(2a+1)(2a+3)(2a+5)(2a+7)`. For `p>7` dividing `a+4`, the required remaining exponent in `C_a` equals the deficiency of `Q=a+4` in `C_Q`. Its positive prime contribution to a square-width-four failure is exactly `max(v_p(Q)−v_p(C_Q),0)`. For the left extension, `C_(a−1)=a C_a/[2(2a−1)]` gives the same relation at `p>7` dividing `a`. Other large primes of the original triple retain their valuations in the left extension because no such divisor of `a+i` for `i=1,2,3` divides `2a−1`. The finitely many small primes cost `o(1)` on this parameter family by step 1. Hence the table applies directly to the corresponding four- or five-factor square windows, with all original triple demands covered and only the extra positions truncated. A full square-width-four window at b would give a full four-factor Erdős #396 window at `b+4`, by the factorial recurrence in the [triple calculation](quadratic727.md).

## The remaining analytic condition

Harman proves positive lower density of `m^(4/5+ε)`-smooth values of `m²+1`. The proof sketch of Teräväinen’s Proposition 2.10, pp. 27–28, describes how the argument extends to `m²−D` for fixed nonsquare D and fixed residue classes. The proposition as *stated*, together with Definition 2.8, gives parameter-smooth values with a uniform lower-bound constant across fixed classes. Neither the statement nor the higher-resolution proof sketch conditions the parameters on carry tests. Bober, Fretwell, Martin and Wooley give arbitrarily strong polynomial smoothness along an infinite sequence, which also leaves this conditioning open. [Harman](https://doi.org/10.1007/s00013-007-2404-z) · [Teräväinen, Definition 2.8 and Proposition 2.10](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-teravainen-FINAL.pdf) · [Bober–Fretwell–Martin–Wooley](https://arxiv.org/abs/1710.01970)

A sufficient estimate involving only first moments is available at the common exponent `β=0.81`. Let Ψ be the parameters with `P⁺(Q)≤X^0.81`. On a sequence of dyadic blocks on which Ψ has positive relative mass, it suffices that

`limsup E[1_(Γᶜ)+Z_Q(0.81) | Ψ] < 1`.

For a numerical target it suffices that the conditional expectation exceed its unconditional upper bound `1−H+T(0.405)<0.962121` by at most `0.0378` in the limit. This would yield a positive fraction of Ψ giving complete four-factor windows, with the negligible fixed-prime exceptions absorbed. Thus control of the mean of seven prime-failure counts (six split factors and one irreducible neighbor) on the smooth locus is enough even if those failure counts are correlated with one another. Unconditional first moments reach the needed precision. A lower bound for smoothness on every fixed congruence class does not supply this moving condition. On this block `Q<X²/100`, so any `p>X` dividing Q is automatically deficient as `p²>2Q`. Indeed full success is exactly `P⁺(Q)≤X` and `Z_Q(1)=0` for large X.

An exact example shows why both conditions matter. For `u=56, m=47431, a=2678211`, the square-width-three condition holds and both neighbors are `m^(4/5)`-smooth. On the left `a=3³·281·353` has `v₃₅₃(C_a)=0`. On the right `a+4=5·197·2719` has zero supply at both 197 and 2719 in `C_(a+4)`. At the common square-window bases the exact missing multipliers are `3·7·353` on the left and `197·2719` on the right. The [standard-library verifier](fourth_site.py) checks them by trial division and Legendre’s formula, and establishes the table by rational logarithm bounds.

Replacing Land’s three split translates by four split ones in another quadratic pencil would require the four discriminants of `Au²+Bu+C+i` to be a nonconstant arithmetic progression of rational squares. Fermat’s four-squares theorem rules this out for `A≠0`. [van der Poorten’s proof](https://arxiv.org/abs/0712.3850)
