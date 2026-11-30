# Actual prime failures in the middle range of the A=61 sextic

On the progression `x≡682707869 mod H`, `H=1658880000`, let `X<x≤2X` and take the four positions in the two-center sextic. Let `t=log(p)/log(X)`. For each compact interval `I` inside a table band, the upper limiting mean of actual deficient primes with exponent in I is at most `2W ∫_I dt/(t−1)`.

| Band | W |
|---|---:|
| (1,6/5) | 7/16 |
| (6/5,4/3) | 7/8 |
| (4/3,3/2) | 7/8 |
| (3/2,5/3) | 5/4 |
| (5/3,2) | 5/4 |

In particular the relative lower limiting proportion passing the small-prime tests, the linear factors, and every prime in `[X^(4/3),X^(3/2)]` is at least `0.751245−(7/4)log(3/2)>0.041681`. Requiring also all `p>X^1.99` leaves at least `0.751245−(7/4)log(3/2)+(5/2)log(.99)>0.016555`. The small-prime bound using the full residue sets is `0.7512451796899434…`. The calculation enumerates the full 50,625 modulus on the +61 branch. [Family and residue enumeration](TwoCenterSextic.md) · [Small-prime and marked fractions](two_center_sextic.py)

## Oscillation on every sieve progression

After fixed bad-prime conditioning for each quadratic branch `f=x²+gx+h`, write `f=bp` and `Hq=f³+(Ax+B)f²+(Cx+E)f`. All raw cofactors b differ from the corresponding primitive cofactors by a fixed multiple. The polynomial parts `b²(f+Ax+B)/H` at the second level and `b³/H` at the third are constant modulo 1 on the fixed x progression for each b. The remaining terms and higher levels are

    q/p² correction = b²(Cx+E)/(Hf),
    q/p³ correction = b³[(Ax+B)/f+(Cx+E)/f²]/H,
    q/pʲ            = bʲ[f³+(Ax+B)f²+(Cx+E)f]/(Hfʲ), j=4,5.

A phase that tends to zero contributes only its deterministic boundary sign. On writing `s=x/X`, each active phase has leading shape `c X^e s^(−d)` for `c≠0` depending on the quadratic and the ratio of b to its dyadic scale. Equivalently use the amplitudes in the following table directly. They multiply functions `c s^(−d)+O(1/X)` with the same error for all fixed derivatives.

| level and branch | amplitude | exponent e at b≈X^(2−t) | d |
|---|---:|---:|---:|
| 2 tilted | b²/X | 3−2t | 1 |
| 3 tilted | b³/X | 5−3t | 1 |
| 3 even, B nonzero | b³/X² | 4−3t | 2 |
| 4 all | b⁴/X² | 6−4t | 2 |
| 5 all | b⁵/X⁴ | 6−5t | 4 |

Even branches have `A=C=0`, so their second level is already frozen on every compact interval above 1. The powers with positive exponent on a single branch are pairwise distinct in each open band. For any fixed nonzero mixed Fourier frequency of the active phases, the largest present amplitude L dominates after every fixed order of differentiation. Coefficients of the leading powers are nonzero. This gives a uniform positive power saving on all the progressions in the Selberg square, including those from the largest sieve moduli.

In detail, trim a thin cofactor cell `b≤X^β`, with `β<1`, and use weights up to `R=X^((1−β)/2−η)`. Given a cofactor root and divisibility class for `l=[d,e]`, the progression length is `N≍X/(bl)≫X^(2η)`. The kth derivative in its lattice coordinate has constant sign and absolute value comparable to `L/N^k`. Choose k fixed and large enough that `L/N^k≤X^(−c)` and retain a compact cell so that `L≥X^c`. The derivative estimate bounds the normalized exponential sum by a fixed power of `X^(−1)`. These bounds are uniform in b, the roots and the sieve divisors. The weighted error over every root and divisor is `o(X)` because `Σ_b ν(b)/b` and `Σ_{d,e}2^ω([d,e])/[d,e]` grow at most by log powers. For the second sum, factor the squarefree Euler product and use the local bound `1+6/p`. [Arias de Reyna, derivative estimate](https://arxiv.org/abs/2407.02094)

Apply a fixed trigonometric majorant of the joint failure box before expanding the nonnegative Selberg square. The constant Fourier mode factors out its volume to arbitrary accuracy. The other modes save powers as above. First let X grow at fixed approximation degree, then shrink its approximation error. The exact inclusion of frozen prime classes is handled by restricting the cofactor to the corresponding fixed unit classes. Each splitting character has a conductor prime outside H. The Euler constants, fixed local conditioning and `η↓0` argument now give the factor `2W/(t−1)` of the table. Unrestricted cofactor bounds dispose of vanishing exponent neighborhoods of the internal endpoints, including at t=2. Constant multiples at the ends cause no loss. Linear factors have size `O(X)` and do not participate on compact bands above 1. [Switched Selberg constants](https://github.com/kaleidoKurt/open-math-agents/blob/0e1997eacf026219480cf45ddaa52e6af14aa1b9/research/erdos396/window-estimates/extraction/finite/four-sites/LandSignedSieve.md) · [Square-sieve oscillation argument on quartics](https://github.com/kaleidoKurt/open-math-agents/blob/0e1997eacf026219480cf45ddaa52e6af14aa1b9/research/erdos396/window-estimates/extraction/finite/four-sites/QuadraticPrimeAudit.md)

For an independent check on the W entries, the even branches with constants `−2761,−4201,−5161,−4921` have adverse second-level fraction zero throughout. The other three even branches and two tilted branches have individual weights `1/16,1/8,1/8,1/4,1/4`. The other two tilted branches have weights `1/16,1/8,1/8,0,0`. These total the quoted five entries. With `p≥X^(1+ε)` large, each quadratic is smaller than `p²` and fixed resultants prevent a prime from dividing different branches.

## How much prime information is still needed

The integral with natural prime density `W dt/t` is `0.6346188790620149`. Even perfect unmarked prime distributions on every branch and fixed unit class, together with all the marked Selberg upper bounds just proved, still allow a model with mean above the available budget. On the cells between 6/5 and 3/2 a fourth-level coordinate varies. Each conditional failure box therefore has mass `w≤1/2` at a fixed unit class. On this box multiply the ideal prime density by `8/5`, and off it by `(1−8w/5)/(1−w)`. Elsewhere retain the ideal density. These nonnegative assignments leave each unmarked unit-class and exponent marginal unchanged. They satisfy all upper bounds for arbitrary phase subsets because their density ratio is at most `8/5`, while the elementary upper sieve allows `2t/(t−1)≥6` on this interval. The model raises the mean to

    0.6346188790620149 + (3/5)(7/8)log(5/4) = 0.7517692435019749.

Thus such unmarked information and the marked Selberg upper bounds alone do not force a positive full-width proportion by this first-moment comparison. These model densities measure what the inequalities permit. They make no assertion about the actual distribution of primes.
