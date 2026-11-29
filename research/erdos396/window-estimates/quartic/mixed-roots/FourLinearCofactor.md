# The four-linear pencil after recovery of all small-prime carry coordinates

Work at `X<a≤2X`, `a≡4981 mod 1088640`, `m=(a²+515)/36`, and `N=(m²−2521)/840`. The four sites are `N+1,…,N+4`. By the four-linear fixed-class and carry calculation together with [the mixed-root estimate](MixedRootProof.md), the relative lower dyadic proportion passing all `p≤X` and all linear factors is greater than

```
L = 0.436480 + 4 [(log(5/4))/8 + (log(6/5))/16]
  = 0.59363216485559… .
```

The only remaining potential defects are on `m−1, m+41, F+=m+18+a, F−=m+18−a`, each at most once above `X` because each quadratic is smaller than `X²`. This note gives an exact one-sided estimate whose proof would suffice for positivity. The estimate is still open.

## Marked branch weights and existing rigorous bound

Write `t=log n/log X` for a candidate divisor `n>X`. Outside the three internal endpoints and the fixed bad primes, the complete mark `M_F(a,n)∈{0,1}` is the conjunction of `{q/n²}<1/2` and `{q/n³}<1/2`, where `q` is the incident site. The first digit vanishes, and all higher ones vanish since `q<X⁴/2`. The same definition makes sense for composite `n` dividing `F(a)`. A cofactor here and below always ranges over all positive integers.

| Branch | `1<t<4/3` | `4/3<t<3/2` | `3/2<t<2` | Integral against `dt/t` |
|---|---:|---:|---:|---:|
| `m−1` | 1/6 | 1/3 | 1/3 | 0.18310204811135… |
| `m+41` | 1/12 | 1/6 | 1/6 | 0.09155102405567… |
| `F+` | 1/4 | 1/2 | 0 | 0.13081203594114… |
| `F−` | 1/4 | 1/2 | 1/6 | 0.17875904801643… |
| **Total** | **3/4** | **3/2** | **2/3** | **0.58422415612460…** |

These fractional entries describe the local-weighted cofactor calculation proved below. Their validity when weighted by actual primes is the missing question. For the two old branches their deterministic adverse classes number 64 and 32 of 192 units modulo 840. For `F+` and `F−` above exponent `3/2`, these counts are 0 and 32. Below exponent `3/2`, both new second-level phases vary; below `4/3` a third-level phase also varies on all four branches. The four relevant discriminant squareclasses are `−479,−1991,−839,−839`, each of conductor not dividing 840.

The existing signed cofactor square sieve gives, for `0<β≤1/2`, an unconditional bound `−(4/3)log(1−β)` for all four branch failures above `X^{2−β}`. At `β=.5` this is `0.92419624…`, already larger than `L`. This upper bound cannot close the proof. It does exclude all primes above `X^{1.641}` for a relative lower dyadic proportion `>0.00066440` passing the previously established small tests. For the middle range the same cofactor sieve on compact cells, with the one- and two-coordinate derivative majorants, costs at most `2 W(t) dt/(t−1)` with `W` the appropriate table total. Near `t=1` this upper integral diverges. In particular one cannot replace the sieve penalty by `dt/t` as if the switched quotients were uniformly prime.

## A computable prime-weight discrepancy

For each `F` separately, condition on a fixed congruence refinement freezing its valuations at the finitely many bad primes (the progression, `2·840`, discriminant, denominators and content). Truncate these valuations at a cap `K`. The discarded parameters have limiting density tending to zero as `K→∞`; the original true defect is at most one per branch and parameter. On a surviving progression write `F(a)=v0 f(s)` with fixed `v0`, primitive quadratic `f` in the progression coordinate `s`, no bad prime dividing `f(s)`, and `f(s)≡c mod 840` a fixed unit, as in the cofactor sieve. On this progression use

```
b | f(s),       n=f(s)/b>X,       raw complementary factor=v0 b.
```

Let `ν(b)` count roots of `f mod b`. At good primes `ν(ℓ^j)=ν(ℓ)=1+χ(ℓ)` for the splitting character `χ`. It vanishes at bad primes. On the support `ν(b)>0` set

```
A_f(b)=∏_{ℓ|b} (1−1/ℓ)/(1−ν(ℓ)/ℓ),
C_f=lim_{B→∞} (1/log B) Σ_{b≤B} ν(b) A_f(b)/b,
S_f(b)=A_f(b)/C_f.
```

`C_f>0` is the residue of the convergent-regularized Euler product given in the existing cofactor sieve. Thus `S_f` is computable from fixed local data. In each eligible unit set `E` for the candidate `n mod 840`, the congruence `b∈cE⁻¹` is fixed. The weighted root sum restricted to this set is asymptotic to `|E| C_f log B/φ(840)` by the nonconductor condition. With all units the coefficient is `C_f`.

On compact exponent cells for `β=log b/log X` inside `(0,1)`, one has `log n=(2−β)log X+O(1)`. On a root progression modulo `b` the number of parameters is `≍X/b`. For a new branch the two varying phases have sizes `L2≍b²/X` and `L3≍b³/X²`, with normalized smooth shapes `s0⁻¹,s0⁻²` in `s0=a/X`. For an old branch only `L3` varies, its second-level mark being dictated by `c b⁻¹`. All fixed factors including `v0` are harmless in these sizes. For any fixed nonzero Fourier mode of the active coordinates the dominant derivative of order `k` has size comparable to `L/(X/b)^k` with a fixed sign; when both are present `L2/L3≍X/b` tends to infinity by a fixed power. On a trimmed cell `X/b` and each active `L` exceed a fixed positive power of `X`. A sufficiently high fixed derivative test therefore gives power saving, uniformly on every root progression. Upper and lower fixed trigonometric approximations to the half-intervals give exactly the varying half-box factors in the table. Baselines such as `(v0 b)²/840` are constant on each progression and do not affect the varying-coordinate mean. There are two phases precisely for the low `F±` rows, and a single phase for the low old and middle new rows. Fixed nonboundary signs in the other bands follow from the exact two-factor formulas and the known unit counts.

For compact cells compare `b` intervals before imposing `n=f/b`: multiplication by fixed constants moves prime-exponent endpoints by `O(1/log X)`. Positive baseline mass in any fixed-width exponent strip is `O(width)+o(1)` by the weighted root sum. The endpoint error from counts `Xν(b)/b+O(ν(b))`, after restoring the fixed progression density, is negligible on the **whole** cofactor range `b≤CX`. Indeed `H(B)=Σ_{b≤B}ν(b)S_f(b)/b∼log B` implies `Σ_{b≤B}ν(b)S_f(b)=o(B log B)` by partial summation. Dividing the summed endpoint errors by `X log X` gives `o(1)`. Small `b` (including `b=1` and fixed composite `b`) are covered by the same bound and the Euler sum. Thus for every fixed admissible local progression,

```
E_a Σ_{b|f(s), n=f(s)/b>X} M_F(a,n) S_f(b)/log n → μ_F,
```

where `μ_F` is the corresponding row integral. This evaluates the cofactor comparison with the *actual deterministic mark* unconditionally. It neither asserts nor uses average primality for the quotients. The four comparison means sum to

```
M = (17/12)log(4/3) + (3/2)log(9/8) = 0.584224156124598… .
```

For `n>X`, replacing an actual prime indicator by `Λ(n)/log n` adds only `o(1)` in mean. A proper prime power `n=p^j>X`, `j≥2`, requires `p²|F(a)`. For `p>P0`, the mean number of such primes is `O(1/P0)+o(1)` by Hensel root counting. At a fixed `p≤P0`, the required valuation tends to infinity, hence the parameter density tends to zero. For each possible base prime the total power weight is bounded, since `log_p X<j≤log_p(CX²)` and `Σ1/j≪1`. Truncating first and taking `P0→∞` gives the assertion and retains the normalization at genuine primes.

Define `D_K(X)` by summing, over the four branches and their accepted local classes at cap `K`, the following expression with the classes weighted by their relative parameter sizes:

```
E_a Σ_{b|f(s), n=f(s)/b>X} M_F(a,n) [Λ(n)−S_f(b)]/log n.
```

It suffices to prove `limsup_{K→∞} limsup_{X→∞} D_K(X) < L−M = 0.009408008730995…`. This permits either sign on individual bands, branches and moduli. For a finite `K` the ignored true failures have upper mean at most the summed discarded proportions, tending to zero. There is no assumption of independence, no claim that the signed upper bound is known, and no requirement for a prime asymptotic at any one fixed complementary factor.

One part of this signed comparison is available exactly. Omitting `M_F`, one has on each fixed class

```
E_a Σ_{b|f(s), n=f(s)/b>X} [Λ(n)−S_f(b)] / log X → 0.
```

For the first term use `Σ_{n|f} Λ(n)=log f=2log X+O(1)`. The expected contribution of `n≤X` is `(1+o(1))log X`. Its leading term is `Σ_{p≤X}ν(p) log p/p`, while higher powers have bounded main contribution, and all root-progression endpoint errors together are `O(X⁻¹ Σ_{n≤X}Λ(n))=O(1)` (with a fixed progression constant). For the other term use the local root sum above, now integrating `dβ` from 0 to 1. Thus subtracting a fixed multiple of `log n/log X` from the mark leaves `D_K` unchanged up to `o(1)`. In particular one may subtract `μ_F log n/log X` branchwise. The remaining problem is the correlation of deficiency with the prime weight after centering. The unmarked first logarithmic moment is already matched.

## Removing the smallest complementary factors rigorously

For any `0<ε≤1/2`, dispose of `p>X^{2−ε}` by the unconditional upper sieve. This includes all sufficiently small complementary factors, whether prime, composite or 1. Fixed multiplicative changes between `v0 b` and `X^ε` have vanishing effect when using shrinking exponent endpoint strips on this upper range. The tail upper bound is `U(ε)=−(4/3)log(1−ε)`. Its evaluated local-weight baseline is `M_tail(ε)=(2/3)log(2/(2−ε))`. The same signed estimate now needs to hold only on `X<n≤X^{2−ε}`, with threshold

```
L−M−U(ε)+M_tail(ε).
```

| `ε` | Upper tail `U` | Tail baseline | Allowed signed excess on the retained range |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0.0094080087 |
| 0.005 | 0.0066833891 | 0.0016687535 | 0.0043933731 |
| 0.009 | 0.0120543262 | 0.0030067703 | 0.0003604528 |
| 0.00935 | 0.0125253142 | 0.0031239747 | 0.0000066692 |

The threshold first reaches zero at `ε≈0.0093565965`; a strict proven threshold such as `0.00439337` at `ε=.005` suffices. No applicable published theorem reviewed here supplies this signed estimate. Grimmelt–Merikoski's Theorem 1.2 gives prime-root error on the `π(P)` scale. Their Theorems 1.4–1.5 treat unmarked normalized smooth tests. The switched cutoff here oscillates by powers of `X` in the middle bands, and the needed prime weight is above the short progression's available elementary sieve level.

The derivative bound, published prime distribution results and family-specific input are available in [Arias de Reyna's derivative theorem](https://arxiv.org/abs/2407.02094), [Grimmelt–Merikoski, Theorems 1.2, 1.4, 1.5](https://arxiv.org/html/2505.00493v2), the [local cofactor sieve](https://github.com/kaleidoKurt/open-math-agents/blob/4421c6a3220722a86da7d4958eab75fb1cb0db05/research/erdos396/window-estimates/extraction/finite/four-sites/LandSignedSieve.md), the [oscillatory square sieve proof](https://github.com/kaleidoKurt/open-math-agents/blob/4421c6a3220722a86da7d4958eab75fb1cb0db05/research/erdos396/window-estimates/extraction/finite/four-sites/QuadraticPrimeAudit.md), and the [four-linear residue and carry calculation](https://github.com/kaleidoKurt/open-math-agents/blob/4421c6a3220722a86da7d4958eab75fb1cb0db05/research/erdos396/window-estimates/extraction/finite/four-sites/LandQuartic.md).
