# Three consecutive square divisors on a quadratic family

Let `m=840u+391`, `n=(m²−2521)/840=840u²+782u+179`. For `i=1,2,3`, the integers `n+i` are `(m−r)(m+r)/840` for `r=41,29,1`, respectively. This is the even-parameter subfamily of Johan Land’s `210t²+391t+179`. Below, density means the lower proportion of successful `u` in a dyadic parameter interval. Counts of the corresponding `n≤Z` have order at least `√Z`.

## Prime decomposition

Take `m` in `[X,2X]` in the displayed progression. A prime outside a fixed finite set containing the divisors of `840`, the signed roots and their pairwise differences divides at most one of the six `m+c` with `c∈{±41,±29,±1}`. For each such root, `m+c=pa` makes

```
n/p² = a²/840 − (2c/840)(a/p) − i/p².
```

For `p>6`, `p^e|n+i` supplies the first `e` carries in base `p`. If `p²|m+c` for some `p>P`, discard the entire parameter. Counting each progression modulo `p²` gives exceptional proportion `O(1/P)+o(1)`: `p≤√(2X+41)` so summing the endpoint errors costs `O(√X)` parameters. Otherwise, every remaining prime has valuation one and requires one additional carry.

Each fixed prime costs zero limiting proportion. To see this for every prime, including divisors of 840, the valuation of each nonzero polynomial `n(u)+i` is bounded in probability. The decreasing congruence sets `p^k|n(u)+i` in `Z_p` shrink to finitely many roots of Haar measure zero. Also `v_p(n'(u))` is bounded in probability by the same argument. Outside `v_p(n')≥H`, each fiber of `u↦n(u) mod p^L` has at most `p^(2H)` elements for `L>2H`: split `u` into classes modulo `p^H`; if two inputs in the same class have equal outputs mod `p^L`, then `v_p(n(u)−n(v))=v_p(u−v)+v_p(n'(v))`, forcing congruence mod `p^(L−H)`. There are `p^H` classes and at most `p^H` lifts per class. The proportion of residues with at most `K` carries tends to zero by counting digits ≥ceil(p/2). This bounds the pullback and then `H` tends to infinity. Finite conjunction follows by the union bound.

When `P<p≤X^δ`, on each root progression the derivative of `n(u)` is a unit mod `p` (its value reduces to `−2c`). Hensel lifting identifies the successive digits of `n` with independent uniform residue choices on complete blocks of length `p^L`, `L=floor(log_p(X/1680))`. At each lift at most `(p+1)/2` digits avoid another carry. As in Section 6 of the linked candidate, the normalized sum is `O(∑_{p≤X^δ} exp(−a log X/log p)/p)=o_{δ→0}(1)` by partial summation and Chebyshev. Endpoint errors are absorbed since `p^L≤X/1680`.

## Uniform estimates for the remaining primes

On a fixed root and prime class, `a=a₀+840v` ranges over `L=X/(840p)+O(1)` terms. Fix nonzero integer frequencies `h₂,…,h_J`. The integer-variable part of `a²/840` drops out of the `h₂` phase. If only `h₂` is nonzero, the normalized exponential sum is `O_h(p²/X)` by the nonzero slope `−2ch₂/p`. Otherwise let `j₀≥3` be the first nonzero higher index. The second derivative of the combined quadratic phase is `1680 ∑_{j≥3} h_j p^(2−j)`, of magnitude comparable to `p^(2−j₀)`. The usual second derivative estimate divided by `L` gives `O_h(p^(−(j₀−2)/2)+p^(j₀/2)/X)`. Both bounds tend to zero uniformly for `X^δ≤p≤min(X^(1/2−η),X^(2/J−η))`. Weyl’s criterion for fixed dimensional boxes then bounds the frequency with all levels `2,…,J` below one half by `2^(1−J)+o(1)`. For the single level 3 the second derivative estimate works uniformly over `X^(1/2+η)≤p≤X^(2/3−η)`.

Below exponent 1/2, integrate `1/p` over exponent bands `(2/(J+1),2/J)` using Mertens. Each of the six roots contributes at most `S=Σ_{J≥4} 2^(1−J)log((J+1)/J)`. Above exponent 1/2, `a/p=o(1)` away from the boundary. For `s=p mod 840`, put `z=(((391+c)/s) mod 840)² mod 840`. The `p²` carry is missing exactly when `0<2z<840`, or `z=0,c<0`, or `2z=840,c>0` (for sufficiently large parameters). For `z=0` the sign decides whether the value is just below an integer; for `z=420` it decides whether the value is below a half-integer. Unit-class counts are exact.

| signed root c | +1 | −1 | +29 | −29 | +41 | −41 |
|---|---:|---:|---:|---:|---:|---:|
| adverse classes among 192 | 0 | 64 | 0 | 64 | 32 | 0 |

For each adverse class, the intermediate exponent band contributes half its total prime weight by the one-dimensional bound at level three. The upper band, above exponent 2/3, costs its full prime weight. Mertens for fixed progressions gives total `[(1/2)log(4/3)+log(3/2)](160/192)=(5/12)log 3`. At fixed `δ`, only finitely many boundaries occur; omitted ±η bands cost `O_δ(η)` by unrestricted Mertens, while the errors of rounding each prime interval total `O(π(2X+41)/X)=o(1)`. Take `X→∞`, `η→0`, `δ→0`, `P→∞`.

Consequently the lower good proportion is at least `1−(5/12)log 3−6S`, about `0.25503932166`. Even `S≤(1/4)Σ_{J≥4}2^(1−J)=1/16` and `log 3<11/10` give a strict lower bound `1/6`. The finite verifier is `python3 -I -S quadratic727.py`.

## Translation and provenance

For every positive integer `L`, put `A=(n+1)…(n+L)`. If `((n+L)!)²|(2n)!`, then `C(2(n+L),n+L)=[(2n)!/((n+L)!)²]·(2n+1)…(2n+2L)`. Its even factors alone contain `2^L·A`. Applied at `L=3`, this supplies adjacent decreasing factors `N,N−1,N−2` at `N=n+3` for a lower-constant multiple of `√Z` endpoints `N≤Z`.

The k=2 candidate’s review issue carries a Nov. 26 comment reporting completed algebra/carry conditions and analytic formalization in progress. Its public repository describes itself as unreviewed. The proof of the estimates (19)–(24) checks by the quadratic-phase calculation above with modulus 6 and slope `(1−2c)h₂/p`; the estimates need no independent carry-digit assumption. [k=2 candidate and source links](https://gist.github.com/Rexyysilent/55c6f58e3a8b349ef720604ce5042ff2)

Separately, Land’s pinned `Final.lean` directly discharges `k3_of_mertensAP` with `mertensAP_210`. His publication supplies a build transcript using Lean 4.34.0-rc2, with exactly `propext, Classical.choice, Quot.sound`. The transcript is the author’s, and this audit did not replay that toolchain. Land’s theorem states at least `X/100` on a fixed subprogression and order `√Z` among integers. [Published theorem and quadratic](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex) · [Lean endpoints](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/Erdos727/Final.lean) · [Build record](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/docs/VERIFICATION.md)

## Four of five fixed descending offsets

Take `m=840u+307` and `N=(m²−169)/840`. For `r∈{13,43,83,97,113}` the integer `N−i=(m−r)(m+r)/840` occurs at the indicated offset. With `p` large and `m+c=pa`, the formula reads `N/p²=a²/840−2c a/(840p)+i/p²`. At level 1 the remainder is `i<p/2`, so every relevant prime of exponent one needs some carry at level 2 or higher. The sign at the two boundaries of the large-prime test is again determined by `−c`, since `a≥1`, `c≠0` and `i` is fixed. The small-prime, repeated-prime and equidistribution estimates above apply unchanged, and treat the support of all five potential factors at once. Any large prime divides at most one linear factor, so simultaneous success at chosen offsets implies their *product* divides `C(2N,N)`. Small primes can be handled simultaneously by using the full five-factor valuation in the fixed-prime lemma.

| `r` | `i` | adverse fraction for `+r` | adverse fraction for `−r` |
|---:|---:|---:|---:|
| 13 | 0 | 1/3 | 1/2 |
| 43 | 2 | 0 | 1/6 |
| 83 | 8 | 1/3 | 0 |
| 97 | 11 | 2/3 | 0 |
| 113 | 15 | 0 | 1/3 |

Let `Z` be the number of good offsets after discarding the preceding negligible exceptional sets. The union estimate for one offset with total adverse class weight `B` gives average success at least `1−2S−B·(log 3)/2`. Thus the lower average of `Z` is at least `E=5−10S−(7/6)log 3>3.2396`. Since `Z≤3+2·1_{Z≥4}`, the union where four of these five factors work has lower dyadic **parameter** proportion greater than `0.1198`. Since `binom(Z,4)≥Z−3`, some fixed four-element subset has upper dyadic parameter proportion greater than `0.04792`. This implies infinitely many endpoints for that one subset; the argument does not identify which one. `quadratic727.py` verifies both signed tables and the rational constant comparisons without floating-point arithmetic.

For comparison `D=24,b=11` gives the seven offsets `0,1,2,5,7,12,15`, with total adverse class weights `1,0,1,2,1,0,1`. Discarding offset 5 yields an analogous four-of-six conclusion.

## Scope of the search for five

For modulus `D`, residue `b`, and positive square root `r`, signed sums depend on the residue class of `b±r` divided by the prime modulo `D`. The image of this quotient over units is uniform on residues having the same gcd with `D`. The capped success lower bound per root is `max(0,1−2S−B_r·(log 3)/2)`. We summed it over every feasible pool with the range of `r²` at most `17D`. In any pool with at least four distinct positive roots the largest `R` satisfies `6R−9≤17D`, since the smallest root is at most `R−3`. This makes the search for each modulus exhaustive.

`quadratic_span.cpp` independently upper bounds that certificate score by substituting `S>47/1000` and `(log 3)/2>549/1000`, both certified in `quadratic727.py`. For `1≤D≤7000`, 91,770 pools were tested, with maximum *upper bound on the method’s score* `623808/192000=3.249`. An additional 514 moduli up to 120,000 were tested, each divisible by 24 and by at least one of 5,7,11 and having no prime factor greater than 19. These produced 600,568 pools and the same bound. Neither test produced a five-of-pool result. This is a finite obstruction to this first-moment estimate for positive roots, not to divisibility events. A repeated zero root has a different prime-power demand and is excluded from these counts.

González-Jiménez and Xarles prove that every 18-term nonconstant arithmetic progression contains at most seven squares; Table 2 identifies the maximal seven-square progression at length 18 up to equivalence as `(D,a)=(24,1)`. Their classification still permits other five- and six-square patterns. [Theorem 1 and Table 2](https://arxiv.org/pdf/1301.5122)

The zero-root possibility can be disposed of separately for the five-offset goal. If 0 and four other square roots occur among 18 shifts, write `D=u²s` with `s` squarefree. Each positive root satisfies `r²=Dk`, `1≤k≤17`, so `k=s v²`. Four distinct positive `v` imply `16s≤17`, hence `s=1`, and the only possible five roots are at relative positions `0,1,4,9,16`. Along the progression `u|m`, the center term is `(m/u)²` and the other four terms differ from it by `v²`. For each nonzero `v` exactly one of its two signed large-prime branches misses its second carry (the two baseline fractional parts are integers and the perturbations have opposite signs). Even granting unit success to the central square, the capped first-moment estimate is at most `1+4(1−2S−(log 3)/2)<3`. Fewer than five available offsets cannot establish five.

The authors’ public Magma catalog additionally lists 618 completed primitive five-pattern entries with bitmask below `2^18` and 262 entries marked unresolved in that range. Its 13 distinct affirmative normalized `(q,a)` outputs all have `q≤168`, already inside the enumerated modulus bound. The file is ordered by the bitmask of the five positions. The selector in `rudin18.py` checked all nonconstant listed solution products algebraically; this was not an independent replay of the underlying genus-five computations. [Published auxiliary data](https://verso.mat.uam.es/~enrique.gonzalez.jimenez/research/tables/rudin/rudin.html)
