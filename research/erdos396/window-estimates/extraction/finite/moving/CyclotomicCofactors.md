# Carry tests for large prime powers in cyclotomic factors

Let `x=Ct^D`, with `x/i=z_i(t)^γ_i`, using the Balog–Wooley monomial and positive integer parameters. For odd `γ_i`, the plus choice gives `m_i=x+i=i(z_i^γ_i+1)`. The `L` terms are an ordinary descending window at `n=x+L`. For every `p>2L` dividing `m_i`, translation by `L−i` preserves the number of base-`p` carries on doubling, and `p` divides no other term. The required test is therefore `v_p B(m_i)≥v_p m_i`, where `B(m)=binom(2m,m)`. [Balog and Wooley, Lemma 2.2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

## An exact sign test

Take either sign, write `f(z)=i(z^γ±1)`, and let `H=Φ_r` be one of its monic cyclotomic factors. Repeated Euclidean division gives a unique expansion `f=∑_{j=1}^s R_j H^j` in `Z[z]`, `deg R_j < deg H`; zero digits are allowed. Write `H(z)=a p^e` where `e=v_p(H(z))≥1`, and assume `p>max(2L,iγ)`. Separability of `Z^γ±1` modulo `p` ensures `v_p m_i=e`. If every `|a^j R_j(z)|<p/2`, then the divisibility test at `p` passes exactly when some `R_j(z)` is negative.

Indeed these are signed coefficients at powers `p^(ej)`. If all are nonnegative they lie below half of `p` and doubling has zero carries. At the first negative coefficient `−c`, all lower blocks are nonnegative and below `p`, and reducing this block modulo `p^e` gives `p^e−c`. Its low digit `p−c` and its next `e−1` digits `p−1` all cause carries. Thus at least `e` copies of `p` are available.

When `e=1`, this test applies to every sufficiently large `z` with bounded positive cofactor `a`. More generally it applies uniformly to `a≤z^(1/(s+1)−η)` for each fixed `η>0`. Indeed `p=H(z)/a` is of order `z^(deg H)/a`, while each `|R_j(z)|` is `O(z^(deg H−1))`. The eventual sign of any nonzero digit is its leading coefficient’s sign. For `e>1` the displayed numerical digit-size requirement continues to give the exact criterion.

For the plus construction, the factors are `Φ_(2h)` for `h|γ`. The factor `z+1` always passes in this range for odd `γ≥3`, since `(H−1)^γ+1` has a negative digit at level two. In contrast, on the minus side `H=z−1` has only positive digits in `(1+H)^γ−1`, hence fails in this range.

## Exact computations for odd squarefree exponents

In the table, an adverse order `r` means every Euclidean digit relative to `Φ_r` is eventually nonnegative. A prime `p=Φ_r(z)/a` with bounded `a` and sufficiently large `z` would automatically fail there. All omitted orders dividing `2γ` with `r/2|γ` have a negative digit and pass under the stated criterion. No primality of any polynomial value is assumed.

| `γ` | `φ(γ)` | Adverse orders among `2h`, `h|γ` |
| ---: | ---: | --- |
| 15 | 8 | 30 |
| 105 | 48 | 210 |
| 165 | 80 | none |
| 195 | 96 | none |
| 231 | 120 | 462 |
| 385 | 240 | 770 |
| 1155 | 480 | 2310 |

For `γ=165`, the negative leading coefficients in order `r=2,6,10,22,30,66,110,330` are respectively `−13530,−4455,−528,−105,−990,−30,−3,−1`. They occur at level two except for `r=330`, where the first digit has degree 79 and leading coefficient `−1`. The two all-favorable examples, 165 and 195, share prime factors. By themselves they do not assign pairwise coprime exponents to a full window. The companion `signed_cyclotomic.py` performs exact divisions and checks that the quotient and remainder reconstruct the dividend at each step.

The signs alone can give the wrong outcome when the digit-size condition is dropped. For `γ=165` and `z=5`, let `p=10895236801197932042869534022823840857626381681`. Then `Φ_330(5)=6379430641·p`. The base-`p` digits of `5^165+1`, from low to high, are `0`, `2272085750531470348144419106576884002757514892` and `180126399386783112385834`. All are below `p/2`, so the valuation in the central binomial is zero. The companion script proves primality by Pocklington with base two at each of three steps and trial division at the bottom. This gives a finite arithmetic failure at a factor whose eventual bounded-cofactor sign test is favorable.

## Eliminating bounded cofactors simultaneously at every site

For the finite list of all original cyclotomic factor polynomials `F_j(t)`, set `P(s)=∏_j F_j(s)` and `G(s)=s+P(s)²`. Then identically in `Z[s]`,

`F_j(G(s)) = F_j(s) · [1+F_j(s)K_j(s)]`

for some `K_j∈Z[s]`, since `G−s` is divisible by `F_j(s)²` and `F_j(G)−F_j(s)` is divisible by `G−s`. At every integer `s` the two displayed factors are coprime. Both increase in absolute value with `s`. Consequently the complementary cofactor of **every complete prime-power component of every original `F_j(G(s))`** tends to infinity uniformly over those components. This removes bounded-cofactor failures across any prescribed number of sites, in either orientation, even for factors with adverse signs.

More precisely, with `M=deg G=2∑_j deg F_j` and `d_j=deg F_j`, the smaller factor has size of order `s^d_j`. Thus every complementary cofactor is at least a constant times `|F_j(G(s))|^(1/M)`. This reparametrization leaves the established smoothness bounds in force and the fixed-prime carry tests pass for a set of `s` of density one, by the same local derivative argument as for general polynomial endpoints.

The bounds leave intermediate cofactors. In particular the new factor `F_j(s)` is still present. Whenever it has an irreducible factor of degree `d≥2`, a lower limiting proportion at least `1−1/d` of `s≤S` encounter a prime divisor exceeding `S√log S`. The size of its complementary factor in `F_j(G(s))` does not determine the binomial carries. The simultaneous splitting identity does not establish the required estimates for these primes. [Sah, Proposition 2.1](https://arxiv.org/pdf/1911.00168) · [Maynard and Rudnick, Theorem 2.1](https://arxiv.org/pdf/1910.13218)
