# Prime carries at the parameter scale in the Balog–Wooley construction

Let `X(t)=C t^D`, where `C,D` are positive fixed integers and `D≥4`. Fix `L≥1` and use the width-`L` descending endpoint `n=X(t)−1`. Write `B(m)=binom(2m,m)` and `W(t)=∏_{1≤i≤L}(X(t)−i)`. Parameters with `X(t)≤L` may be discarded. A prime is bad when `v_p B(n)<v_p W(t)`.

For `t≤T`, the upper limiting proportion having any bad prime `p≤T^(1−2/D)` is bounded by

`8L·2^(−D) + L D·2^(−D/2) log D`.

In particular, for fixed `L` the loss decays exponentially as `D` increases, with the limit in `T` taken first. The Balog–Wooley monomial also makes every prime-power component of `W(t)` at most `O(X(t)^ε)` by taking its fixed exponents sufficiently large. This is a statement about parameter density on this sparse family. [Balog and Wooley, Lemma 2.2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

## Reduction to a single missing carry

Discard the finitely many primes dividing `CD·L!` or at most `2L`. More generally, for any fixed prime `p`, write `F(t)=X(t)−1`. Away from the finite zero sets of `F′` and `W`, the map `t↦F(t)` on `Z_p` restricts on sufficiently small balls to a scaled bijection onto a ball and preserves normalized measure there. This follows from the Taylor expansion about a point with nonzero derivative and Hensel lifting. The valuations of the nonzero `W` are finite. For almost every `p`-adic value of `F`, its digits that individually cause a carry on doubling occur infinitely often, by the independent uniform digit law. Consequently almost every `p`-adic parameter has a finite digit prefix certifying enough carries to cover the window valuation. These good residue classes are open, and finite subsets of them can have measure arbitrarily close to one. The natural density of failing integer parameters is zero. This also applies after restriction to units in the parameter.

Now let `p` exceed these exceptions. It divides at most one `m_i=X(t)−i`. For `p^e|m_i` and `0≤i−1≤L−1<p/2`, concatenation of the low digits gives `v_p B(n)=v_p B(m_i)`. Outside a negligible set of parameters the relevant moving primes furthermore occur to exponent one. Indeed, `C t^D−i` has at most `D` simple roots modulo `p` and the same number modulo `p²`. The count for `B<p≤T^b`, with fixed `b<1`, of parameters having any such square factor is at most

`L D ∑_{B<p≤T^b}(T/p²+1) = O_{C,D,L}(T/B + T^b)`.

Let `T→∞` and then `B→∞`. At the remaining primes a failure forces `p|m_i` and a complete absence of carries in `m_i+m_i`.

## Small primes

For `p≤T^(1/D)`, put `T^(1/(h+1))<p≤T^(1/h)` so `h≥D`. Each root class `t≡r mod p` is mapped bijectively by `t↦m_i` modulo `p^h` onto the multiples of `p` modulo `p^h`. The units derivative gives this by Hensel’s lemma. For no carry, the next `h−1` digits of `m_i` must each be at most `(p−1)/2`. There are at most `D ((p+1)/2)^(h−1)` surviving classes modulo `p^h`. Each contains at most `2T/p^h` parameters. For each fixed `h`, the harmonic prime mass of the band tends to `log(1+1/h)` by Mertens’ theorem. The tail is uniformly summable since the digit ratio is at most `2/3` for `p≥3` and every band has bounded harmonic prime mass (its upper endpoint is at most the square of its lower endpoint). The limiting upper proportion is at most

`2L D ∑_{h≥D} 2^(1−h) log(1+1/h) < 8L·2^(−D)`.

## Moving primes below the parameter

Take any fixed `0<η<b<1`. For `T^η≤p≤T^b` and a simple root `r mod p` of `m_i`, put `t=r+p s`. The interval of consecutive `s` has length `N=T/p+O(1)`. Select degrees `j` from `J,…,D`, where `J≥2` and `J(1−b)>b`. On this progression consider the vectors with coordinates

`{m_i(r+ps)/p^(j+1)}`, for `j=J,…,D`.

They become uniformly distributed in the unit cube, uniformly over all primes and root classes in the stated band. To see this, take any fixed nonzero integer Fourier vector and let `j` be its largest nonzero coordinate index, of coefficient `h_j`. Modulo one, the resulting scalar phase is a polynomial of degree `j` in `s`. In the summand with denominator `p^(j+1)`, powers above degree `j` have integral coefficients. The degree-`j` coefficient in all lower-index summands is also integral. Hence its leading coefficient modulo one is

`h_j C binom(D,j) r^(D−j)/p`.

The reduced denominator is `p` for all sufficiently large `T`, uniformly since `r` is a unit. Weyl’s inequality bounds the normalized exponential sum by

`O_{D,κ}(N^κ (N^(−1)+p^(−1)+p/N^j)^(1/2^(j−1)))`.

All three terms in parentheses are `O(T^(−c))` for some `c>0` depending only on the fixed band and `J`. Choose `κ>0` sufficiently small. This gives uniform convergence for each fixed Fourier vector, and trigonometric upper and lower approximations to boxes give the stated equidistribution. [Wooley, Lemma 3.7](https://www.math.purdue.edu/~twooley/2023ant/2023antnotes.pdf)

At every level `p^k`, the Legendre contribution to `v_p B(m)` equals one exactly when `{m/p^k}≥1/2`. Thus no carries confines all selected coordinates to the lower half. The proportion in any root progression is at most `2^(−(D−J+1))+o(1)`, uniformly. Summing over the at most `LD` root classes per prime shows the upper bad proportion on this band is at most

`LD·2^(−(D−J+1)) log(b/η)`.

The `O(1)` error in the progression lengths vanishes upon normalization since `b<1`. Set `η=1/D`, `b=1−2/D`, `J=⌊D/2⌋`. Then `J≥2` and `J(1−b)>b`. There are at least `D/2` selected coordinates, yielding the asserted bound together with the small-prime result.

## Primes beyond the full parameter range

If `H` is an irreducible integer polynomial of degree `d≥2`, then for every positive `g(T)=o(log T)` with `g(T)≥1`, a lower limiting proportion at least `1−1/d` of `t≤T` satisfy `P⁺(H(t))>Tg(T)`. The classical starting point is `log∏_{t≤T}|H(t)|=dT log T+O_H(T)` and the asymptotic `log Q_S(T)∼T log T` for its part supported on primes up to `T`. Each `T<p≤Tg(T)` divides at most `d` of the values, with multiplicity at most `d+O_H(1)`, hence the extra contribution is `O_H(Tg(T))=o(T log T)` by the prime number theorem. The portion above `Tg(T)` is therefore `(d−1+o(1))T log T`. Each individual `t` contributes at most `d log T+O_H(1)`. The proportion `1−1/d` at the threshold `t` also appears expressly in the literature. [Sah, Proposition 2.1](https://arxiv.org/pdf/1911.00168) · [Maynard and Rudnick, Theorem 2.1 and remark](https://arxiv.org/pdf/1910.13218)

For the Balog–Wooley factor `Φ_γ(B t^(D/γ))` at any site, take an irreducible factor `H` and let `α` be one of its roots. Then `Bα^(D/γ)` is primitive of order `γ`, so `Q(α)` contains `Q(ζ_γ)` and `d≥φ(γ)`. The last result applies with `g(T)=√log T`, for example. In particular almost all parameters, up to a proportion at most `1/φ(γ)`, must address a prime beyond the parameter range. This lower bound counts divisors and makes no claim about their carries. A primitive choice of `H` divides the integer polynomial in `Z[t]` by Gauss’s lemma.

In fact a lower limiting proportion at least `1−∑_{i≤L}1/φ(γ_i)` have a prime above `T√log T` at **every** site, by the union bound. These `L` primes are distinct since each exceeds the window width. Subtracting the explicit small-prime failure proportion gives a lower bound for the simultaneous occurrence of these `L` large factors and success at every prime through `T^(1−2/D)`.

Introducing more parameters while retaining the exact Balog–Wooley power identities cannot increase the family of integer endpoints. If `x/i` is an integral `γ_i`-th power for every `1≤i≤L` and the `γ_i` are pairwise coprime, each prime `q` satisfies `v_q(x)≡v_q(i) mod γ_i`. By CRT this prescribes a unique `c_q` in `[0,D)` for `D=∏γ_i`, and `c_q=0` outside the primes dividing `L!`. Thus `x=C_* u^D` with integer `u` and a single constant `C_*=∏q^(c_q)` determined by the identities. A multivariable choice can still select a subfamily or give useful weights to individual `u`. Producing more distinct endpoints than this parameter-count bound permits requires changing the identities.

## A bad moving-prime criterion for the same pencil

Suppose `X(t)−i=i(z_i^γ−1)`, with `z_i=B_i t^(D/γ)`. Let `p>2L` divide `z_i−1`, and write `z_i=1+a p` with positive integer `a`. If

`p > 2i·2^γ·a^γ`,

then `v_p B(X(t)−1)=0`. Indeed, `X(t)−i=∑_{j=1}^γ i binom(γ,j)a^j p^j`. Every displayed coefficient is positive and smaller than `p/2`, so these are the base-`p` digits and none can carry on doubling. Translation by `i−1` preserves the result. In particular every sufficiently large prime value of the factor `B_i t^(D/γ)−1` is fatal in this original pencil.

One may choose all primes used to construct the pairwise coprime `γ_j` above `log₂ L` by discarding finitely many primes at the start. For such a choice `B_i t^(D/γ_i)−1` is irreducible for every `i`. In fact, for a prime `ℓ | D/γ_i` take the unique `j≠i` with `ℓ|γ_j`. There is a prime `q` with `v_q(j)≠v_q(i)`, and their difference has absolute value less than `ℓ`. Because `C/i=B_i^γ_i` and `C/j` is a `γ_j`-th power, `γ_i v_q(B_i)≡v_q(j)−v_q(i) (mod ℓ)`. This proves `B_i` and `1/B_i` are not `ℓ`-th powers in `Q`. The rational binomial irreducibility criterion applies to `t^(D/γ_i)−1/B_i`, with its negative exceptional parameter excluded by positivity. The degree-one case is immediate. The constant term `−1` rules out a fixed prime divisor. Thus Bunyakovsky’s conjecture predicts infinitely many fatal parameters for each individual site, without giving their density. The deterministic test above holds unconditionally. [Koley and Reddy, rational binomial irreducibility](https://arxiv.org/abs/2006.03787)
