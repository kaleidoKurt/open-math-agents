# Independent review of the quadratic strip and switched upper range

**Verdict.** The two rows `z²±z+1` can both be paid at the two undivided endpoints, on the same positive subpopulation that pays the middle. The elementary Kloosterman proof gives the requisite `O(1/G)` limiting loss in the strip. Here `G` is fixed first and `x→∞`; rectangle widths need only be positive for that `G`. Larger cyclotomic rows are outside this verdict.

## Strip reduction and discrepancy

Put `θ=1/(G+1)`, `u=1−θ`, `z=1+2pq`, `Q=x^u`, and fix the small input prime `p∈x^θ I`. Let `R` be a dyad meeting `x^{u²}≤r≤x^{1+θ+1/G}`. For all sufficiently large fixed `G` and `x`, `x^.999≤R≤x^1.001` and `p≤2x^.001`. Both roots of each row prime `r>3` have Eisenstein representations `r=N(a,b)=a²−ab+b²` with `b z≡λa mod r` for an appropriate sign `λ`. Indeed `Z[ω]` is norm Euclidean, a split prime ideal generator satisfies `a+bω=0` in its residue field, and the root of `z²−z+1` is the negative of the corresponding `ω`. Multiplication by a unit puts the generator into an absolute fixed sector with `b≍√R>0, |a|≪√R`. Primality of `r` gives `(a,b)=1`. Choose a fixed annular sector or the larger `b` band for an upper count, with uniformly bounded perimeter `O(√R)` and number of fixed-`b` intervals. Each actual incidence has a representative.

For squarefree sieve index `D` prime to `6p` allocate `D=de`, with `d|q,e|r`. No prime `ℓ>3` can satisfy both divisibilities even for composite candidate norms: `q=0 mod ℓ` implies `a=λb mod ℓ`; then `N≡b²` or `3b²`, whereas `(a,b)=1`. Restrict the composite pool from the start by `(r,6p)=1`. On `d|q` necessarily `(r,6pd)=1`; conversely these conditions make the root for `q=dv` one residue of `v mod r` since `(r,b)=1`.

I verified the discrepancy estimate in [BalancedQuadraticErrors.md](BalancedQuadraticErrors.md). The two endpoints of the interval `(Q/d)J` can each be treated by circle discrepancy or one-sided sawtooth majorants, including exact endpoints. Split `b=b'b1` with all factors of `b` supported on `he` in `b1`, `h=2pd`. The large `b1>x^{1/16}` contribution in each Fourier mode is `≪R x^{-1/32+o(1)}` using the Euler product on primes dividing `he`. A condition `(r,3)=1` is fixed by incorporating 3 in this supported part and the bounded residue period. Otherwise reciprocity and CRT, on each class of `a mod lcm(e,3h b1)`, yield the classical inverse character `e_{b'}(−kλ (h b1)⁻¹ a⁻¹)`. Its complete frequencies are bounded by `τ(b')√(b'(k,b'))` by [Iwaniec–Kowalski, Corollary 11.12](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf). This includes all squareful `b'`, the zero Fourier frequency and `k` sharing factors with the modulus. The fixed-`b` progression spans `O(1)` periods. On the norm shell the real endpoint factor costs total variation `O(1+kQ/(dR)+k/(hR))`. With cutoff `k≤x^{1/32}`, the worst exponents are `1.001−1/32` and `(3/4)·1.001 +.003+1/16+(3/2)/32+.001`, both below `.98`. No frequency-size exclusion or GRH is needed.

## Primitive lattice main term

The discrepancy gives `(Q|J|/d) Σ 1/N` over the filtered primitive lattice points, plus `O(x^.98)`. Put `K=rad(6pde)` and `T_R=∫_sector da db/N(a,b)`, which is bounded absolutely. Modulo `K`, insist on a nonzero vector at each prime to handle that part of primitivity. For each allowed residue class impose remaining primitivity by Möbius indices `j` coprime to `K`. Points then lie in one square lattice of step `Kj`. Its weighted count is

```
T_R/(Kj)² + O(1/(Kj√R)+1/R).
```

For example obtain the ordinary lattice estimate `area/(Kj)²+O(1+√R/(Kj))` on partial annuli and partial-sum the smooth weight `1/N`. There are at most `K²` classes and `j≪√R`. The extended main sum has tail `O(R^-1/2)` after multiplying by class density. All accumulated errors are `O(K² log R/√R)` before the extra scale `Q|J|/d`. Hence the error is negligible here, even after Selberg expansion.

The local conditional density `t_ℓ` of `ℓ|N` among nonzero pairs is `2/(ℓ+1)` for `ℓ=1 mod 3`, zero for `ℓ=2 mod 3`, and `1/4` at 3. This follows from two, zero or one projective zero-lines respectively. The norm shell actual main term for a fixed allocation therefore equals

```
(Q|J| T_R/ζ(2)) · ∏_{ℓ|6p}(1−t_ℓ)
                     · ∏_{ℓ|e}t_ℓ · ∏_{ℓ|d}(1−t_ℓ)/d.
```

Distinct allocations exhaust divisibility `D|qr`. Summing gives a multiplicative density `g(ℓ)=t_ℓ+(1−t_ℓ)/ℓ`. In particular `1−g(ℓ)=(1−1/ℓ)(1−t_ℓ)`. Its Euler product outside `6p` is `≪1/(log z)²` by Mertens in the two unit classes mod 3, uniformly in `p`. A Selberg square of radius `Y=x^{1/4096}` has main quadratic form `≪1/(log x)²` with an absolute constant. To see the sieve denominator retains a fixed part of the Euler product use primes `≤Y^{1/10}` for which `Σg(ℓ)log ℓ≤(.31+o(1))log Y`. The weights have modulus at most one. With `d,e≤Y²`, summing the `O(x^.98)` errors over `≤Y²` pairs of weights, their at most `x^{o(1)}` allocations, costs `O(x^.982)`. In the primitive lattice estimate `K≤6pY²`, so its aggregate error is smaller. Both size exponents are below `u` for sufficiently large `G`.

Thus each fixed `p`, sign and dyad cost at most `C Q|J|/(log x)²+O_G(x^.982)`, with absolute `C`. The denominator count of genuine `q` primes is `∼|J|Q/(u log x)`. Dyadic union has `O(1+(1+θ+1/G−u²)log x)=O(1+log x/G)` pieces, including the endpoint pieces. The limiting loss is `O(1/G)`. A tiny fixed `|J|` only changes how large `x` must be. This discards **every** incidence in the strip, including `r²|H` when `r` is on the lower side of `√H`. The curve case `k=H/r` of the same scale as `r` introduces no further condition. The two parameter primes do not cause omitted incidences since `H(1)` is 1 or 3.

## Switched and deterministic intervals

I checked [SwitchedQuadratics.md](SwitchedQuadratics.md). For `x^{1+θ+η}≤r≤x^{5/3+ε}`, `η=1/G`, fixed `0<ε<1/24`, the complementary factor `m=H/r` is in `[x^{1/3−ε+o(1)}, C x^{u−η}]`, coprime to `2p`. All `m`, including composite and squareful ones, are counted by their ordinary root numbers; Hensel gives `ν(ℓ^j)=1+χ_{−3}(ℓ)` away from 6 and the exceptional local factors converge. The root progression length after a sieve modulus `D≤x^{η/5}` is `≫_G |J|x^{4η/5}`. The Laurent coefficients for `(1+s y+y²)^{-k}` cannot have two consecutive zero terms by the displayed recurrence. Each selected level therefore has first negative Laurent degree `−1` or `−2`. The spaced levels `k=12,20,…,≤G/2` have amplitudes separated by `≫m^8/x` after any fixed number of derivatives. Every active scale grows by a fixed power since the lowest `k` is 12. The quoted derivative theorem applies with `G` fixed. Keeping the full progression length `U/D` in the error is necessary and suffices to sum the Selberg weights with only a polylogarithmic loss. The two prime conditions are disjoint at local primes `ℓ∤6pm`. The upper bound `O(η^{-2} (.52)^K)` after normalization has an absolute constant, and the rectangle width cancels. This proves the switched loss is `o_G(1)`.

At the top there is a short direct check. Put `L=G/3`, which is odd, and `H_s=z²+s z+1`, `s=±1`. The equalities `z³−s=(z−s)H_s` and `(z−s)²=H_s−3s z` give

```
z^G−s ≡ L(z−s)H_s − 3 binom(L,2) z H_s²  (mod H_s³).
```

For large `z` the indicated remainder is negative with magnitude `≍_G z^5`. Adding either bounded endpoint shift keeps this sign. For `r|H_s`, `r>x^{5/3+ε}`, it lies between `−r³/2` and zero. Thus both endpoints have the level-three carry. All `r` in the switched and deterministic ranges exceed `√H_s`; the signed factorization has simple, noncoincident roots modulo `r>2G`, so the required exponents are one at the later endpoint and two at the earlier. The earlier endpoint has the additional automatic level-one carry from residue `−1` or `−3`. This leaves no gap at the top or at the two endpoints of the balanced strip.

The [alternative homogeneous-space calculation](BalancedQuadraticOrbit.md) is consistent with this result. Its spectral norm for averages of arbitrary bounded measurable sets is indeed allowed in [Gorodnik–Nevo, Theorem 4.5 and Remark 4.6(iii)](https://arxiv.org/pdf/0903.1515#page=17). The elementary argument above already suffices.
