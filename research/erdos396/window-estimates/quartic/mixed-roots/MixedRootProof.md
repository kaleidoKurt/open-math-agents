# Mixed projections of roots modulo prime squares

Let `d` be a fixed squarefree integer different from 0 and 1, let `A,B` be fixed integers with `A≠0`, and let `P→∞`. Count both roots `r` of `r²≡d (mod p²)` at each unramified prime `P<p≤2P`. Let `z_p(r)=(A+Bp)r/p² (mod 1)`. The following estimate suffices even when the geometric progression of the carry proof is arbitrarily short by a fixed power of `X`.

**Claim.** Uniformly in the center of an arc of length at most `(log P)^−2`, the number of these root-prime pairs in the arc is `o(P/log P)`. The positive integers `13969=61·229`, `14401`, and `23041` and the negative integers `−551=−19·29`, `−479`, `−1559`, and `−1991=−11·181` are all squarefree. Apply the claim independently on their branches. A fixed arc, followed by an arc-length limit, is also admissible by the additional sieve argument at the end.

## Fixed quadratic-field representatives

Write `S=√P`. Each root corresponds to a degree-one prime ideal `𝔭` of `O_K` for `K=Q(√d)`; lift reduction to `O_K/𝔭²≅Z/p²Z`. For each ideal class choose one fixed integral ideal `J` in the inverse class. The finitely many `p|2dN(J)` can be omitted. The ideal `𝔭J` is principal.

For `d>0`, multiply a generator by a totally positive unit of norm one and by `−1` to put its first embedding between `2√(p N(J))` and `2ε√(p N(J))`, for one fixed real unit `ε>1`. The absolute value of the other embedding is at most `√(p N(J))/2`. Consequently twice the generator has the form `a+b√d` with positive integers `a,b≍S`, and `a²−db²=κp` for one of finitely many fixed nonzero integers `κ`.

For `d<0`, a complex generator `w` satisfies `|w|=√(pN(J))`. The arguments of the two choices `w` and `(1+√d)w` differ by a fixed angle that is not a multiple of `π/2`. Hence at least one lies a fixed positive angular distance from both coordinate axes. Its real and imaginary parts have absolute value `≍S`. Twice that choice is `a+b√d`, with `|a|,|b|≍S`, and its norm is `κp`, the possible extra factor `1−d` being fixed. Record the signs of `a,b`; taking their absolute values replaces `r` by `sign(ab)r` in the modular square identity below and merely reflects the observed arc. This gives finitely many positive-coordinate charts also in the imaginary cases.

In either case the gcd `g=(a,b)` satisfies `g²|κp` and `p∤g` for large `p`. Divide by `g` and replace `κ` by `κ/g²`. This leaves `a,b` primitive, still of size `≍S`. An assigned representative cannot serve two distinct pairs `(p,r)` within a fixed chart: the norm fixes `p`, and the signed equation `a+br≡0 (mod p)` determines the root modulo `p`. We can thus bound the target by all such representatives in finitely many charts.

The square `(a+b√d)²` belongs to `𝔭²` up to the fixed removed factors. In `Z/p²Z` this gives

```
r ≡ −n/(2ab) (mod p²),       n=a²+db².
```

## Exact reciprocity and the single modulus

Scale the observed point by `2d`. An arc in `z_p(r)` of length `λ` maps into an arc of length at most `2|d|λ`, so an upper bound for the scaled point suffices. This integer scaling removes all fixed denominators and every coprimality requirement beyond `(a,b)=1` and `p∤2ab`. Write `e_q(x)=exp(2πix/q)`. A fraction in `e_q` denotes multiplication by a modular inverse. With `W=d(A+Bp)n`, additive reciprocity gives

```
e_{p²}(−W/(ab)) = e_{ab}(W/p²) · exp(−2πi W/(ab p²)).
```

The real factor has argument `O(1/P)` in turns. Split the first factor by CRT. At modulus `a`, use `κp≡−d b²` and `n≡d b²`. At modulus `b`, use `κp≡a²` and `n≡a²`. These substitutions do not divide by `d` or `κ`. The respective factors are

```
e_a( Aκ²/b³ − Bdκ/b ),      e_b( dAκ²/a³ + Bdκ/a ).
```

For the two terms in the `b` factor use

```
e_b(c/a^j) = e_{a^j}(−c/b) · exp(2πi c/(a^j b)),  j=1,3.
```

Write `u=a,v=b`. We have proved the following identity modulo one for actual prime representatives, with the given exact real error:

```
2d z_p(r) = f_u(v)/u³ + E                           (mod 1),
f_u(v) = c0/v + u²(c1/v+c3/v³)                      (mod u³),
c0=−dAκ²,  c1=−2Bdκ,  c3=Aκ²,
E=−W/(abp²)+dAκ²/(a³b)+Bdκ/(ab) = O(1/P).
```

In particular `c0≠0`. For arbitrary `u,v` in the chart the right-hand modular phase is well-defined while `(u,v)=1`. For counting exceptional prime representatives we only need containment in this larger set of integer pairs.

## Five differences for a coordinate with a medium prime factor

Fix small `η>0`. Call `u` good if `u=ℓm`, where `ℓ` is a prime, `(ℓ,m)=1`, and `S^η<ℓ<S^{1−η}`. Then `m≪S^{1−η}`. Write `H=⌊S^{η/4}⌋`. For each good `u`, and every integer `1≤|h|≤(log P)^4`, the sum

```
Σ e_{u³}(h f_u(v))  ≪ S^{1−δ(η)}
```

over `v≍S` in any interval, with `(v,u)=1`, admits a power saving uniform in `u,h`. The constants may depend on the fixed chart. To retain a further residue class of step `w≤S^{η/4}` with `(w,u)=1`, use the same proof with every shift multiplied by `w`. The saving may be chosen uniformly for these classes.

Here are the details. Let `T=w`, or `T=1` when no progression is specified. All functions are zero outside their interval, residue class and unit set. Apply the finite van der Corput inequality three successive times with positive shifts `Tmh_i`, `1≤h_i≤H`, then twice with shifts `Tℓh_i`, `1≤h_i≤H`. The exceptional diagonal at each application costs `O(1/H)` after normalization by `S` and squaring. Every cumulative shift is `o(S)`, since `T≪S^{η/4}` and `m,ℓ≪S^{1−η}`. More explicitly, for a correlation `a_n` supported in an interval of length `O(S)`, shifts of step `D` with `DH≪S` give

```
|S^{-1} Σ a_n|² ≪ H^{-1} + H^{-1} Σ_{1≤j≤H} |S^{-1} Σ a_{n+Dj} conjugate(a_n)|.
```

At unit arguments, a finite difference of a rational function with integral localized coefficients introduces a factor of the shift in its numerator. Three differences by multiples of `m` therefore kill the phase modulo `m³`. At `ℓ³`, Taylor expansion after the two shifts by `Tℓh4,Tℓh5` leaves `ℓ² T² h4h5` times the second derivative of the function already differenced three times, modulo `ℓ³`. This Taylor identity also follows by expanding inverses through order two on the units. Only `h c0/v` remains in the rational function modulo `ℓ` before differentiation. Splitting `ℓ³ m³` by CRT thus leaves an additive character modulo `ℓ` of a nonzero constant times

```
R(v)= Σ_{J⊂{1,2,3}} (−1)^{3−|J|} · 2/(v+Tm Σ_{j∈J} h_j)^3.
```

The coefficient is nonzero modulo `ℓ` since `ℓ∤h c0 m T h4 h5` for large `S`. The empty subset gives a unique pole at `v=0`, because `Tm` is a unit and `0<Σ_{j∈J}h_j≤3H<ℓ` for every nonempty `J`. Adding any linear function from Fourier completion preserves the pole of order three. Since `ℓ>3`, the function is not an Artin–Schreier difference. The Weil–Bombieri bound for rational additive characters therefore bounds every complete Fourier coefficient by `O(√ℓ)`, with an absolute implied constant. The excluded shifts where a denominator vanishes mod `ℓ` are at most eight classes, and excluding any extra such classes preserves the bound.

The `m`-unit indicators remaining after all five differences involve at most four shifts, namely `v+Tℓ(e4 h4+e5 h5)` for `e4,e5∈{0,1}`. The first three shifts are divisible by `m`. Möbius expansion gives at most `τ(m)^4` terms, each empty or one progression of step `lcm(T,d)` with `d|m`. This is coprime to `ℓ` (also when the fixed class and congruences are merged). The shifted interval restrictions intersect in an interval. On each such progression, full periods and ordinary interval completion give a bound

```
≪ (S/(ℓ·lcm(T,d))+1)√ℓ log(2ℓ).
```

Thus every fifth correlation is `≪S^{o(1)}(S/√ℓ+√ℓ)≪S^{1−η/3}` for sufficiently small fixed `η`. Taking square roots through the five inequalities gives some `δ(η)>0`, for instance any `δ<η/160` after margins. This proves the exponential-sum estimate. Erdős–Turán with cutoff `⌊(log P)^4⌋` and the trivial bound `O(S)` on the number of points now gives `O(S/(log P)^2+S^{1−δ/2})` representatives in the required arc, allowing the `O(1/P)` approximation. Summing over good `u` gives `o(P/log P)` for each fixed chart, without imposing prime values on `v`.

## Upper sieve for the omitted coordinates

For every fixed chart and every integer `a≍S`, prime values of `(a²−d b²)/κ` with `b≍S`, `P<p≤2P` number at most

```
≪ (S/log S) W(a) + S^{1/3},
W(a)= ∏_{s|a, s∤2dκ} (1−ν(s)/s)^{−1},   ν(s)=1+(d/s).
```

For all `s∤2dκa`, `s|a²−db²` removes `ν(s)` classes of `b`. Omit the primes dividing `a` from the sieve. Take Selberg square weights supported on squarefree divisors `≤R=S^{1/9}` of primes `s≤z=S^{1/100}`. The sieve denominator captures a fixed positive part of its Euler product: under independent inclusion with probabilities `ν(s)/s`, the expected log-divisor is at most `2∑_{s≤z}(log s)/s≤(2+o(1))log z`, which is less than `log R/2`. The minimizing weights have absolute value at most one. Each root progression on `[d,e]` has endpoint error `O(1)` by CRT, so the squared-weight errors total `O(R^{2+o(1)})`. The unrestricted product is `≪1/log S` by the prime harmonic asymptotic for the nonprincipal quadratic character, and omitting the divisors of `a` costs `W(a)`. The mean of `W(a)^2` over `a≪S` stays bounded by expanding its product, since the local coefficient at a prime is `O(1/s)` and the density of multiples is at most `1/s` when summing from 1 to `C S`.

The proportion of bad `u≍S` is `O(η)+o(1)`. Indeed numbers with a prime factor above `S^{1−η}` have this density by summing reciprocals of primes from `S^{1−η}` to `CS`. For numbers with all prime factors `≤ S^η`, their small-prime part has log `log S+O(1)`, while summing its log over all `u≤CS` gives at most `CS ∑_{s≤S^η} log s/(s−1)≪ηS log S`. Finally multiples of squares of primes `s>S^η` number `O(S^{1−η})` by summing `CS/s²`. The upper sieve and the bounded second moment give `O(√η P/log P)+o_η(P/log P)` prime representatives with bad `u`. Sending `η→0` proves the claim.

## Optional fixed-arc estimate

For arcs of fixed length `λ`, one may keep a short Selberg square on good `u`. Majorize the scaled arc by a fixed nonnegative trigonometric polynomial of integral at most `2|d|λ+ε`, covering the vanishing real-argument error by a fixed margin. Use sieve-square weights on `v` with the above local root classes away from `u` and fixed primes, but now take `R=S^ρ`, `z=S^{ρ/10}`, with `2ρ<min(η/4,δ/2)`. For each nonzero Fourier term, expansion on the at most `[d,e]^{o(1)}` root classes of each sieve modulus `[d,e]≤R²` uses the uniform progression estimate above. The total error per good `u` is `O(S^{1−δ+2ρ+o(1)})`. In the zero mode, bound the nonnegative sieve square on `(u,v)=1` by its sum on all `v`; it costs `O_η((2|d|λ+ε)S W(u)/log S)+O(S^{1/3})`. Adding the bad-coordinate exception and taking limits in the order `P→∞`, `λ,ε→0`, `η→0`, excludes any positive limiting prime-root mass in arcs shrinking to any given point. This stronger conclusion does not assert prime equidistribution.

## Carry consequence

For a site numerator `(a²+B0)²+const`, take `R²=d+pv0`, `r=R+pz` with `R v0≡−2dz (mod p)`. Expanding the exact slope gives, modulo one,

```
4R(R²+B0)(k2/p+k3/p²)
= −8d k3 r/p² + 4(d+B0) k2 r/p + (12d+4B0) k3 R/p².
```

On an interior exponent cell `p≈X^t`, `2/3<t<1`, the last term is `O(1/p)` and the normalized quadratic perturbation is `O(X²/p³)=o(1)`. Outside the exceptional arc a normalized length-`X/(Qp)` geometric sum is `O((log p)^2 p/X)=o(1)` uniformly on a trimmed cell. A dyadic bound `o(P/log P)` for exceptional prime-root pairs gives total harmonic mass `o(1)` over each fixed exponent cell by dyadic summation. This establishes the previously omitted third carry coordinate on each of the three positive-discriminant and four negative-discriminant branches in their respective families. The full width-four theorem still requires control of superparameter primes.

Primary references for the standard tools: [Heath-Brown, determinant analysis of square roots in the Gaussian field](https://arxiv.org/pdf/1010.6217), [Cochrane and Pinner, rational additive-character Weil bound, Theorem 1.1 and its stated Weil estimate](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf), [Wu and Xi on arithmetic van der Corput differencing](https://arxiv.org/abs/1603.07060), [Selberg's upper sieve, chapter 21 of D. Koukoulopoulos](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf), and [J. S. Milne, Algebraic Number Theory, chapters 4–5](https://www.jmilne.org/math/CourseNotes/ANT.pdf). The five-difference estimate above is derived directly.
