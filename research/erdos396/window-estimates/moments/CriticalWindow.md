# The critical cutoff and the odd-moment Charlier certificate

For L fixed sites let Z count full prime-valuation failures through X^(1/r), and μ=L T(r), where T(r)=Σ_{h≥r}2^(1−h)log(1+1/h). The quoted arithmetic hypothesis is the fixed-(r,L) convergence of the first r falling-factorial moments to the Poisson(μ) values in [WindowMoments.md](WindowMoments.md). It also gives mixed moments on finitely many disjoint sub-bands and site subsets below the total exponent budget. All statements here take the inner lower/upper limit in X **first**. L, r, all offsets and any modulus of a relative AP are fixed for that limit. They may depend on the outer r. There need be no actual limiting density at a fixed r. No uniform rate for jointly increasing parameters is obtained.

## Exact finite lower and upper certificates

Normalize the Charlier polynomials by e^(−μt)(1+t)^z=Σ C_j(z)t^j/j!. For a Poisson variable Y, comparing coefficients gives E[C_i(Y)C_j(Y)]=1_(i=j)j!μ^j. Define
```
K_m(z) = Σ_{j=0}^m (−1)^j C_j(z)/j!,       S_m = K_m(0) = Σ_{j=0}^m μ^j/j!.
```
For nonnegative integer z,
```
(1−z) [K_m(z)/S_m]^2 ≤ 1_(z=0) ≤ [K_m(z)/S_m]^2.
```
The finite difference C_j(z+1)−C_j(z)=j C_(j−1)(z) telescopes, giving K_m(z+1)=(−1)^m C_m(z)/m!. Therefore
```
E K_m(Y)^2 = S_m,                       E[Y K_m(Y)^2] = μ^(m+1)/m!.
```
The second identity follows from E[Y f(Y)]=μ E[f(Y+1)] and orthogonality. For 2m+1≤r the polynomials in the pointwise sandwich have moments equal, in the inner limit, to those just computed. Both limiting arithmetic proportions of zero lie between
```
1/S_m − μ^(m+1)/(m! S_m²)   and   1/S_m.
```
For an even moment budget the upper certificate only needs 2m≤r. This also works for μ=0 directly. The general finite Gram inequality and the integer zero-event sandwich compile with Mathlib alone under Lean 4.33.1 in [FiniteKernel.lean](FiniteKernel.lean). [charlier.py](charlier.py) independently checks the polynomial Gram matrix entries through degree 16 for indeterminate μ. [odd_kernel.py](odd_kernel.py) independently verifies the squared and size-biased identities through m=16 by finite polynomial interpolation and exact falling-factorial linearization.

For m=floor((r−1)/2) and μ≤(1−ε)m for any fixed 0<ε<1, S_m=e^μ P(Y≤m). The Poisson Chernoff bound gives 1−P(Y≤m) and P(Y=m) both exponentially small in m with constants depending only on ε. The relative difference between the two certificates equals μ P(Y=m)/P(Y≤m), still exponentially small after decreasing the exponent. Consequently **both the lower and upper limiting proportions are e^(−μ)(1+O_ε(e^(−c_ε r)))**. For an explicit exponent before absorbing the factor μ use I(1−ε)=−log(1−ε)−ε>0, via exp(−mI). This includes μ→∞ of order r with any fixed ratio below 1/2. Since T(r)~2^(2−r)/r, the range extends to r=log₂ L−2log₂log L+O(1) with the additive constant chosen sufficiently large. A shorter Bonferroni proof reaches only fixed ratios μ/r below the positive solution to α+log α+1=0.

For a fixed finite degree there is also strict positivity all the way to μ<m+1. The two endpoint values C_(m+1)(0)=(−μ)^(m+1) and C_(m+1)(1)=(−μ)^m(m+1−μ) have opposite signs. Let θ∈(0,1) be an intervening root, and put P(z)=C_(m+1)(z)/(z−θ). This is a nonzero degree-m polynomial with P(0)≠0. Orthogonality against P gives E[(Y−θ)P(Y)^2]=E[C_(m+1)(Y)P(Y)]=0, so E[(1−Y)P(Y)^2]=(1−θ)E[P(Y)^2]>0. Applying (1−z)P(z)^2/P(0)^2 ≤ 1_(z=0) gives a positive lower limiting arithmetic proportion whenever μ=L T(r)<floor((r+1)/2). This covers the thin region near μ≈r/2 where the preceding explicit lower polynomial can become negative. For m=1 it gives μ<2; necessity is not asserted at higher degrees.

## Point process and limit order

For L=L(r) with μ_r=L T(r)→λ∈(0,∞), normalize the consecutive site index i by L and mark an incidence p by y=(log X)/(log p)−r≥0. The critical limit is a Poisson point process with intensity
```
λ dx · 2^(−1−floor y) dy,       0≤x≤1, y≥0.
```
Indeed, on a fixed mark interval [j+s,j+t], 0≤s<t≤1, band mass equals 2^(1−r−j) log((r+j+t)/(r+j+s)). Relative to T(r) this tends to (t−s)2^(−1−j), by the geometric sum and r log(1+1/r)→1. The site restriction contributes its limiting length. For each fixed total factorial degree, sufficiently large r permits that degree. The fixed-parameter arithmetic joint moment lemma therefore gives independent Poisson mixed factorial moments for disjoint rectangles. Multivariate moment determinacy proves convergence in distribution along any diagonally chosen inner subsequences realizing potential counterexamples; probability bounds use inner limsup/liminf when needed. Mark tails above j have limiting mean ≤λ·2^(−j), so no mass escapes. Ordered pairs of failures at one site have mean L T(r)^2→0, hence distinct failing sites and incidences agree with limiting probability one. The possible finitely many repeated-prime discrepancies vanish at each fixed r,L.

For any fixed real s, the lower and upper limiting probabilities of no failures through X^(1/(r+s)) tend to
```
exp{−λ·2^(−floor s)·(1−{s}/2)}.
```
For s<0, apply the nonnegative-mark argument with the base threshold r+floor(s). The threshold for s=0 is e^(−λ). If μ_r→0 use Markov. If μ_r→∞, all fixed centered and standardized arithmetic moments converge, in the iterated sense, to the Gaussian moments since the corresponding Poisson moments do. In particular the normalized failed-incidence count has a Gaussian iterated limit. The general existence of some sufficiently slow joint diagonal schedule by diagonal selection does not yield a specified rate of r(X).

## Global multiband upper estimate

The assumptions and asymptotics in [MultibandWindowBound.md](MultibandWindowBound.md) check out. A prime p>2L that divides a site cannot divide an intervening numerator or denominator in the recurrence, so zero carries there exclude a true descending endpoint. All central intervals in a fixed band are a positive distance from their digit endpoints, and trimming at budget equality makes the CRT bound strict. Removing the trimming follows from bounded counts at a fixed positive lower exponent. Quantitative AP-relative error bounds may depend on its fixed modulus. An increasing union over finitely many tested bands bounds the success event, avoiding any uniform moment claim over infinitely many bands. In the lower estimate on log K, band-pair width √H produces the (3/2)log H correction after Stirling. In the upper estimate, the Gaussian sum in the tilted band index costs O(H^(−1/2)). Thus log K=(log L)^2/(8log 2)−3(log L)(log log L)/(8log 2)+O(log L); this comparison determines the kernel, not the true density. Exact finite examples from charlier.py give D₅₀≤.046349788, D₁₀₀≤.019515805 and D₁₀₀₀≤.000406633, using individual bands through height 12 and grouping heights 13 through 40.

No stated upper bound excludes one endpoint at each length, and the cutoff survival laws leave all larger primes uncontrolled.
