# A fully passing center with arbitrarily many prescribed failures

Write \(C(m)=\binom{2m}{m}\), \(\kappa_p(m)=v_p(C(m))\) and
\(G(m)=[m\mid C(m)]\). Fix distinct nonzero integers \(h_1,\ldots,h_k\).
For each \(i\) choose a nonempty finite set \(T_i\) of positive integers.
At the center choose finitely many positive integers \(s_j,a_j,e_j\) and
arbitrary integer intercepts \(b_j\), \(1\le j\le J\). The pattern
\[
 (s_jn)^{e_j}\mid C(a_jn+b_j)\quad(1\le j\le J),
 \qquad G(t(n+h_i))=0\quad(t\in T_i,\ 1\le i\le k)
 \tag{1}
\]
has **positive lower natural density in every fixed arithmetic progression
of \(n\)**. In particular a genuine \(G(n)=1\) can be isolated between two
arbitrarily long consecutive runs of failures. One can simultaneously require
full powers at any finite list of multiples of the center. Initial
nonpositive arguments can be omitted.

Here is an explicit lower bound for the relative density. Write
\(E=\max e_j,\ \tau_i=1/(2\max T_i)\). Choose integers \(u\ge2E,\ H\ge2\)
such that \(k/H+1/u\le1/2\) and \((k+1)/H\le1/2\). Set
\[
 c_i=\tau_i^{H-1}\log(1+1/H),\qquad
 \Delta=J(u+1)^E2^{1-u}.
\]
The lower bound is
\[
 \boxed{\quad \rho(u)\Big(\prod_{i=1}^k c_i\Big)
       \left(1-\Delta-\tfrac12\sum_{i=1}^k c_i\right).\quad}
 \tag{2}
\]
Taking \(u\) large enough for \(\Delta<1/2\), and then \(H\) large enough,
makes this positive. The offsets do not enter the bound. All limits in the
scale \(X\) are taken with the pattern fixed. [Affine prime-tuple and shifted Kátai estimates, §§2–3](https://github.com/kaleidoKurt/open-math-agents/blob/d8ff82f394bac76c8a2b854f050fabbf3fee67f4/research/erdos396/consecutive-divisibility/Consecutive.md) · [Ford–Konyagin, analytic inputs](https://arxiv.org/html/1909.03903v2)

## Off-center witnesses

Fix \(1/(H+1)<a<b<1/H\). Let \(M_i(n)\) count \(p\mid n+h_i\) in
\((X^a,X^b)\) with \(\{(n+h_i)/p^d\}\in(0,\tau_i)\) for \(d=2,\ldots,H\).
Put \(W(n)=\prod_i M_i(n)\) and \(\mu_i=\tau_i^{H-1}\log(b/a)\),
\(\mu=\prod_i\mu_i\). Such a prime witnesses **every** specified failure at
that offset. Its units residue is zero after any multiplication by \(t\in T_i\);
the displayed fractions after that multiplication are below \(1/2\), and
\(p^{H+1}>2t(n+h_i)\) for all large \(X,\ n\le X\).
Therefore \(\kappa_p(t(n+h_i))=0\) by Legendre's floor formula.
The threshold \(p>X^a\) gives \(M_i\le H\) for large \(X\).

We use the affine incidence lemma: on any fixed interval in the parameter
divided by \(X\), distinct primes assigned to fixed affine rows have product
prime harmonic measure and independent Haar coordinates at powers
\(p^2,\ldots,p^{\lfloor1/z\rfloor}\), where \(z=\log_X p\).
The exponent bands must be trimmed inside single-height intervals and their
upper exponents must sum to less than one. Distinct rows must have nonzero
pairwise determinants; multiple labels on the same row are allowed with
distinct primes. Its CRT and exponential-sum proof is given in the cited note.
For \(W\) the limit is \(\mu\) per unit length.
[Full incidence lemma and its proof, §2](https://github.com/kaleidoKurt/open-math-agents/blob/d8ff82f394bac76c8a2b854f050fabbf3fee67f4/research/erdos396/consecutive-divisibility/Consecutive.md)

Let \(S_X(n)=[P^+(n)\le X^{1/u}]\), and let \(A\) be any fixed residue
class modulo \(d\ge1\). Use \(f_X(n)=S_X(n)1_A(n)\). Amplify by primes
\(P\equiv1\bmod d,\ P>\max_i|h_i|\), so \(f_X(Pm)=f_X(m)\) for fixed \(P\)
and large \(X\). For distinct amplifier primes \(P,Q\), the rows
\(Pm+h_i,\ Qm+h_j\) are pairwise nonproportional: \(Ph_j=Qh_i\) would
force \(P\mid h_i\). Within either amplifier, distinct offsets already
give a nonzero determinant. Any common prime divisor of two distinct rows is
therefore a fixed determinant divisor and disappears from the growing bands.
The two incidence counts factor with mean \(\mu^2\) as \(2kb<1\).
Kátai reweighting consequently gives
\[
 X^{-1}\sum_{n\le X} f_X(n)W(n)=\mu\,\rho(u)/d+o(1).
 \tag{3}
\]
The fixed-class smooth density is \(\rho(u)/d\), including nonunit classes.
Indeed finite inclusion–exclusion for primes \(>X^{1/u}\) counts each
tuple product \(D\le X\) in the given class with \(X/(dD)+O(1)\).
All such primes are eventually coprime to \(d\). At each positive order
the aggregate errors are \(O_u(X/\log X)\): count the last prime by
\(\pi(X/D')\ll_u X/(D'\log X)\) when \(X/D'\ge X^{1/u}\), and sum the
bounded prime harmonic masses of the remaining factors. Compare with
the same expansion in all integers. [Ordinary smooth-number and AP means, §4](https://arxiv.org/pdf/1710.01195)

**A shorter proof of qualitative positivity.** Choose the off-center bands first with \(2kb<1\). Since \(0\le W\le H^k\), equation (3) gives lower relative density at least \(\rho(u)\mu/H^k\) for an \(X^{1/u}\)-smooth center with all the specified off-center failures, in each fixed progression. Conditional on a smooth prime-size partition of \(n\), the one-shared-divisor formula bounds the probability of any center failure by \(J(u+1)^E2^{1-u}\). At every part the binomial lower tail is at most this constant per row times the size of the part after dropping \(J\), and the part sizes sum to one. The fixed factors in the divisors are harmless. Taking \(u\) large after \(\mu,H,k\) are fixed gives a positive difference. This proof already gives (1). The rest of the argument gives the sharper explicit lower bound (2). [Affine shared-divisor law](../affine/AffineDivisorDensity.md)

## Simultaneous central prime losses

First keep central prime exponents \(\eta\le z\le1/u\), omitting small
neighborhoods of the reciprocal integers. There are finitely many trimmed
bands \(B\) with fixed height \(h=\lfloor1/z\rfloor\). On any such band
let \(\theta_\ell=\{n/p^\ell\}\), \(\ell=2,\ldots,h\). For each central
row put
\[
 g_{j,h}(\theta)=
 \left[\sum_{\ell=2}^{h}
       1_{\{a_j\theta_\ell\}\ge1/2}<e_j\right],\qquad
 m_{j,h}=2^{1-h}\sum_{\ell=0}^{e_j-1}{h-1\choose\ell}.
\]
The fractional parts in the indicators are understood modulo one. Thus
\(m_{j,h}\) is the Haar mean of \(g_{j,h}\). Define
\[
 U_X(n)=\sum_{B,j}\ \sum_{\substack{p\mid n\\\log_Xp\in B}}g_{j,h}(\theta),
 \qquad
 V_X(n)=\sum_{B,j}\ \sum_{\substack{p\mid n\\\log_Xp\in B}}m_{j,h}.
\]
The count \(U_X\) detects every full center failure on these bands at
simple primes, with a density-zero exception. For \(p>X^\eta\) all fixed
coefficients are units at \(p\). At level \(p^\ell\) the intercept changes
the fraction by at most \(\max|b_j|/p^\ell\), and the union of shrinking
boundary neighborhoods has limiting density zero by the one-row incidence
lemma. Ignoring a possible units-level carry can only add to \(U_X\).
Repeated macroscopic primes divide \(n\) on a set of density \(o(1)\).

We claim
\[
 {1\over X}\sum_{n\le X} f_X(n)W(n)(U_X(n)-V_X(n))=o(1).
 \tag{4}
\]
Write \(F_X=W(U_X-V_X)\), which is bounded for fixed \(\eta\).
In the correlation \(F_X(Pm)F_X(Qm)\) the off-center rows just considered
are also nonproportional to \(m\), since every \(h_i\ne0\).
The two central tags at \(Pm,Qm\) both divide \(m\) when \(X\) is large.
For distinct central tags, read the two centered functions on independent
Haar coordinates for distinct primes assigned to the row \(m\). Their
joint mean vanishes. The total upper exponent of all labels is at most
\(2kb+2/u<1\); trim a band endpoint if necessary.

If the two tags are the *same* central prime, keep that prime once and
read both functions on the same \(\theta_\ell=\{m/p^\ell\}\). The center
phases are multiplied by \(P,Q\) respectively. These marks can correlate.
Let \(b_0(t)=1_{\{t\}\ge1/2}\). The covariance of
\(b_0(a_jP\,t)\) and \(b_0(a_{j'}Q\,t)\) for a single uniform \(t\) is
\(O_{a_j,a_{j'}}(1/(PQ))\) for distinct primes \(P,Q\) exceeding all the
central coefficients. The Fourier coefficients at frequency \(v\ne0\)
are \(O(1/|v|)\). The nonzero matching frequencies are
\((a_{j'}Qm/g,-a_jPm/g)\), where \(g=(a_jP,a_{j'}Q)\) is bounded in terms
of the fixed coefficients. Sum \(O(g^2/(a_ja_{j'}PQm^2))\) over
\(m\ne0\). The same bound holds for any pair of prescribed binary values.
Each \(g_{j,h}\) is a finite union of binary words and the coordinates at
its different levels are independent. Expanding these words and using
the single-level bound gives
\[
 \left|\int (g_{j,h}(P\theta)-m_{j,h})
              (g_{j',h}(Q\theta)-m_{j',h})\,d\theta\right|
 \ll_{\eta,\mathrm{data}}(PQ)^{-1}.
\]
The off-center factors have independent Haar coordinates, also independent of
this common tag. The weight of the common prime in a trimmed band is just
its harmonic mass. Summing the finitely many cases bounds the absolute
limiting mean of the correlation on any interval by its length times
\(O_{\eta,\mathrm{data}}((PQ)^{-1})\).

For clarity, take a fixed finite set \(\mathcal P\) of these amplifier
primes and \(\lambda=\sum_{\mathcal P}1/P\). Replacing \(1\) by
\(\sum_{P\mid n}1/\lambda\) (sum over \(P\in\mathcal P\)) costs
\(O(\|F_X\|_\infty/\sqrt\lambda)+o(1)\), by the mean and variance of the
periodic divisibility count. Change \(n=Pm\), use
\(f_X(Pm)=f_X(m)\), and apply Cauchy–Schwarz on \(m\le X\).
The normalized mean square of the sum over \(Pm\le X\) has limit superior
\[
 \le\|F_X\|_\infty^2\lambda+
 O_{\eta,\mathrm{data}}\left(\sum_{P\ne Q}
       \frac{1}{PQ\max(P,Q)}\right)=O_{\eta,\mathrm{data}}(\lambda+1).
\]
The double series is finite by comparison with
\(2\sum_{m\ge2}(1+\log m)/m^2\). Divide its square root by \(\lambda\),
take \(X\to\infty\) first, then enlarge the primes \(1\bmod d\), whose
reciprocal sum diverges. This proves (4).

On the smooth set a deterministic bound suffices for \(V_X\). For
\(z\in(1/(h+1),1/h]\), \(m_{j,h}/z\le(h+1)^E2^{1-h}\), using
\(\sum_{\ell=0}^{e_j-1}\binom{h-1}{\ell}\le h^{E-1}\).
The right side decreases when \(h\ge2E\). Summing
\(\sum_{p\mid n}\log p/\log X\le1\) proves \(V_X(n)\le\Delta\)
for \(S_X(n)=1\). Hence, by (3)–(4), the limiting upper weighted loss
of good centers on the trimmed bands is \(\le\mu\rho(u)\Delta/d\).

The discarded strips have vanishing unweighted probability as their widths
shrink, by the prime harmonic bound applied to \(p\mid n\). The weight
\(W\le H^k\) is fixed. The probability of a full center failure at any
\(p\le X^\eta\) tends to zero as \(\eta\downarrow0\). To verify the latter,
fixed primes pass almost surely in the density limit after truncating
the demand and counting arbitrarily many higher digits of \(a_jn+b_j\).
For \(p>B_0\), repeated factors of \(n\) cost \(O(1/B_0)\), uniformly in
\(X\). For a simple \(p\mid n\), vary \(n=pt\).
The quotient above the units digit of \(a_jpt+b_j\) is
\(a_jt+\lfloor b_j/p\rfloor\). Its slope is a unit for large \(B_0\).
For \(p\in(X^{1/(h+1)},X^{1/h}]\), at most \(e_j-1\) digits above
\((p-1)/2\) can occur among its lowest \(h-1\) digits if the row fails.
Completing to periods \(p^{h-1}\le X/p\) bounds its frequency by
\(O_E(p^{-1}h^{E-1}(2/3)^{h-1})\). The prime harmonic mass of each band
is absolutely bounded. Sum in \(h\) and let \(B_0\to\infty\).
Take \(X\to\infty\) before discarding the strips and sending \(\eta\to0\).
This proves the positive weighted lower bound
\(\mu\rho(u)(1-\Delta)/d\) for all full center tests together.

## From counted tuples to a pattern

Put \(W_i'=\binom{M_i}{2}\prod_{j\ne i}M_j\). Pointwise
\[
 1_{\forall i,\ M_i>0}\ \ge\ W-\sum_i W_i'.
\]
For positive \(M_i\) the right side is
\(W(1-\frac12\sum_i(M_i-1))\), which equals one for at most one extra
tag and is nonpositive for two or more. When a count is zero both sides
are zero. For \(W_i'\) factor the two dilates as in (3), assigning two
distinct primes to row \(i\), and then divide the ordered count by two.
The product bound is \(2(k+1)b<1\), whence
\(\lim X^{-1}\sum f_X W_i'=\rho(u)\mu\mu_i/(2d)\).
Use the weighted lower bound for \(W\) and subtract these terms irrespective
of the center condition. Finally let \(a\downarrow1/(H+1)\) and
\(b\uparrow1/H\). Every finite trimmed bound holds for the same unweighted
pattern (1). This proves (2) even at equality in either upper exponent budget.

If only the \(k\) failures are prescribed, apply the incidence lemma
directly to \(W,W_i'\) on any fixed progression, without an amplifier.
The offsets can then include zero. Use \(H=k+1\), since the largest
moment has \(k+1\) labels. For ordinary single failures put
\(c=2^{-k}\log(1+1/(k+1))\). Their relative lower density is at least
\(c^k(1-kc/2)\), in particular
\(\exp(-(\log2)k^2-k\log k-O(1))\).

For the ordinary single failures \(T_i=\{1\}\) and fixed center data, (2)
implies the uniform lower bound
\[
 \exp\!\left(-2(\log2)k^2-k\log k-O_{\rm center}(k\sqrt{\log k})\right).
\]
For large \(k\) choose \(u=\lceil k/\sqrt{\log k}\rceil\) and
\(H=\lceil k/(1/2-1/u)\rceil=2k+O(\sqrt{\log k})\), which
also exceeds \(2k+2\). The correction in parentheses in (2) tends to one.
The Dickman identity and monotonicity give
\(\rho(u)\ge(2u)^{-1}\rho(u-1/2)\), hence \(-\log\rho(u)=O(u\log u)\).
Finally \(\log(1+1/H)\asymp1/H\), giving the displayed estimate.

## At least one nearest-neighbor isolation per 3,200 integers in lower density

For the special center \(G(n)=1\) and offsets \(-1,1\), a larger bound
follows from the ordinary two-consecutive smooth-size law. A divisor prime
of \(n\pm1\) exceeding \(\sqrt{2(n\pm1)}\) forces that neighbor's failure.
On the fourth-root-smooth center the complement has limiting mass
\(\rho(4)\rho(2)\) for each neighbor separately. For the moving threshold,
discard \(n<\delta X\) first, use the vanishing harmonic mass of the
constant-ratio strip at \(\sqrt X\), and then let \(\delta\downarrow0\).
Thus a lower bound for both adjacent failures and actual central success is
\[
 \rho(4)(2\log2-1)-
 \sum_{h\ge4} 2^{1-h}
   \int_{1/(h+1)}^{1/h}\rho(4(1-z))\,\frac{dz}{z}.
 \tag{5}
\]
Indeed apply (4) with \(W=1\), \(a_1=s_1=e_1=1\), and \(b_1=0\).
On the smooth center the positive expected count of possible central
failures equals the expectation of \(V_X\), up to the stated cutoff
errors. With a specified prime \(p\mid n\), the remaining integer
\(n/p\le X/p\) must be \(X^{1/4}\)-smooth. Its relative count tends to
\(\rho(4(1-z))\) at exponent \(z=\log_Xp\), uniformly on compact
subintervals by monotone approximation and Dickman continuity.
Mertens' prime sum gives the integral. Dropping repeated and small
prime failures uses the same bounds as above. The missing deterministic
weight at \(z<\eta\) tends uniformly to zero as \(\eta\downarrow0\), since
\(\sup_{h\ge1/\eta-1}(h+1)2^{1-h}\to0\).

Exact integer arithmetic gives a lower bound for (5) of
\(1453165143159/4503599627370496>1/3200\).
For grid mesh \(m=2^{17}\) the recurrence for \(-\rho'(v)\) brackets
the decrement from \((i-1)/m\) to \(i/m\) between
\(\rho((i-m)/m)/i\) and \(\rho((i-1-m)/m)/(i-1)\).
Each integral through \(h=23\) uses 256 upper rectangles, with the
right endpoint for \(\rho\) and left endpoint for \(1/z\). The tail from
\(h=24\) is bounded by \(2^{2-24}/24\). Five terms of
\(2\operatorname{atanh}(1/3)\) give a lower estimate for \(\log2\).
This numerical bound uses the ordinary pair law. The all-width result
(1)–(2) uses only single-site smooth density.
[Exact numerical certificate](nearest_bound.py) ·
[Two-site prime-bin law](https://github.com/openai/math/blob/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/distribution.tex)
