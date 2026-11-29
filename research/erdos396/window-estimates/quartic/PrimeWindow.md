# Primes just above the parameter in the four-site constructions

In each of the two quartic families, a positive lower proportion of parameters passes all four divisibility tests except possibly at primes in a strictly smaller interval. For the six-linear family there is a fixed $\eta>0$ such that every possible failure on these parameters occurs at

$$ X^{1+\eta}<p\le X^{1.507}. $$

The corresponding upper endpoint for the four-linear family is $X^{1.641}$. There is also a choice of $\eta>0$ for which the lower proportions are respectively greater than $0.0013$ and $0.0006$. Both proportions are relative to the family's prescribed arithmetic progression in $X<a\le2X$. The estimates leave the middle range open. [Small-prime estimates and the six-linear cutoff](mixed-roots/IndependentAudit.md) · [Four-linear cofactor calculation](mixed-roots/FourLinearCofactor.md)

## A bound on actual divisors of a fixed quadratic

Fix an irreducible quadratic $F\in\mathbf Q[T]$, a fixed progression of integers on which $F$ is integral, and $\epsilon>0$. In the range $1\le s<t\le4/3-\epsilon$,

$$
\limsup_{X\to\infty}
{\mathbf E}_{X<a\le 2X}\ \#\{X^s<p\le X^t:p\mid F(a)\}
\ \ll_{F,\epsilon,\text{progression}}\ t-s .
$$

The expectation is relative to the progression. It counts actual prime incidences with either sign of the discriminant. To see this, clear fixed denominators and complete the square. Outside finitely many primes, any such incidence gives an integer $y$ with $|y|\ll_F X$ and $y^2\equiv d\bmod p$ for a fixed nonsquare integer $d$. A fixed square factor of the discriminant can be cleared by taking $y$ to be the corresponding affine-linear expression before dividing by that factor: equivalently use the original, possibly nonsquarefree, discriminant as $d$. The map from $a$ to $y$ is injective. In the upper bound one may count all such $y$ in this interval and absorb the fixed progression density into the constant.

Partition the primes into dyads $P<p\le2P$ with $X\le P\le X^{4/3-\epsilon}$. Partial final dyads may be enlarged. The desired upper bound per dyad is $O(X/\log X)$. For each of the two roots at $p$, choose one of finitely many fixed ideal-class charts in $\mathbf Q(\sqrt d)$. In each chart it is represented by a primitive pair $(u,v)$ of integers such that

$$p=(u^2-dv^2)/\kappa,\qquad |u|,|v|\asymp\sqrt P,\qquad vy\equiv-u\pmod p,$$

with a fixed nonzero integer $\kappa$. Signs are retained. For squarefree $d$ these charts come from principalizing the prime ideal with a fixed ideal and choosing a generator in a bounded archimedean sector. At a real place one chooses a representative modulo a norm-one unit. At a complex place one can multiply by one of two fixed elements to keep both coordinates away from zero. If $d=d_0 b^2$ with squarefree $d_0$, use the charts for $d_0$, multiply the first coordinate by $b$, and divide the resulting pair and norm constant by its common divisor and its square, respectively. The common divisor divides $b$ after starting with a primitive pair. This preserves the displayed congruence for the corresponding root of $d$ and still gives finitely many charts. [Chart construction for both signs](mixed-roots/MixedRootProof.md)

Count all primitive pairs in the resulting fixed coordinate and norm inequalities with $n=(u^2-dv^2)/\kappa$ integral in $(P,2P]$. Impose $vy\equiv-u\bmod n$ and $e\mid n$, with $e$ squarefree and prime to $2d\kappa$. Write $J$ for the interval for $y$, of length $O(X)$. The resulting count is

$$
 |J|\sum_{\substack{(u,v)\ \mathrm{primitive}\\ e\mid n}}\frac1n
       + O(P/H+P^{3/4}X^{o(1)}(1+HX/P)).
$$

Here $H\ge2$ is a Fourier cutoff with $H\le\sqrt P$, and the error is uniform for $e\le X^{1/100}$. Constants may depend on the chart. To prove this, apply the usual one-sided sawtooth approximants, at each endpoint $V$ of $J$, to the residue $-u\bar v/n-V/n$. The count of pairs is $O(P)$. Reciprocity at frequency $h\ge1$ gives

$$
-\frac{hu\bar v}{n}\equiv
\frac{h\kappa\bar u}{v}-\frac{hu}{vn}\pmod 1 .
$$

This uses $\kappa n\equiv u^2\bmod v$ and primitivity. A change of signs allows $v>0$. At each fixed $v$, the constraint that $\kappa e$ divides $u^2-dv^2$ requires $(v,\kappa e)=1$ and restricts $u$ to $O_\kappa(2^{\omega(e)})$ residue classes modulo $|\kappa|e$. The allowed real $u$ lie in a bounded number of intervals of length $O(\sqrt P)$. On each class, complete the inverse exponential sum modulo $v$. The step is coprime to $v$, and at most $O(1)$ whole periods occur. The classical Kloosterman bound, including composite moduli, gives an incomplete-sum bound $O(v^{1/2+o(1)}(h\kappa,v)^{1/2})$, uniformly on subintervals. Fourier completion adds at most a logarithm. The phase from the real correction and the endpoint has total variation $O(h(X+1)/P)$ on each interval. Finally,

$$
 \sum_{v\asymp\sqrt P}(h\kappa,v)^{1/2}
 \ll_\kappa \sum_{j\mid h\kappa}\sqrt j\,(\sqrt P/j+1)
 \ll \sqrt P\,X^{o(1)}
$$

for $h\le H$. Sum over $h$ with weights $1/h$. This proves the displayed discrepancy, including endpoint coincidences. [Related completion proof for the two-prime family](https://github.com/kaleidoKurt/open-math-agents/blob/b24ef2b6c812117c134f9e0248040630e6c50baf/research/erdos396/hypothesis-h/prime-pair-windows/BalancedQuadraticErrors.md)

For good primes $\ell$ the fraction of primitive pairs modulo $\ell$ with zero norm is $g(\ell)=(1+(\frac d\ell))/(\ell+1)$. The numerator counts distinct root lines of the binary form, and their only intersection is the excluded origin. Extend $g$ multiplicatively to squarefree integers. Lattice counting gives

$$
\sum_{\substack{(u,v)\ \mathrm{primitive}\\ e\mid n}}1/n
  =c_P g(e)+ O_{\kappa,d}((e\log P+e^2)/\sqrt P),\qquad 0\le c_P\ll_{\kappa,d}1 .
$$

Indeed, put the fixed integrality constraint and the conditions at primes of $e$ into residue classes modulo $|\kappa|e$. Impose primitivity at primes of this modulus there, and elsewhere use Möbius inversion. For a common divisor $j\ll\sqrt P$ coprime to the modulus, a single residue pair gives a translated square grid of step $j|\kappa|e$. Its weighted count differs from its area integral by $O(1/(j|\kappa|e\sqrt P)+1/P)$. This follows by covering the boundary of each truncated norm region with grid squares and then partial summation. There are $O((|\kappa|e)^2)$ residue pairs, and the boundaries have a bounded number of arcs of total length $O(\sqrt P)$. Extending the main Möbius sum costs $O(P^{-1/2})$. The local fractions now follow by the Chinese remainder theorem.

Take $0<\delta<\min(\epsilon/30,1/1000)$ and $H=\lceil(P/X)X^{5\delta}\rceil$. Then $H\le\sqrt P$ for large $X$. The first discrepancy term is $O(X^{1-5\delta})$ and the second is $O(X^{1-3\epsilon/4+5\delta+o(1)})$. Apply a dimension-one Selberg upper sieve with squared weights supported on divisors $\le X^\delta$ and sieving primes $\ell\le X^{\delta/10}$ outside $2d\kappa$. Thus $e$ is a least common multiple at most $X^{2\delta}$. The weights have absolute value at most one. The total of all discrepancy and lattice errors is $o(X/\log^2 X)$ after summing over the $O(X^{2\delta})$ weight pairs. For example the lattice cost times $|J|$ is $O(X^{1/2+4\delta+o(1)})$ per pair.

The sieve denominator is $\gg_{d,\delta}\log X$. Indeed the full local product is of this size by prime harmonic sums in fixed quadratic residue classes and $g(\ell)=(1+(\frac d\ell))/\ell+O(\ell^{-2})$. In its squarefree expansion, under independent inclusion probabilities $g(\ell)$, the expected log-divisor is at most $(2+o(1))(\delta/10)\log X$, so the cutoff $X^\delta$ retains a fixed positive fraction. This proves the required bound for the dyad. There are at most $1+(t-s)\log_2 X$ dyads, and the extra end dyad contributes $o(1)$ to the relative expectation. All constants are independent of $s,t$ in the displayed range. [Selberg upper sieve, chapter 21](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

## Returning to the factorials

For the six-linear family the prior bounds give relative lower proportion above $0.0013536$ where only three quadratic rows can fail and each failing prime lies in $(X,X^{1.507}]$. For the four-linear family the corresponding bounds are $0.0006644$, four rows, and $(X,X^{1.641}]$. Apply the lemma with $s=1$ and $t=1+\eta$ to each relevant row polynomial. The upper limiting proportion lost is at most the sum of their fixed constants times $\eta$. Taking $\eta$ sufficiently small proves the two claims. A numerical value for $\eta$ would require explicit constants.

The same estimate and the complementary-cofactor upper sieve show that an exponent in a fixed compact set of Lebesgue measure zero in $[1,2]$ accounts for zero limiting proportion of parameters of any fixed irreducible quadratic. Below $4/3-\epsilon$ cover the set by a finite union of open intervals of arbitrarily small total length. On a compact subinterval of $(1,2]$ away from 1, switch to the cofactor $b=|F(a)|/p$ and apply the usual dimension-one upper sieve on each root progression modulo $b$. For clarity, after absorbing the fixed progression into $a$ and removing content, let $\nu(b)$ count roots and let $W(b)=\prod_{\ell\mid b,\,\ell\ {\rm good}}(1-\nu(\ell)/\ell)^{-1}$. The cumulative sum $\sum_{b\le Y}\nu(b)W(b)/b\sim c_F\log Y$ follows from its Dirichlet series $\zeta(1+s)L(1+s,\chi_d)$ times an absolutely convergent product at $s=0$, using the Tauberian theorem for nonnegative Dirichlet coefficients. On $s_0\le \log_X p\le t_0$ the corresponding cofactor interval has endpoints constant multiples of $X^{2-t_0},X^{2-s_0}$. The sieve main term, divided by $X$, is therefore $O_F((t_0-s_0)/(s_0-1))+o(1)$, taking Selberg level $X^{(s_0-1)/8}$ so its summed endpoint errors are $o(X)$. Fixed bad-prime factors affect only constants. For an endpoint at 2 this includes $b=O(1)$ and any $p$ exceeding $X^2$ by a fixed factor. Covering by finitely many intervals completes the assertion. This controls the location of the primes. Their correlation with the actual carry signs on an interval of positive length remains the obstacle.
