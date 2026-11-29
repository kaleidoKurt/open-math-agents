# A uniform count in the two quadratic rows near the base scale

Let $G=165^t$, $\theta=1/(G+1)$, $u=1-\theta$, $b=u^2$, and let $p\in x^\theta I, q\in x^u J$ run over prime pairs in the fixed positive-length intervals of `UnbalancedCenter.md`. They lie in a fixed compact subset of the positive reals. Their widths may tend to zero arbitrarily quickly with $G$. Write $S$ for the number of pairs, $z=1+2pq$, and $H_s(z)=z^2+sz+1$ for $s=1,-1$.

**Proposition.** For every sufficiently large fixed $G$, the upper limiting fraction of pairs having a prime divisor $r\mid H_s(z)$, for either sign, in
$$
                 x^b\le r\le x^{1+\theta+1/G}
$$
is $O(1/G)$, with an absolute implied constant. The limit in $x$ comes first. Repeated divisors are covered by discarding the entire incidence.

## The orbit and its real measure

Set $c=2+s$, $w=2z+s=c+4pq$, and $k=H_s(z)/r$. The positive definite integral binary quadratic form $[r,w,k]$ has discriminant −3. It is primitive since any common divisor of its coefficients has square dividing 3. Each such form lies in the proper equivalence class of $Q(a,c')=a^2+ac'+c'^2$. Indeed a reduced representative $[A,B,C]$ has $3=4AC-B^2\ge3A^2$, forcing $A=C=1, B=\pm1$, and the two resulting forms are properly equivalent. Thus there is a matrix in $\Gamma=\mathrm{SL}_2(\mathbb Z)$ whose first and second columns $v,v'$ have $Q(v)=r$ and $B_Q(v,v')=w$, where $B_Q$ is the polarization with $B_Q(v,v)=2Q(v)$. An upper bound for the number of matrices bounds the number of incidences.

In $\mathcal L=\mathrm{SL}_2(\mathbb R)$, for each nonzero first column $v$ choose its unique companion $v_0$ with $\det(v,v_0)=1$ and $B_Q(v,v_0)=0$. Write the second column $v'=v_0+a v$, so $w=2r a$. A left Haar measure is $dv\,da$: left multiplication by a determinant-one matrix preserves $dv$ and translates $a$ by a quantity depending only on $v$. In elliptical polar coordinates $dv=C\,dr\,d\varphi$. For fixed $p$, the set
$$
    B=B_{p,R}=\{R<r\le2R,\quad w\in c+4p x^u J\}
$$
therefore has **exact** Haar volume $C_0(\log2)4p x^u |J|$, with one absolute $C_0>0$ after normalizing Haar measure. This formula preserves the width of the actual interval, however small it is for a given $G$.

## A power saving in every congruence class

There is an absolute $h>0$ such that, for all sufficiently large $G$, every integer $n\ge1$ and every lift $g_0\in\Gamma$ of a matrix modulo $n$,
$$
 \#(g_0\Gamma(n)\cap B)=\frac{\mu(B)}{\mu(\mathcal L/\Gamma)\,[\Gamma:\Gamma(n)]}+O_G(x^{1-h}). \tag{1}
$$
This is uniform over the interval primes $p$ and all full dyads meeting the displayed strip. Here and below an error constant may depend on the fixed intervals for $G$.

On the orthogonal complement of constants on $\mathcal L/\Gamma(n)$, the operator of averaging over *any* bounded measurable $E\subset\mathcal L$ of Haar measure at least 1 has norm $O(\mu(E)^{-\sigma})$, for some absolute $0<\sigma<1/10$, uniformly in $n$. This is Gorodnik and Nevo, Theorem 4.5 and Remark 4.6(iii), applied with the uniform integrability exponent for congruence quotients. Probability or covolume normalization gives the same operator norm. [Counting lattice points, pp. 17–19](https://arxiv.org/pdf/0903.1515#page=17)

Here are details ensuring the slightly changing shape in (1) is permitted. Take $a_0=\sigma/10$, $\varepsilon=x^{-a_0}$, and two identical, nonnegative, probability Haar bumps supported in the symmetric identity ball of radius $\varepsilon$, each with $L^2$-norm $O(\varepsilon^{-3/2})$. Periodizing at the identity and at $g_0$ on the right quotient $\mathcal L/\Gamma(n)$ leaves this bound unaffected: $\Gamma(n)$ is a normal subgroup of the fixed discrete group $\Gamma$ and the bump translates embedded at both centers are disjoint for small $\varepsilon$. Use covolume, unnormalized $L^2$ here. For each set $E$, the double-smoothed count is
$$
 \sum_{\gamma\in g_0\Gamma(n)}\int\!\int
      \mathbf 1_E(a\gamma d^{-1})\psi_\varepsilon(a)\psi_\varepsilon(d)\,da\,dd
 =\frac{\mu(E)}{\mu(\mathcal L/\Gamma(n))}+O(\mu(E)^{1-\sigma}\varepsilon^{-3}). \tag{2}
$$
Unfolding the two periodized bumps identifies the left side with their matrix coefficient integrated over $E$. Their constant parts give the main term, their mean-zero parts the error above.

For every full dyad meeting the strip, $x^{1-3/G}\ll R\ll x^{1+3/G}$. For matrices with $r\asymp R,w\asymp_G x$ in a fixed enlargement of $B$, the squared matrix norm is $O_G(R+(w^2+1)/R)=O_G(x^{1+3/G})$. Multiplication by two elements of the identity ball perturbs the two quadratic functions $r,w$ by at most $C_G\varepsilon x^{1+3/G}$. Enlarge and contract both defining real intervals of $B$ by that amount, taking $C_G$ sufficiently large. Formula (2) for the two resulting sets sandwiches the ordinary count in $B$. The relative volume variations, by the exact Haar formula, are $O_G(\varepsilon x^{6/G})$: divide the two perturbations respectively by $R$ and $4p x^u|J|\asymp_G x$. For $G>12/a_0$ these are $O_G(x^{-a_0/2})$. Both volumes are $\asymp_G x$. The two errors in (2) are $O_G(x^{1-\sigma+3a_0})$. This gives (1) with $h=a_0/2$.

## The residue factors and the prime upper bound

At every prime ℓ>3, the first column of a uniform element of $\mathrm{SL}_2(\mathbb F_\ell)$ is uniform among nonzero vectors. The chance $Q(v)=0$ is
$$
 A_\ell=\frac{2\mathbf1_{\ell\equiv1\ (3)}}{\ell+1}.
$$
For $Q(v)\ne0$ the ℓ possible second columns translate by $a v$, and hence $w$ takes each residue exactly once. If $Q(v)=0$, the determinant-one discriminant identity gives $w^2=-3\bmod\ell$. For the base prime $p>3$, $c^2+3\in\{4,12\}$, so the density of $w=c\bmod p$ is $(1-A_p)/p\le1/p$. At other primes ℓ>3 the density $g(\ell)$ of the forbidden residue property ℓ dividing $r(w-c)$ satisfies
$$
  1-g(\ell)=(1-A_\ell)(1-1/\ell),\qquad 0<g(\ell)\le3/\ell.
$$
The base prime and these densities multiply by CRT and the surjection of $\mathrm{SL}_2(\mathbb Z)$ onto $\mathrm{SL}_2(\mathbb Z/n)$. Dropping the parity condition $4p\mid w-c$ enlarges the counted set. At primes ℓ not dividing $6p$, the true prime pairs pass the sieve for $r(w-c)$ since $w-c=4pq$.

For fixed $p$ upper-sieve $r(w-c)$ outside $6p$ by squared Selberg weights supported on squarefree integers $d\le D=x^\delta$, where $\delta=h/100$. In (1), for $d=[d_1,d_2]\le D^2$, sum over residue matrices modulo $pd$ satisfying $w=c\bmod p$ and $d\mid r(w-c)$. There are at most $(pd)^3$ matrices. The sieve coefficients have absolute value at most 1. The total error for both weights on one dyad is therefore
$$
 O_G(x^{1-h}p^3D^8)=o_G(x^u/\log^2x),
$$
when $G$ is sufficiently large, since $4\theta+8\delta<h$. The optimized main quadratic form is the reciprocal of the Selberg sum of squarefree multiplicative weights $\prod_{\ell\mid d}g(\ell)/(1-g(\ell))$ up to $D$. This sum is $\gg(\log D)^2$ uniformly in $p$. Restrict the product to permitted primes $\ell\le D^{1/10}$. Under its normalized weights the expectation of $\log d$ is $\le\sum 3\log\ell/\ell\le(.31+o(1))\log D$. At least half the full Euler mass occurs for $d\le D$, and Mertens in the two fixed residue classes modulo 3 gives $\gg(\log D)^2$ for that Euler mass, also after omitting $p$. Both $r,q>D$ for all sufficiently large $x$.

Combining this inverse squared logarithm with (1) and the base density bounded by $1/p$, the number on a given dyad for a given $p$ is bounded by
$$
  C_1\frac{|J|x^u}{\log^2 x}+o_G(x^u/\log^2 x)
$$
for an absolute $C_1$. There are $O(1+(1+\theta+1/G-b)\log x)=O(1+\log x/G)$ full dyads. Summing over $p$, dividing by $S\sim(\#p)|J|x^u/(u\log x)$, and first sending $x\to\infty$ proves the proposition for each sign. The errors tend to zero at fixed $G$ for intervals of every fixed positive relative width. The main constant is independent of $G,I,J$.

Together with `OuterRange.md` and `SwitchedQuadratics.md`, the proposition pays all actual quadratic-row primes at the two endpoints on the positive central-site subfamily, after choosing $G$ sufficiently large.
