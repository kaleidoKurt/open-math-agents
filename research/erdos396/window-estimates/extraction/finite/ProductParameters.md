# Carries on a Balog–Wooley family with a product parameter

Fix a width $L\ge2$. The construction supplies $X=Cz^D$ such that $F_i(z)=Cz^D-i=i(B_i^{\vphantom 1}z^{D/\gamma_i})^{\gamma_i}-i$ for $1\le i\le L$, with pairwise coprime exponents $\gamma_i\mid D$. Each $F_i$ is squarefree as a polynomial over $\mathbb Q$. Use $n=X-1$. A prime fails if $v_p\binom{2n}{n}<v_p(\prod_i F_i(z))$. The exponents can be chosen arbitrarily large, with $\varphi(\gamma_i)/\gamma_i$ arbitrarily small. All prime-power components of the window can then be bounded by $O(n^\epsilon)$ by cyclotomic factorization and the fixed resultants. Replacing $z$ by $Mz$ for fixed $M$ gives $M\mid n+1$, so this includes the congruence required at width 19. Every density below gives each parameter tuple unit weight. [Balog–Wooley, Lemma 2.2 and the construction on pp. 4–5](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf#page=4) · [Single-parameter estimate](BWParameter.md)

## The whole scalar scale and a logarithmic extension

Set $a=1-2/D$, $K=L\tau(D)$ and $\Delta=8L2^{-D}+LD2^{-D/2}\log D$, with $D\ge4$. For scalar integers $T\le z<2T$ the earlier digit estimate bounds the upper proportion with a failed prime $p\le T^a$ by $\Delta$. For any fixed $c>0$ the upper proportion with a failure anywhere up to $cT\log T$ is at most

$$
\Delta+K\log(1/a)+cK. \tag{1}
$$

For $p\nmid CD L!$, let $\rho_i(p)$ count roots of $F_i$ modulo $p$. It is zero or $\gcd(D,p-1)$. The average of $\gcd(D,u-1)$ over units $u\bmod D$ is $\tau(D)$, because $\gcd(D,u-1)=\sum_{d\mid D,\ d\mid u-1}\varphi(d)$ and the reduction map on units to every $d\mid D$ is onto. The prime number theorem in the fixed progressions modulo $D$ and partial summation give the upper mass $\tau(D)\log(b/a)+o(1)$ for $\sum_{T^a<p\le T^b}\rho_i(p)/p$. The count $\sum_{p\le Y}\rho_i(p)$ is at most $(\tau(D)+o(1))Y/\log Y$. Up to $T$, each root contributes at most $T/p+1$ and the total rounding cost is $o(T)$. Above $T$ each root contributes at most one scalar. Counting every divisor in those two new ranges as a possible failure gives (1). With $c=1/(8K)$ and a sufficiently large fixed choice of $D$, (1) is below $3/8$, since $\tau(D)\le2\sqrt D$. The resulting parameter density is positive at a cutoff exceeding the entire one-dimensional parameter interval.

## Multiplicative character mixing

Now choose $r$ independent integers $x_j\in[T,2T)$ and set $z=\prod_{j=1}^r x_j$. Let $U_Q$ be the number of units modulo $Q$ represented by the interval, counted with multiplicity. For $r=40$, every modulus $Q\le T^{5/2}$ having at most a fixed number $m$ of distinct prime divisors satisfies, uniformly in unit residues $b$,

$$
\#\{\boldsymbol x:z\equiv b\bmod Q\}
=\frac{U_Q^r}{\varphi(Q)}\bigl(1+O_m(T^{-1/3})\bigr). \tag{2}
$$

For a nonprincipal character let $S_\chi=\sum_{T\le x<2T}\chi(x)$. Burgess's interval bound with exponent parameter 3 applies to arbitrary primitive conductors. For a conductor $q\mid Q$, strip the primes dividing $Q$ outside the conductor by inclusion–exclusion. This creates at most $2^m$ shorter interval sums, and complete periods can be removed for a nonprincipal primitive character. The upper bound is $O_{m,\epsilon}(T^{2/3}Q^{1/9+\epsilon})$. For sufficiently small fixed $\epsilon$ it gives $|S_\chi|\le T^{1-1/20}$ when $T$ is large. Character orthogonality gives $\varphi(Q)^{-1}\sum_\chi |S_\chi|^2\le T(1+T/Q)$. In the progression count the nonprincipal contribution is therefore at most $T^{(r-2)(1-1/20)}T(1+T/Q)$. Since $U_Q=T\varphi(Q)/Q+O(2^m)\gg_m T$, the relative error is $O_m((1+Q/T)T^{-(r-2)/20})=O_m(T^{-2/5})$, which implies (2). [Burgess, On Character Sums and L-Series II](https://doi.org/10.1112/plms/s3-13.1.524) · [Pierce–Xu, precise arbitrary-modulus range in the introduction](https://msp.org/ant/2020/14-7/ant-v14-n7-p08-s.pdf#page=2)

More generally, for any fixed $\theta<4$, the same uniform relative conclusion with some power saving holds for cubefree $Q\le T^\theta$ and sufficiently large fixed $r=r(\theta)$. Choose a Burgess exponent $s$ for which $1/s-\theta(s+1)/(4s^2)>0$, then choose $r$ so the second-moment argument saves a power after division by the main term. The implied constant may depend on $\theta,r,m$.

## A genuinely moving carry above each component parameter

Let $p>2L$ avoid $CD$ and let $w$ be a root of $F_i\bmod p$. As $u$ runs modulo $p$,

$$
\frac{F_i(w+pu)}p\equiv\frac{F_i(w)}p+F_i'(w)u\pmod p.
$$

The derivative is a unit. Of the $p$ lifts, $(p-1)/2$ have a Kummer carry at level $p^2$ of $n+n$, and $(p+1)/2$ miss it. The extra low digit $i-1<p/2$ does not alter this count. Apply (2) to these unit residue classes modulo $p^2$. Conditional on $p\mid F_i(z)$ the carry probability is $(p-1)/(2p)+O(T^{-1/3})$ uniformly up to $p\le T^{5/4}$ whenever roots exist. CRT gives the full joint product law for these bits at fixed distinct moving primes with $\prod p_j^2\le T^{5/2}$, and the preceding cubefree version allows $\prod p_j^2\le T^{4-\delta}$ after increasing $r$. In particular one prime can exceed every component $x_j$. Two primes both exceeding $2T$ make their squared-product modulus greater than $T^4$, beyond this Burgess argument for any fixed $r$.

For fixed $0<u<v\le5/4$, the mean number of incidences at site $i$ with $T^u<p\le T^v$, $p\mid F_i(z)$, and a missed first available carry tends to

$$
\frac{\kappa_i}{2}\log(v/u),
$$

where $\kappa_i$ is the number of irreducible factors of $F_i$ over $\mathbb Q$. Indeed the probability at one prime is $(1+o(1))\rho_i(p)/(2p)$ uniformly. The mean root count is $\kappa_i$ by Chebotarev and the orbit-counting lemma. In particular $\kappa_i\le\tau(D)$ by the previous root bound. A missed first bit can be repaired by a higher bit. [Chebotarev root sum in Sah’s proof of Proposition 2.1](https://arxiv.org/pdf/1911.00168#page=3)

Repeated moving primes cost $o(1)$ here. The multiplicity of each scalar $z\le(2T)^r$ as a product is at most the $r$-fold divisor function and hence $O_{r,\epsilon}(T^\epsilon)$. For $p$ in the band the number of scalar roots modulo $p^2$ is at most $D$ by simple lifting. Summing $O(T^\epsilon(p^{-2}+T^{-r}))$ over the band gives $o(1)$ by choosing $\epsilon<\min(u,r-v)$. Therefore the missed-bit mean is also an upper bound for the limiting expected number of full failures in the band.

The bound $\Delta$ for primes through $T^a$ also holds in these product boxes. For moving primes fix the other coordinates and put $A=\prod_{j<r}x_j$. A prime $p\mid A$ exceeding $L$ misses every $F_i$. Otherwise the single-variable proof applies to $CA^D x_r^D-i$. Its root and square counts, Hensel bijections, and Weyl bounds are uniform in $A$ because the decisive leading coefficient in the Weyl phase has reduced denominator $p$ for every unit $A$. The bounds use the interval length $T$. For each fixed exceptional prime, the product of independent Haar $p$-adic integers has an absolutely continuous law: conditional on the nonzero product of the first $r-1$ inputs, the remaining input is scaled Haar. Almost every resulting scalar has a finite digit certificate, and uniform distribution on each fixed finite modulus transfers this to the boxes. [Single-variable proof with the leading coefficient and cutoff](BWParameter.md)

Consequently, with $b=1+1/(4K)$ the upper failure proportion from **all** primes through $T^b$ is at most

$$
\Delta+\frac K2\log(b/a). \tag{3}
$$

For any fixed $L$ this is below $3/8$ for a sufficiently large fixed $D$. This is a positive all-site truncated result on the product-weighted family. Its threshold exceeds the individual coordinates by a fixed power. Relative to the scalar $z\asymp T^{40}$, that threshold is only $z^{b/40+o(1)}$.

## Large prime divisors still occur at all sites

For any fixed irreducible $H\in\mathbb Z[Z]$ of degree $d\ge1$ with $H(0)\ne0$, the same $r=40$ box satisfies

$$
\limsup_{T\to\infty}\Pr\big(P^+(|H(z)|)\le T^{5/2}\big)\le\frac{5}{2rd}. \tag{4}
$$

Write $Y=T^{5/2}$. At all regular primes $p\le Y$, apply (2) with $Q=p$. Since $U_p/T\le1$, the expected contribution of the first power to the logarithm of the $Y$-smooth part of $H(z)$ is bounded by $(1+o(1))\sum_{p\le Y}\rho_H(p)\log p/(p-1)=\log Y+o(\log Y)$ by the irreducible root mean. For $p\le T$, fix the first $r-1$ coordinates with product $A$. If $p\mid A$, a regular prime does not divide $H(Ax_r)$ because it misses $H(0)$. Otherwise simple lifting bounds the higher powers' contribution by a constant times

$$
\sum_{p\le T}\left(\frac{\log p}{p(p-1)}+\frac{\log T}{T}\right)=O(1).
$$

Here $v_p(H(z))\log p=O_{H,r}(\log T)$. Finitely many exceptional primes also cost $O(1)$ in expectation. For fixed $p$, the number of roots of separable $H$ modulo $p^j$ is bounded independently of $j$ by Hensel's lemma (away from small neighborhoods of the finitely many $p$-adic roots there are no sufficiently deep roots, and near each root the derivative has fixed valuation). If $v_p(A)>v_p(H(0))$ then $v_p(H(Ax_r))=v_p(H(0))$; otherwise the root count increases by at most $p^{v_p(H(0))}$. For $T<p\le Y$ the same divisor-multiplicity argument as above bounds the probability that any $p^2\mid H(z)$, summed over $p$, by $O_{r,H,\epsilon}(T^\epsilon(T^{-1}+Y/T^r))=o(1)$. Even counting the full logarithmic weight at each such incidence costs $o(\log T)$. Finally $\log|H(z)|=rd\log T+O_{H,r}(1)$ throughout the box. The smooth event needs all of this logarithm from the bounded expected contribution, proving (4).

In the Balog–Wooley construction choose an irreducible factor $H_i$ of $\Phi_{\gamma_i}(B_i Z^{D/\gamma_i})$. A root generates a field containing a primitive $\gamma_i$th root of unity, hence $d_i=\deg H_i\ge\varphi(\gamma_i)$. The constant term is nonzero. A lower limiting proportion at least $1-(5/(2r))\sum_i d_i^{-1}$ has a prime above $T^{5/2}$ at every site. These primes are pairwise distinct since the offsets differ by less than $L$. Combining (3) and (4), and choosing all $\gamma_i$ sufficiently large first, produces a positive proportion passing all primes through $T^b$ and simultaneously presenting **19 distinct primes above $T^{5/2}$** at width 19. Their carries remain unevaluated. The original bound $p\ll n^\epsilon$ is measured against $n\asymp T^{40D}$.

The scalar result (1) has the same separation at its own cutoff. For each irreducible $H_i$, the prime-power count in a scalar interval of length $T$ gives expected logarithm of the $T$-smooth part at most $\log T+O_{H_i}(1)$ by Sah's argument, so the upper proportion with $P^+(|H_i(z)|)\le T$ is at most $1/d_i$. The fraction having any divisor from $T<p\le cT\log T$ is at most $c+o(1)$ for that factor, by its mean root count one and at most one hit per residue. Thus the limiting loss from requiring all sites to have a prime **above** $cT\log T$ is at most $\sum_i d_i^{-1}+Lc$. Intersecting with (1) still gives positive lower proportion when $c=1/(8K)$ and the exponents are sufficiently large.

For an explicit width-19 choice take $D\ge10^8$ and $\varphi(\gamma_i)\ge304$ for every $i$. The construction permits both alongside any desired fixed smoothness exponent. Since $K\le38\sqrt D$ and $\log(1/a)\le3/D$, one has $K\log(1/a)<1/64$. Also $\Delta\le19(8+D^2)2^{-D/2}<1/64$ and $\sum_i d_i^{-1}\le1/16$. Equations (3) and (4) give lower limiting proportion **greater than $4/5$** of 40-tuples passing through $T^{1+1/(4K)}$ with every site having a prime above $T^{5/2}$. Equation (1) and the scalar large-prime estimate give lower limiting proportion **greater than $1/2$** of scalar inputs passing through $T\log T/(8K)$ with every site having a prime beyond that cutoff.
