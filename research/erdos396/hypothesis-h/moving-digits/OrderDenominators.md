# The exact congruence information in an actual cyclotomic divisor

Let $g$ be odd, $h\mid g$, $H=\Phi_{2h}$, and write $X^g+1=H^kQ+R$ by monic division. Let $z$ be an integer, $M\mid z^g+1$, $a>0$, $s=a(z^g+1)/M$, and $p\mid H(z)$ a prime outside $2agM$. This prime has $\operatorname{ord}_p z=2h$. Set $b=H(z)/p$. The level-$k$ test at a bounded shift $s+w$ uses
$$
 (s+w)/p^k = ab^kQ(z)/M + (aR(z)+Mw)/(Mp^k).
$$

**One-site order and multiplicity lemma.** The quotient phase modulo one is always $-aR(z)/M$ whenever for every $\ell^e\parallel M$ either $\ell^e\mid 2h$, or
$$
 v_\ell(g/h)\ge e+\lfloor\log_\ell(k-1)\rfloor.
$$
In the first case $p=1\bmod\ell^e$. In the second, put $Y=X^h+1$, $m=g/h$, and expand $X^g+1=1-(1-Y)^m$. The terms indexed by $j\ge k$ are divisible by $H^k$. For $1\le j<k$ with $j\le m$, the identity $j\binom mj=m\binom{m-1}{j-1}$ shows $v_\ell\binom mj\ge v_\ell(m)-\lfloor\log_\ell(k-1)\rfloor$. Monic division now shows $R=0\bmod\ell^e$ as a polynomial. Since $M\mid z^g+1$, both $b^kQ(z)$ and $H(z)^kQ(z)$ vanish modulo that prime power. CRT proves the claim. In particular any squarefree $M\mid g$ with prime factors at least $k$ works at every row. At an $\ell\mid M$ dividing $h$ the order fixes the prime's residue. At an $\ell\mid M$ coprime to $h$, the numerator becomes an $\ell$-th power modulo $\ell$ and the remainder vanishes.

**A rescued positive-remainder seed.** For $g=105$, $M=7$, $z=3\bmod7$ and $a=4\bmod7$, the following are the level, numerator of the universal phase modulo 7, remainder degree, and leading coefficient. All phases equal $-aR(3)\bmod7$.

| $h$ | $k$ | phase numerator | $\deg R$ | leading coefficient |
|---:|---:|---:|---:|---:|
| 1 | 3 | 0 | 2 | −5460 |
| 3 | 3 | 0 | 5 | −1785 |
| 5 | 3 | 0 | 10 | −210 |
| 7 | 2 | 5 | 7 | 15 |
| 15 | 3 | 0 | 23 | −378 |
| 21 | 3 | 0 | 35 | −30 |
| 35 | 2 | 5 | 35 | 3 |
| 105 | 2 | 6 | 95 | 3 |

The stand-alone verifier [check105.py](check105.py) checks exact reconstruction by multiplication and tests these integers. A zero baseline has a negative error for every sufficiently large $z$. A strict baseline survives any error tending to zero. Hence for each row every actual $p$ with $b^k=o(z^{k\varphi(h)-\deg R})$ supplies a higher carry throughout any fixed shift window. On the top row $H\sim z^{48}$ and $R\sim3z^{95}$ give the stronger $b\le c\sqrt z$ for any fixed $c<1/\sqrt{3a}$. The baseline is $6/7$. Here $H(3)=1\bmod7$; an unconstrained unit cofactor of residue 2 would move that phase to $3/7$, while the genuine order enforces $p=1\bmod7$. The intermediate cofactors still remain. This one-site example does not cover consecutive sites.

**All compatible prime classes really occur in a frozen many-site pencil.** For the standard private-prime construction, the irreducible row field has $K_0=\mathbb Q(\zeta_{2h})$, $K=K_0(\theta)$ with $\theta^m=\zeta_{2h}/B_i$, $m=D/\gamma_i$ odd and coprime to $2h$. We may choose $\theta=\eta u$, $\eta\in K_0$, $\eta^m=\zeta_{2h}$, $u>0$ and $u^m=1/B_i$. Set $E_1=K_0(\mu_m)$. The construction's private $\rho_i\nmid 2Dm$ is unramified in $E_1$, and the valuation of $1/B_i$ there is coprime to $m$. In $E_1(u)$ the ramification index at any extension of this place is therefore divisible by $m$. The defining binomial bounds the degree above by $m$. Thus $[E_1(u):E_1]=[K:K_0]=m$ and $K\cap E_1=K_0$. The normal extension $E_1(u)/K_0$ has an automorphism $\tau$ generating $\operatorname{Gal}(E_1(u)/E_1)$ by $u\mapsto\zeta_m u$. As $m$ and $2h$ are coprime, the automorphism inverting $\zeta_m$ exists over $K_0$ and extends while fixing $u$. Its commutator with $\tau$ is $\tau^{-2}$, still a generator. Therefore every abelian intermediate extension over $K_0$ inside $E_1(u)$ belongs to $E_1$; inside $K$ it equals $K_0$. For $m=1$ the statement holds directly.

For any modulus $n$, put $E=\mathbb Q(\mu_{\operatorname{lcm}(n,2h)})$. The result gives $K\cap E=K_0$, regardless of the support of $n$. Each $v\in(\mathbb Z/n)^\times$ with $v=1\bmod\gcd(n,2h)$ gives by CRT an automorphism of $E$ fixing $K_0$ and inducing $v$ on $\mu_n$. It extends to $EK$ while fixing $K$, and further to a finite normal closure over $\mathbb Q$. Chebotarev yields positive-density primes $p=v\bmod n$ with a Frobenius conjugate fixing a conjugate row root. Away from finitely many bad primes the row has a simple root modulo each such $p$, and CRT gives actual parameter values in any fixed arithmetic progression with that root. Lifting at $p^2$ can ensure a simple valuation. Conversely the cyclotomic order gives the stated congruence at every nonexceptional prime. This classifies prime congruence conditions obtainable on the full row; it does not put those primes above the parameter at the specially selected input.

**Criterion for a common level-two phase.** Freeze $z=z_0\bmod M$ and set $n=M/\gcd(M,a H(z_0)^2Q(z_0))$. If $n>1$, the reduced phase is $c p^{-2}/n$ with $c$ a unit modulo $n$. In the standard frozen pencil its possible values are exactly those with $p$ ranging over units $p=1\bmod\gcd(2h,n)$. These values cannot all fit the closed upper semicircle $[1/2,1]$ if $n$ violates both divisibilities
$$
       n\mid\operatorname{lcm}(8,3,5,h)\quad\text{or}\quad
       n\mid\operatorname{lcm}(8,3,7,h).
$$
For the 2-primary obstruction use the specific closed upper semicircle $[1/2,1]$ required for a carry: if $2^e\parallel n$, $e\ge4$, multiplying the 2-component of the unit by $1+2^{e-2}$ switches to the opposite phase. Neither endpoint can occur because the phase has reduced denominator $n>2$. An arbitrary closed semicircle could contain two antipodal endpoints, so the 2-primary statement specifically uses the carry semicircle.

For odd $\ell^e\parallel n$ with $e\ge2$ and $\ell^e\nmid h$, changing the last $\ell$-adic digit while preserving all other components yields a complete grid of $\ell$ points, which cannot fit a semicircle. For $e=1$ and $\ell\nmid2h$, the varying component is a translate of the quadratic residues or nonresidues modulo $\ell$, rescaled by $1/\ell$. For $\ell\ge11$ neither coset fits a semicircle. Its $(\ell-1)/2$ elements would occupy a block of at most $(\ell+1)/2$ consecutive slots, with at most one hole, forcing at least $(\ell-5)/2$ adjacent pairs. In a coset with quadratic character $\delta$, the actual number of pairs $x,x+1$ equals $(\ell-3-\delta(1+\chi(-1)))/4\le(\ell-1)/4$. Expand $(1+\delta\chi(x))(1+\delta\chi(x+1))$, exclude $0,-1$, and use $\sum_x\chi(x(x+1))=-1$, obtained by counting $y^2=x(x+1)$ via $(2x+1-2y)(2x+1+2y)=1$. The two bounds conflict at $\ell\ge11$. Finally the residues $1,2,4\bmod7$ and their negative each have a unique complementary gap exceeding half the circle. Their shortest containing arc has length $3/7$. The translations fitting one fixed semicircle form an interval of length $1/14$, but the two varying 5-components are at least $1/5$ apart. Thus 5 and 7 cannot both occur outside $h$.

When one of the divisibilities holds, all components except possibly this single 5 or 7 are fixed after squaring. Testing the resulting one, two, or three phases against the desired upper half is necessary and sufficient. This only classifies the baseline; the size and sign of the error $(aR+Mw)/(Mp^2)$ still matter. If $n=1$, the baseline is zero and the sign is essential. The many-site squarefree exponents are pairwise coprime, so a large odd denominator prime cannot be fixed by order at top rows of two sites. At a foreign site where $\ell\mid m_i$, the substitution turns the numerator and its row into $\ell$-th powers modulo $\ell$, leaving their relative multiplicity unchanged.
