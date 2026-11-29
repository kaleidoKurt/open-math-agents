# An independent check of the smooth middle site on an unbalanced box

Fix $g=165^t$, $t\ge2$. Write $x\asymp PQ$, $P\asymp_g x^{1/(g+1)}$, $Q\asymp_g x^{g/(g+1)}$. The prime variables $p,q$ lie in fixed positive-relative-length intervals at these two scales, and $z=2pq+1$. Under these hypotheses a positive relative fraction of the pairs has $P^+(z)\le x^{0.31}$. The lower bound on that fraction can be chosen independently of the **fixed** $g$ and box shape. The starting scale beyond which it holds may depend on both. As usual, adjust the reference parameter by a bounded factor or move the exponent down slightly when comparing the cutoff to $z^{0.31}$.

## Distribution input

Let $A$ count the pairs, so $A\asymp_g x/(\log x)^2$, and let $A_d$ count those with $d\mid z$. Write $G(d)=1/\phi(d)$ for odd $d$ and zero for even $d$. For every fixed $K,B$,

$$
\sum_{d\le x^{.51}}\tau(d)^K|A_d-A G(d)|\ll_{g,K,B} x(\log x)^{-B}.
$$

Apply Fouvry–Radziwiłł Corollary 1.1(i) with the long sequence the indicator of $2q$, the short sequence the indicator of primes $p$, and fixed progression residue $-1$. For odd moduli the factor 2 introduces no local loss. For even moduli both sides vanish using the exact coprime main term. All $g\ge27225$ satisfy the short-variable exponent bound since $17/36-(11/12)(.51)=17/3600$. The prime indicator is Siegel–Walfisz, including truncation to a fixed proportional interval. The extra coprimality parameter in their definition removes at most the number of its prime factors in the interval and is absorbed by its divisor weight, using the usual elementary split between small and large moduli. A bounded union of dyadic product cuts covers a rectangle. Replacing their coprime main term for odd moduli by $A/\phi(d)$ costs $O(A(\log x)^C/P)$ in weighted mean. Indeed for each fixed pair the discarded harmonically weighted moduli are divisible by $p$ or $q$. Finally Cauchy–Schwarz inserts $\tau(d)^K$ into the error using $|A_d-A G(d)|\ll x\tau(d)/d$ and standard divisor moments. This crude bound follows because the separated prime boxes give distinct $z$. This proof uses an unrestricted short prime, and does not automatically include a fixed congruence restriction on $p$. [Fouvry–Radziwiłł, Definition 1 and Corollary 1.1](https://arxiv.org/pdf/1811.08672#page=3)

## Divisor switching with bounded multiplicity

Take $a=.499,b=.501,\beta=.31,\lambda=.008$, and write $w=x^\eta$ for a sufficiently small fixed $\eta>0$. Count all pairs with an auxiliary divisor $d\mid z$, $x^a<d\le x^b$, and $P^-(d)>w$. Let $h=z/d$. Each pair contributes at most $2^{(1+o(1))/\eta}$ representations, since the product of the prime factors of $z$ greater than $w$, with multiplicity, is at most $z\ll_g x$. The complementary divisor ranges over $[c_gx^a,C_gx^b]$ since $a+b=1$. Enlarging to this interval in an upper bound affects the harmonic integrals by $o(1)$ for fixed $g,\eta$.

1. In units of $A$, total representation mass is $T_\eta+o(1)$, where $T_\eta=\eta^{-1}\int_a^b\omega(v/\eta)\,dv$. Indeed $G(d)=(1+o(1))/d$ uniformly for the rough divisors, and partial summation of Buchstab's rough-number estimate gives the integral. Thus $\eta T_\eta\to e^{-\gamma}(b-a)$ as $\eta\downarrow0$. [Pomerance–Thompson–Weingartner, equation (2.2)](https://math.dartmouth.edu/~carlp/practicalacta.pdf)

2. If $P^+(d)>x^\beta$, the large prime occurs once, since $b<2\beta$. In $d=rm$ the remaining $m$ is rough. The detached case $m=1$ contributes $\log(b/a)+o(1)$ in units of $A$. For $m>1$, partial summation of the same rough-number estimate and the prime reciprocal sum gives

$$
\frac1\eta\int_a^b\int_\beta^{v-\eta}\omega((v-t)/\eta)\frac{dt}{t}\,dv+o(1).
$$

Hence after dividing by $T_\eta$ this loss tends to $L=(b-a)^{-1}\int_a^b\log(v/\beta)\,dv$, by bounded convergence, in the order $x\to\infty$ then $\eta\downarrow0$.

3. If $P^+(h)>x^\beta$, switch to $h$ in the enlarged interval, keeping $d=z/h$ rough by an upper-bound sieve. Apply the one-dimensional fundamental lemma at level $x^\lambda$ to the divisibility of $z/h$ by odd primes up to $w$. For each odd $h$ its conditional local density is $1/(l-1)$ for $l\nmid h$, and $1/l$ for $l\mid h$, directly from $G(hl)/G(h)$. These local densities have a common dimension-one product bound independent of $h$. The relative main-term error goes to zero with $\lambda/\eta\to\infty$. The total sieve error is bounded by $\sum_{m\ll_g x^{b+\lambda}}\tau(m)|A_m-A G(m)|=o(A)$, as $b+\lambda=.509<.51$. The sieve acts only on the complementary divisor. Sieving $z$ itself would instead remove almost every pair.

   To evaluate the main term, put $V(w)=\prod_{2<l\le w}(1-1/(l-1))$, where products indexed by $l$ here and below run over primes. The summand including the conditional sieve product is $V(w) k_w(h)/h$ on odd $h$. Its local factor for $l\mid h$ is $(l-1)/(l-2)$ below $w$ and $l/(l-1)$ above. Replacing the second by the first changes the product by $1+o(1)$ uniformly in the given range. Write the resulting function as $k=1*v$ with $v$ squarefree-supported and $v(l)=1/(l-2)$ at odd primes. The absolutely convergent series $\sum_{e\ \text{odd}}v(e)/e$ gives the mean coefficient $C=\tfrac12\prod_{l>2}(1+1/[l(l-2)])$ on odd integers. Restricting to $P^+(h)>x^\beta$ multiplies the leading harmonic integral by $L$. To see this, write $h=rm$ with its unique large prime, replace $k(h)$ by $k(m)(1+o(1))$, and use the harmonic mean for $m$ followed by the prime reciprocal sum for $r$. The endpoint $m=1$ is $O(1)$ before multiplying by $V(w)$, and can be dropped here. The leading mass before the large-prime restriction is $V(w)C(b-a)\log x\sim e^{-\gamma}(b-a)/\eta$. The local identity $(1-1/(l-1))(1+1/[l(l-2)])=1-1/l$ and the odd-integer factor $1/2$ give the constant. Thus the upper bound for this loss also tends to $L$ relative to $T_\eta$.

The average $L=0.4780351343$ leaves $1-2L=0.0439297314$ of limiting **representation** mass. The conservative estimate $1-2\log(.501/.31)>0.03993$ suffices. Fix $\eta$ so the rough-number and upper-sieve errors leave more than 0.02 of $T_\eta$. Dividing by the representation bound gives, for example, a relative smooth-pair lower bound $c=0.01T_\eta 2^{-2/\eta}>0$ for all sufficiently large $x$. This constant is independent of the chosen fixed $g$. It can be much smaller than 0.02. The argument is a transfer of the balanced-divisor idea. Friedlander's original result concerns shifted primes, so its exponent alone cannot give a proportion on this semiprime family. [Baker–Harman, introduction and Friedlander reference](https://matwbn.icm.edu.pl/ksiazki/aa/aa83/aa8342.pdf)

## Comparison with the carry proof

I checked the full argument in the companion draft with $H=54g/25$ and $U=(.501,.999)$. Here $2(H|U|-g)^2/(Hg)=0.00530320593>1/200$. A fixed-frequency nonnegative polynomial majorant of the exceptional set exists because its boundary lies on finitely many coordinate hyperplanes and its volume is at most $e^{-g/200}$. The frequencies and coefficients can depend freely on fixed $g$. On a root progression, imposing the Selberg sieve divisor $d\le R^2<r$ leaves interval length $N\asymp_g Q/(rd)$ in the free variable. The degree-$g$ coefficient in any nonzero phase has denominator exactly $r^{j_*}$, including on the two signed roots, once $r$ exceeds all fixed frequencies. The upper denominator exponent is $.31H=.6696g$; the interval length exponent is greater than .689. The lower denominator is at least $x^{1/(100g)}$. Bourgain's bound therefore gives the stated $x^{-1/(250g^3)}$ power saving after absorbing $N^\epsilon$. The Selberg expansion contributes $R^2=x^{1/(5000g^3)}$, strictly inside that saving. Its error after summing over $r$ is $o_g(Q/\log Q)$. Its main term costs $O(g^3)$ from the sieve radius. Further summation costs $O(g(1+\log g))$ from the number of roots and the harmonic mass of the prime range. [Bourgain, Theorem 5](https://arxiv.org/pdf/1601.08173#page=5)

For $r\le x^{1/(100g)}$, after the repeated prime occurrences have been discarded for $r>B>2g$, simple-root lifting gives independent higher digits on ordinary residue classes. The central root uses $z/r$ a unit and the map $u\mapsto u^g$ on its lifts. At signed roots the derivative of the divided polynomial is a unit. There are at least $30g$ usable levels, whose individual high digits have probability at least .4. Brun–Titchmarsh costs a bounded factor on the prime variable and the dyadic reciprocal-prime sums convert the lower tail bound into $O(g e^{-c g})$. Repeated occurrences cost $O(g/B)$. For every fixed prime, equidistribution modulo each fixed prime power and the local inverse function argument give arbitrarily many carries on a set of measure one, including at 2; the finitely many roots or critical points have zero Haar measure. These steps keep the short prime free of arithmetic restrictions, exactly as required for the smoothness proof.

The resulting limiting exception is $O(g e^{-c g}+g^4(1+\log g)e^{-g/200})$ relative to the full rectangle. Both absolute-rate terms tend to zero while the smoothness lower bound above is independent of $g$. This proves the claimed simultaneous intersection for all sufficiently large fixed $165^t$. No particular first exponent follows from these estimates. The claims cover the entire central factor $z^g$, both parameter primes and the outside factors up through $x^{.31}$; the remaining large prime divisors of the outside factors are beyond this argument. The direct Friedlander chapter was not available in the publisher's displayed text; Baker–Harman's original paper and Lenstra–Pomerance's independent contextualization confirm the historical distinction. The transfer here was verified by the divisor counts above. [Lenstra–Pomerance, discussion before Theorem 5](https://math.dartmouth.edu/~carlp/aks06-2015.pdf)

## Independent extension for the signed sites

There is a stronger joint conclusion. Write $\theta=1/(g+1)$ and $\beta_*=1-2/(g+1)$. On a positive fraction of the same prime boxes the entire center passes, and **every prime divisor of either outside site up to $x^{\beta_*}$ passes**. The argument below also proves the slightly larger cutoff $x^{\beta_+}$ with $\beta_+=\beta_*+1/(g(\log g)^4)$. The exponent remains below one for every fixed sufficiently large $g$.

Set $L=\lceil(\log g)^2\rceil$ and $\beta_0=\beta_*-4L/g^2$. For $x^{.31}<r\le x^{\beta_+}$, the proportion with $r^2\mid X-1$ or $r^2\mid X+1$ tends to zero with fixed $g$. For a fixed $p$, each signed root has a unique lift modulo $r^2$, and summing the number of integer $q$ in these classes gives $O_g(Qx^{-.31}+x^{\beta_+})=o_g(Q/\log Q)$. In this range $r\ne p,q$ for large $x$.

On a simple signed root the level one carry at $X-2$ is automatic. It suffices to find one further level with $\{X/r^h\}\in(.501,.999)$. This positive-margin mark works at both shifts. Begin with $x^{.31}<r\le x^{\beta_0}$. Impose one root progression on $q$ and a sieve divisor $d\le R^2$ as in the draft, where $R=x^{1/(10000g^3)}$. Write $z=A+2prdn$, with $r\nmid A$. For a level $h=k+1$ with $g-L\le k\le g$, terms of degree at least $k+1$ in $z^g/r^{k+1}$ have integral coefficients. The coefficient of $n^k$ equals $\binom{g}{k}A^{g-k}(2pd)^k/r$, with denominator exactly $r$ for large $x$. In a nonzero combination of these coordinates the largest $k$ with nonzero frequency retains this denominator, because lower coordinates have only integral coefficients at that degree. Thus Bourgain's Theorem 5 applies with polynomial degree and coefficient index both $k$.

At the upper endpoint let $\Delta=1-\theta-\beta_0=1/(g+1)+4L/g^2$. The length of the free interval is $N\asymp_g Q/(rd)$. The exponent margin for its worst denominator term is

$$
  (g-L)\Delta-\beta_0
  =\frac{1-L}{g+1}+\frac{4L(g+1-L)}{g^2}>\frac{2L}{g}
$$

for all sufficiently large $g$, before subtracting at most $2g/(10000g^3)$ for $d$. Hence $rN^{-k}$, $N^{-1}$ and $r^{-1}$ give a common Weyl-bracket bound $\ll_g x^{-1/(2g)}$. The free-interval and sieve estimates in the draft therefore apply with room in their exponent budgets. The volume of the no-mark set is at most $.502^L$. Its nonnegative trigonometric-polynomial majorant can have mean at most $2(.502)^L$. The relative cost after summing primes and roots is $O(g^4(.502)^L)=o_g(1)$. Sieve errors are $o_g(1)$ first in $x$, since $R^2x^{\beta_0}=o_g(Q/\log Q)$.

For the narrow band $x^{\beta_0}<r\le x^{\beta_+}$ even all pairs with a signed root cost $o_g(1)$. The exponent gap to $Q=x^{1-\theta}$ is at least $1/(2g)$ for sufficiently large $g$, so Brun–Titchmarsh bounds the limiting relative frequency of any single reduced $q$-class modulo $r$ by $O(g/r)$, uniformly in the fixed prime-box sizes after letting $x$ grow. Because $g$ is odd the two signs give exactly $2\gcd(g,r-1)$ possible roots in $\mathbb F_r$. Nonunit $q$-classes can be omitted. The multiplicative group of a finite field is cyclic. Consequently fixed-progression Mertens, obtained by partial summation from PNT in progressions for each fixed $g$, yields

$$
\sum_{x^{\beta_0}<r\le x^{\beta_+}}\frac{\gcd(g,r-1)}{r}
=\sum_{e\mid g}\phi(e)\sum_{\substack{x^{\beta_0}<r\le x^{\beta_+}\\ r\equiv1\bmod e}}\frac1r
\longrightarrow \tau(g)\log(\beta_+/\beta_0).
$$

Here $\tau(g)=(t+1)^3=O((\log g)^3)$. The limiting discarded fraction is therefore
$$
 O\left(\tau(g)\frac{L}{g}+\frac{\tau(g)}{(\log g)^4}\right)=o_g(1).
$$
Take $g$ large after the common smoothness constant is fixed. The extra exclusions still leave a positive proportion. This proof does not furnish a usable numerical lower threshold on $t$.

At the natural scale $r\asymp x$, $r$ already exceeds the entire length of the $q$ interval for each fixed $p$, because $Q\asymp_g x^{1-\theta}$. There is then no growing sequence of $q$ in a single root class to which this Weyl or Brun–Titchmarsh argument applies. Nor does the vanishing transition-band estimate extend over the whole remaining range to $x$. A factor of $X\pm1$ can be much larger than $x$. Other deterministic certificates on certain nearly full cyclotomic factors may cover individual primes there; this audit gives no blanket conclusion for that range.

### The final manuscript's cutoff and deterministic overlap

The companion manuscript uses the simpler exponent $b=(g/(g+1))^2=\beta_*+1/(g+1)^2$, discards a terminal band of width $g^{-3/2}$, and takes $k\ge g-\lfloor\sqrt g/4\rfloor$ below that band. I checked these constants independently. With $u=g/(g+1)$, $s=u-b=g/(g+1)^2$, $gs=b$, the margin $k(u-b+g^{-3/2})-(b-g^{-3/2})$ exceeds $1/(2\sqrt g)$ for all sufficiently large $g$. The uniform Weyl saving still covers the sieve expansion. The unmarked tail costs $O(\tau(2g)/\sqrt g)=o(1)$. This clean exponent and the smaller optional improvements give the same distinction at the scale $x$.

Both elementary factors $z-1$ and $z+1$ are fully covered. The former is $2pq$. For $H=z+1$, the exact remainder $gH-\binom g2H^2$ of $X+1$ modulo $H^3$ is negative, of size $O_g(H^2)$, and unbounded in magnitude. At $r\mid H$, $r>H^{2/3+\epsilon}$, this remainder and its translate by $-3$ force the missing high carry. The thresholds overlap since $b>2/3+\epsilon$ at fixed suitable $\epsilon$ and $H\asymp x$. For all other cyclotomic factors I compared the manuscript's seven radical-dependent margin exponents to the earlier signed polynomial-remainder identities. Once $g$ is fixed, $z\to\infty$ is sufficient to preserve them. Already for $\Phi_3(z)=z^2+z+1$ and $\Phi_6(z)=z^2-z+1$, the known coverage leaves a possible gap from $x^b$ to about $x^{5/3+O(\epsilon)}$. No definite failure in that interval is claimed.
