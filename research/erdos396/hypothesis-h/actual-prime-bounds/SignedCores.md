# Negative cyclotomic remainders in an unbounded family

Write $H_s(Y)=\Phi_{2s}(Y)$ for odd $s$, and $C(n)=\binom{2n}{n}$.
All exponents
$$
                     \gamma=3^a5^b11^c,\qquad a,b,c\ge1,
$$
have a negative-leading remainder at **every** factor $H_h$, $h\mid\gamma$. The remainder modulo $H_h^2$ works when $\operatorname{rad}(h)=165$. In the other cases the remainder modulo $H_h^3$ works. This gives actual carries for primes with growing complementary factors.

The same family has a limitation for consecutive divisibility. In an integral monomial construction at width 19, making every top factor admit a negative remainder requires a prime of more than 170,000 decimal digits among the exponents, even allowing repeated support across sites. The signed constants $-1,0,1,2$ have separate arithmetic behavior described below. The zero site's full contribution can be supplied unconditionally on a sequence of semiprime parameters. [Proof for the zero site](ZeroSite.md)

## Exact factor identities

For $h\mid\gamma$, put $s=\operatorname{rad}(h)$, $v=h/s$, $m=\gamma/h$, $Y=X^v$. Then $H_h(X)=H_s(Y)$. Indeed a complex number whose $v$-th power has order $2s$ must have order $2h$, since the prime factors of the odd integer $v$ already divide $s$. The degrees are $v\varphi(s)=\varphi(h)$. Euclidean digits based at $H_s(Y)$ remain Euclidean digits on putting $Y=X^v$.

Let $d_s=\varphi(s)$, $S_s=(Y^s+1)/H_s$. For $s$ a proper divisor of 165, $\deg S_s<d_s$. Since $m$ is odd,
$$
 Y^{sm}+1=1-(1-H_sS_s)^m.
$$
Its first two digits are $mS_s$ and $-\binom m2 U_s$, respectively, where $U_s=S_s^2\bmod H_s$. For these proper $s$, at least one prime of 165 is absent from $h$, so $m\ge3$. The exact leading data are below. At $s=165$, the displayed polynomial is $U_s=S_s\bmod H_s$; the first digit is $mU_s$, including when $m=1$.

| $s$ | $d_s$ | $\deg U_s$ | Leading coefficient of $U_s$ | Allowed simple-prime cofactor exponent, strictly below |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 1 | $1/3$ |
| 3 | 2 | 1 | 3 | $1/6$ |
| 5 | 4 | 2 | 1 | $1/6$ |
| 11 | 10 | 2 | 1 | $4/15$ |
| 15 | 8 | 7 | 18 | $1/24$ |
| 33 | 20 | 15 | 3 | $1/12$ |
| 55 | 40 | 30 | 1 | $1/12$ |
| 165 | 80 | 79 | $-1$ | $1/160$ |

The checker constructs $H_s$ from $Y^s+1=\prod_{j\mid s}H_j$ and checks the reconstruction in every division. There is no search over $a,b,c$. [Rational and integer checks](cores.py)

For $s<165$ the actual remainder modulo $H_s^3$ is
$$
 R=mH_sS_s-\binom m2 H_s^2 U_s.
$$
For $s=165$ the remainder modulo $H_s^2$ is $R=mH_sU_s$. Both are negative for all sufficiently large $Y$, uniformly in all admissible $m$. In the first case $m/\binom m2\le1$, and $H_sU_s$ has higher degree than $S_s$. Write $k=3$ or $2$ according to the two cases. Uniformly for large $Y$,
$$
          |R|/H_s(Y)^k\ \ll\ m^{k-1}Y^{-(d_s-\deg U_s)}. \tag{1}
$$

If $H_s(Y)=bp$ with $p$ prime and $b>0$, then $p^k$ divides $H_s^k$. For fixed positive $a_0$ and fixed bounded integer $w$, the residue of $a_0(X^\gamma+1)+w$ modulo $p^k$ is represented by $a_0R+w$. Whenever $|a_0R+w|<p^k/2$ and this representative is negative, doubling has a carry at level $k$. For fixed $\gamma$ and any $\eta>0$, this holds for all large $X$ whenever
$$
 b\le H_h(X)^{(d_s-\deg U_s)/(kd_s)-\eta}.
$$
In particular a simple prime above $H_h(X)^{159/160+\eta}$ passes. Uniformly for $\gamma\le X^{1/4}$ and $p>H_h(X)^{319/320}$, (1) gives the same conclusion. Indeed $b<H_s^{1/320}$, $Y\ge X$, and the error exponents, relative to $Y$, are at most $1/2+120/320-1=-1/8$ for proper supports and $1/4+160/320-1=-1/4$ for the full support. These primes occur to exponent one in $H_h(X)$. For large $X$ they exceed $2a_0\gamma$, so separability of $Z^\gamma+1$ modulo $p$ excludes every other factor of that same site. At a fixed negative shift $w$ from the site there is also a carry at level one. The proof leaves the primes at or below the near-full-factor threshold untreated.

## A propagation criterion and a counterfamily

Here is the general fixed-support argument. For fixed odd squarefree $s>1$, put $H=H_s$, $S=(Y^s+1)/H$, $d=\varphi(s)$. For every sufficiently large odd $m$, some fixed digit of $Y^{sm}+1$ is negative-leading. To see this, interpolation shows that the coefficient of $Y^{d-1}$ in $S^j\bmod H$ equals
$$
       T_j=\sum_{H(\zeta)=0} S(\zeta)^j/H'(\zeta).
$$
This expression extends to negative $j$, as $S(\zeta)=-s/(\zeta H'(\zeta))\ne0$. In particular $T_{-1}=-\mu(2s)/s\ne0$. On the unit circle $H(e^{i\theta})=e^{id\theta/2}v(\theta)$ for a real $v$, so the phases of $S(\zeta)$ are of the form $\pm i\zeta^{-d/2}$. They have finite order and none is real, since $4\nmid 2s$. Group the real sequence $(-1)^{j+1}T_j$ by the radii $|S(\zeta)|$. Each radius multiplies a real periodic function of $j$ of mean zero. At least one such function is nonzero, by $T_{-1}\ne0$. On some residue class the largest-radius nonzero function is strictly negative, and the smaller radii are negligible as $j$ grows. Choose any sufficiently large positive $j$ in that class. In the digit multiplying $H^j$ of $1-(1-HS)^m$, the coefficient of $Y^{d-1}$ is a polynomial in $m$ of degree $j$ whose leading coefficient is $(-1)^{j+1}T_j/j!<0$. This proves the claim. The case $s=1$ follows from the ordinary binomial expansion.

Consequently any squarefree odd $g>1$ with $S_g\bmod H_g$ negative-leading supplies an entire support: for all sufficiently large $t$, every row $h\mid g^t$ has a negative digit in $X^{g^t}+1$. For $\operatorname{rad}(h)=g$ the first digit is a positive multiple of the given one. For $s=\operatorname{rad}(h)<g$, the multiplier $g^t/h$ exceeds or equals the $t$-th power of an absent prime. Apply the preceding result simultaneously at the finitely many $s$.

One easily checked sufficient test for such a core is
$$
 [X^{g-2\varphi(g)+1}]S_g^2<0.
$$
In fact this coefficient equals $[X^{d-1}](S_g\bmod H_g)$. By interpolation and the derivative identity this last quantity is $-g^{-1}\sum_\zeta\zeta S_g(\zeta)^2$. Extend to all roots of $X^g=-1$, since $S_g$ vanishes at the other roots. Summing the roots extracts $[X^{g-1}]S_g^2$, and reciprocity gives the claimed low index. A negative first digit with a still lower actual degree can also suffice.

For a new prime $q\nmid 2s$, $H_{sq}(X)=H_s(X^q)/H_s(X)$. A digit $D_j(X)$ at $H_s$ becomes $D_j(X^q)H_s(X)^j$ at $H_{sq}$ without any reduction when $q>(j+1)\varphi(s)$. To read a specified digit $j$, apply the bound to all lower levels also. This proves sign inheritance. It also gives arbitrarily large *squarefree* adverse exponents even under $\varphi(\gamma)<\gamma/2$. For the top row at 105 the only nonzero digits at $H_{105}$ have (degree, leading coefficient) $(47,3)$ and $(9,1)$. Thus for every prime $q>144$, the top row of $105q$ has no negative digit at any level. Conversely one positively verified all-signed core, extended by sufficiently large primes, always retains its original prime support.

## How many different cores a consecutive window requires

Suppose $A=a_i B_i^{\gamma_i}$ with $a_i=c+i>0$, $1\le i\le L$, $A>0$ rational, $B_i>0$ rational, all $\gamma_i$ odd. At a prime $p\mid\gamma_i$, the valuations of $a_i$ at **every** prime are fixed modulo $p$ by $A$. Thus all $a_i$ tagged by $p$ have the same $p$-free part and are of the form $b u_i^p$ for a single positive integer $b$. The shortest interval containing $k$ distinct positive $p$-th powers has width $k^p-1$. At most $\lfloor L^{1/p}\rfloor$ rows share $p$. Adjacent positive coefficients cannot share an exponent prime. A fixed finite library whose exponents all meet a fixed finite set $S$ of odd primes can cover at most $\sum_{p\in S}\lfloor L^{1/p}\rfloor=O_S(L^{1/3})$ positions.

Each negative **top** row requires $\gamma_i>2\varphi(\gamma_i)$. Otherwise the quotient $(X^{\gamma_i}+1)/H_{\gamma_i}$ already has degree below $\deg H_{\gamma_i}$ and has positive leading coefficient. No later digit can be negative. Equality cannot occur for odd $\gamma_i$. Thus, if $P$ is the largest prime in all exponents, a necessary condition is
$$
 2^L<
 \prod_{\substack{3\le p\le P\\p\ {\rm prime}}}\frac{p}{p-1}
 \prod_{\substack{3\le p\le\log_2 L\\p\ {\rm prime}}}
       \left(\frac{p}{p-1}\right)^{\lfloor L^{1/p}\rfloor-1}. \tag{2}
$$
At $L=19$ only 3 can occur twice. The two coefficients would have to be $(1,8)$ or $(2,16)$, because the next shortest gap between distinct positive cubes is 19. If the smallest coefficient is at least 3, all exponent supports are pairwise disjoint.

Rosser–Schoenfeld (3.29) bounds the product over **all** $p\le P$, for $P\ge286$, by $e^{\gamma_{\rm E}}(\log P+1/(2\log P))$. Divide by two to exclude 2. For $P<286$ even the telescoping product over all integers up to 285 contradicts (2) at $L=19$. Using $e^{\gamma_{\rm E}}<1.782$ and $\log10<2.303$ in (2) gives $P>10^{170000}$, or $P>10^{255000}$ with disjoint supports. The checker verifies the finite inequalities using $\gamma_{\rm E}<H_{2000}-\log2000$ and rational Taylor bounds for the exponential. This obstructs an explicit search for a width-19 set of such exponents; it does not disprove their abstract existence. [Rosser–Schoenfeld, Theorem 8, equation (3.29)](https://doi.org/10.1215/ijm/1255631807) · [Exact constants](cores.py)

## Signed coefficients and the negative real root

For signed $a_i\ne0$ and odd exponents, the same congruence restriction applies to the prime valuations of $|a_i|$. Opposite signs with the same absolute value can share an exponent. In the window $-1,0,1,2$, the $-1$ and $1$ rows can therefore share the $3,5,11$ support. The $2$ row shares no exponent prime with either, by the valuation at 2. The zero row has prime divisors belonging to $A t^D$ itself. [Its actual prime supply on semiprime parameters](ZeroSite.md)

The sign change creates an irreducible adverse factor for the $-1$ row at **every** positive integral $A,D$. Put $\ell=\gcd(D,\{v_r(A):r\mid A\})$, taking $\ell=D$ if $A=1$, then $B=A^{1/\ell}$, $e=D/\ell$. The polynomial $H(t)=B t^e-1$ is irreducible over $\mathbb Q$. Its positive root $\alpha=B^{-1/e}$ has conjugates of common absolute value $\alpha$. If the minimal polynomial has degree $d$, then $B^{-d/e}=|N_{\mathbb Q(\alpha)/\mathbb Q}(\alpha)|$ is rational, so $e\mid d\,v_r(B)$ for each $r\mid B$. Their joint gcd with $e$ is 1, giving $e\mid d$ and $d=e$. For $A=1$, $e=1$ directly.

The exact identity
$$
                 A t^D-1=(1+H(t))^\ell-1
$$
has only positive coefficients in $H$. If $H(t)=b p^v$ with $b$ bounded and $p$ a sufficiently large prime, each coefficient $\binom{\ell}{j}b^j$ is less than $p/2$. All base-$p$ digits of the site are below $p/2$. This genuine prime divisor has no carries. When $e=1$ these inputs occur infinitely often: take $p\equiv-1\bmod B$ and $t=(p+1)/B$. In particular $t=p+1$ works for $A=1$ with any $D$. If $e>1$, infinitude of near-prime values of $H$ is not assumed. The irreducible adverse factor remains after factoring every available binomial power.

Thus the zero row is tractable on an explicit two-prime family, and the positive unit row has the near-full-factor theorem above if its exponent uses the $165$ support. For the symmetric pair there is a separate diagonal parameter choice with $A=1$: $z=1+2^\gamma$, $\gamma=165^t$. This handles the real-root binomial $z-1$ and its growing valuation at 2, and gives a common near-full-factor cutoff on both signed sites. It leaves intermediate odd primes and the odd divisors of the middle site, and the $2$ row still requires its own exponent support or another construction. [Actual divisibilities on the symmetric diagonal](Symmetric.md)
