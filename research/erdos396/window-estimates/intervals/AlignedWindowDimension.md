# Comparing three central-binomial conditions on arbitrary intervals

Fix $L\ge1$, $a\ge0$, $W=\prod_{i=1}^L(a+i)$, and $C_n=\binom{2n}{n}$. On this same start compare the events

* $S$, meaning $W^2\mid C_a$,
* $D$, meaning $W\mid C_{a+L}$,
* $G$, meaning $a+i\mid C_{a+i}$ for every $1\le i\le L$.

For every interval $I$ of $H\ge1$ nonnegative integers,
$$
\#\{a\in I:S,D,G\text{ differ}\}\le K_L H^{\beta_L},\qquad
\beta_L=\max_{p\le2L}\log_p\gamma_p<1.
$$
Here $\gamma_2=(1+\sqrt5)/2$ and $\gamma_p=(b+\sqrt{b^2+4p})/2$ for odd $p=2b+1$. A formula for $K_L$ appears below. The location of $I$ is arbitrary. The proof uses the previously derived exact count of single deficient sites. [One-site generating function and bounds](DeficientSites.md)

## Exact valuation near a multiple of a high prime power

Write $\kappa_p(m)=v_p(C_m)$. Put $e=\max_{1\le i\le L}v_p(a+i)$. When $p^e>2L$ there is a unique maximizing $i$. Write $a+i=p^e u$, $p\nmid u$, and put
$$
d_i=v_p((i-1)!(L-i)!),\qquad
\ell_i=\#\{h\ge1:2((-i)\bmod p^h)<p^h\}.
$$
The last set only involves $p^h\le 2i$. Then
$$
v_p(W)=e+d_i,\qquad
\kappa_p(a)=e-\ell_i+\kappa_p(u)-v_p(2),\qquad
\kappa_p(a+L)=\kappa_p(u)+\kappa_p(L-i).
$$
Other factors of $W$ have valuations $v_p(|j-i|)$. For the square base, the first $e$ Kummer tests see the residue $-i$ and give $e-\ell_i$ carries. Above these levels, put $q=p^h$. The two factorial quotients are $\lfloor(2u-1)/q\rfloor$ and $\lfloor(u-1)/q\rfloor$. Their contribution to the difference from $\kappa_p(u)$ is $2v_p(u)-v_p(2u)=-v_p(2)$. For the descending endpoint, the low block $L-i$ ends without an outgoing carry because $2(L-i)<p^e$. The pivot self-site has $\kappa_p(a+i)=\kappa_p(u)$.

For $p>2L$, if $p\mid W$, the high-pivot identities apply with $d_i=\ell_i=\kappa_p(L-i)=v_p(2)=0$. All three local conditions therefore reduce to $\kappa_p(u)\ge e$. If $p\nmid W$, all three pass. At every prime $S$ implies both $D$ and $G$: the factorial condition $((a+L)!)^2\mid(2a)!$ implies $((a+j)!)^2\mid(2a)!$ for $j\le L$. Following the factorial ratio from $a$ to $a+j$ gives $C_{a+j}=(C_a/W_j^2)\prod_{r=1}^{2j}(2a+r)$, where $W_j=(a+1)\cdots(a+j)$. The binomial quotient $C_a/W_j^2$ is an integer under $S$ and the even factors give a multiple of $W_j$. The same argument prime by prime proves local containment. A discrepancy therefore requires a failed square test at a prime $p\le2L$.

## A bound independent of the interval location

For a positive $m$ with $r=m\bmod p^w\ne0$, one has $v_p(m)=v_p(r)$ and $\kappa_p(m)\ge\kappa_p(r)$. All carry tests up to level $w$ coincide, and $r$ has none above $w$. Thus every deficient $m$ reduces to a deficient residue or zero. Choosing $w=\lceil\log_p H\rceil$, each residue occurs at most once in $I$. The one-site bound gives at most $(1+2\gamma_p)H^{\beta_p}$ deficient positive sites on any such interval, including $H=1$.

Let $E_p=\lfloor\log_p(2L)\rfloor$ and $D_p=2(\lfloor L/(p-1)\rfloor+E_p)$. If $p^e\le2L$, count multiples of each $p^h$ to get $v_p(W)\le\lfloor L/(p-1)\rfloor+E_p$. A square failure at $a>0$ sends $a$ injectively to the ordinary deficient site $p^{D_p}a$. For $p^e>2L$, square failure gives $\kappa_p(u)<e+2d_i+\ell_i+v_p(2)\le e+D_p$, so $p^{D_p}(a+i)$ is deficient. The images for each fixed shift lie in an interval of at most $p^{D_p}H$ integers. Accounting separately for $a=0$, a permissible constant is
$$
K_L=1+(L+1)\sum_{p\le2L}(1+2\gamma_p)\gamma_p^{D_p}.
$$

There is a version for growing $L$. Use the existing bound $\gamma_p\le5p/6$ and $\gamma_p^{D_p}\le(2L)^2\exp(2L\log p/(p-1))$. Write $c=\log(6/5)$. The elementary inequality $(\log p)^2\le p-1$ follows by integrating $1/x\le1/(2\sqrt{x-1})$ from 1. Thus, whenever $c\log H\ge2L$, the exceptional proportion is at most
$$
H^{-1}+(L+1)(2L)^3(1+4L)
\exp\!\left(\frac{2L-c\log H}{\log(2L)}\right).
$$
For every fixed $\delta>0$ this tends to zero uniformly over intervals with $H\ge\exp((2/c+\delta)L)$ as $L$ tends to infinity.

## Optimal interval scale for the primes up to $2L$

Let $S_{\rm loc},D_{\rm loc},G_{\rm loc}$ use the primes $p\le2L$. Natural logarithms are used for the exponential span. If $\log H/L$ stays strictly above $4\log2$, the proportion of $S_{\rm loc}$ successes tends to one uniformly in interval location. For $D_{\rm loc}$ the threshold is $2\log2$. On the initial interval $0\le a<H$, success tends to zero when $\log H/L$ stays strictly below its threshold. Thus both constants are sharp for uniform clearing. The event $G_{\rm loc}$ already has probability tending to one uniformly if $\log H/(\log(2L))^2\to\infty$, by the one-site bound and the union over $L$ positions and the primes through $2L$.

To clear growing primes, fix $c_0>0$ and suppose $\log H\ge c_0L$. Choose a fixed $P=P(c_0)$ such that
$$
\sup_{x>P}\frac{2(\log x)^2}{x-1} < \tfrac12 c_0\log(6/5).
$$
Using the preceding injection prime by prime, all square failures from $P<p\le2L$ cost at most
$$
(L+1)(2L)^3(1+4L)\exp\!\left(-\frac{c_0\log(6/5)L}{2\log(2L)}\right)+H^{-1}
$$
in proportion. This also bounds descending failures from those primes since local square success implies local descending success.

For each of the finitely many primes $p\le P$, put $d=\lfloor\log_p H\rfloor-\lceil L^{1/4}\rceil$. On any interval of $H$ integers, the distribution of the low $d$ digits of either endpoint $a$ or $a+L$ differs from the independent uniform digit distribution in total variation by at most $p^d/H$. Carries from these $d$ digits lower bound the full carry count. At odd $p$ the uniform-digit carry chain has conditional expectation
$$
\mathbb E[C_{j+1}\mid C_j]=\frac{p-1}{2p}+\frac{C_j}{p},\qquad C_0=0.
$$
Thus the total has mean $d/2-(1-p^{-d})/(2(p-1))$ and variance at most $d(p+1)/(4(p-1))$. Indeed $\operatorname{Cov}(C_j,C_{j+r})=p^{-r}\operatorname{Var}(C_j)$. For $p=2$ the total has distribution $\mathrm{Binomial}(d,1/2)$.

Uniformly in height and for each fixed $p$, $v_p(W)=L/(p-1)+O_{\mathbb P}(\log(2L))$. The lower bound follows from $L!\mid W$. For the upper bound use $v_p(W)\le L/(p-1)+\max_i v_p(a+i)$, and the union bound $L(p^{-k}+H^{-1})$ for that maximum to reach $k$, taking $k=\lceil3\log_p(2L)\rceil$. Thus a fixed prime clears whenever $\liminf\log H/L>4\log p/(p-1)$ for square and $>2\log p/(p-1)$ for descending. These thresholds strictly decrease as $p$ increases. On origin intervals with $d$ of order $L$, the remaining upper digits contribute at most $O(L^{1/4})$, including after shifting $a$ to $a+L$. At subexponential $H$, binary carry count is deterministically $O(\log(H+L))=o(L)$, while $v_2(W)\ge L-O(\log L)$. This proves the subcritical origin claims, by subsequences if $\log H/L$ oscillates.

Write $\Phi$ for the standard normal cumulative distribution function. For any fixed real $s$, on the initial interval
$$
\begin{aligned}
\log_2 H&=4L+s\sqrt L+o(\sqrt L)
&\Longrightarrow&&\Pr(S_{\rm loc})&\longrightarrow\Phi(s/2),\\
\log_2 H&=2L+s\sqrt L+o(\sqrt L)
&\Longrightarrow&&\Pr(D_{\rm loc})&\longrightarrow\Phi(s/\sqrt2).
\end{aligned}
$$
The binomial central limit theorem and $v_2(W)=L+o_{\mathbb P}(\sqrt L)$ give the two constants, without independence between the demand and the digits. All fixed odd primes have a strict margin, and the growing-prime error tends to zero. The starting point $a=0$ costs at most $1/H$.

For arbitrary translations the corresponding $\liminf$ bounds hold because upper digits only add carries. The origin realizes equality, so the infimum over interval positions tends to the same Gaussian. The supremum over interval positions equals one for every finite $L,H$. For each $p\le2L$ fix $d_p$ with $p^{d_p}>H+L$ and put $r_p=2Ld_p$. By CRT choose a positive $A$ with $A\equiv-p^{d_p}\bmod p^{d_p+r_p}$ for all these primes. For $0\le j\le H+L$, $A+j$ has $r_p$ prescribed upper digits equal to $p-1$, giving at least $r_p$ carries. For $1\le j\le H+L$ its valuation is $v_p(j)<d_p$, covering the full square demand of every window starting in $[A,A+H)$. These thresholds and probabilities pertain to the specified local tests. The common conditions for primes exceeding $2L$ can still fail.

## Origin proportion after imposing the remaining primes

When $L\asymp\log H$ tends to infinity, the common test for $p>2L$, and hence each of the three complete events, holds on at most $O(HL^{-1/50})$ starts $0\le a<H$. This upper bound uses an established short-interval theorem and is compatible with both positive densities at fixed widths and rare witnesses of growing width. [Matomäki and Radziwiłł, Theorem 1, pp. 1015–1016](https://annals.math.princeton.edu/2016/183-3/p06) and [author manuscript, Theorem 1](https://arxiv.org/pdf/1501.04585)

On $X\le a\le 2X$ with $X\ge\sqrt H/2$, let $y=\sqrt{6X}$, eventually $>2L$. If $p>y$ divides a site $a+i$, then $p^2>2(a+L)$ and the residue of $a+L$ modulo $p$ is $L-i<p/2$. Thus $\kappa_p(a+L)=0$ and the common large-prime condition fails. Any successful window has all $L$ sites $y$-smooth.

The completely multiplicative $f(m)=1_{P^+(m)\le y}$ has mean $1-\log2+o(1)$ on $[X,2X]$: each integer there has at most one prime factor $>y$, and counting its multiples costs $O(\pi(2X))=o(X)$ in aggregate. Mertens' theorem evaluates the reciprocal-prime main term. At a start with all $L$ sites smooth, $L^{-1}\sum_{a\le m\le a+L}f(m)\ge1$. Matomäki–Radziwiłł's Theorem 1 with $h=L,\ \delta=3/5<\log2$ bounds the proportion of these starts by
$$
O\!\left((\log L)^{1/3}L^{-3/125}+(\log X)^{-1/50}\right).
$$
The theorem's additive $O(\log\log L/\log L)$ tends to zero and its constants are uniform in $f$. Sum over dyadic blocks down to $\sqrt H$ and bound the remainder trivially. Since $\log X\asymp L$, the displayed bound is $O(L^{-1/50})$. Taking first $H\to\infty$ at fixed large $L$ similarly gives the common natural upper density bound $O_\eta((\log L)^{1/3}L^{-(\log2-\eta)/25})$ for every fixed $0<\eta<\log2$, by choosing $\delta=\log2-\eta$.

## Sharpness of the prime-by-prime comparison

For every $p\le2L$ the local $S$ versus $D$, and local $S$ versus $G$, disparity counts up to $X$ are of order $X^{\beta_p}$. Take the pivot $i=L$, let $d=v_p((L-1)!)$, and impose $\kappa_p(u)=e+d$ and sufficiently large $e$. Descending passes with equality, and the pivot self-site passes. For any other self-site $p^eu-h$, $1\le h<L$, the same low-block formula gives $\kappa_p(p^eu-h)=e-\ell_h+\kappa_p(u)-v_p(2)$, exceeding its fixed demand $v_p(h)$. The square fails because $d+\ell_L+v_p(2)>0$. For $p\le L-1$ use $d\ge1$. For odd $L\le p<2L$ the residue $(-L)\bmod p$ is below $p/2$. For $p=2$, $v_2(2)=1$.

To count that band put $x=p^e u<p^w$ and let $B_p(w)$ be the prior exact deficient count. For a fixed $t\ge0$, multiplying $x$ by $p^t$ identifies the sites with $\kappa_p(u)<e+t$ with deficient sites below $p^{w+t}$ having valuation at least $t$. Those omitted have boundedly many carries. Removing all $e$ below a fixed cutoff has the same type of error on this band. For odd $p$, at most $O_{p,L}(w^{O_L(1)}((p+1)/2)^w)$ words have a bounded number of carries: each digit larger than $(p-1)/2$ forces one. For binary this gives a polynomial in $w$, as $\kappa_2$ counts ones. Taking the count at $t=d+1$ minus the count at $t=d$ gives $B_p(w+d+1)-B_p(w+d)$ up to that lower-order error. The prior rational generating function has a simple positive dominant root and a strictly smaller secondary base, so the difference is asymptotic to a positive constant times $\gamma_p^w$. Bracketing by consecutive powers proves the claim. Other primes can mask a local disparity. A matching lower bound for the unrestricted global symmetric difference needs additional arithmetic information.

## Consequences for a population of witnesses

On any interval, more than $K_L H^{\beta_L}$ descending witnesses guarantee a square witness. The same applies to a population of true self-governor windows or starts passing the common test at every $p>2L$: any small-prime square failure is already in the exceptional count above. The events differ on at most the stated number even if the common large-prime test is included as a fourth event.

If at each fixed width there are intervals $H\to\infty$ with $\#D/H^{\beta_L}\to\infty$, the square and self populations are asymptotically equal to the descending population along those intervals. In particular a count $H^{1-o(1)}$ suffices. At unbounded widths this yields squares of unbounded length. A square of length $L+q-1$ starting at $a$ automatically supplies width $L$ squares at every one of $a,\ldots,a+q-1$, since $((a+j+L)!)^2\mid((a+L+q-1)!)^2\mid(2a)!\mid(2a+2j)!$. Thus prescribed residue classes are available. The registered seeded density statement requires positive natural upper density at each fixed width after its seed. A population with size $H^{1-o(1)}$ can have density zero, and the intervals here may be arbitrarily translated. [Registered seeded statement and equivalence](https://github.com/kaleidoKurt/open-math-agents/blob/fcf33a369d6750e3c4af8606d5b7ec858cbbd55f/research/erdos396/aligned-runs/Equivalence.md)

The companion verifier checks the exact high-pivot identities on 11,027 inputs including binary, both endpoints and long upper words, and checks the low-residue inclusion on 80 translated blocks. [Finite check](verify_window_dimensions.py)
