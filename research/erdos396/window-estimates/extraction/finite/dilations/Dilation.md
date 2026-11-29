# What survives when a successful progression is divided by its step?

Write $C(n)=\binom{2n}{n}$, $G=\{n\ge1:n\mid C(n)\}$, and $D_L(t)=\prod_{j=0}^{L-1}(t-j)$. Every prescribed finite set of positive integers $S$ has infinitely many dilations $dS\subset G$. In particular a long arithmetic progression can consist entirely of genuine self-dividing integers even when its normalized consecutive sites all fail. This applies when its first term is an exact multiple of its step. Two elementary prime-pair constructions make the loss explicit.

## An exact 19-term example

Take $d=111\cdot1000003\cdot1099051=121995026983983$. Every term $46d,47d,\ldots,64d$ divides its own central binomial coefficient. Every normalized term $46,47,\ldots,64$ fails the same test. The two large factors are certified primes by trial division, and the remaining factors of each source term come from $111s$, $46\le s\le64$. Checking each prime by Kummer gives complete certificates. A smaller three-term example is $66,88,110$, which becomes $3,4,5$ on division by 22. [Standalone exact verifier](verify.py)

## Infinite constructions using two primes

**Any strict rational downscaling can lose a required prime.** Fix integers $a>b\ge1$. Take primes $p<q$ with $q/p=1+\epsilon$ and

$$\frac1{2a}<\epsilon<\frac1{2a-1}.$$

At $apq$ the $p^2$-level has fractional part $a\epsilon\in(1/2,1)$, and the $q^2$-level has fractional part $1-a\epsilon/(1+\epsilon)>1/2$. Both primes supply their required copy. For **every** $1\le b<a$, $b\epsilon<1/2$; the $p^2$-level at $bpq$ loses its carry. The $p$-level has zero remainder and $p^3>2bpq$ for all sufficiently large $p$. Thus $p$ certifies $bpq\notin G$ simultaneously for all smaller multipliers.

At $\ell^e\Vert a$ prescribe $p\equiv1\pmod{\ell^e}$ and $q\equiv-(a/\ell^e)^{-1}\pmod{\ell^e}$. The $e$ digits above the $e$ trailing zeros of $apq$ are $\ell-1$, supplying all $e$ copies. CRT combines the unit classes at the finitely many primes dividing $a$. The prime number theorem in fixed progressions supplies the large $p$ and $q$ and gives $\gg_a X/(\log X)^2$ distinct products $pq\le X$: choose $p$ in a fixed interval of positive length times $\sqrt X$ and $q/p$ in a fixed closed subinterval of the displayed open range, below the product cutoff. The ordering $p<q$ ensures distinct products. In particular $a$ can be the first successful multiplier for infinitely many squarefree semiprimes. [Montgomery and Vaughan, PNT in arithmetic progressions](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf)

**Every fixed finite template has many successful dilations.** Let $M=\max S$ and choose an integer $h\ge2$ so that $c=h(h+1)+1>2M$. Set $A=c+h+1$, $B=c-h$. The identity $AB=c^2+1$ gives, at $r_0=\sqrt{A/B}>1$,

$$c r_0=A\frac{c}{\sqrt{c^2+1}},\qquad c/r_0=B\frac{c}{\sqrt{c^2+1}}.$$

These numbers are strictly below their respective integers $A,B$ by less than $A/(2c^2)<1/c<1/(2M)$. By continuity the same strict bounds by $1/(2M)$ hold for both on an open interval $I$ about $r_0$, contained in $(1,\infty)$. Take $q/p\in I$ and $d=cpq$. For every $s\in S$ the fractional parts of $scq/p$ and $scp/q$ exceed $1/2$, so both large primes have a carry at the second level of $C(sd)$.

For each prime $\ell\mid c\prod_{s\in S}s$ choose $J$ with $\ell^J>cM$ and require $pq\equiv-1\pmod{\ell^{2J}}$. Specify $p\equiv1$ and $q\equiv-1$ at these powers. Since $0<cs<\ell^J$, the low $2J$ digits of $s c p q$ agree with those of $\ell^{2J}-cs$, whose upper $J$ digits all equal $\ell-1$. This supplies $v_\ell(cs)<J$ copies; take $p,q$ larger than every fixed coefficient. These checks exhaust the factors of $sd$. The same fixed-progression prime count gives $\gg_S X/(\log X)^2$ such scales $d\le X$. Choosing $S$ to be any integer interval yields bona fide successful arithmetic progressions with exactly the requested normalized sites. To impose an extra fixed $Q\mid d$, apply the statement to $QS$ and multiply the resulting scale by $Q$.

## Even a common spaced product does not transfer

Fix a finite $S$, $k=|S|$, and $Q=\prod_{s\in S}s$. There is a positive **lower** density of scales $d$ for which

$$\prod_{t\in S}(dt)\mid C(ds)\quad\text{for every }s\in S.$$

This stronger assertion uses the smooth restriction of the one-site Ford–Konyagin argument. For fixed $e$ and integer $u\ge2e$, among inputs $m\le X$ with $P^+(m)\le X^{1/u}$, the limiting failing fraction for $m^e\mid C(m)$ is at most $\delta_e(u)=(u+1)u^{e-1}2^{1-u}$. Indeed, conditional on a prime-size part $y$, let $v=\lfloor1/y\rfloor-1$. A prime fails with probability $2^{-v}\sum_{j<e}\binom vj\le (v+1)^{e-1}2^{-v}$. For $v\ge u-1$, $(v+2)(v+1)^{e-1}2^{-v}$ decreases, and $1/y<v+2$. Sum the resulting bound $\delta_e(u)y$ over parts. The joint restriction to $\max y\le 1/u$ follows by imposing that cutoff on the sampled primes in Section 5 of Ford–Konyagin and removing small primes using their Proposition 1. [Ford–Konyagin, Theorem 1 and Section 5](https://arxiv.org/html/1909.03903) · [Detailed restricted-law proof](../affine/SharedDivisor.md)

Let $t\le X$ be $X^{1/u}$-smooth. For each fixed $m=Qs$, $mt$ is $(mX)^{1/u}$-smooth for large $X$. Injection $t\mapsto mt$ bounds the exceptional count at that slope by $(m\rho(u)\delta_e(u)+o(1))X$, where $\rho(u)>0$ is the Dickman density. Choose $e=k+1$, then fixed $u$ with $\delta_e(u)\sum_sm<1/2$. The union bound leaves a lower density at least $\rho(u)/2$ of parameters $t$ with $(Qst)^e\mid C(Qst)$ for every $s$. For $d=Qt$, the desired product equals $Q d^k\mid d^{k+1}$, proving the claim. More generally any fixed power of the spaced product can be requested by increasing $e$.

For width 19 take the set $S=[2^T,2^T+32766]\cap\mathbb Z$ with $T\ge16$. Each $s=2^T+j$ has binary digit sum $1+s_2(j)\le15$, since the smallest integer with 15 ones is $32767$. But $v_2(D_{19}(s))\ge v_2(19!)=16$. Hence **every one of the 32,767 normalized endpoints fails ordinary width 19**. The preceding theorem gives integral steps for which the full spaced product divides the central coefficient of *every* source site in this same interval. At width $L$ with $v_2(L!)\ge2$ the corresponding block has $2^{v_2(L!)-1}-1$ sites. This binary argument supplies a finite gap at each width. The separate mixed-shift argument proves that gaps at every fixed width are unbounded. [Proof and explicit lower density](Gaps.md)

The remaining additive question is concrete. A purported theorem extracting an ordinary width-$L$ endpoint **inside the normalized template** of every length-$K$ successful aligned progression, even with the common-product premise, would imply a width-$L$ endpoint in *every* integer interval of length $K$ above the width. Conversely, that interval property would trivially give such an extraction. The gap theorem rules it out for every $K,L\ge1$. A proof using additional information about particular steps or a new endpoint outside the normalized interval would have different hypotheses. [Gap theorem](Gaps.md)
