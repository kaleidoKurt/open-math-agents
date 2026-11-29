# How many primes could prevent a long descending witness from giving a factorial square?

Suppose $K_s\to\infty$, $n_s\ge K_s$, and
$$ n_s(n_s-1)\cdots(n_s-K_s+1)\ \mid\ {2n_s\choose n_s} . $$
Such a sequence exists if Erdős #396 is true. Pass to a subsequence on which $n_s$ converges at every prime. An odd prime $p$ enters the set $E$ if its limit is $j_p+1/2$ for an integer $j_p\ge0$ and, eventually,
$$p\nmid {2(n_s-j_p-1)\choose n_s-j_p-1}.$$
One can first refine the subsequence so that these binomial valuations have limits in $\mathbf N\cup\{\infty\}$ at every prime. The offsets $j_p$ may differ at every prime.

Put
$$ d_-=\liminf_{Y\to\infty}\frac{\sum_{p\le Y,\ p\in E}1/p}{\log\log Y},
\qquad A=\sum_{h=1}^{\infty}2^{1-h}\log(1+1/h)=1.0156678457\ldots .$$
For each fixed $L$ with $L A d_-<1$, infinitely many $a$ satisfy $((a+L)!)^2\mid(2a)!$. In particular, **#396 implies #727 if just one such subsequence has $d_-=0$**. The condition allows $\sum_{p\in E}1/p$ to diverge and allows $E$ to contain every prime in arbitrarily long ranges. A counterexample to #727 at width $L$ would require $d_-\ge1/(LA)$ on *every* such subsequence of ordinary witnesses. For example the required fraction at width four would exceed $0.2461$.

## Counting the exceptional shifts

Call $t\ge L$ good if the fixed-shift local criterion in the [descending-to-square extraction proof](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/height/SubwindowExtraction.md) holds. Every good $t$ gives $a=n_s-t$ for all sufficiently large $s$. Write $B(T)=T^{-1}\#\{L\le t\le T:t\text{ is not good}\}$. We prove the stronger estimate

$$
\limsup_{Y\to\infty}\frac1{\log\log Y}
\left(\int_3^Y B(T)\frac{dT}{T\log T}
 -L A\sum_{\substack{p\le Y\\p\in E}}\frac1p\right)\le0. \tag{1}
$$

The local calculation gives the following uniform bounds in the shift count. Fixed primes contribute $o(1)$ to $B(T)$ and repeated prime powers do likewise, by first truncating at a large fixed prime. At remaining failures one of the $L$ odd factors is divisible by a prime $p\in E$ to the first power. At its coordinate, write $b=t-j_p-1=(p+2i-1)/2+pm$ for $1\le i\le L$. A failure forces all base-$p$ digits of $m$ to be at most $(p-1)/2$. The shift only shortens the interval $0\le m\le T/p$. Primes $T<p\le2T+2L$ cost $o(1)$.

Fix $H$ and $0<\eta<1/2$. For each $1\le h\le H$ restrict the band to $h+\eta\le\log T/\log p\le h+1-\eta$. Complete low-digit blocks of length $p^{h-1}$ and one end block give at most $(2^{1-h}+o(1))T/p$ failures per coordinate, uniformly on the trimmed band. At the edges use $T/p+O(1)$. Summed over all primes, their reciprocal mass is $O_H(\eta)+o(1)$ by Mertens' theorem. The total normalized endpoint error is $O_L(\pi(2T+2L)/T)$. For $h>H$, the same block count gives $O((2/3)^{h-1}T/p)$ even at the band endpoints. Prime harmonic mass on every such band is absolutely bounded; if its lower endpoint is below two the assertion follows directly, and otherwise its upper endpoint is at most the square of the lower. Including the $L$ coordinates therefore costs $O_L((2/3)^H)$ for this tail.

It follows, after extending the trimmed positive sums to the full bands, that

$$ B(T)\le L\sum_{h=1}^{H}2^{1-h}
\sum_{\substack{p\in E\\p^h\le T<p^{h+1}}}\frac1p
+ O_{L,H}(\eta)+O_L((2/3)^H)+o_{L,H,\eta}(1). $$

Integrate this inequality against $dT/(T\log T)$ from $3$ to $Y$. Each fixed $p,h$ appears on at most $[p^h,p^{h+1})$, an interval of measure exactly $\log(1+1/h)$ in this measure. Every contributing prime is at most $Y$. Divide by $\log\log Y$, let $Y\to\infty$ with the cutoffs fixed, then let $\eta\downarrow0$ and $H\to\infty$. This proves (1). The choice of subsequence and the offsets have been fixed throughout.

## What the estimate transfers

Choose $Y$ along the lower limit that defines $d_-$. From (1),
$$\liminf_{T\to\infty} B(T)\le L A d_- .$$
Consequently the good shifts have upper ordinary density at least $1-L A d_-$. If this number is positive there is a fixed good shift, and the cofinal source widths give infinitely many distinct endpoints for the required factorial square. When $d_-=0$, upper density one also gives good shifts in every fixed residue class and arbitrarily long prescribed finite sets of good shifts at once. Indeed, on a sequence of prefixes whose bad fraction vanishes, taking a finite union of translations of the bad set still costs $o(T)$. To put the resulting endpoints in a chosen residue class, use the eventual residue of $n_s$ at that fixed modulus.

More precisely (1) bounds the logarithmically weighted frequency of the bad shifts themselves, with weight $1/(t\log t)$. Interchanging the integral and the finite count replaces the coefficient of a shift $t$ by $\int_t^Y dT/(T^2\log T)$. Its difference from $1/(t\log t)$ is $O(1/(t\log^2t)+1/(Y\log Y))$. The summed errors are bounded, so the same normalized estimate holds for the weighted shift count.

The preceding extraction proof furnished a lower ordinary density bound using the **upper** natural density of $E$ among primes. Here the lower harmonic prime density suffices for existence. Neither estimate proves that ordinary witnesses of unbounded width exist or that their exceptional primes satisfy the new condition.
