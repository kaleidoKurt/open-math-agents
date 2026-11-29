# The width-18 witness and its possible square-pencil extensions

Salofe's merged proof gives $N=70\,020\,105\,129\,170\,771\,310\,930\,252$ with $N^{\underline{18}}\mid\binom{2N}N$. It imports the registered split and Mathlib. The only premise of the resulting solution is the target's definition. The proof factors the full product, supplies Kummer positions for 85 distinct prime divisors and proves the needed larger primes by Lucas certificates. The single 1366-line file gives a numerical certificate. It supplies no parameter search or rule generating a further witness. The GitHub API metadata records merge at 05:31:59 UTC on November 29, 2026. [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/11cd62025d158145a46f731717d50b1e72cb9cc3/proofs/Erdos396.erdos_396.R1.H2.R1.H2.lean)

Here $24N-23=x_0^2$, $x_0=40\,993\,688\,820\,355$. For $P(i)=24i-23$, the seven offsets $i=1,2,3,6,8,13,16$ give $P(i)=r^2$ with $r=1,5,7,11,13,17,19$. Every member of this pencil has $n-i=(x-r)(x+r)/24$ at those offsets. Its complete width-18 success also uses the other eleven integer factorizations and all prime valuations. The certificate alone does not ensure those for a different $x$.

## A twelve-factor extension to length 19

The progression $120i+49$ has seven squares on $0\le i\le18$, at $i=0,1,2,4,11,15,18$. Combine it with $24i-23$ by solving $y^2=120n+49$, $x^2=24n-23$. This gives $y^2-5x^2=164$ and twelve split offsets
\[
 \{0,1,2,3,4,6,8,11,13,15,16,18\}.
\]
The seven remaining offsets are $5,7,9,10,12,14,17$. Neither individual linear polynomial nor the product of the two is a square at those seven offsets. On each of the twelve, $n-i$ is a product of two size-$O(\sqrt n)$ integers divided by $24$ or $120$. This gives balanced factors and leaves their Kummer carry tests to be checked. [González-Jiménez and Xarles, Table 2 and Theorem 1](https://arxiv.org/pdf/1301.5122#page=21)

All positive integral endpoints in this norm-164 family come from four rays. Starting at $(y,x)=(13,1),(17,5),(53,23),(97,43)$, iterate
\[
 (y,x)\longmapsto(9y+20x,4y+9x),\qquad n=(x^2+23)/24.
\]
For a positive solution with $x\ge52$, the inverse $(9y-20x,9x-4y)$ is positive and has smaller second coordinate: $9x>4y$ follows from $x^2>16\cdot164$, and $y>2x$. Checking $0\le x<52$ gives the four listed seeds and $(22,8),(38,16)$. The last two even seeds cannot give an integer $n$. The matrix preserves parity, and the equation modulo 3 forces $3\nmid xy$, so all four odd rays yield integers. For the other adjacent translation $x^2=24n-47$, the same seven-square second pencil instead gives norm $284$.
