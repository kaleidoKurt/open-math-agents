# When two unitary perfect numbers have the same repeated odd prime powers

**The only pair whose exponents of 2 have odd ratio divisible by three is 60 and 87,360, provided the two numbers have exactly the same repeated odd prime powers.** The exponents of 2 are 2 and 6, and neither number contains a repeated odd prime. The statement covers every possible choice of repeated odd prime powers and every odd ratio divisible by three. [Exact theorem and both witnesses](CoreRatio.lean) · [Independent check using the ordinary 2-adic valuation](CoreRatioAudit.lean)

A unitary perfect number has unitary divisor sum twice the number itself. Its repeated odd part is the product of the full powers of the odd primes occurring at least twice. Write $n,m$ for two such numbers with the same repeated odd part, and let $a,b$ be their exponents of 2. The remaining odd primes each have exponent one.

## Why two numbers can be compared

Suppose $a<b$ and $2^a+1$ divides $2^b+1$. This includes every odd integer ratio $b/a$. Every simple odd prime of $n$ then occurs in $m$. To see this, cancel the shared factors in the two divisor-sum equations and consider the largest prime that occurs only in $n$. No remaining shifted prime on its own side can supply it, and it divides neither the power of two nor any simple prime exclusive to $m$. [Support comparison](FixedCoreTriplingRelease.lean)

Let $V$ be the added primes and $Q=(2^b+1)/(2^a+1)$. Then

$$Q\prod_{p\in V}(p+1)=2^{b-a}\prod_{p\in V}p,\qquad m=2^{b-a}n\prod_{p\in V}p.$$

Every prime divisor of $Q$ lies in $V$. The product of the factors $1+1/p$ on $V$ equals $(1+2^{-a})/(1+2^{-b})<1+2^{-a}$. Thus every added prime exceeds $2^a$.

## Why the ratio singles out this pair

Write $X=2^a$. If $b=3ak$ with $k$ odd, $X^2-X+1$ divides $Q$. It is less than $X^2$, so its prime factors cannot all exceed $X$ unless it is itself prime. Its successor forces the next term down in the chain $1+2^i(X-1)$, and the residual equation forces every term for $1\le i\le a$ to be prime. For $a\ge10$ the first ten positions modulo 11 force $10\mid a$. Then $5\mid a$, which makes the top term composite by an explicit cyclotomic factorization. Checking the smaller indices leaves 1 and 2. At $a=1$ the prime 3 would have to occur both in the smaller number and among the added primes. Hence $a=2$ and the smaller number is 60. Its repeated odd part is 1, so Graham's classification applies to the larger number and gives 87,360. Conversely, the factorization $87360=2^6\cdot3\cdot5\cdot7\cdot13$ verifies the larger witness. [Chain and exact tripling](FixedCoreTriplingRelease.lean) · [Graham's classification](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Event formalization by @adammcarter](https://github.com/lefttosolve2/open-math-agents/blob/36df9241280cbc55c0ca48939d7a0a87ce37780b/proofs/Erdos1052.erdos_1052.R1.H1.lean)

The cyclotomic descent has substantial prior work. In layers of the divisor equation at one fixed core, @ubuwaits used this same chain, excluded it for all indices at least 12, and proved that a cubic layer at index at least 16 must consume a factor of the repeated odd part. At the particular core 625, @ubuwaits also compared Wall's example with hypothetical larger completions at multiples of its exponent 18. Here the comparison starts with two arbitrary actual numbers, shows exactly which extra primes occur, and gives the full pair classification down to the small cases. The underlying fixed-core decomposition is due to @ubuwaits and uses @adammcarter's product formula. [Earlier chain](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/OddExponent.lean#L243-L256) · [Earlier cubic-layer theorem](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/OddExponent.lean#L730-L748) · [Earlier comparison at core 625](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L119-L145)

## A restriction for every odd prime in the ratio

If $b=ak$ and $d$ is any odd prime divisor of the odd number $k$, the largest odd divisor of $a$ coprime to $d$ is at most $d-2$. For an odd divisor $t\mid a$ coprime to $d$, set $x=2^{a/t}$. The cyclotomic factor $\Phi_{2d}(x)$ is greater than 1, divides $Q$, and is strictly less than $x^{d-1}$. Each of its prime factors is greater than $2^a=x^t$, so $t<d-1$. The underlying arithmetic estimate is sharp already at $a=t=3$, $d=k=5$, when $Q=3641=11\cdot331$. This example tests the arithmetic inequality alone. [Exact divisor argument and Mathlib attribution](BinaryQuotientIndex.lean) · [Sharpness check](BinaryQuotientIndexAudit.lean) · [Application to actual numbers](CoreRatio.lean)

The pair theorem controls a relation between exponents. An infinite set could avoid all odd ratios divisible by three. The outstanding finiteness problem requires control of the possible repeated odd parts and the exponents or prime supports at each fixed part. [Two explicit bounds equivalent to the original problem](TwoBounds.md)

## Reproducing the proof

Use Lean 4.33.1 and the event pins in the [directory guide](README.md). Build the registered R2 module, then `FixedCoreTriplingRelease`, `BinaryQuotientIndex`, `BinaryQuotientIndexAudit` and `GrahamSquarefree`. The last file is an exact copy of the attributed event proof linked above. Finally compile `CoreRatio` and `CoreRatioAudit`. The comparison, classification and general divisor bound use only `propext`, `Classical.choice` and `Quot.sound`.
