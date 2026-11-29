# How large a period protects a positive fraction of endpoints?

Let \(C(n)=\binom{2n}{n}\), let \(D_H(n)=n(n-1)\cdots(n-H+1)\), and put \(\kappa_p(n)=v_p(C(n))\). Fix \(0<\lambda\le1\), let \(M=\lfloor\lambda H\rfloor\), and take \(H\) to infinity. We seek a periodic family on which one genuine width-\(H\) descending witness guarantees
\[
       n-j\mid C(n-j)\qquad(0\le j<M).
\]
The fraction of allowed residues matters. The estimates below quantify the cost of keeping a fixed positive fraction.

For a period \(P\), a residue \(r\) is **locally protective** if for every prime \(p\), every integer \(n\ge H\) with \(n\equiv r\bmod p^{v_p(P)}\) satisfies the implication
\[
  v_p(D_H(n))\le\kappa_p(n)
     \ \Longrightarrow\ 
  v_p(n-j)\le\kappa_p(n-j)\quad\text{for all }0\le j<M .
\]
Thus membership in a locally protective class and \(D_H(n)\mid C(n)\) imply the displayed divisibilities at the actual integer. Write \(g_{H,M}(P)\) for the fraction of locally protective residues and fix \(0<\delta<1\). Let \(P_*(H,M,\delta)\) be the least positive period with \(g_{H,M}(P)\ge\delta\).

**Theorem.** With natural logarithms,

| Fraction of the source interval to protect | Least logarithmic period |
| --- | --- |
| \(0<\lambda\le1/3\) | \(\log P_*=(4+o(1))M\) |
| \(1/3<\lambda\le1\) | \(\log P_*=\big((2\lambda-\max(1/2,1-\lambda))/\log 2+o(1)\big)H\log H\) |

Both upper bounds achieve \(g_{H,M}(P)\to1\). The lower bounds hold for every period meeting the definition, including a period with selected global classes that are specified jointly. The assertions about necessary period concern this prime-by-prime implication. They leave open whether the genuine all-prime descending test alone forces such an interval.

## A necessary crossing for a failed site

Suppose \(x=n-j\) fails at \(p\) despite the descending test at that prime. Put \(s=v_p(D_H(n))-v_p(x)+1\). The descending test and the deficit imply \(\kappa_p(n)-\kappa_p(x)\ge s\). The binary carry count is the digit sum, so \(\kappa_2(n)-\kappa_2(x)\le s_2(j)\le\lfloor\log_2 H\rfloor\). For \(H\ge6\) this is at most \(\lfloor H/2\rfloor-1\), whereas \(s\ge\lfloor H/2\rfloor\) for a multiple \(x\) of 2. Thus \(p\) is odd. At each level \(p^k\), the carry indicator is \(1_{2(x\bmod p^k)\ge p^k}\). If it increases between \(x\) and \(n\), some \(x<y\le n\) has \(p^k\mid2y-1\). Since \(p\mid x\), the positive integer \(2(y-x)-1\le2j-1\) is divisible by \(p\). At least \(s\) distinct levels must increase, so some \(k\ge s\) increases. At least \(\lfloor H/p\rfloor-1\) other multiples of \(p\) lie in the full window, and the bottom \(H-M\) sites alone contain at least \(\lfloor(H-M)/p\rfloor\) multiples distinct from \(x\). Hence we can use
\[
   d_p=\max\{\lfloor H/p\rfloor,\,1+\lfloor(H-M)/p\rfloor\}.
\]
For any \(e\le d_p\) a failure therefore puts \(n\) in one of at most \(M-1\) classes modulo \(p^e\), namely \(2(n-u)\equiv1\bmod p^e\) for \(0\le u<M-1\). The absence of such an anchor is sufficient however large the unspecified digits of \(n\) are. [Carry crossing lemma](https://github.com/kaleidoKurt/open-math-agents/blob/db44d071fa4f36899f5d02c21cd34c8d58c11556/research/erdos396/window-estimates/extraction/lean/AnchorCrossing.lean)

## An upper bound below and at one third

For odd \(p\le2M-3\), \(H\ge3M\) gives \(d_p\ge2\). Put \(Y=H/\sqrt{\log H}\). At \(p>Y\) choose \(e=2\). At \(p\le Y\) choose \(e=\lceil 2\log H/\log p\rceil\). For sufficiently large \(H\), \(\lfloor H/p\rfloor\log p\ge(H/2)(\log Y)/Y>2\log H\) throughout the latter range, since \((\log p)/p\) decreases for \(p\ge3\). Thus \(e\le d_p\) in both ranges. Use the product of these prime powers as the period and discard the indicated anchor classes at each prime. By the union bound the discarded fraction is at most
\[
    \frac{M\pi(Y)}{H^2}+M\sum_{p>Y}p^{-2}
       \ll \frac{M\pi(Y)}{H^2}+\frac{M}{Y\log Y}=o(1).
\]
Partial summation gives the bound for the reciprocal squares. The small primes cost at most \(2\log H\,\pi(Y)+\vartheta(Y)=o(H)\) in log period. The others cost at most \(2\vartheta(2M)=(4+o(1))M\) by the prime number theorem.

## A matching lower bound for positive fractions

By the Chinese remainder theorem the proportion of protective residues is a product of the individual protective fractions, provided the primes outside the period impose no restriction. Fix \(0<\varepsilon<1\). For any prime \(\varepsilon M<p<(2-\varepsilon)M\), choose an integer \(u\ge0\) so that \(j=(p+1)/2+u<\min(M,p)\). This gives at least \(c_\varepsilon p\) different classes \(j\bmod p\) for all sufficiently large \(H\). For each, take
\[
    n=(p^T+2u+1)/2,\qquad n-j=(p^T-p)/2 .
\]
The second integer has \(p\)-valuation one and zero carries at all levels for \(T\ge2\). At the first, \(\kappa_p(n)\to\infty\) while \(v_p(D_H(n))\) stabilizes: each \(2(n-i)=p^T+2u+1-2i\) has the eventually constant valuation of its fixed nonzero odd difference. Thus for large \(T\) the local descending test passes and the shifted site fails. In particular \(p\nmid P\) makes all classes fail, and \(v_p(P)=1\) discards at least \(c_\varepsilon\) of the classes modulo \(p\).

If the global fraction is at least \(\delta\), at most \(O_{\varepsilon,\delta}(1)\) of these primes can have exponent one. Summing twice the logs of all others gives
\[
     \log P\ \ge\ 2\big(\vartheta((2-\varepsilon)M)-\vartheta(\varepsilon M)\big)-O_{\varepsilon,\delta}(\log M)
                =(4-4\varepsilon+o(1))M .
\]
Let \(\varepsilon\) decrease to zero. This lower bound applies throughout \(0<\lambda\le1\).

## Why larger target fractions require more digits

Suppose \(\lambda>1/3\). Set \(s=\max(1/2,1-\lambda)\), \(b=2\lambda\). Choose a closed interval \([s',b']\) of positive length strictly inside \((s,b)\). There are \(N=(b'-s'+o(1))H/\log H\) primes \(p\) with \(p/H\) in this interval. At each choose
\[
       \max((p+1)/2,H-p)\ \le j<\min(M,p).
\]
The inequalities \(p/H>s\) and \(p/H<b\) give, with positive margins, \(H-p<p,\ H-p<M,\ p/2<M\). Thus the number of choices exceeds \(c p\), for a positive constant depending on the chosen interval. For \(n\equiv j\bmod p\), \(x=n-j\) is the unique multiple of \(p\) in the full \(H\)-term window. At exponent \(e=v_p(P)\ge2\), prescribe the first \(e-1\) digits of \(x/p\) in \([0,(p-1)/2]\), with its units digit positive. Complete the number with sufficiently high digits 0 or 1. This produces arbitrarily large \(x\) with \(v_p(x)=1\) and \(\kappa_p(x)=0\). Meanwhile the units digit \(j\) of \(n\) gives \(\kappa_p(n)\ge1=v_p(D_H(n))\). For \(e=1\) the same construction permits any of the chosen \(j\), and \(e=0\) is already impossible. Different \(j\) give disjoint bad classes. The fraction discarded at \(p\) is at least \(c'2^{-e}\), because the units of \(x/p\) have \((p-1)/2\) choices and each remaining visible digit has \((p+1)/2\) choices.

The CRT product bound yields \(\sum_p 2^{-e_p}=O(1)\) over these \(N\) primes, with the interval and \(\delta\) fixed. Convexity gives \(N2^{-\sum e_p/N}\le\sum 2^{-e_p}\). Their average exponent must therefore exceed \(\log_2 N-O(1)\). As \(\log p=\log H+O(1)\), these primes alone give a lower limit of \((b'-s')/\log 2\) for \(\log P/(H\log H)\). Letting the interval increase to \((s,b)\) gives the claimed coefficient.

## An upper bound for the whole window

Call an odd prime at most \(2M-3\) critical if \(p>\max(H/2,H-M)\). Exactly these primes have \(d_p=1\). At the other primes use the previous construction, with \(Y=H/\sqrt{\log H}\), exponent two above \(Y\), and \(\lceil2\log H/\log p\rceil\) below. Their combined logarithmic period is \(O(H)\), and they exclude a proportion \(o(1)\).

For each critical prime take \(e=1+\lceil\log_2 H\rceil\). For every \(x=n-j\) in the target window discard its residue if \(p^2\mid x\), or if \(p\mid x\) and every one of the \(e-1\) visible digits of \(x/p\) is at most \((p-1)/2\). Each remaining multiple of \(p\) has valuation one and a forced carry. For a uniformly chosen residue modulo \(p^e\), the fraction removed at \(p\) is at most
\[
      \frac M{p^2}+\frac M p\left(\frac{p+1}{2p}\right)^{e-1}=O(1/H).
\]
Here \(p>H/2\) and \((1+1/p)^{e-1}=1+o(1)\) uniformly. Summing over \(O(H/\log H)\) critical primes still gives \(o(1)\). By the prime number theorem their logarithmic period is
\[
       e\big(\vartheta(2M-3)-\vartheta(\max(H/2,H-M))\big)
          =\left(\frac{b-s}{\log2}+o(1)\right)H\log H .
\]
Adding the other primes gives the matching upper bound. In particular, protecting the entire source window has leading coefficient \(3/(2\log2)\).

## Relation to the original problem

At \(M=\lfloor H/3\rfloor\) this construction gives an explicit family of periods \(\exp((4/3+o(1))H)\) with permitted proportion tending to one. Finding one genuine ordinary width-\(H\) witness in its allowed classes for cofinally many \(H\) is equivalent to Erdős #727. Such witnesses give arbitrarily long self-dividing runs, which imply the exact factorial-square conjecture. [Run equivalence and earlier credits](https://github.com/kaleidoKurt/open-math-agents/blob/fcf33a369d6750e3c4af8606d5b7ec858cbbd55f/research/erdos396/aligned-runs/Equivalence.md)

Conversely let \(W_i(a)=\prod_{j=1}^i(a+j)\). Erdős #727 supplies \(a\) with \(W_T(a)^2\mid C(a)\) for arbitrarily large \(T\). For \(i\le T\), the recurrence \(W_i(a)C(a+i)=2^iC(a)\prod_{j=1}^i(2a+2j-1)\) gives \(W_i(a)\mid C(a+i)\). Every \(a+i\), \(H\le i\le T\), is a width-\(H\) descending witness. Taking \(T\) sufficiently large therefore meets any given nonempty periodic family. Producing the required genuine witnesses unconditionally remains open. [Formal catalogue statements and progression equivalence](https://github.com/kaleidoKurt/open-math-agents/blob/db44d071fa4f36899f5d02c21cd34c8d58c11556/research/erdos396/window-estimates/extraction/README.md) · [de la Vallée Poussin, prime number theorem](https://books.google.com/books/about/Recherches_analytiques_sur_la_th%C3%A9orie_d.html?id=7e0GAAAAYAAJ)

At the finite widths \(H=55,M=19\), a refined version of the anchor test admits approximately \(0.9705813430\) of the classes at its explicit period. For each odd \(p\le2M-3\) and \(0\le u<M-(p+1)/2\), put \(j_0=u+(p+1)/2\) and \(d_{p,u}=1+\lfloor j_0/p\rfloor+\lfloor(H-1-j_0)/p\rfloor\). Discard \(p^{d_{p,u}}\mid2(n-u)-1\). At a failed site \(j\equiv j_0\bmod p\), the last two floors count all other multiples of \(p\) in the full window, so this exponent is justified by the same crossing argument. The linked standard-library program eliminates overlapping classes at each prime and multiplies the exact allowed fractions. At \(H=100,M=19\) the result is \(0.9997048471\). [Integer calculation](moving/band.py)
