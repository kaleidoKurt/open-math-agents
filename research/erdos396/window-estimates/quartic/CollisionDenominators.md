# Which primes can remain at an ordinary factorial witness?

Let $C_N=\binom{2N}{N}$, and let $D(n,K)$ be the reduced denominator of $(2n)!/((n+K)!)^2$. Call $N\ge W$ an ordinary width-$W$ witness when $N(N-1)\cdots(N-W+1)\mid C_N$. The existence of one such witness for every $W$ is Erdős 396. Erdős 727 asks for infinitely many $n$ with $D(n,L)=1$ at each fixed $L\ge2$.

Here are three consequences, valid without a bound on the size of $N$.

* If $W\ge3K$, the integer $D(N-K,K)$ divides an explicit integer depending only on $K$. We compute the smallest possible such multiplier when the ordinary hypothesis is used one prime at a time.
* At cofinal $K$, one ordinary width-$3K$ witness suffices for Erdős 727 if its collision primes $E$, defined below, satisfy $\sum_{p\in E}\log p/(p-1)=o(\log K)$. This allows on the order of $K/\log K$ collision primes near $K$. Existence of witnesses meeting this condition remains open.
* If width four has only finitely many exact starts, every sufficiently large width-$W$ ordinary witness belongs to one of $\exp(O(W))$ explicit arithmetic progressions. Each progression has modulus at least $\exp((0.03997613-o(1))W\log W)$. The argument also bounds the count in any translated interval, before a complete residue period has elapsed.

These results use the factorial-window denominator theorem, the single-witness transfer, and the subwindow work of GlobalARB and mattdorman. [Denominator packing and the width-four constant](SparsePrimeCorrections.md) · [Ordinary-witness transfer](https://github.com/kaleidoKurt/open-math-agents/blob/43deaf56981216667ccce4224d118835006a6831/research/erdos396/window-estimates/extraction/finite/CofinalResidues.md)

## A pointwise bound and its sharpness

Write $m=N-K$, $V=\prod_{0\le i<K}(N-i)$, $O=\prod_{0\le j<K}(2N-2j-1)$, and $r=W-K$. We assume $K\ge1$, $W\ge3K$. For a prime $p$, let $d_p=v_pD(m,K)=(2v_pV-v_pC_m)_+$. The recurrence $V C_N=2^K O C_m$ and $r!V\mid C_N$ give
$$
 d_p\le \bigl(v_p(2^K O)-v_p(r!)\bigr)_+ .
$$
The power of two is always covered, since $v_2(r!)\ge K$. At each odd $p$ set $b_p=v_p(r!)-v_p((K-1)!)$. In the consecutive progression of odd numbers in $O$, choose an entry of largest $p$-adic order, say $2N-2j-1$. The sum of the other orders is at most $v_p((K-1)!)$. Indeed the $i$-th remaining order is at most $v_p(|i-j|)$, and $j!(K-1-j)!\mid(K-1)!$. Whenever $d_p>0$ we therefore have
$$
                p^{b_p+d_p}\mid 2N-2j-1.                                      \tag{1}
$$
Such a prime also divides some $N-i$ with $0\le i<K$. Consequently $p\le2K-1$, by subtracting these two congruences. Write $E=E(N;W,K)$ for all odd primes with a pair $i,j<K$ meeting $N\equiv i\pmod p$ and $2N\equiv2j+1\pmod{p^{b_p+1}}$. The collision set may contain primes whose factorial tests pass.

One has $p^{b_p+1}>2K-1$ for odd $p\le2K-1$. To see this, put $t=\lfloor\log_p(2K-1)\rfloor$. If $p^t\le K$, some multiple of $p^t$ occurs among $K,\ldots,2K$. If $p^t>K$, that very power occurs there. In both cases $b_p\ge t$. For a deficient prime, (1) consequently gives exact equality
$$
       v_p(N-i)=v_p(|2j+1-2i|)\qquad (0\le i<K).                             \tag{2}
$$
In particular all deficit valuations have an upper bound independent of $N$.

There is a useful improvement from Kummer's theorem. Put $s=K-j-1$, $a=j+1$. At every odd prime power $P\mid p^{b_p+1}$, the residues of $m$ and $s$ sum to $(P-1)/2$ modulo $P$. Reflection about this residue preserves each of the lower and upper halves of $0,\ldots,P-1$: if $0\le x\le(P-1)/2$, its image is $(P-1)/2-x$, and otherwise the image is $P+(P-1)/2-x$. Doubling $m$ and doubling $s$ thus have the same carry at these levels. Higher levels contribute no carries to $C_s$ since $2s< p^{b_p+1}$. It follows that $v_p C_m\ge v_p C_s$. Substituting (2) and simplifying the odd double factorials gives
$$
 d_p\le v_p\bigl(((2a-1)!!)^{2}(2K-2a)!\bigr).
$$
Accordingly $D(m,K)\mid M_K$, where $M_K$ is the odd part of the least common multiple of these integers over $1\le a\le K$.

For every odd prime $p$ this bound is attained in the **single-prime problem**, which requires the ordinary inequality only at $p$. Fix $a=j+1$ attaining the maximum and take $N=(p^h+2j+1)/2$ with $h$ large. All $W$ row valuations stabilize once $p^h>2W$, since each doubled row is congruent to a nonzero odd integer of magnitude at most $2W-1$. At every level $2j+1<p^i\le p^h$, $N\bmod p^i=(p^i+2j+1)/2$ gives a carry. Thus the ordinary inequality at this prime holds for all sufficiently large $h$. At $m=N-K=(p^h-1)/2-s$, reflection gives exactly the carries of $s$ through $h$, and there are no higher carries. Equality follows at the selected prime. Simultaneous ordinary success at all primes is an additional requirement.

The bound is sharp even with the full ordinary condition at $K=2$. Take $N=127132092690$. Its descending product of six consecutive integers divides $C_N$, yet $D(N-2,2)=9=M_2$. The ternary expansion of $N-2$ uses only 0 and 1, so doubling gives no carries, while $N(N-1)$ contains one factor of 3. The remaining primes all pass. The Lean certificate checks the exact descending product, its prime factors, all Kummer comparisons, and the reduced denominator. The Python verifier checks the same endpoint independently. [Lean certificate](FullCollision.lean) · [Independent replay](collision_denominators.py)

The odd part of $(2K)!$ divides $M_K$, by taking $a=K$. Also
$$
 M_K\mid \operatorname{oddpart}\bigl((2K)!\,\operatorname{lcm}(1,\ldots,2K)\bigr).
$$
Indeed the $p$-adic order of each entry is $v_p((2a)!(2K-2a)!)+v_p(C_a)$ for odd $p$. The factorial product divides $(2K)!$ and $C_a$ has at most $\lfloor\log_p(2K)\rfloor$ carries. Thus $\log M_K=2K\log K+O(K)$.

## The weight of the remaining collisions

For any fixed $j$, the $K$ odd integers in (2) include at most $K/p^t+1$ multiples of each odd $p^t$, and all have magnitude below $2K$. This bounds $v_pV\le K/(p-1)+\log(2K)/\log p$. Since $d_p\le2v_pV$, summing over just the actual denominator primes gives
$$
 \log D(m,K)\le 2K\!\sum_{p\mid D(m,K)}\frac{\log p}{p-1}+O(K)
              \le 2K\!\sum_{p\in E}\frac{\log p}{p-1}+O(K).                 \tag{3}
$$
Here $\pi(2K)\ll K/\log(2K)$ suffices. If the last weight is $o(\log K)$ along a sequence of genuine ordinary witnesses, the denominator packing theorem gives density one of exact width-$L$ subwindows for every fixed $L$. Conversely full squares of arbitrarily large width supply ordinary endpoints outside all the collisions at each fixed $K,W=3K$, as proved in the earlier residue theorem. For example, (3) permits **all** collision primes to lie in $[K^{1-o(1)},2K]$, by the weighted prime sum estimate, whatever their number or the depths of the collisions.

## How much of an interval the exceptional classes can occupy

Fix $W\ge3K\ge6$ and $Y>1$. Ordinary endpoints with $D(N-K,K)\ge Y$ lie in at most $\exp(O(K))$ residue classes, possibly of different moduli, each with modulus at least
$$
                        Y^{W/(2K)}\exp(-O(W)).                              \tag{4}
$$
All implied constants in (3) and (4) are absolute. A finite construction enumerates the contributing odd primes $p\le2K-1$, their indices $j<K$, and their positive exponents $d_p$ up to the corresponding bounds in $M_K$. Keep the choices with $\prod p^{d_p}\ge Y$ and use (1) to specify one class modulo $M=\prod p^{b_p+d_p}$. One may discard inconsistent row congruences. Each $d_p=O(K)$, by (2), so all choices together number at most $(1+O(K^2))^{\pi(2K)}=\exp(O(K))$.

Legendre's formula gives $b_p=(W-2K+1)/(p-1)+O(\log W/\log p)$. Hence
$$
 \log M\ge \log D+(W-2K)\sum_{p\mid D}\frac{\log p}{p-1}-O(W)
              \ge \frac W{2K}\log D-O(W).
$$
For enumerated choices the same argument uses $D'=\prod p^{d_p}$ and the individual bounds $d_p\le 2K/(p-1)+2\log(2K)/\log p$ implied by the entries of $M_K$ via (2). The sum of the Legendre errors is $O(\pi(2K)\log W)=O(W)$. Keeping the actual $d_p$ in the exponent of (1) accounts for the factor $W/(2K)$. In any interval of $H$ consecutive integers the count is therefore at most
$$
           \exp(O(K))\bigl(1+H\exp(O(W))Y^{-W/(2K)}\bigr).
$$

If there are only finitely many exact width-$L$ starts, the previous packing theorem gives $\log D(n,K)\ge(c_L-o(1))K\log K$ uniformly in $n$. In its notation $c_L=\int_0^{\beta_L}2^{1-\lfloor1/u\rfloor}\,du$. Take $K=\lfloor W/3\rfloor$ in (4). Then all ordinary width-$W$ endpoints lie in $\exp(O(W))$ classes with individual moduli $\ge\exp((c_L/2-o(1))W\log W)$. At $L=4$ one has $c_4/2>0.03997613$. Alternatively take $K=\lfloor W^t\rfloor$ for fixed $0<t<1$: only $\exp(O(W^t))$ classes are needed, with coefficient $tc_L/2$ in the modulus exponent. These bounds cover genuine witnesses if width $L$ fails. They neither produce such witnesses nor assert that an endpoint in a listed class is ordinary. [Constant and denominator proof](SparsePrimeCorrections.md) · [Finite and prime-local checks](collision_denominators.py)

The separate Lean theorem extracts an exact subwindow from any sufficiently long window with a fixed bound on the number of denominator primes. A single prime $p>2L$ can affect at most one of two adjacent length-$L$ windows. At smaller $p$ a prescribed block of digits forces enough carries and bounds all the row orders. Iterating this operation removes primes one at a time, with no restriction on their exponents. The equivalence uses the exact pinned proposition of Erdős 727. A second Lean proof verifies that reflection at a large enough prime power transfers every doubling carry of $s$ to $m$. [Lean extraction theorem](BoundedSupport.lean) · [Kummer reflection](HalfReflection.lean) · [Earlier digit-block lemma](https://github.com/kaleidoKurt/open-math-agents/blob/43deaf56981216667ccce4224d118835006a6831/research/erdos396/window-estimates/extraction/finite/lean/RelativeWindow.lean)
