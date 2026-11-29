# A single descending witness and its top self-dividing sites

Write $C(n)=\binom{2n}{n}$, $D_L(n)=\prod_{0\le j<L}(n-j)$, and $\kappa_p(x)=v_p C(x)$. Work with $n\ge L$. Call a residue modulo $p^e$ safe if every $n$ in it satisfying $v_p(D_L(n))\le\kappa_p(n)$ also satisfies $v_p(n-j)\le\kappa_p(n-j)$ for all $0\le j<L$. This definition permits a separate witness of unsafety for each prime. Combining safe classes yields the stated all-prime consequence for a genuine descending witness. Percentages here count allowed endpoint residues; they do not estimate how many actual descending witnesses there are.

## Sharp scalar and smaller alternative periods

| $L$ | Least two-root scalar $Q$ for $Q\mid n(n+1)$ | Least period $P$ with any safe class | A safe class mod $P$ | Maximum safe fraction over every period $\le Q$ |
|---:|---:|---:|---:|---:|
| 7 | 363,825 | 3,465 | $n\equiv2$ | $23902/72765=32.8482\ldots\%$ |
| 18 | 1,151,866,527,932,995,875 | 347,471,049,150,225 | $n\equiv5$ or $6$ | $347456/4836279=7.1843\ldots\%$ |
| 19 | 21,885,464,030,726,921,625 | 347,471,049,150,225 | $n\equiv6$ | $10405289984/130746618639=7.9583\ldots\%$ |

The last column uses all safe classes at the displayed $Q$. In contrast, the two roots alone occupy $1024/Q$ for $L=18,19$ and $16/Q$ for $L=7$. At the least periods $P$, all acceptable residues together have respective fractions $32/693$, $5696/2560383$ and $12800/19934629$. Requiring two *distinct* safe residues at every essential prime gives the least periods $17,325$, $347,471,049,150,225$ and $4,517,123,638,952,925$. At those periods the simple scalar tests are respectively divisibility of $(n-1)(n-2)$, $(n-5)(n-6)$ and $(n-5)(n-6)$ by the period. In the last case the extra factor is 13, because only residue 6 is safe modulo 13. At the absolute least period for $L=19$, $P\mid(n+319)(n+371)$ is also sufficient: the two roots coincide only at 13 among the prime divisors of $P$, and 13 has exponent one.

For $L=7$, in prime order $3,5,7,11$, the sharp exponents for the roots $0,-1$ are $(3,2,2,1)$. For $L=18,19$ the prime order is $3,5,7,11,13,17,19,23,29,31$ and the exponents are $(4,3,2,2,2,2,1,1,1,1)$ and $(4,3,2,2,2,2,2,1,1,1)$. Each agrees with the lead's general formula $1+\lfloor\log_p(2L-p)\rfloor$. Every displayed upper bound follows independently from the exact finite cylinder test below.

At $L=19$ here are all safe residues at the *least* period, and the number of safe residues in each larger prime-power modulus at the two-root period.

| $p$ | Least $p^e$ | Safe residues (inclusive intervals) | Safe count / modulus at $Q$ | Counterexample $(n,j)$ at one exponent below the two-root threshold |
|---:|---:|---|---:|---|
| 3 | 27 | 4–13 | 64 / 81 | (3293,14) |
| 5 | 25 | 4–12 | 109 / 125 | (74,14) |
| 7 | 49 | 0–24, 40–48 | 34 / 49 | (27,6) |
| 11 | 121 | 0–7, 11–18, 22–29, 33–40, 44–51, 55–60, 74–120 | 93 / 121 | (21,10) |
| 13 | 13 | 6 | 121 / 169 | (25,12) |
| 17 | 17 | 2–8 | 215 / 289 | (33,16) |
| 19 | 19 | 0–9 | 271 / 361 | (37,18) |
| 23 | 23 | 0–11, 19–22 | 16 / 23 | (35,12) |
| 29 | 29 | 0–14, 19–28 | 25 / 29 | (44,15) |
| 31 | 31 | 0–15, 19–30 | 28 / 31 | (47,16) |

These examples meet the descending requirement at the indicated prime and fail at $n-j$ there. For $L=18$ the same pairs work except at $p=19$, where $(29,10)$ works at depth zero. For $L=7$ the four pairs in prime order are $(8,5),(9,4),(13,6),(17,6)$. The smaller prime-power modulus divides $n(n+1)$ in every case. Direct Legendre calculations verify these and every excluded cylinder produced by the program. They do not assert $D_L(n)\mid C(n)$ over all primes.

## Why only finitely many residue tests are needed

There are no binary restrictions for $L\ge6$. Binary digit sum is subadditive, so $\kappa_2(n)-\kappa_2(n-j)\le s_2(j)$. Whenever $2\mid n-j$, the other factors of $D_L(n)$ include at least $\lfloor L/2\rfloor-1$ even numbers. This is at least $\max_{j<L}s_2(j)$: check 6 and 7 directly, and for $L\ge8$ use $s_2(j)\le\lfloor\log_2 L\rfloor$. An odd $p>2L-3$ also imposes no restriction. If $p\mid x=n-j$, then $2j<p$, and doubling $x+j$ generates exactly the same carries as doubling $x$. Indeed at each $p^k$ both $x\bmod p^k$ and the endpoints of its block of $p$ consecutive residues are aligned at multiples of $p$. Before adding $j$, any noncarrying multiple of $p$ is at least $(p+1)/2$ below the first carrying residue. The addition cannot cross the modulus either.

For a fixed remaining prime, choose $K=1+\lfloor\log_p(2L)\rfloor+\lfloor\log_p L\rfloor$ and $q=p^K>2L$. Write $n=qu+r$, $0\le r<q$. For odd $p$ the exact formula is

$$
 \kappa_p(qu+s)=\kappa_p(u)+\kappa_p(s)+[2s\ge q]v_p(2u+1)
 \quad(0\le s<q).
$$

The first $K$ levels count the carries of $s$. Above them an incoming carry adds one to the sum $2u$, producing exactly $v_p(2u+1)$ extra carries. At $p=2$ use the binary digit sum directly.

If $r<L$, then $u\ge1$ and

$$
 v_p(D_L(n))=K+v_p(u)+S_r,\qquad S_r=v_p(r!)+v_p((L-1-r)!).
$$

The source implies $\kappa_p(u)\ge K+v_p(u)+S_r-\kappa_p(r)>\lfloor\log_p L\rfloor$. All sites $j\ne r$ pass, since their demands are $v_p(|r-j|)\le\lfloor\log_p L\rfloor$ and their carry supplies are at least $\kappa_p(u)$. For $j>r$ the borrow produces lower block $q-(j-r)>q/2$, and $\kappa_p(u-1)+v_p(2u-1)=\kappa_p(u)+v_p(u)$ for odd $p$. Binary uses $s_2(u-1)=s_2(u)+v_2(u)-1$ and the nonzero lower block. The site $j=r$ can fail precisely if $\kappa_p(r)>S_r$. To attain failure take $u=p^t(p^{K+t-1}-1)$ with $K+t-1\ge1$ and $t\ge0$. Its valuation is $t$ and its carry count is $K+t-1$.

If $r\ge L$, put $V=\sum_{h<L}v_p(r-h)$, $s=r-j$, $b=v_p(s)-\kappa_p(s)$ and $d=\max(0,V-\kappa_p(r))$. The cylinder permits a bad site $j>0$ exactly when

$$
 b>0\quad\hbox{and}\quad (b>d\ \ \hbox{or}\ \ (p\text{ odd and }2s<q\le 2r)).
$$

Indeed all demands are fixed by the lower block. If both compared sites have the same upper contribution, the least compatible upper carry supply is $d$. It is attained with $u=p(p^d-1)$, including $u=0$ at $d=0$. The alternate case is the sole possible threshold crossing. Choose $u=(p^d-1)/2$, which has zero own carries and $v_p(2u+1)=d$. This supplies the source without helping the target. Conversely the exact formula shows these two cases exhaust all failures. Thus the enumeration classifies entire infinite cylinders, with a direct witness for each unsafe one.

Project the unsafe residues modulo $p^K$ to any shallower modulus. A shallow class is safe precisely when it has no unsafe lift. The set allowed by an arbitrary period is the CRT product of these safe sets for its prime-power divisors. This also describes the largest certified set when the permission to combine residues is unrestricted.

## Sharp minimality and period budget

For completeness, the two-root criterion also has a short proof for all $L\ge6$. For odd $p\le2L-3$ and $q=p^e$, $e\ge1$, it is exactly $q+p>2L$. In this range $q>L$. At the zero root $n=qu$, a tested $j>0$ with $p\mid n-j$ is a multiple of $p$ at most $(q-p)/2$. The borrowed lower block $q-j>q/2$ gives $\kappa_p(n-j)\ge\kappa_p(n)$ by the block formula. The site $j=0$ follows from the descending source itself. At the negative-one root $n=qu-1$, write a tested $j=a-1$ with $a=pk\le L$; again $a\le(q-p)/2$. Complementary residues at the $e$ levels give $\kappa_p(q-a)=e-v_p(a)-\kappa_p(a)$: a level dividing $a$ contributes to neither side's carries, and at every other level precisely one of $a$ and $q-a$ carries. The two borrowed blocks have the same upper contribution, so

$$
 \kappa_p(n)-\kappa_p(n-j)=v_p(a)+\kappa_p(a),\qquad
 \kappa_p(n)\ge \max\{e,v_p(L!)\}.
$$

It suffices to check that the maximum is at least $2v_p(a)+\kappa_p(a)$. Put $b=v_p(k)$. Then $b+\kappa_p(k)\le\lfloor\log_p(2k)\rfloor$ because the first $b$ levels have no carries. Also $v_p(a!)=k+v_p(k!)\ge k+b$. For $k\ge3$ one has $k\ge2+\lfloor\log_p(2k)\rfloor$, by $2k<3^{k-1}$. The same inequality holds for $k=2$ and $p\ge5$. These inequalities prove the needed bound using $v_p(L!)$. The case $k=1$ requires only $e\ge2$ because $p\le L$. For $k=2,p=3$, one needs three, and $q>2L-p\ge9$ forces $e\ge3$.

If $q+p\le2L$, take $n=(p^T+q-2)/2$ and $j=(q+p)/2-1<L$. For $T\ge e$ the endpoint is $-1\bmod q$ and $n-j=(p^T-p)/2$ has a factor $p$ and zero carries. The implicit half-integer limit $(q-2)/2$ makes every descending valuation bounded, while the carry supply at $n$ grows with $T$. This disproves safety. Depth zero at the listed primes is covered by the unrestricted-root obstruction below.

The lead's closed-form least-period criterion is particularly simple. For $q=p^e$ and $c=(p-1)/2$, a safe residue exists exactly when $q+c\ge L$. If this holds, choose $n\equiv(q-1)/2\bmod q$. The lower $e$ levels have no carries. At every higher level a carrying residue of $n$ is at least $q$ above the last noncarrying residue $(p^k-1)/2$, since both are congruent modulo $q$. Thus subtracting $j<q$ preserves every carry. For $q\le j<L\le q+c$, $j\bmod p<c$, so $p\nmid n-j$. The case $e=0$ has no tested low digits; its first alternative gives $j=0$, and $1\le j<L\le(p+1)/2$ is already handled by the large-prime argument above.

Conversely, in any residue choose $0\le a<q$ with $a+1/2$ in that class modulo $q$. If $q+c<L$, take $n=(p^T+2a+1)/2$ with $T$ large and $j=a+(p+1)/2<L$. The target $(p^T-p)/2$ is divisible by $p$ and has no carries. At $n$, every level $p^k>2a+1$, $k\le T$, supplies a carry. The descending demand stabilizes because each $2a+1-2h$ is nonzero. This proves the necessity at all depths.

Any local counterexample at odd $p$ in the census persists while imposing arbitrary classes at other fixed primes, and may be made to pass their descending tests. For $n=p^K u+r$ add isolated high base-$p$ ones to $u$, with a full zero spacer after its original digits. This preserves its carry count and its needed low valuations, including $v_p(2u+1)$. The case $u=0$ only occurs in the $r\ge L$ argument, where $v_p(u)$ is unused. Given a modulus $V$ coprime to $p$, take the added exponents of $p$ in $n$ to be distinct large multiples of $\mathrm{ord}_V(p)$, so their number can give any desired correction mod $V$. For another prime $\ell$ with prescribed low class first choose a representative $r_\ell>L$ and a power $\ell^F>r_\ell$. This fixes each factor's valuation below $F$. Prescribe sufficiently many digits $\ell-1$ above those $F$ digits to ensure descending success. Combine these congruences at the other primes and use the digit insertion at $p$. Thus interactions with any fixed set of other local descending tests cannot enlarge the CRT-safe set. Uncontrolled primes remain in the full descending problem.

For each width the program maximizes the product of safe fractions over exponent vectors with period at most the displayed $Q$. For $e\le K$ it uses the exact projection count. For $e>K$ it grants the perfect upper bound one at the cheaper exponent $K+1$; this dominates all deeper choices. If any such uncomputed depth is included, the resulting aggregate upper bounds at $L=7,18,19$ are respectively $8/77$, $3822016/118874925$, and $154504448/2949171849$. All are strictly below the attained fractions in the table. Extra primes consume period without increasing the maximal certified proportion. Without a period budget the supremum is one at fixed $L$, since sufficient low-digit carry certificates occur with relative frequency tending to one at each of these finitely many primes as the depth increases.

Run the standard-library certificate with `python3 -I -S local.py`. A second audit uses explicit base-$p$ addition, compares it with Legendre's formula through 25,000, and checks the complete printed width-19 safe intervals. It verified respectively 4,213, 14,892 and 15,494 actual prime-local counterexample incidences through that bound at widths 7, 18 and 19. [Finite certificate](local.py) · [Independent digit replay](replay.py)
