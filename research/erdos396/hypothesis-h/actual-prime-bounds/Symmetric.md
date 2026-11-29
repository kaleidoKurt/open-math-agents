# The two signs at one power, with the actual prime 2 covered

For $t\ge2$, put $\gamma=165^t$, $z=1+2^\gamma$, $X=z^\gamma$.
Write $C(m)=\binom{2m}{m}$ and $W=(X-1)X(X+1)$. The descending test asks for $W\mid C(X+1)$ and the factorial-square test for $W^2\mid C(X-2)$. The following conclusions hold unconditionally.

* Prime $2$ pays the full valuation required in both width-three tests.
* The primes $3,5,11$ divide neither signed site.
* For every fixed $\epsilon>0$ and all sufficiently large $t$, each odd prime dividing an elementary cyclotomic factor of either signed site, and exceeding that factor to power $199/200+\epsilon$, gives a carry at that site and at every fixed bounded translate. It gives two carries at any fixed negative translate of that site. The stated cutoff applies separately to each such factor. The negative-side factor $z-1$ is a pure power of two.

The primes of $z$ in the middle site $X$ and the remaining odd primes of $X\pm1$ still require control. The [semiprime construction](SemiprimePair.md) uses a different parameter family. In particular $z=2^\gamma+1$ here is divisible by 3, 11 and 683 (from $2^3+1,2^5+1,2^{11}+1$); $\gamma$ is an odd multiple of $3,5,11$.

## Signed odd-prime residues

Use $H_s^+(Y)=\Phi_{2s}(Y)$ and $H_s^-(Y)=\Phi_s(Y)$. At $s>1$ odd, $H_s^-=H_s^+(-Y)$ and their degree $d=\varphi(s)$ is even. For odd $m$, the Euclidean digit $D_j^+$ of $Y^{sm}+1$ becomes $D_j^-(Y)=-D_j^+(-Y)$ in $Y^{sm}-1$. Thus a negative-leading digit of odd degree keeps both its leading degree and its sign.

For $h\mid\gamma$, let $s=\operatorname{rad}(h)$, $v=h/s$, $m=\gamma/h$. Substitution $Y=z^v$ lifts each of the two digit identities at $s$ to its row at $h$. For $s>1$ the following are exact. The coefficient given is the complete coefficient at the stated highest degree, with no contributions from any other binomial coefficient in $m$.

| $s$ | $d$ | Negative digit $j$ | Its odd degree $r$ | Leading coefficient | $(d-r)/((j+1)d)$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 2 | 1 | $-3\binom m2$ | $1/6$ |
| 5 | 4 | 4 | 3 | $-5\binom m4$ | $1/20$ |
| 11 | 10 | 10 | 9 | $-11\binom m{10}$ | $1/110$ |
| 15 | 8 | 2 | 7 | $-18\binom m2$ | $1/24$ |
| 33 | 20 | 2 | 15 | $-3\binom m2$ | $1/12$ |
| 55 | 40 | 4 | 39 | $-1905\binom m4$ | $1/200$ |
| 165 | 80 | 1 | 79 | $-m$ | $1/160$ |

To verify, put $H=H_s^+$ and $S=(Y^s+1)/H$. In $1-(1-HS)^m$, the term with binomial coefficient $\binom m\ell$ contributes $(-1)^{\ell+1}$ times the digit of $S^\ell$ at $H^{j-\ell}$ to $D_j^+$, $1\le\ell\le j$. The checker divides these short fixed polynomials and verifies the exact coefficients in the table. For proper $s$, $m\ge (165/s)^t$, hence $m\ge j$ in every displayed row for $t\ge2$. For $s=165$, $m\ge1$. [Exact signed coefficient calculations](cores.py)

The remainder at $(H_s^\pm)^{j+1}$ consequently has degree $jd+r$, with the indicated leading coefficient. All its coefficients are $O_s(m^j)$; its leading coefficient has size $\gg_s m^j$ for $m\ge j$. It is negative at all sufficiently large $Y$, uniformly in $m$. Furthermore
$$
   \frac{|R(Y)|}{|H_s^\pm(Y)|^{j+1}}\ll_s m^j Y^{-(d-r)}.
$$
Here $m\le\gamma$, $Y\ge2^\gamma+1$, so $m^j=Y^{o(1)}$ uniformly in all $h$. If $p$ is a row prime with $p>|H_s^\pm(Y)|^{199/200+\epsilon}$, the complementary factor $b=H_s^\pm(Y)/p$ satisfies $b^{j+1}|R|/(H_s^\pm)^{j+1}=o(1)$ by the last table column. The negative representative $R$ modulo $p^{j+1}$ therefore forces a genuine carry, as does $R+w$ for any fixed bounded translate $w$. The primes concerned exceed $2\gamma$ and are simple and exclusive to their own row. At any $w<0$ the terminal residue $w\bmod p$ forces a second, distinct carry. For $h=1$ on the plus side, the usual second digit $-\binom\gamma2$ gives the larger cofactor margin $1/3$. On the minus side $z-1=2^\gamma$ and has no odd prime divisor.

## The prime 2

Merely fixing $\gamma$ and sending $n\to\infty$ in $z=1+2^n$ fails. Once $2^n>\max_j\binom\gamma j$, the binary blocks in $z^\gamma-1$ do not overlap. The number of binary ones is
$$
               B_\gamma=\sum_{j=1}^\gamma s_2\!\binom\gamma j,
$$
whereas $v_2(z^\gamma-1)=n$. Thus all $n>B_\gamma$ in this range fail at 2.

On the stated diagonal $n=\gamma$, the blocks are still disjoint because every binomial coefficient in question is less than $2^\gamma$. Since $\gamma$ is odd,
$$
 s_2(X-1)=B_\gamma,\qquad
 s_2(X+1)=B_\gamma+1,\qquad
 s_2(X-2)=\gamma+B_\gamma-1.
$$
For the last identity, subtracting one from $X-1$ fills the lowest $\gamma$ bits and replaces the odd first coefficient $\gamma$ by $\gamma-1$, removing one binary one. The summands at indices $1,2,\gamma-1$ in $B_\gamma$ are each at least two: the odd factor $\gamma>1$ divides $\binom\gamma2$, and the two outer coefficients are $\gamma$. Every other summand is at least one. Thus $B_\gamma\ge\gamma+3$. For $W=(X-1)X(X+1)$ we have $v_2(W)=\gamma+1$; Kummer's binary identity $v_2(C(m))=s_2(m)$ proves $2v_2(W)\le v_2(C(X-2))$ and $v_2(W)\le v_2(C(X+1))$. Finally $\gamma\equiv1\bmod4$, $\gamma\equiv5\bmod10$. Consequently $X\equiv0\bmod3,11$ and $X\equiv3\bmod5$, as claimed. [Checker, including the diagonal at $\gamma=165$](cores.py)
