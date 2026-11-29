# Four squared factors at the left endpoint of the 108 pencil

Let $a=16273+181440t$, $m=(a^2-14185)/216$, $N=(m^2-2521)/840$, and $A=N-1$. The tested assertion is $\bigl(N(N+1)(N+2)(N+3)\bigr)^2\mid\binom{2A}{A}$. The first nonnegative parameter satisfying it is $t=6$, which gives $a=1{,}104{,}913$, $m=5{,}652{,}003{,}349$, and **$A=38{,}029{,}930{,}782{,}270{,}491$**. The checker proves all integer factorizations and compares the 22 individual prime valuations. It gives one deficient prime at each of $t=0,\ldots,5$. In particular $t=0$ has demand four and supply two at 17. This is one exact success in this pencil. [Standard-library verifier](check.py)

## Which prime classes lose the second carry

The old sites satisfy $840(N+i)=(m-r)(m+r)$ for $(i,r)=(1,41),(2,29),(3,1)$. Exactly three of the six factors split further into linear functions of $a$, since $216(m+c)=a^2-(14185-216c)$ and the latter constant is $73^2,89^2,143^2$ for $c=41,29,-29$, respectively. The fourth site is $q=N$ itself, with $840q=F_+F_-$ and $F_\pm=m+108\pm a$. Indeed $216F_\pm=(a\pm108)^2-2521$.

For large primes outside the fixed resultants, at most one component is hit. For a hit $p^e\mid q=N+i$, $p>8$, write $q=p^eu$ with $u$ a unit. At the square base $A=q-i-1$ the exact formula is $\kappa_p(A)=e+\kappa_p(u)=e+\kappa_p(q)$, where $\kappa_p(x)=v_p\binom{2x}{x}$. Thus the residual test at a simple hit is $\kappa_p(q)\ge1$. If $m+c=bp$, then
$$
(N+i)/p^2=b^2/840-2cb/(840p).
$$
For $F_\pm=bp$, the corresponding expression is
$$
N/p^2=b^2/840\mp2ab/(840p).
$$
The first error is $O(a^2/p^2)$ and the second $O(a^3/p^2)$; they tend uniformly to zero for $p>a^{1+\eta}$ and $p>a^{3/2+\eta}$, respectively, at fixed $\eta>0$. In these ranges $p^2$ exceeds the size of the individual component for large $a$, so the hit is simple. In the old square-split components all primes are $O(a)$.

Let $z=b^2\bmod840$. The level associated to $p^2$ fails when $0<z<420$, when $z=0$ and the perturbation is positive, or when $z=420$ and the perturbation is negative. The comparison is exact eventually uniformly away from the size breakpoints. For $p\bmod840=s$ a unit, $b\equiv(\text{component})s^{-1}\pmod{840}$. At $a\equiv16273\bmod181440$ the full tables are as follows. A superscript records the number among the 192 unit classes.

| Component | Site | Component mod 840 | Sign of perturbation | Distribution of $z$ | Adverse count |
|---|---:|---:|---|---|---:|
| $m+1$ | $N+3$ | 350 | negative | $700^{(192)}$ | 0 |
| $m-1$ | $N+3$ | 348 | positive | $144,456,576,624,744,816$, 32 each | 32 |
| $m-41$ | $N+1$ | 308 | positive | $616^{(96)},784^{(96)}$ | 0 |
| $F_+$ | $N$ | 770 | negative | $700^{(192)}$ | 0 |
| $F_-$ | $N$ | 144 | positive | $144,456,576,624,744,816$, 32 each | 32 |

The two adverse sets of 32 classes are disjoint. Both represent actual obstructions on this progression:

* At $t=7$, $a=1{,}286{,}353$ and $m-1=12p$ with prime $p=638{,}388{,}899\equiv659\bmod840$. Here $p>10a$, $p^2>2(N+3)$, $\kappa_p(N+3)=0$, and $\kappa_p(A)=1$.
* At $t=50{,}484$, $a=9{,}159{,}833{,}233$ and $F_-=432p$ with prime $p=899{,}161{,}339{,}140{,}167\equiv47\bmod840$. Here $p^2>a^3$, $p^3>2N$, $\kappa_p(N)=0$, and $\kappa_p(A)=1$. This obstruction is a failed carry despite $p^2<2N$. The verifier proves primality with Lucas's full-order test using base 5 and $p-1=2\cdot3361\cdot133763960003$, whose factors are certified by trial division.

## Changing the parameter residue

The period $181440=216\cdot840$ preserves integrality and every component residue modulo 840. Of its residues $a_0$, exactly 1024 give an integral $m$ with $m^2\equiv1\pmod{840}$. Full enumeration gives the following distribution of residual components with at least one adverse class.

| Number of residual components | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|
| Number of admissible parameter classes | 48 | 200 | 416 | 360 |

The minimum sum of adverse unit-class counts is 64. Exactly eight classes attain it: $16273,29087,61633,74447,106993,119807,152353,165167$. In each, 32 adverse classes lie on $m-1$ and 32 on one of $F_+,F_-$. The old irreducible components have positive squarefree discriminant representatives $61\cdot229,\ 14401,\ 23041$ in the table order, and both new components have representative 2521. All displayed factors are odd primes coprime to 840 and the four squareclasses are independent. By quadratic reciprocity and CRT, on every fixed unit class modulo 840, each pattern of their four quadratic characters occurs for primes on a nonempty union of reduced classes modulo the combined conductor. Dirichlet's theorem gives positive prime density there. Thus the quadratic-root necessity $(D/p)=1$ cannot itself eliminate the remaining classes. For any fixed refinement of the parameter progression and $p$ outside its modulus, any root modulo $p$ can still be realized somewhere on that progression. Neither assertion puts such a root in a parameter interval shorter than $p$, which is the moving-prime difficulty. The table proves an obstruction to this congruence-class argument; it does not determine the frequency of full four-site witnesses.
