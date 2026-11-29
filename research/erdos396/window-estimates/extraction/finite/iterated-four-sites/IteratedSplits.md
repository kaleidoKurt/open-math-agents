# An integral second splitting on the four-site family

Let $a(T)=(73T^2-7093)/180$, $m=(a^2-109)/12$ and $N=(m^2-73)/24$. Two of the original factors are $12(m+1)=a^2-97$ and $12(m-7)=a^2-193$. The latter splits further on each of two explicit, unbounded integral progressions in a new parameter $v$. The former remains irreducible as a polynomial in $v$. These are algebraic statements about the four sites $N,N+1,N+2,N+3$. Their divisibility by the relevant central binomial coefficients still involves moving primes.

The original four-site construction and its four integral parameter classes come from the [previous four-site calculation](../four-sites/Splitting.md). The second pullback below uses the square-root identity in the quartic field.

## Rational centers on both elliptic curves

Write $F_d(h)=a(h)^2-d$. Its smooth projective curve $w^2=F_d(h)$ has two rational points at infinity, since the leading coefficient is a nonzero rational square. There are also the following finite rational points.

| $d$ | $h$ | $a(h)$ | $\lvert w\rvert$ |
|---:|---:|---:|---:|
| 97 | $12331/1106$ | $53855489/4892944$ | $24044673/4892944$ |
| 193 | $-553/73$ | $-3533/219$ | $1796/219$ |

Put $z=a(h)+w$, $x=6570z$ and $y=73xh$. The inverse formulas are $h=y/(73x)$ and $w=x/6570-a(h)$. This gives the elliptic model

$$
E_d\colon\quad y^2=x^3+517789x^2+6570^2 d x.
$$

At $d=97$ use $P=(249817680/6241,16062616591560/493039)$. At $d=193$ the point with $x=-52110$ and $h=-553/73$ has $x(2P)=2903054400/305809$. Under the integral short-model change $(x',y')=(9x+3\cdot517789,27y)$, the first point and the second double have nonintegral $x'$. Thus both curves have positive rank by Nagell–Lutz. Their rational torsion is exactly $\{O,(0,0)\}$. For 97 the curve orders at good primes $11,13,17$ are $16,12,18$. For 193 the orders at $7,11$ are $8,14$. At odd good primes rational torsion injects under reduction. This proves infinitely many finite rational centers on both curves. The exact ranks and generators are undetermined here. [Nagell–Lutz and reduction of torsion, Michael Stoll's elliptic-curve notes](https://mathe2.uni-bayreuth.de/stoll/teaching/ElliptischeKurven-SS2023/Notes-EllipticCurves-pub-screen.pdf)

## Actual integral values on the 193 branch

Write $A=73/180$, $B=-7093/180$. From either root $z=a(h)\pm w$ form

$$
L=2h(z^2-d),\qquad M=2z(A^2h^4-B^2+d)/A .
$$

If $\theta$ is a root of $F_d$ and $w_0=A\theta^2+B$, expansion gives $[\theta(w_0+z)+h(z-w_0)]^2=L\theta+M$. Thus adjoining a square root of $LT+M$ splits this irreducible quartic when $L\ne0$. The exact product below verifies the particular factors directly.

Take $d=193$, $h=-553/73$, $z=-579/73$. Then $L=766741136/389017$, $M=908791974644/28398241$. Put

$$
D=72502724,\qquad K=1177191677,\qquad
T(v)=\frac{193v^2-K}{D}.
$$

The identity $LT(v)+M=(386v/5329)^2$ holds. Each row of the table gives an entire progression, since $193v^2-K\equiv Dr\pmod {51840D}$ depends only on $v$ modulo $51840D=3758541212160$.

| $v\bmod 3758541212160$ | $T(v)\bmod51840$ | $T$ at the displayed $v$ |
|---:|---:|---:|
| $862402519$ | $38629$ | $1979807741029$ |
| $20603582551$ | $12709$ | $1130026086876709$ |

With

$$
H(v)=37249v^4-123592182v^3-249356557384v^2
+1105557453055734v-856293297149965113
$$

one obtains the integer-coefficient factors

$$
(73T(v)^2-7093)^2-32400\cdot193
=\frac{H(v)H(-v)}{5185272382017200656275468544}.
$$

For the other $z=-73/3$ and either sign of $h$, the square equation reduces to $v^2=K\pm DT$. The integer $K$ is a nonsquare modulo 73, which divides $D$. This branch has no integral $T$.

## The remaining factor and the square-center question

The original $F_{97}(T)$ is irreducible. Over $\mathbb Q(\sqrt{97})$ a root $\theta$ must satisfy $\theta^2=(\sqrt{97}-B)/A$, whose norm has nonsquare numerator $7093^2-32400\cdot97=47167849$ after a square denominator. Now write $T(v)=cv^2+e$. The norm of $(\theta-e)/c$ from the quartic field to $\mathbb Q$ is $F_{97}(e)/(A^2c^4)$. Here

$$
F_{97}(e)=\frac{9251438048901046321423010796004449}{2074108952806880262510187417600}
$$

is a nonsquare. Thus $[\mathbb Q(\sqrt{(\theta-e)/c}):\mathbb Q]=8$, proving irreducibility of $F_{97}(T(v))$. With the substitution $T(v)$ the complete factorization has fourteen degree-four factors and this remaining degree-eight factor, with rational constants removed.

A further rational center for this octic would be a rational solution of

$$
h=\frac{193v^2-K}{D},\qquad F_{97}(h)=w^2 .
$$

This degree-eight hyperelliptic curve is smooth of genus three because its irreducible polynomial is separable. The two points at infinity have rational leading square roots. A finite solution corresponds to a point of $E_{97}$ with $x\ne0$ and $(K+D y/(73x))/193$ a square. For all $1\le |n|\le10^6$ the latter fails at $nP$ and every rational torsion translate. Finite-field addition and square checks at the good primes through 181 leave only index zero, where the corresponding points are the two infinities on the elliptic quartic. Adding $(0,0)$ changes $h$ to $-h$, already covered by negating $n$. The sieve accepts both poles and zero residues at each prime, so it allows all possible reductions of rational solutions. Primes through 151 already leave just six indices. This is an exact finite exclusion in one rational subgroup. It does not bound all rational points of the genus-three curve. [Mordell–Weil sieve](./mw_sieve.py)

There is also a uniform obstruction when the proposed center $h$ itself is in any of the four specified integer $T$ classes. Then $a(h)\equiv23\pmod{32}$, so $F_{97}(h)\equiv48\pmod{64}$. Its 2-adic valuation is four and its unit is 3 modulo 4. A rational center outside these four classes can nevertheless produce an integral progression after a new substitution, as the 193 example demonstrates.

## A direct integral 97 lift

For $h=12331/1106$ the two $z$ values are $6241/392$ and $38024/6241$. After scaling the square variable their equations, including reflection of $h$, become

$$
S v^2=1169565573264102229\ \pm\ 47876804459518188\,T,
\qquad S\in\{73,73\cdot97\}.
$$

An integral right side and squarefree $S$ force a rational $v$ to be integral. Modulo 73 the right side is 59 and the left side is zero. Thus neither choice, with either reflection, has any integral $T$.

The first eight positive multiples of $P$ give a finite further test. On each center we checked both conjugate $z$ values, both signs of $h$, and all four target progressions. Every combination has a local obstruction. All but one choice of center and $z$ are excluded with primes through 271. The remaining choice at $4P$ has an obstruction at 316243 for every integral $T$. For the check, $LT+M$ on $T=r+51840t$ lies in $(Lr+M)+51840L\mathbb Z_p$. If the constant has smaller valuation than the increment, its valuation and available low unit digits give a necessary square test. [Local certificate](./local_centers.py)

The new integral 193 family preserves the earlier fixed congruences and the pointwise upper-prime estimates. A density result about varying $T$ in an arithmetic progression requires a new proof on the quadratic image $T(v)$. Neither the polynomial identity nor the elliptic searches certify the remaining prime range for the four central binomial coefficients. [Standalone identity and rank checker](./verify.py)
