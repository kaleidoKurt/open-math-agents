# Which Pell factors survive every index progression?

Every one of the eighteen nonsquare rows in the eleven-position construction keeps its existing irreducible factors when the indices are restricted to any arithmetic progression. This rules out splitting the factors into smaller polynomials by choosing a large common multiple of indices. At offset 15 a genuine witness requires both $7U_{2r}-19$ and $7U_{2r}+19$ to have every prime factor below the cube-root cutoff, for all sufficiently large $r$. Both factors resist every such substitution.

Write $\alpha=5+\sqrt{24}$, $\alpha^r=U_r+V_r\sqrt{24}$ and $n_r=2+49V_{2r}^2$. The coordinates $U_r,V_r$ become Laurent polynomials in $z=\alpha^r$ over $K=\mathbb Q(\sqrt6)$. We have

$$
96z^4(n_r-j)=F_j(z),\qquad F_j(z)=49z^8+(94-96j)z^4+49 .
$$

**Theorem.** Let $j$ be any integer with $j\not\equiv2\pmod{49}$. For every irreducible factor $P\in K[z]$ of $F_j$, every $c\in K^\times$ that is a unit at 7 and every integer $h\ge1$, $P(cz^h)$ is irreducible in $K[z]$. In particular, restricting to $r=A+ht$ multiplies the degree of each factor by $h$, preserving the number of factors over $K$. This includes widths beyond 19. The square row $j=2$ has $F_2=49(z^4-1)^2$ and admits cyclotomic factorizations as $h$ varies. [Earlier smoothness construction on that row](supply/PellSupply.md)

### Proof

Complete $K$ at 7, writing $K_7$ for the resulting local field. Its ramification index over $\mathbb Q_7$ is one because the discriminant of $K$ is 24. Normalize $v(7)=1$. Put

$$
s=\frac{96j-94}{49}=2+\frac{96(j-2)}{49},\qquad a=-v(s)\in\{1,2\}.
$$

A root $\xi$ of $F_j$ satisfies $\xi^4=\gamma$, where $\gamma+\gamma^{-1}=s$. The two roots $\gamma$ are already in $K_7$: the unit $1-4/s^2$ is congruent to 1 modulo 7 and has a square root by Hensel's lemma. Their valuations are $a$ and $-a$, by their product and sum.

Put $e=4/\gcd(a,4)$. The valuation of $\xi$ is $\pm a/4$, with denominator $e$. Conversely, take a finite unramified extension of $K_7$ containing the fourth roots of unity and the fourth roots of the unit part of $\gamma$. Such an extension exists by lifting the nonzero roots from a finite residue-field extension. Adjoining $7^{1/e}$ then gives a field with ramification index $e$ containing all fourth roots of $\gamma$. It follows that the local ramification index of $K_7(\xi)$ is exactly $e$. The normalized integer valuation of $\xi$ in this field is therefore $\pm a/\gcd(a,4)=\pm1$. Equivalently, there is a place of the global field $E=K(\xi)$ where $\xi/c$ has valuation $1$ or $-1$. [Milne, *Algebraic Number Theory*, Chapter 7](https://www.jmilne.org/math/CourseNotes/ANT301.pdf)

Let $\eta^h=\xi/c$ and $m=[E(\eta):E]$. The norm satisfies $(N_{E(\eta)/E}\eta)^h=(\xi/c)^m$. Applying the integer valuation gives $h\mid m$. The defining polynomial gives $m\le h$, hence $m=h$. Since $\xi=c\eta^h$ and $[K(\xi):K]=\deg P$, $\eta$ has degree $h\deg P$ over $K$. This is the full degree of $P(cz^h)$.

### Exact degrees for the nineteen rows

For $j\ne2$ in the table let $t=\xi^2$ and set $u=7(t+t^{-1})/2$, $v=7(t-t^{-1})/2$. Then

$$
u^2=24j+1,\qquad v^2=24(j-2),\qquad t=(u+v)/7 .
$$

Thus $K(t)=K(u,v)$ has degree $2^b$, where $b$ is the rank of these two radicands modulo squares of $K$. The same local calculation with a square root of $\gamma$ in place of a fourth root gives normalized valuation $\pm a/\gcd(a,2)=\pm1$ for $t$ in $K_7(t)$. Hence $t$ is not a square in $K(t)$ and every root $\xi$ has degree $2^{b+1}$. Each rational number $q$ is a square in $K$ exactly when $q$ or $q/6$ is a rational square. Checking the two radicands and their product gives the table. The roots are distinct except at $j=2$. [Exact squareclass and independent factorization checks](power_substitutions.py)

| Offsets $j$ | Degrees over $K$ at $r=t$ |
| --- | --- |
| $0,1,3,5,6,7,8,11,12,15,18$ | $4,4$ |
| $4,9,10,13,14,16,17$ | $8$ |
| $2$ | $1,1,2$, each repeated twice |

The quartics at offset 8 are conjugate algebraic factors. The earlier count of eleven split rows concerns factorizations giving rational coordinate values on the Pell conic. The table uses the larger split coordinate field and allows coefficients in $\mathbb Q(\sqrt6)$. [Coordinate factorizations](SplitRoots.md)

## A necessary smoothness test at offset 15 and its higher-width relatives

Let $x>a>0$ be integers coprime to 6, $n=(x^2-1)/24$ and $j=(a^2-1)/24$. For $s=a$ or $s=-a$, let a prime $p\mid x-s$ satisfy

$$
p>\max(3,2a,2j),\qquad p^3>2n,\qquad p^2>2ax+a^2+1 .
$$

Then $p$ divides $n-j$ exactly once. It cannot divide the other signed factor, and $p^2>x+a$. The units digit of $n$ is $j<p/2$ and $p^3>2n$ rules out a carry at level three or higher. The sole remaining test is $\{n/p^2\}\ge1/2$. Write $x=py+s$. Direct expansion gives

$$
\frac n{p^2}=\frac{y^2}{24}+\frac{2sx-s^2-1}{24p^2}.
$$

The correction has the sign of $s$ and absolute value less than $1/24$. Also $y^2\equiv(x-s)^2\pmod{24}$ since $p^2\equiv1\pmod{24}$. The four possible square residues of an even integer are $0,4,12,16$. This gives the complete table.

| Positive $a$ modulo 12 | $p\mid x-a$ | $p\mid x+a$ |
| --- | --- | --- |
| $x$ | fails | fails |
| $x+6$ | passes | passes |
| $-x$ | fails | passes |
| $6-x$ | passes | fails |

Here “passes” means $v_p(C(n))\ge1$. For fixed $a$ and sufficiently large $x$, the single condition $p^3>2n$ implies the two other inequalities. On the Pell orbit $x=7U_{2r}\equiv7\pmod{12}$ by the addition law for $\alpha^2=49+10\sqrt{24}$. For each such fixed $a$ and all sufficiently large $r$, every ordinary witness with $d>j$ must have $P^+(n_r-j)\le(2n_r)^{1/3}$ for each fixed positive $a\equiv7\pmod{12}$ with $j=(a^2-1)/24$. Here $P^+$ is the greatest prime factor. A factorial square at the same width implies the same condition. This gives offsets $2,15,40,77,\ldots$ as the width increases.

At $j=15$, the two factors $x-19$ and $x+19$ correspond, up to a nonzero scalar and Laurent unit, to $7z^4-38z^2+7$ and $7z^4+38z^2+7$. The degree table and the theorem prove both remain irreducible on every index progression. For fixed $r$ their actual integer values can factor, and the size of the largest prime in those integer factorizations remains the arithmetic question. At $r=1$, $n_1=4902$ and $181\mid n_1-15$ already certifies a failure. At $r=63$, a certified 125-digit prime in this row excludes the 251-digit endpoint. [Certificate at index 63](IndicesAndSquares.md)
