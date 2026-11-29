# A quadratic substitution cannot split both remaining quartic factors

The first two remaining cyclotomic factors after the [three-term partial divisibility theorem](QuadraticRows.md) are $H_+(z)=z^4+z^3+z^2+z+1$ and $H_-(z)=z^4-z^3+z^2-z+1$. For **every polynomial $P\in\mathbf Q[T]$ of degree two, at least one of $H_+(P(T)),H_-(P(T))$ is irreducible over $\mathbf Q$**. In particular no choice of rational coefficients in a quadratic polynomial simultaneously factors the two rows. This tests one proposed way of reducing their prime-divisor problem.

## The rational points needed for the obstruction

The only rational solutions of

$$w^2=d^8+d^6+d^4+d^2+1$$

with finite $d$ are $(d,w)=(0,\pm1)$. Indeed, if $d\ne0$, take $v=d+1/d$ and $s=w/d^2$. Then $v\ne0$ and $s^2=v^4-3v^2+1$. Thus $(v^2,vs)$ would be a rational point of

$$E:\quad y^2=x(x^2-3x+1)$$

with positive first coordinate. In fact the only finite rational point on $E$ is $(0,0)$.

Here is a descent verification of that last assertion. In the usual descent by a rational 2-isogeny on $y^2=x^3+ax^2+bx$, the image of the first descent map is represented by squarefree divisors of $b$. The map takes a nonzero first coordinate to its squareclass, the identity to $1$, and $(0,0)$ to $b$. The curve $E$ has $b=1$, and every nonzero rational first coordinate must be positive by the sign of the cubic on the negative axis. This descent image has order one. The isogenous curve is $E': y^2=x(x+1)(x+5)$, with $b'=5$. Its image has at most the four classes $1,-1,5,-5$, all represented by its rational 2-torsion and identity. The product of the two image sizes is $2^{2+\operatorname{rank}E(\mathbf Q)}$, so $E$ has rank zero. [Descent formula and squareclass images, §2](https://www.imsc.res.in/~anupdixit/rankproblem.pdf)

The discriminant of $E$ is $80$. Counting modulo $3$ and $7$ gives four points in each case, including infinity. Good reduction injects the prime-to-residue-characteristic torsion. The two counts together bound the torsion order by four. There is just one rational point of exact order two, since $x^2-3x+1$ has discriminant five. A point of order four would have $x^2=1$ by the duplication formula $x(2P)=(x(P)^2-1)^2/(4y(P)^2)$. At $x=\pm1$ the cubic takes values $-1,-5$. This proves the point assertion. Translating $x$ by one identifies $E$ with the database curve $y^2=x^3-2x-1$, whose recorded rational group also has order two. [LMFDB curve 80.a3](https://www.lmfdb.org/EllipticCurve/Q/80/a/3)

## Applying the point calculation to both rows

Complete the square as $P(T)=c(T-a)^2+d$, with $a,c,d\in\mathbf Q$ and $c\ne0$. Put $K=\mathbf Q(\zeta)$ for a primitive fifth root of unity. Representatives for the two rows are $\zeta$ and $-\zeta$, each of degree four over $\mathbf Q$. If $H_+(P)$ is reducible then $(\zeta-d)/c$ is a square in $K$. Indeed, adjoining a root of $P(T)-\zeta$ adjoins $\zeta$ as well. If the quadratic over $K$ were irreducible, the extension would have degree eight over $\mathbf Q$, proving $H_+(P)$ irreducible. The same argument for $H_-(P)$ gives the necessary square $(-\zeta-d)/c$.

If both rows split, taking norms shows that $H_+(d)$ and $H_-(d)$ are squares in $\mathbf Q$, since $c^4$ is a square. Their product is the right side of the rational-point equation above. Hence $d=0$. The quotient of the two necessary squares in $K$ would then be $-1$. The unique quadratic subfield of the cyclic quartic field $K$ is $\mathbf Q(\sqrt5)$, so $K$ cannot contain a square root of $-1$. This rules out the last case.

The polynomial result also holds over $\mathbf Q(U_1,\ldots,U_m)$. Two generic proper factorizations could be specialized to rational coefficients while avoiding their finitely many zero denominators and leading coefficients. The specialized quadratic would contradict the result just proved.

## Integer inputs from a fixed rational map of degree two

Suppose instead that $P=A/B$ is a fixed rational map of degree two with rational coefficients, given in lowest terms. If its two poles coincide, that double pole is rational. A rational change of variable taking it to infinity turns the map into a quadratic polynomial, so this case is already excluded. If the poles are distinct, the discriminant of $A(T)-zB(T)$ is a quadratic $D(z)=a z^2+bz+c$ of degree two with nonzero discriminant, up to a fixed nonzero square. The homogenized quadratic in $T$ gives the same criterion when one pole is infinity. A rational preimage of an integer $z$ forces $D(z)$ to be a square in $\mathbf Q$.

After clearing fixed denominators by a square, take $a,b,c$ integral and write $D(z)=y^2$ with $y$ integral. Then

$$
                (2az+b)^2-a(2y)^2=b^2-4ac\ne0.
$$

For negative $a$ there are finitely many integral solutions. If $a$ is a positive square, factorization of the fixed nonzero right side again gives a finite set. For positive nonsquare $a$, the solutions of this fixed norm equation are contained in finitely many orbits under the units of a real quadratic order. For instance the principal ideals generated by the norm elements divide the fixed ideal generated by $b^2-4ac$. Each orbit contributes $O_P(\log Z)$ solutions with $|z|\le Z$, by the growth of powers of a fundamental unit. Thus every fixed degree-two rational substitution capable of splitting both rows would supply at most $O_P(\log Z)$ integer inputs of height at most $Z$. A separate argument would be needed on such a sparse sequence to establish the required binomial divisibilities.
