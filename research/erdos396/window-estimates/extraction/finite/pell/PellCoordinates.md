# Two further factorizations on minho1511’s norm-103 orbit

Exactly **nine** of the nineteen functions $n-j$ factor nontrivially on this Pell conic. The seven previously split rows have $24j-23$ a square. The extra rows are $j=4$ and $j=11$. For $j=11$, every prime divisor $p$ with $p^8>864n^3$ supplies the required carry. The analogous guarantee for all $p^3>2n$ fails at the fifth iterate. At $j=4$ sufficiently large prime divisors always have zero carries. These conclusions give local tests on the orbit and leave the width-19 existence problem open.

## Integer and Laurent factors

Use minho1511’s recurrence $(y,z)\mapsto(577y+816z,408y+577z)$ from $(21,13)$, indexed from zero. Write $z^2=4x+77$, $y^2=8x+257$, $24n=x^2+23$. The public seven-row argument applies from iterate two and pays any $p^3>2n$ dividing $n-j$ for $j\in\{1,2,3,6,8,13,16\}$. [Original public board notes 347178 and 348727](https://lefttosolve.com/api/desk/board?problem=Erdos396.erdos_396)

The additional rational coordinate identities are

$$
24(n-4)=(x+2-z)(x+2+z),\qquad 24(n-11)=(x+4-y)(x+4+y).
$$

Set $K=\mathbb Q(\sqrt2)$, $u=y+\sqrt2z$, $f=u^4-822u^2+103^2$. The inverse coordinates are $y=(u+103/u)/2$, $z=(u-103/u)/(2\sqrt2)$, and $x=f/(32u^2)$. With $d=24j-23$ the polynomial representing the row after clearing the unit $24576u^4$ is $f^2-1024d u^4$. Its irreducible factor degrees over $K$ are

| Offsets $j$ | Degrees |
|---|---|
| $0,5,7,9,10,12,14,15,17,18$ | $8$ |
| $2,4,11$ | $4,4$ |
| $1,3,16$ | $2,2,4$ |
| $6,8$ | $2,2,2,2$ |
| $13$ | $1,1,1,1,4$ |

Here is a proof independent of a symbolic algebra library. At a root of the polynomial take $x^2=d$, $a=y^2=257+8x$ and $b=z^2=77+4x$. Then $K(u)=K(x,y,z)$ by the inverse coordinates. When $d$ is square and $x$ is one of its two signed roots, the degree is $2^r$ with $r$ the rank of $a,b$ modulo squares in $K$. Each such degree occurs $4/2^r$ times on that signed branch. A rational integer $t$ is square in $K$ if and only if $t$ or $2t$ is a rational square.

At a nonsquare $d$ in the table put $F=K(\sqrt d)$ and

$$A=N_{F/K}(a)=257^2-64d,\qquad B=N_{F/K}(b)=77^2-16d.$$

At each of the ten irreducible rows none of $A,B,AB$ is square in $K$. Consequently none of $a,b,ab$ is square in $F$, giving field degree $2\cdot4=8$. At $j=4$, $b=(x+2)^2$, while $A$ is nonsquare in $K$. At $j=11$, $a=(x+4)^2$, while $B$ is nonsquare in $K$. This gives the exact degree four for each of the displayed new integer factors. The finite square and nonsquare checks use only integer square roots. The optional symbolic check refactors every octic over $K$. [Reproducible verifier](verify.py)

### Passing to powers of the Pell unit

The ten degree-eight polynomials and all four new quartics remain irreducible after *every* substitution $u=c t^m$ with $m\ge1$ and $c=(21+13\sqrt2)(1+\sqrt2)^s$, $s\in\mathbb Z$. This includes the actual orbit and its subdivisions by any fixed congruence on the iterate, since $577+408\sqrt2=(1+\sqrt2)^8$.

For one such root let $E=K(x,y,z)$. At every prime above 103 the extension $E/\mathbb Q$ is unramified. Successive quadratic radicands are units there: the integer $2dAB$ is nonzero modulo 103 in every row concerned. At odd residue characteristic adjoining a square root of a unit is unramified, possibly trivial. Thus normalized valuations have $v(103)=1$. Since $u$ and $u'=y-\sqrt2z$ are integral and $uu'=103$, their valuations are zero and one in some order. The same holds for $21\pm13\sqrt2$, and $1+\sqrt2$ is a unit. The free sign change in $E/K$ sends $u$ to $u'$ or $-u'$. In each unsplit row one can change $z$. At row 4 change $y$, and at row 11 change $z$; each acts within the specified quartic component. At a place above 103, select this conjugate if necessary to get $v(u/c)=1$ or $-1$. Eisenstein applied to $T^m-u/c$, or to the reciprocal equation, gives relative degree $m$. If $t^m=u/c$ then $K(t)$ contains $K(u)$, proving the full multiplied degree. Thus fixed-index subsequences of the orbit cannot reveal further factors by this monomial reparametrization. Accidental integer factorizations at individual indices remain possible.

## Which additional large primes carry?

Write $F_s=x+g_s=hp$, $s=\pm1$, where $g_s=4+sy$ at row 11 and $g_s=2+sz$ at row 4. Set $E_s=23-2xg_s-g_s^2$. Then

$$\frac{24n}{p^2}=h^2+\frac{E_s}{p^2}.$$

The recurrence gives $y\equiv21$, $z\equiv13\pmod {24}$ and $x\equiv11\pmod{12}$. For $p>3$, $p^2\equiv1\pmod {24}$, so $h^2\equiv F_s^2\pmod {24}$. At row 11 the residues for $s=+,-$ are $0,12$; at row 4 they are $4,0$. In both rows $E_+<0<E_-$ from iterate two onwards, since $x\ge85966395773423$ and the two shifts have opposite signs and size $O(\sqrt{x})$.

At row 11, if $|E_s|<12p^2$, the fractional part of $n/p^2$ is at least $1/2$ for either sign. In particular $p^8>864n^3$ suffices. Indeed $|g_s|\le2.9\sqrt x$ for $x\ge10^4$, and consequently $|E_s|<6x^{3/2}$. The stated hypothesis gives $p^2>x^{3/2}/2$ by $x^2<24n$. Such a prime exceeds $2y$ and $18$, and $p^2>F_s$, so its exponent in the entire window is exactly one. The second digit provides it.

At row 4, $|E_s|<4p^2$ instead forces the fractional part of $n/p^2$ below $1/2$ on *both* signs. For $p>4n^{3/8}$ this bound holds because $|2\pm z|<2.1\sqrt{x}$ and $|E_s|<5x^{3/2}$ for $x\ge10^4$. Such a divisor has $n\bmod p=4$ and $p^3>2n$, leaving zero carries. Hence an actual width-19 witness on this orbit requires that both $x+2\pm z$ have all prime divisors at most $4n^{3/8}$. At iterate two, the plus and minus factors respectively exhibit certified failing primes $42983207158519$ and $28541293901$. For the second prime the exact $E_-$ test yields the zero carry directly.

There is a genuine obstruction to lowering the new row-11 theorem all the way to the published cube-root range. At iterate five,

$$
p=2137960114086314803331,\quad x+4+y=94964659716p,\quad p^3>2n,\quad n\bmod p=11,
$$

but $2(n\bmod p^2)=2257558307612365349465042471656879244747826 < 4570873449423968209546314924742069208695561=p^2$. The full Kummer count is zero and $v_p(n-11)=1$. A complete recursive Lucas certificate proves primality. [Integer verification](verify.py)

## Which primes can divide the ten unsplit rows?

There is also an exact necessary congruence sieve. At each of the ten rows a proportion $7/32$ of rational primes admits *any* point on the fibre over $\mathbb F_p$. At rows 4 and 11 the proportion is $3/8$. Divisors that occur on the particular Pell orbit form a subset.

To see this work over $F_0=\mathbb Q(\sqrt d)$. At each of the ten rows, the four classes $257\pm8\sqrt d,77\pm4\sqrt d$ are independent in $F_0^\times/F_0^{\times2}$. The norm of a dependence would force the parity of the two exponents in each conjugate pair to agree, by independence of $A,B$ in rational squareclasses. What remains is a product of $A,B$ that is square in $F_0$. The verifier checks that none of $A,B,AB$ or their multiples by $d$ is a rational square. Therefore the extension adjoining all four roots of these squareclasses has degree 16 over $F_0$ and 32 over $\mathbb Q$. It is Galois, since conjugation interchanges the pairs. Away from finitely many ramified primes, inert primes in $F_0$ give no point. Among the 16 Frobenius elements fixing $\sqrt d$, a point exists if both quadratic signs are positive at either value of $x$. Exactly $4+4-1=7$ sign patterns qualify. Chebotarev yields $7/32$. The same proof for rows 4 and 11 has two remaining independent signs: three of their four patterns qualify, giving $3/8$ in the full group of order eight. These proportions address modular solvability of each single fibre. They give no count of successful integer endpoints or averages of the Kummer marks. [Stevenhagen and Lenstra, Chebotarev’s density theorem](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf)
