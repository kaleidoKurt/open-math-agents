# A global restriction on the common difference

Use the rational-center construction and its requirement that each irreducible factor's frozen second carry pass in every compatible prime class. Write \(x>y>0\) for the coprime, opposite-parity parameters of the primitive three-square progression, \(H=4xy(x-y)(x+y)\), \(s=u/v>0\) in lowest terms, and \(D\) for either adjoining discriminant. Then
\[
                   H=h z^2,\qquad h\mid 210 .
\]
In particular no prime above seven can occur to odd valuation. Moreover, outside finitely many primitive progressions any fully protected center must split exactly five of the six old signs. These conditions apply to the stated class test. A moving prime in an adverse class need not occur on a given polynomial progression. [Class test and denominators](../four-sites/FourSites.md)

## The local obstruction

For a factor with frozen baseline \(f^2p^{-2}/M\), put \(h'=M/\gcd(M,f^2)\), so the reduced numerator is a unit. Suppose prime classes at an odd \(\ell\mid h'\) can vary freely while all other prime-power coordinates are fixed. If \(\ell^2\mid h'\), inverse classes \(1+t h'/\ell\) give \(\ell\) equally spaced squared phases. They cannot all lie on the good closed semicircle. If \(\ell\parallel h'\), the resulting phases are a translate on the circle of an affine multiplicative-square coset modulo \(\ell\), with spacing \(1/\ell\). This follows by holding the unit at \(h'/\ell\) fixed in the Chinese remainder theorem.

Only \(\ell=3,5,7\) admit a square coset in any translated closed semicircle. Indeed, rotate such a semicircle to \(\cos\theta\ge0\). Then \(\sum\cos\theta\ge\sum\cos^2\theta\). For the \((\ell-1)/2\) angles of a coset, each of the two nontrivial Fourier sums at frequencies 1 and 2 has modulus at most \((1+\sqrt\ell)/2\), by the quadratic Gauss sum. Consequently \(\ell-1\le3(1+\sqrt\ell)\), which gives \(\ell\le16\). Checking the cyclic gaps of the square and nonsquare cosets at \(3,5,7,11,13\) gives the asserted list. The use of a *closed* semicircle permits either correction at a boundary.

The new factors have \(M=Hv^2\), \(G_\pm=vm+u\pm A\), and quadratic character belonging to \(\mathbb Q(\sqrt D)\). Every root \(r_i\) and the residue \(m\) are coprime to \(H\) by the primitive parametrization and \(m^2\equiv r_i^2\bmod H\). Since \(D\equiv m^2\bmod H\) and \(D\equiv1\bmod8\), its conductor is coprime to \(Hv^2\). Here the denominator theorem gives \(v=1\), or \(v=2\) and \(v_2(H)=3\). Thus all local units extend to compatible split prime classes. The two new reduced denominators actually belong to
\[
 1,2,3,4,6,8,12,15,20,24,30,40,56,84,120 .
\]
Their odd parts are squarefree by the equally spaced phases. At \(16\mid h'\), inverse units \(1\) and \(1+h'/4\) have squares differing by \(h'/2\), while neither baseline is a boundary. Hence \(h'\mid840\). For \(h'>2\) a good baseline must be strictly in the upper half, and enumerating square cosets on the divisors of 840 gives the displayed list. Only the exclusion of \(\ell>7\) is needed below.

Fix \(\ell>7\) with \(\ell^e\parallel H\). The two new denominators cannot contain \(\ell\). Thus \(\ell^{\lceil e/2\rceil}\mid G_+,G_-\), and
\[
                    u\equiv-vm\pmod{\ell^{\lceil e/2\rceil}}. \tag{1}
\]
In an old pair \(c\in\{\pm r_i\}\), exactly one sign has \(c\equiv m\bmod\ell\), equivalently \(c\equiv m\bmod\ell^e\). Its \(m+c\) is a unit at \(\ell\). If this old factor did not split as a polynomial, its prime character would correspond to
\[
              E_c=u^2-2cuv+Dv^2\equiv4v^2m^2\not\equiv0\bmod\ell .
\]
Its conductor is prime to \(\ell\), so we may vary the inverse prime freely at \(\ell\) and keep it equal to 1 on all the other conductor coordinates. This contradicts the semicircle obstruction for the reduced denominator of \((m+c)^2/H\). The three sides \(c\equiv m\bmod\ell\) therefore must split.

If \(e\) is odd, each opposite side \(c\equiv-m\bmod\ell^e\) cannot split. Indeed
\[
             E_c=(u-cv)^2+(D-c^2)v^2 .
\]
The first term is divisible by \(\ell^{e+1}\) by (1). The second has valuation exactly \(e\), since \(D-c^2=kH\), \(1\le|k|\le3\). Thus \(E_c\) has odd valuation.

## Elimination of odd valuations above seven

One prime above seven of odd valuation fixes exactly three split signs, one per old pair. Every other prime above seven must select those same signs. The four components \(x,y,x-y,x+y\) are pairwise coprime. For the signed roots \((x^2-2xy-y^2,x^2+y^2,x^2+2xy-y^2)\), the normalized signs modulo a prime in the four respective components are
\[
                        (-,+,-),\quad (+,+,+),\quad (-,+,+),\quad (+,+,-).
\]
These are pairwise distinct up to simultaneous negation. Thus all primes above seven would have to belong to a single component. The other three are \(S\)-units for \(S=\{2,3,5,7\}\).

Any three of the components yield one of the equations
\[
 y+(x-y)=x,\quad x+y=(x+y),\quad (x-y)+2y=(x+y),\quad (x-y)+(x+y)=2x.
\]
The three numbers in the relevant equation are pairwise coprime: in the last two equations \(x-y,x+y\) are odd and coprime. All are positive \(S\)-units. The complete \(S\)-unit solution list has 63 unordered positive triples and maximum right side 4375. This reduces the unbounded-height branch to 151 primitive input pairs, of which 138 have a unique component with a large prime and some odd large valuation. [Von Känel–Matschke, primary complete table](https://bmatschke.github.io/solving-classical-diophantine-equations/s-unit-equation/solutions_2_3_5_7.txt)

For each such pair, each of the two sign orientations, each adjoining \(D\), and each permitted \(v\), intersect the candidate numerators for the three forced signs by factoring the fixed nonzero integer
\[
          (w-u+cv)(w+u-cv)=(D-c^2)v^2.
\]
Taking all positive and negative divisors includes every integer square \(E_c=w^2\). Only two center choices survive these three necessary equations, and (1) leaves only \(x=10,y=1,H=3960,D=18121,u=68,v=1\), with split sides \(-79,-101,119\). The other sides \(79,101\) are both nonsquare. There are 16 candidates \(m\bmod3960\) satisfying \(m^2\equiv D\) and \(m\equiv-68\bmod11\). For every candidate, some \(c\in\{79,101\}\), \(t\in\{1,7,13\}\) have \(0<2((m+c)^2t^4\bmod H)<H\). The inverse prime class \(t^2\bmod H\) always has a lift in the splitting character: choose a lift of \(t\) coprime to the entire conductor and square it. This excludes the final center and proves the squareclass theorem. [Exact standard-library check](./s_unit_branch.py)

## Split count outside a finite family

Each of the pairwise coprime positive forms \(L_i=(x,y,x-y,x+y)_i\) has the shape \(h_i z_i^2\), with squarefree \(h_i\mid210\). If some \(L_i\) is an \(S\)-unit, so is \(z_i\). For each of the finitely many fixed tuples \(h_i\), the projective point \([z_1:z_2:z_3:z_4]\) lies on
\[
 h_3 z_3^2=h_1 z_1^2-h_2 z_2^2,\qquad
 h_4 z_4^2=h_1 z_1^2+h_2 z_2^2 .
\]
This complete intersection is geometrically integral and smooth of genus one. Over \(\overline{\mathbb Q}\), its function field over \(t=h_1z_1^2/(h_2z_2^2)\) is generated by the three independent square roots of \(t,t-1,t+1\). Their squareclasses are independent by their distinct finite simple zeros. Above each of \(0,1,-1,\infty\) the ramification index is 2, so Riemann–Hurwitz gives genus one. Smoothness of the displayed model follows as well from the rank-two Jacobian at all common zeros: each pair of columns of its coefficient matrix is independent before multiplication by the coordinates, and every point has at least two nonzero coordinates. On the affine chart \(z_i=1\) the ratios \(z_j/z_i\) are \(S\)-integers. Siegel's theorem gives finitely many such projective points. Each determines \(x/y\), hence at most one primitive \(x,y\). [Lang, Integral points on curves, Theorem 2](https://www.numdam.org/article/PMIHES_1960__6__27_0.pdf)

Outside this finite set, all four prime-component types occur, so the split sides must contain one representative of each of the four sign patterns up to simultaneous negation. If at most four old signs split, and every pair contains a split sign, at most one pair is fully split. This supplies at most two of the four pattern classes. Thus at least five signs split. Six are impossible: if both sides at \(r_i\) split, \((s^2+D)^2-4s^2r_i^2\) is a rational square, being the product of the two square radicands. At the adjoining discriminant \(D\) the same expression is \((s^2-D)^2\). Six split sides would therefore give four nonconstant rational squares in arithmetic progression, contrary to the four-squares theorem. A zero term cannot yield an exceptional four-square progression: it would have to be an endpoint and would force a rational square ratio 2. The only possible split count left is five.
