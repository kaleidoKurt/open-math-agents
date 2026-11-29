# Four-spoke compatibility, wickets and fixed cross-ratios

A four-spoke star at \(p\) is a set of four distinct four-point carriers through \(p\). It is compatible when some nonidentity projectivity preserving each line through \(p\) simultaneously takes one of the three noncenter points on each carrier to a different noncenter point on the same carrier. All six directed choices on each carrier are allowed.

Over fields of characteristic three, fixed positive four-line density, a common cross-ratio on **all** four-lines, and \(\Omega(n^4)\) complete grids coexist with \(O(1/n)\) compatible-star fraction at **every** center. There is a corresponding wicket obstruction over arbitrarily large primes. Over \(\mathbb R\) a lattice construction below simultaneously gives \(n^{4-o(1)}\) complete grids, a common cross-ratio on all \(n^{2-o(1)}\) four-lines, and at most \(n^{-1+o(1)}\) compatible-star fraction. Its normalized four-line density tends to zero.

## Counting four spokes at one center

Given \(d\) four-carriers at \(p\), let \(m\) be the largest number of their \(3d\) noncenter points moved to selected points on the same carriers by one central projectivity. Write \(C_p\) for the number of compatible four-spoke subsets. Then

\[
 {\,\lceil m/3\rceil\choose4}\ \le C_p\le
 6^3{d\choose3}m+\frac16{3d\choose2}.                          \tag{1}
\]

A map attaining \(m\) moves points on at least \(\lceil m/3\rceil\) carriers. For the upper bound, if some witnessing assignment has three noncollinear source points, choose their three carriers and the directed move on each. A move \(X\mapsto Y\) on a spoke determines a unique scalar \(b\) with \(Y=[X+bp]\) after choosing nonzero representatives \(X,p\). Indeed \(Y\ne[p]\) and \(X,p\) are independent. A central map has the unique normalization \(G=I+p f^{\mathsf T}\), so this prescription requires \(f^{\mathsf T}X=b\). Three independent \(X\)'s determine at most one \(f\), and the chosen map has at most \(m\) additional moved roots. If all four chosen sources are collinear, their supporting line already determines them. Each such line uses six different pairs among the \(3d\) roots by the four-point cap. This proves (1), including the degenerate assignments.

In particular, for \(d\to\infty\), a fixed positive fraction of compatible unmarked four-stars is equivalent, up to constants, to \(m/d\) bounded away from zero. For a family of \(L\) four-point carriers on \(n\) vertices, write \(d_p\) for their degrees. Then \(\sum_p d_p=4L\). If \(L=n^{2-o(1)}\), at least \(2L\) of these incidences occur at vertices with \(d_p\ge2L/n\). As \(\binom{d_p}{4}\gg d_p(2L/n)^3\) there, the total number of four-spoke stars is \(\gg L^4/n^3=n^{5-o(1)}\).

## Central projectivities on the quartic

Work over an algebraically closed field of characteristic \(3\) or greater. The irreducible quartic
\[
  \mathcal C:\ Y^4=X^3Z,\qquad [X:Y:Z]=[1:t:t^4]\quad\text{on }X\ne0
\]
has a unique singular point \(u=[0:0:1]\), by the partial derivatives. Irreducibility follows from the relatively prime coefficients of this linear polynomial in \(Z\). Every projectivity preserving \(\mathcal C\) fixes \(u\). Its first two matrix rows have the form \((A,B,0),(C,D,0)\). Each affine point of \(\mathcal C\) remains affine, so \(A+Bt\ne0\) for all \(t\). Hence \(B=0\). After scaling, the first two output coordinates are \(1,b+at\) with \(a\ne0\). The last coordinate \(c+et+jt^4\) must equal \((b+at)^4\). The coefficient \(4a^3b\) of \(t^3\) forces \(b=0\). Thus every projective automorphism is \(\operatorname{diag}(1,a,a^4)\).

For a nonidentity diagonal map to be central, two diagonal entries must coincide. When \(a^4=1\), its center is \([0:1:0]\). When \(a^3=1\), its center is \([1:0:0]\). In characteristic three the latter case only gives the identity. Thus no point of the affine graph with \(t\ne0\) can center a nonidentity projective automorphism. For any other projectivity, evaluate its three coordinate rows \(P_0(t),P_1(t),P_2(t)\) on \([1:t:t^4]\). The polynomial \(P_1(t)^4-P_0(t)^3P_2(t)\) is nonzero of degree at most 16. If it vanished identically then the projectivity would take the irreducible curve onto itself. Consequently every central map at one of the indicated centers has at most 16 graph-to-graph matches, including its fixed matches. This holds even when projectivities over the algebraic closure are allowed.

### Characteristic three, with complete grids

Write \(q=3^k\), \(k\ge4\), and take the previously counted pair-packing example
\[
 T=\{[x:x^3:x^9]:x\in\mathbb F_q^\times\}
   =\{[1:t:t^4]:t\in(\mathbb F_q^\times)^2\},\qquad n=(q-1)/2 .
\]
The map from the vector space \(\mathbb F_q\) over \(\mathbb F_3\) to the three homogeneous coordinates is \(\mathbb F_3\)-linear. Two nonzero parameters give the same projective point exactly when they differ by a scalar in \(\mathbb F_3^\times\). On a line the parameter satisfies \(A x+B x^3+C x^9=0\), a nonzero polynomial whose kernel has dimension at most two over \(\mathbb F_3\). Thus the points on a spanned line are exactly the four rays of the parameter two-space generated by its endpoints. The four image points are an \(\mathbb F_3\)-subline, of cross-ratio \(-1\) in every order. There are \(n(n-1)/12\) carriers, and each center has \(d=(n-1)/3\) of them. The preceding quartic calculation gives \(m\le16\) at every center, so (1) bounds the compatible-star fraction by \(O(1/n)\). The projective-polynomial family and the pair-packing count predate the compatibility argument. [Earlier calculation and construction](fixed_cross_ratio_sections.md) · [Bluher, *On \(x^{q+1}+ax+b\)*](https://doi.org/10.1016/S1071-5797(03)00069-8)

There is an exact classification. Fix a center parameter ray \([y]\), put \(s=y^2\), and use \(p=(1,s,s^4)\). For a central map \(I+p(a,b,c)\), an input with \(t=x^2\) has output \([1+u:t+us:t^4+us^4]\), where \(u=a+bt+ct^4\). In characteristic three its quartic condition factors as
\[
 (t+us)^4-(1+u)^3(t^4+us^4)=u(t-s)^3(s-u^2t).
\]
For a noncenter source the map moves its point within \(T\) exactly when
\[
               L(x)=\pm y,\qquad L(x)=a x+b x^3+c x^9.
\]
Indeed the movable cases have \(u\ne0,-1\), and \(s=u^2t\) gives output affine parameter \(t(1+u)^2=(x\pm y)^2\), different from \(x^2,y^2\). The \(\mathbb F_3\)-linear polynomial \(L\) has degree at most nine. Each moved ray has exactly one representative solving \(L(x)=y\), so \(m\le9\). All moved representatives lie in \(L^{-1}(\mathbb F_3y)\), of vector dimension at most three.

The spokes at \([y]\) correspond to the projective rays of \(V=\mathbb F_q/\mathbb F_3 y\). Four distinct spokes are compatible **if and only if** their four quotient rays are linearly dependent. Necessity follows by projecting the preceding three-dimensional space. For sufficiency, first suppose the quotient span has dimension three. Choose a three-dimensional lift \(U\subset\mathbb F_q\) complementary to \(\mathbb F_3 y\) in its preimage. Four spanning points of \(\mathbb P(U)=\mathrm{PG}(2,3)\) miss some line. Indeed there are 13 lines; if no three of the four are collinear their four pencils cover 10, and if three are collinear their pencils cover 11. Thus there is a linear form \(\ell:U\to\mathbb F_3\) nonzero on all four rays. There is a unique polynomial \(L\) of the above form with \(L(z)=y\ell(z)\) on \(U\). Evaluation on three basis vectors of \(U\) is a linear map of three-dimensional \(\mathbb F_q\)-coefficient spaces; its kernel is zero because a nonzero polynomial of degree nine cannot vanish on the 27 points of \(U\). The resulting \(L\) is nonzero, and one of \(L,-L\) has \(1+L(y)/y\ne0\). This is precisely the determinant condition on the central map. Either sign still covers all four rays.

If the quotient span has dimension two, let \(U\) be its whole three-dimensional preimage. Prescribe \(L|_U\) with range \(\mathbb F_3y\) and \(L(y)=y\), again using the same interpolation. Each of the four quotient rays has a representative \(x\) with \(L(x)=\pm y\), because adding multiples of \(y\) changes \(L(x)\) by those multiples of \(y\). The determinant is \(2\ne0\). This covers all possible ranks.

After choosing two distinct quotient rays, their span has four rays, and the span of three independent rays has thirteen. Thus the exact fraction of compatible unordered four-stars is
\[
       1-\frac{(d-4)(d-13)}{(d-2)(d-3)}
                 =\frac{12d-46}{(d-2)(d-3)} .
\]
For \(q=81\) a direct enumeration of all 524,879 invertible nonidentity central matrices at \(y=1\) verifies the maximum of nine moved roots and all 715 compatible four-spoke subsets. For \(q=243\), direct vector-rank enumeration of the 91,390 four-subsets of the 40 quotient rays gives 130 of rank two, 28,080 of rank three and 63,180 of rank four. Hence 28,210 are compatible.

The same configuration contains \(\Omega(n^4)\) complete unmarked \(4\times4\) grids. In each four-dimensional \(\mathbb F_3\)-subspace \(U\) choose an identification with \(\mathbb F_3^2\otimes\mathbb F_3^2\). Its 16 rank-one rays are indexed by \(\mathbb P^1(\mathbb F_3)\times\mathbb P^1(\mathbb F_3)\). Holding either parameter fixed gives one of its eight four-point carrier lines. A \(3\times3\) subgrid already spans \(U\): two independent vectors in each factor supply a tensor-product basis of four of its points. Grids chosen from different \(U\)'s are distinct even after forgetting their labels. Their number is at least
\[
              {k\brack4}_3=\prod_{j=0}^{3}
                    \frac{3^k-3^j}{3^4-3^j}=\Omega(n^4).
\]
Deleting one column edge of each \(3\times3\) subgrid supplies distinct wickets on the same nine vertices. This direct count concerns unmarked carriers. The general wicket supersaturation argument also supplies \(\Omega(n^4)\) wickets for **every** choice of one marked triple per four-carrier. [Solymosi, §2.2](https://arxiv.org/pdf/2305.01193#page=5) · [Derivation of the counting consequence](wickets.md)

### Arbitrarily large primes

For \(p>3\), use the affine graph over \(\mathbb F_p\) and remove its origin. With \(\chi_p\) the quadratic character, the previously computed four-line count of this \((p-1)\)-point set is
\[
 L'_4=\frac{(p-1)\bigl[p+1-6(1+\chi_p(-2))\bigr]}{24}
        -\mathbf1_{p\equiv1\ (3)}\,\frac{p-1}{3}
       \sim p^2/24.
\]
The first term is the full graph count, from the Vieta equations for the four distinct abscissae. The subtraction counts four-lines through zero: the remaining nonzero abscissae on \(y=mx\) solve \(x^3=m\). The diagonal scalings act transitively on the retained centers, each of degree \(4L'_4/(p-1)\sim p/6\). Every centered map there has at most 16 matches. Thus (1) gives \(O(1/p)\) compatible-star fraction at each center even though every marking has \(\Omega(p^4)\) wickets. The common cross-ratio assertion above is specific to characteristic three. [Earlier full graph count](quartic-over-prime-fields.md)

## Real complete grids with few compatible stars

Take \(M=2^d\) and sixteen rational labels \((i,j)\in\{0,1,2,3\}^2\). For each ordered \(u,v,w,z\in[M]^d\), form
\[
                 X_{ij}=u+i v+j w+ij z .
\]
Every coordinate is an integer between 1 and \(16M\). Group the \(M^{4d}\) tuples by their sixteen squared norms \(\|X_{ij}\|^2\), with at most \(H^{16}\) groups for \(H=256dM^2+1\). Fix a largest group. In layer \((i,j)\), use **all** points \((i,j,x)\) with \(x\in[16M]^d\) of the prescribed norm for that layer. Denote the resulting finite set by \(S\), of size \(n\). A line of constant label meets one sphere in at most two points. A varying label projects injectively along the line into the integer \(4\times4\) square, which contains at most four collinear labels. Thus \(S\) is cap-four. Every carrier of size four projects to four equally spaced labels: their primitive lattice direction fits three steps in the square, so these are precisely its four consecutive points. The four marked points upstairs are equally spaced too.

Every tuple in the selected group gives a full \(4\times4\) grid on distinct points. On each row and column \(X_{ij}\) is affine in the varying label. Its three-by-three subgrid with indices \(0,1,2\) already determines all four input vectors from \(X_{00},X_{10},X_{01},X_{11}\). The layer labels recover these corners even from an **unordered** subgrid in the configuration. Consequently there are \(G\ge M^{4d}H^{-16}\) distinct full grids, distinct \(3\times3\) subgrids and distinct wickets. They work for the same global marking: on each horizontal or vertical label carrier mark the three points whose varying label is \(0,1,2\); mark any other carrier arbitrarily. All six marked rows and columns of every indicated subgrid are present. The assertion about this explicit real marking does not require a supersaturation theorem.

The number of points satisfies
\[
              M^d H^{-4}\le n\le16(16M)^d .
\]
The lower inequality uses four determining corners and \(G\le n^4\). It follows that \(\log n=d\log M+O(d)\), \(n\ge M^{d/2}\) for large \(d\), and \(G\ge n^4\exp[-O(\sqrt{\log n})]\). If \(L\) counts all four-point carriers, selecting rows indexed 0 and 1 in each grid determines the four corners, so \(G\le L^2\). Hence \(L\ge n^2\exp[-O(\sqrt{\log n})]\).

Every projective two-plane contains at most \((16M+1)^2\) source points. Its intersection with the finite affine chart has dimension at most two, and at most two coordinate functionals suffice to separate the points of such a flat. All coordinates belong to \(\{0,\dots,16M\}\). A generic homogeneous projection into the projective plane preserves every triple incidence, the full traces and the projective cross-ratios. The generic projection lemma bounds the matches of **every** nonidentity projectivity by \(4(16M+1)^2=n^{o(1)}\). The projection can be rational and its denominator can be chosen positive on the finite set. Thus all projected four-lines have the single unordered cross-ratio type of \(0,1,2,3\), including the value \(4/3\). By (1) the number of compatible four-stars is at most \(n^{4+o(1)}\), while their total is \(n^{5-o(1)}\). [Generic projection bound](generic-projective-matches.md)

The actual normalized four-line density of this family tends to zero. Before projection, for each progression orient its four points \(a,a+v,a+2v,a+3v\) and count it at its first endpoint. Distinct counted carriers at \(a\) give distinct matches from \(S/2\) into \(S\) under translation by \(a/2\), since \((a+2v)/2+a/2=a+v\). A fixed positive density of carriers would give a fixed positive fraction of endpoints with a fixed positive proportion of translation matches. The dimension-free popular-translation bound excludes this. Faithful projection preserves the total number of four-carriers. [Popular translations into a cap-four set](popular_shift_power_saving.md)

### A fixed rational template

More generally let \(K\subset\mathbb Q^r\) be a fixed finite cap-four label set, and prescribe some of its carrier lines. Let \(f_1,\ldots,f_t:K\to\mathbb Q\) be linearly independent as functions, with each \(f_j\) affine along all the labels of every prescribed carrier. Assume \(t\ge1\). Clear fixed denominators in the functions and labels. Let \(v_1,\ldots,v_t\in[M]^d\) vary and set \(X_s=\sum_j f_j(s)v_j\). All resulting coordinates lie in a fixed integral box \([-CM,CM]^d\). One may require the \(d\times t\) parameter matrix to have rank \(t\) while retaining at least \((1-t/M)M^{td}\) choices: the determinant of its first \(t\) rows is a nonzero degree-\(t\) polynomial, and an induction on the number of variables bounds its zero fraction on a product of \(M\)-element sets by \(t/M\).

Pigeonhole the \(|K|\) norms \(\|X_s\|^2\) at cost \((C^2dM^2+1)^{|K|}\); fill each layer with its chosen lattice sphere inside the box. The same line projection gives cap four. The copies indexed by the surviving parameter tuples are distinct as vertex sets, since the layer labels recover the role of each point and evaluations at \(t\) independent labels recover the parameters. Thus their number is at least \(M^{td}\exp[-O_K(d)]\), for \(M=2^d\) and constants depending also on the chosen functions. It is at most \(n^t\), while \(n\le |K|(2CM+1)^d\). In particular \(n\ge M^{d/2}\) eventually, and the count is \(n^t\exp[-O_{K,f}(\sqrt{\log n})]\) or larger. The plane cap remains \(O_{K,f}(M^2)\), so the same generic projection preserves the copies with \(n^{o(1)}\) matches for every nonidentity projectivity. The method of lattice points on a few spheres followed by generic affine projection has precedent in the construction of Solymosi and Stojaković. The separately indexed norm levels permit this simultaneous grid and template count. [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327)

Within a copy, full matrix rank means its point set is an affine injection of the scalar graph \(\{(s,f_1(s),\ldots,f_t(s)):s\in K\}\). Each prescribed label line has exactly its original complete trace in the whole new set: the physical line already meets every one of its label fibers, and its label projection is injective. Noncollinear labels cannot become collinear. Other collinearities of the label set persist precisely when all chosen functions satisfy their affine dependencies. To preserve all original incidences, impose the affinity condition on every original carrier. The finite-field countermodels and the real near-quadratic construction leave the fixed-positive-density real question open.
