# Sharp noncentral projective alignment on genuine four-point lines

For every \(m\ge2\) there is a rational planar set with
\[
                 n=6m^2-3m+1
\]
points, at most four on any line, and exactly \(m^3\) four-point lines. At each of \(3m^2\) centers one noncentral affine projectivity moves a marked point to a different mark on each of \(m\) distinct four-point spokes. All coordinates can have polynomial height in \(m\). Here noncentral means that the map does not preserve the pencil at the specified center.

This proves sharpness, up to an absolute constant, of the \(O(n^{3/2})\) upper bound for the sum over centers of the maximum number of aligned moves of a noncentral projectivity. Every counted move has a third noncenter witness on its line.

## The contact bound

For each marked \(p=[P]\) choose any nonsingular projective matrix \(G\) not preserving its pencil, and count moves \([X]\mapsto[GX]\) where \([P],[X],[GX]\) are distinct, marked and collinear. Their sources lie on the proper quadratic \(C:\det(P,X,GX)=0\). If this quadratic were identically zero, every line through \(p\) would map into itself by considering its entire point set. The outputs lie on \(GC\). Both curves contain \(p\), using \(G^{-1}p\in C\) for the second assertion. More than eight moves on a four-capped set force both conics to be nonsingular and geometrically irreducible: the real points of a degenerate quadratic are covered by at most two real lines or a single point. The conics are distinct since equality would put the distinct collinear \(p,x,Gx\) on one nonsingular conic.

For \(t>2\sqrt n\), choose \(t\) marked points on each of \(h\) distinct conics with at least \(t\) marks. Bézout bounds pairwise intersections by four. Cauchy–Schwarz on the point multiplicities gives
\[
                 h^2t^2/n\le ht+4h(h-1),
                 \qquad h\le nt/(t^2-4n).
\]
Thus at most \(2n/t\) such conics occur when \(t\ge\sqrt{8n}\). An ordered pair of distinct source and output conics allows at most four centers. The number of centers admitting \(t\) aligned moves is therefore \(O(n^2/t^2)\) for \(t\ge\max(9,\sqrt{8n})\). Below that threshold there are at most \(n\) marked centers. Summing these tail bounds gives \(O(n^{3/2})\). Separate four-capped source and target sets of at most \(n\) points also work, counting their conics separately.

## Four classes of marks

Write
\[
    P(u,v)=(-(u+v),u^2+uv+v^2).
\]
The three points \(P(a,b),P(a,c),P(b,c)\) lie on
\[
    L(a,b,c):\quad y=-(a+b+c)x-(ab+bc+ca).
\]
Indeed direct substitution gives zero residual \(y+(a+b+c)x+ab+bc+ca\). If a real orthogonal matrix fixing \((1,1,1)\) sends \((a,b,c)\) to \((v,w,f)\), then sums and squared norms agree, hence \(ab+bc+ca=vw+wf+fv\). Thus \(P(v,w)\) lies on the same line.

For \(r=4m+1,\ D=r^2+r+1\) use
\[
   \alpha=r(r+1)/D,\quad\beta=(r+1)/D,\quad\gamma=-r/D,\qquad
   R=\begin{pmatrix}\beta&\gamma&\alpha\\
                     \gamma&\alpha&\beta\\
                     \alpha&\beta&\gamma\end{pmatrix}.
\]
The three entries have sum one and pairwise product sum zero. Consequently their squared norm is one, the rows of \(R\) are orthonormal, and \(R(1,1,1)^{\mathsf T}=(1,1,1)^{\mathsf T}\). In particular \(R(\alpha,\beta,\gamma)^{\mathsf T}=(0,0,1)^{\mathsf T}\).

Choose three initially independent real parameters \(A,B,C\). For \(1\le i,j,k\le m\), set
\[
 a=A+\alpha i,\qquad b=B+\beta j,\qquad c=C+\gamma k,\qquad
 (v,w,f)^{\mathsf T}=R(a,b,c)^{\mathsf T}.
\]
Use the three classes \(P(a,b), P(a,c), P(b,c)\) and the fourth class \(P(v,w)\). The first three have \(m^2\) marks each. Within each class, distinct offsets have different pair sums. For the first class a sum coincidence requires \(r\Delta i+\Delta j=0\). For the second it requires \((r+1)\Delta i-\Delta k=0\), and for the third \((r+1)\Delta j-r\Delta k=0\). Because \((r,r+1)=1\) and every difference has magnitude \(<m<r\), each forces both differences to vanish.

In the fourth class the offset pair \((v-v_0,w-w_0)\), where \((v_0,w_0,f_0)=R(A,B,C)\), depends only on \(I=i-k,J=j-k\). This follows from \(R(\alpha,\beta,\gamma)^{\mathsf T}=e_3\). The increments of its pair sum are \(\alpha(1-\alpha)=-\beta\gamma\) for \(I\) and \(\beta(1-\beta)=-\alpha\gamma\) for \(J\). Equal sums therefore imply \(\Delta I+r\Delta J=0\), hence \(\Delta I=\Delta J=0\) since \(|\Delta I|\le 2m-2<r\). The possible \((I,J)\) are the integer points with \(\max(0,I,J)-\min(0,I,J)\le m-1\). At level \(h\ge1\) this difference equals \(h\) at \(6h\) lattice points on the boundary of the corresponding hexagon. The fourth class has \(1+3m(m-1)\) marks.

The four classes have different first-coordinate leading terms as polynomials in \(A,B,C\): the omitted parameter from their pair sum is respectively \(C,B,A,f_0\). These four linear forms are distinct. A generic choice makes all four mark classes disjoint.

## The four-point cap

In any one class write the two parameters as \(S+u,T+v\), with independent guards \(S,T\) and fixed offsets. The offsets have distinct sums \(z=u+v\). After removing the common coordinate terms, the abscissa is \(-z\) and the ordinate is
\[
                   S(2u+v)+T(u+2v)+u^2+uv+v^2.
\]
If three such marks were identically collinear in the guards, the coefficient of \(S\) would require \(2u+v=z+u\) affine-linear in \(z\) on the three chosen offsets. Write \(u=u_0+h z\), \(v=-u_0+(1-h)z\). The guard-independent term \(u^2+uv+v^2\) has quadratic coefficient \(h^2-h+1>0\), precluding collinearity at three different \(z\). Hence every one-class triple is excluded for generic guards.

Nor can two points of one class be collinear with a point of another class for generic guards. Scale \((A,B,C)\) by \(\tau\), leaving offsets fixed. For a secant through two points of the same class, its slope divided by \(\tau\) tends to a fixed linear form in that class's **two** guards \(S,T\), since its constant horizontal difference is a nonzero offset difference. For a secant between two classes, the corresponding limit is the slope of their baseline points \(P(S,T)\) before adding offsets. All four baseline points are on \(L(A,B,C)\) and have distinct first coordinates for generic guards. This limit is therefore \(-(A+B+C)\). The third guard omitted by the chosen class, one of \(C,B,A,f_0\), is independent of its two used guards, and their sum with that third guard is \(A+B+C\). The two limiting slopes cannot agree identically as functions of \(A,B,C\). Thus each mixed triple reusing a class has a nonzero collinearity determinant polynomial. A line meeting two classes has at most one point from each class. Together with the one-class cap of two, this proves the full cap of four.

## Exact line count

A four-point line must use each class once. Its first three marks, if generically collinear, come from a single coherent triple \(a,b,c\). To verify this last condition, absorb chosen offsets into the independent guards, so any triple from the first three classes reads
\[
                   P(A,B),\quad P(A+u,C),\quad P(B+v,C+w).
\]
Write \(X=A-C,Y=B-C\). Relative to \(L(A,B,C)\), the three vertical residuals are
\[
              0,\quad u(X-Y)+u^2,\quad v(Y-X)-wX+v^2+vw+w^2 .
\]
The horizontal differences from the first point are \(Y-u\) and \(X-v-w\). The homogeneous quadratic part of the collinearity equation is
\[
                   vY^2-(v+w)XY=uX^2-uXY .
\]
Comparison of coefficients forces \(u=v=w=0\). Thus only the coherent triples can be identically collinear. Every coherent triple does give its fourth point \(P(v,w)\) by the orthogonal identity, and that point is unique by the cap. Different index triples have different lines since a line contains at most one mark from each class and the first three marks recover all three indices. This proves the exact count \(m^3\), and disjointness of classes gives \(n=6m^2-3m+1\).

All unwanted coincidences or collinearities were excluded by \(O(n^3)\) nonzero rational polynomials in three guards of degree at most three. Distinct values \(a,b,c\) across classes can be imposed by the same argument. The elementary grid zero bound for a polynomial of degree at most three gives at most \(3H^2\) zeros in \(\{1,\ldots,H\}^3\). Taking \(H\) larger than three times the number of exclusions gives integer guards of polynomial size in \(m\). The finitely many denominators from \(R\) and \(P\) divide \(D^4\), also polynomial in \(m\).

## The noncentral maps

At \(p=P(a,b)\) put \(d=b-a\ne0\). The affine transformation
\[
                       g_{ab}(x,y)=(x-d,\ y-dx+db)
\]
has determinant one in its linear part, and it sends \(P(a,c)\) to \(P(b,c)\) for every \(k\). All four points on the corresponding spoke are distinct. The first coordinate changes by a nonzero constant, so \(g_{ab}\) does not fix the finite point \(p\) and cannot preserve its pencil. These are \(m\) different spokes at each of the \(m^2\) centers of type \(AB\). Permuting the roles gives the same count at every center of type \(AC\) or \(BC\). The sum of the maxima over centers is consequently at least \(3m^3=\Theta(n^{3/2})\).

As an independent finite check, exact integer arithmetic with \((A,B,C)=(17,17^4,17^{16})\) gives respectively \(46,136,361\) points at \(m=3,5,8\). Enumerating all pair lines gives maximum occupancy four and exactly \(27,125,512\) four-point lines. Every specified shear move was checked. The generic choice and grid argument above establish the result for all \(m\).
