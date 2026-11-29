# Noncentral alignments on genuine four-point carriers

For every \(m\ge1\) the proposed circulant construction has a rational realization with
\[
 n=6m^2-3m+1,\qquad L_4=m^3,\qquad L_3=0,\qquad
 L_2=\binom n2-6m^3 .
\]
At each of the \(n\) points one can choose a single noncentral invertible affine map that moves one noncenter mark to another on **every four-point carrier through that point**. The total over all points of these aligned moves is exactly \(4m^3\), of order \(n^{3/2}\). The maps move their designated centers. If a projectivity is required to fix the center, a noncentral map induces a nonidentity Möbius map on its pencil and can fix at most two pencil lines.

## Rotation and size

Set \(D=r^2+r+1\) and
\[
  (\alpha,\beta,\gamma)=(r(r+1),r+1,-r)/D .
\]
Their sum is one and their pair-product sum is zero. Thus
\[
 R=\begin{pmatrix}\beta&\gamma&\alpha\\
                   \gamma&\alpha&\beta\\
                   \alpha&\beta&\gamma\end{pmatrix}
\]
is orthogonal, fixes the all-ones vector, and maps the column \(d=(\alpha,\beta,\gamma)^{\mathsf T}\) to \(e_3\). Set \(a=A+\alpha i,b=B+\beta j,c=C+\gamma k\), \(1\le i,j,k\le m\). Write \((v,w,f)^{\mathsf T}=R(a,b,c)^{\mathsf T}\). Orthogonality gives
\[
  S=a+b+c=v+w+f,\qquad Q=ab+bc+ca=vw+wf+fv .
\]
For \(P(s,t)=(-(s+t),s^2+st+t^2)\), the four marks \(P(a,b),P(a,c),P(b,c),P(v,w)\) therefore lie on \(y=-Sx-Q\).

For \(r=\sqrt2\) the ratios of every two of \(\alpha,\beta,\gamma\) are irrational. Within each of the first three types the abscissae are distinct. For the fourth type the displacement in \(v+w\) has coefficients
\[
 (\alpha(1-\alpha),\beta(1-\beta),\gamma(1-\gamma))
      =(-\beta\gamma,-\alpha\gamma,-\alpha\beta).
\]
They sum to zero and the ratio of the first two is \(\beta/\alpha\). Thus the abscissa distinguishes exactly the pairs \((i-k,j-k)\). Equal differences give equal \(v,w\) because \(Rd=e_3\). The number of possible difference pairs is \(m^3-(m-1)^3\): each class has one representative with \(\min(i,j,k)=1\). Different types have distinct generic base abscissae, since their omitted guards are \(A,B,C,f_0=\alpha A+\beta B+\gamma C\) respectively, up to order. There are consequently \(m^2,m^2,m^2,3m^2-3m+1\) points of the four types.

## All carrier traces

For a fixed type write its two independent base guards as \(s_0,t_0\), and its finitely many offsets as \((h,k)\). These guards are \(A,B\) or another pair for an original type, and the first two components of \(R(A,B,C)^{\mathsf T}\) for the rotated type. The omitted third guard is independent in every case. For an offset difference \((u,v)\ne0\), the abscissa difference is \(-(u+v)\ne0\). Under scaling of the three base guards by a large factor, the linear part of the secant slope in those guards is
\[
 -\frac{(2u+v)s_0+(u+2v)t_0}{u+v}.                         \tag{1}
\]
Two secant differences from three same-type marks can have identical forms in (1) only when their offset directions are proportional. Along any such direction the abscissa is affine nonconstant, and the ordinate is quadratic with positive leading coefficient \(u^2+uv+v^2\). Hence three same-type marks are generically noncollinear in both cases.

For any two different types the leading slope is \(-A-B-C\), because their two distinct guard-level marks belong to the common carrier of the guard-level quadruple. This linear form lies outside \(\langle s_0,t_0\rangle\) for every fixed type. Comparison with (1) excludes any two points of one type and a third point of another type. These are exclusions of finitely many nonzero determinant polynomials in \(A,B,C\). In particular every carrier has at most four points.

Every collinear triple of distinct types must use two of the three original types. After relabeling and translating the guards, these two points have the form \(P(A,B),P(A+u,C)\), for a fixed offset mismatch \(u\). If their collinearity with the proposed third type were a polynomial identity, specialize \(C=B-u\). The two abscissae now agree. For \(u\ne0\) their ordinates are generically different, since the product difference of the pairs \((A,B),(A+u,B-u)\) is \(u(B-A-u)\). The remaining original pair's abscissa differs from their common value with nonzero coefficient in \(A\). For the rotated type its abscissa differs with coefficient the component of the omitted rotated guard on \(A\), one of \(\alpha,\beta,\gamma\), all nonzero. Thus a third-type collinearity requires \(u=0\). The two original marks then come from a consistent triple of indices \(i,j,k\); their designated four-point carrier already contains exactly one point of each type. This proves that all lines with at least three points are precisely the \(m^3\) intended four-carriers. Different triples give distinct carriers because their first three marks recover \(i,j,k\).

As a separate check on the three original types, let the points be \(P(A,B),P(A+u,C),P(B+v,C+w)\) and put \(X=A-C,Y=B-C\). After subtracting the base carrier equation the latter two ordinates have residuals \((X-Y)u+u^2\) and \((Y-X)v-Xw+v^2+vw+w^2\), and the abscissa gaps are \(Y-u,X-v-w\). The highest degree terms of collinearity require \(u(X^2-XY)=vY^2-(v+w)XY\), which forces \(u=v=w=0\).

## One map for every point and every four-carrier

For an original pair \(p=P(a,b)\) take \(h=a-b\) and
\[
               g_{a,b}(x,y)=(x+h,\ y+h x-hb).
\]
This sends \(P(a,t)\) to \(P(b,t)\) for all \(t\), and \(P(a,b)\) lies on their joining line when the three parameters are distinct. The homogeneous matrix is unipotent and \(G-I\) has rank two for \(h\ne0\), so there is no projective center. The aligned locus at \(p\) is exactly the nondegenerate parabola parameterized by \(P(a,t)\), as follows either from the slope \(x-b\) or by taking the determinant of \(p,(x,y),g_{a,b}(x,y)\). Each designated four-carrier has exactly one moved noncenter source on this locus. At \(P(a,c)\) use \(g_{a,c}\) and at \(P(b,c)\) use \(g_{b,c}\) likewise.

For a rotated point \(p=P(v,w)\), fix a seed \((a_0,b_0,c_0)\) with \(R(a_0,b_0,c_0)=(v,w,f_0)\). Vary \((a,b,c)=(a_0,b_0,c_0)+t(\alpha,\beta,\gamma)\). The last rotated parameter is \(f_0+t\). Thus for all real \(t\) the points
\[
 U(t)=P(a,b),\qquad V(t)=P(a,c),\qquad p
\]
are collinear on a line of slope \(-a_0-b_0-c_0-t\). Both \(U,V\) are invertible affine images of \(t\mapsto(t,t^2)\). For \(U\) the linear abscissa coefficient is \(-(1-\gamma)\) and the quadratic ordinate coefficient is \(\alpha^2+\alpha\beta+\beta^2=1-\gamma>0\); for \(V\) replace \(\gamma\) by \(\beta\). Composing these affine identifications gives an invertible affine \(g_p\) with \(g_p(U(t))=V(t)\) on the entire parameter line.

The unique times when \(U,V\) respectively equal \(p\) are
\[
                 t_1=\frac{c_0-f_0}{1-\gamma},\qquad
                 t_2=\frac{b_0-f_0}{1-\beta}.
\]
It suffices to compare abscissae since all the carrier slopes are finite. The times differ generically: the numerator of \(t_1-t_2\) after a common denominator has nonzero original \(A\)-coefficient \(\alpha(\beta-\gamma)\). Therefore \(g_p(p)\ne p\). If \(g_p\) were central at some point, the infinitely many distinct lines \(U(t)V(t)\) would put that center at \(p\), an impossibility. The aligned determinant at \(p\) is a nonzero homogeneous quadratic since \(g_p\) does not preserve the entire pencil. It vanishes on the irreducible projective closure of the parabola \(U\), so that conic is its whole zero set. Each of the finitely many actual four-carriers through \(p\) contains exactly one noncenter source on it: \(U(t)\) for its corresponding indices. It moves to the distinct marked \(V(t)\). This proves the claimed \(4L_4\) count.

## Rational coordinates and exact checks

The parameter \(r=2m+1\) works over \(\mathbb Q\). The ratios \(\alpha/\beta=r\), \(\alpha/\gamma=-(r+1)\) exclude equal original-type abscissae on the bounded ranges. For \(\beta/\gamma=-(r+1)/r\), coprimality of \(r,r+1\) excludes an equality. Equality of rotated abscissae would require \(\Delta(i-k)+r\Delta(j-k)=0\), with each difference at most \(2m-2\) in magnitude, so the same classes are obtained. All remaining generic requirements on the guards avoid \(O(m^6)\) nonzero polynomials of degree at most three, since there are \(O(m^2)\) points and only triples, pairs and a bounded number of exclusions per point. A product-grid count for polynomial zeros permits positive integer guards of size \(O(m^6)\). The parameter denominator \(D\) is \(O(m^2)\), and \(v,w\) have denominator dividing \(D^2\). Scaling the two planar coordinates by \(D^2,D^4\) respectively and translating into the positive quadrant gives an integral box of side \(O(m^{20})=O(n^{10})\).

An independent exact verifier enumerates all spanned lines and all claimed pointwise maps at guards \((17,263,5449)\). It uses integer-pair arithmetic in \(\mathbb Q(\sqrt2)\) and exact fractions for the affine maps. For \(r=\sqrt2\) and again for \(r=2m+1\) it gives the same counts.

| \(m\) | Points | \(L_2\) | \(L_3\) | \(L_4\) | Aligned moves on four-carriers |
|---|---:|---:|---:|---:|---:|
| 3 | 46 | 873 | 0 | 27 | 108 |
| 4 | 85 | 3,186 | 0 | 64 | 256 |

[Exact enumeration](check_noncentral_fourth.py)
