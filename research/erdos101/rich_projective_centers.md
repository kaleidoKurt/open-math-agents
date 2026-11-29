# Rich central projectivities with arbitrary axes

Let \(T\subset\mathbb{RP}^2\) consist of \(n\) points, with at most four on each projective line. Fix \(0<\delta\le1\). A central projectivity is a nonidentity projective transformation represented by

\[
                  G=I+p f^{\mathsf T}
\]

with nonzero real column vectors \(p,f\) and \(1+f^{\mathsf T}p\ne0\). Its center is \([p]\), its pointwise fixed axis is \(\mathbb P(\ker f^{\mathsf T})\), and it preserves every line through its center. The center may lie on the axis.

**Real bound.** Suppose that each of \(h\) distinct centers in \(T\) has such a projectivity moving at least \(\delta n\) roots of \(T\) into \(T\). Then

\[
                      h=O_\delta(n^{1-c_\delta})
\]

for some \(c_\delta>0\). The axes may be arbitrary. In fact the argument permits sources \(A\), outputs \(B\), and centers \(P\) from different sets: \(|A|,|B|\le n\), \(B\) and \(P\) are cap-four, and each of the \(h\) chosen centers has \(\delta n\) matches from \(A\) into \(B\). It is enough even to count fixed matches, since at most five outputs are on the fixed locus of a nonidentity central projectivity.

The main intermediate bound is that for a cap-four \(X\subset\mathbb{RP}^2\) with \(|X|\le n\), the number of real projectivities taking at least \(\theta n\) of its points into itself is \(O_{\theta,\epsilon}(n^{1+\epsilon})\), for every \(\epsilon>0\) and all sufficiently large \(n\). Regular polygons already have linearly many such projectivities. The projective group and the cap here are independent of the affine chart.

## 1. Rich maps with one prescribed point image

For any real projective points \(o,o'\), the number of \(\theta\)-rich maps \(X\to X\) satisfying \(g(o)=o'\) is \(O_\theta(n)\). Neither point needs to belong to \(X\).

Project from \(o\) and \(o'\) respectively, taking the distinct pencil lines through members of \(X\) other than the respective center. These give two subsets \(U,V\) of real projective lines, each of size at most \(n\). The induced pencil map of \(g\) is a real Möbius transformation. It matches at least \((\theta n-1)/4\) members of \(U\) into \(V\), since at most four successful points lie on each source line and only \(o\) had to be discarded.

For completeness, the number of Möbius maps matching \(\gamma n\) members of two at-most-\(n\)-element subsets of \(\mathbb{RP}^1\) is \(O_\gamma(n)\) when \(\gamma n\ge3\) and \(n\) is sufficiently large. Follow the cyclic order of the matched source points and the corresponding order, possibly reversed, of their images. In each set the sum of the cyclic rank gaps is at most \(n\). At most \(\gamma n/8\) gaps in each set exceed \(8/\gamma\). Each such gap spoils at most two consecutive matched triples. At least \(\gamma n/2\) starting positions thus encode the map by its starting source and target ranks, orientation, and four rank gaps at most \(8/\gamma\). These data recover three ordered matches, which uniquely determine a real projectivity of the line. There are \(O_\gamma(n^2)\) encodings.

For each fixed pencil map \(\phi\), only \(O_\theta(1)\) rich lifts to a plane projectivity are possible. Fix one lift \(g_0\). Every other lift \(g\) has \(g g_0^{-1}\) fixing \(o'\) and inducing the identity on its pencil. For a vector \(v\) representing \(o'\), the induced linear map on \(\mathbb R^3/\langle v\rangle\) is scalar. Dividing its matrix by that nonzero scalar gives the unique normalization \(I+v\ell^{\mathsf T}\). For any given source point \(z\ne o\), the target must lie on the specified line \(\phi(oz)\). It has at most four choices in \(X\). Choose any vector representing \(g_0z\). Since that vector and \(v\) are independent, the projective target determines the number \(\ell^{\mathsf T}(g_0z)\) uniquely using this chosen representative. Three noncollinear source points and their images then determine the entire form \(\ell\). Each rich lift supplies \(\gg_\theta n^3\) ordered noncollinear source triples excluding \(o\): after the first two choices their joining line contains at most four points. There are at most \(4^3 n^3\) possible source and target triples for this fixed \(\phi\). This proves the bounded fiber and the pinned bound.

Summing over \(o,o'\in X\) gives \(O_\theta(n^2)\) rich projectivities in total: there are at most \(n^2\) pinned pairs, and each rich map supplies at least \(\theta n\) of them.

## 2. Real points fixed by a nilpotent matrix group

Every nilpotent subgroup of \(\mathrm{SL}_3(\mathbb R)\) has a subgroup of absolute bounded index which fixes a real projective point. By the Mal'cev–Platonov lemma it has an absolute bounded-index subgroup \(N\) simultaneously triangularizable over \(\mathbb C\). Thus \(N\) fixes some \(z\in\mathbb{CP}^2\). If \(z\) is real the assertion follows. [Breuillard, Green and Tao, *Approximate subgroups of linear groups*, Lemma 6.3 and Appendix B](https://arxiv.org/pdf/1005.1881#page=45)

Otherwise \(N\) fixes both \(z,\bar z\) individually. Their real join \(L\) is an invariant line. Send it to infinity by a real change of projective coordinates and choose its real basis so the two points become the circular points \([1:\pm i:0]\). Such a basis comes from the real and imaginary parts of a representative of \(z\). Real projectivities fixing both points now act in the complementary affine plane by complex similarities \(w\mapsto aw+b\), \(a\in\mathbb C^\times\), \(b\in\mathbb C\). Indeed the induced real linear part has both circular eigendirections and hence is a real multiple-and-rotation matrix. The projective image of \(N\) is nilpotent. If it contains \(g(w)=aw+b\) with \(a\ne1\), then it contains no nonzero translation \(T_v\): iterating commutators with \(g\) gives nonzero translations with vectors \((a-1)^jv\), contradicting nilpotence. All commutators of these similarities are translations because their multipliers commute. The group is therefore abelian and fixes the unique affine fixed point of \(g\). If all its multipliers are one, it fixes each real point of \(L\). This proves the real fixed-point assertion.

For use in the complex approximate-group theorem, consider also a left coset \(u\Gamma\) of a nilpotent subgroup of \(\mathrm{GL}_3(\mathbb C)\). If this coset meets \(\mathrm{SL}_3(\mathbb R)\), choose a real member \(b\) of the intersection. Then

\[
    (u\Gamma)\cap\mathrm{SL}_3(\mathbb R)
       =b\bigl(\Gamma\cap\mathrm{SL}_3(\mathbb R)\bigr).
\]

The real subgroup on the right is nilpotent, so this intersection is covered by an absolute number of real cosets each prescribing one real point image. By Section 1 each contains at most \(O_\theta(n)\) of the rich projectivities.

## 3. A nearly linear number of rich real projectivities

Identify \(\mathrm{PGL}_3(\mathbb R)\) with \(\mathrm{SL}_3(\mathbb R)\) via the unique real determinant-one representative \(M/(\det M)^{1/3}\). Work in the discrete multiplicative group for finite-set combinatorics. For \(\theta_0=\theta\) put \(\theta_{j+1}=\theta_j^2/2\). Let \(F_j\) be the set of all projectivities matching at least \(\theta_j n\) members of \(X\) into \(X\), and \(m_j=|F_j|\). If \(F_0\) is empty there is nothing to prove. For each fixed integer \(J\ge1\), all these sets up to \(J\) are finite when \(n\) is sufficiently large, by Section 1. They increase and \(m_J\le C_{\theta,J} n^2\). Thus for some \(0\le j<J\),

\[
                         m_{j+1}/m_j\le C_{\theta,J} n^{2/J}.          \tag{1}
\]

For each \(g\in F_j\) let \(D_g=\{x\in X:g(x)\in X\}\). Cauchy–Schwarz on \(X\) gives \(\sum_{g,h}|D_g\cap D_h|\ge\theta_j^2 n m_j^2\). At least \(\theta_{j+1}m_j^2\) ordered pairs have \(|D_g\cap D_h|\ge\theta_{j+1}n\). Each such pair has \(g h^{-1}\in F_{j+1}\), by using the distinct inputs \(h(x)\), \(x\in D_g\cap D_h\). The restricted product graph on \(F_j\times F_j^{-1}\) therefore has fixed positive density and product support at most \(m_{j+1}\).

Take \(K=\max(2,1/\theta_{j+1},m_{j+1}/m_j)\). Tao's polynomial noncommutative Balog–Szemerédi–Gowers theorem supplies an \(O(K^{O(1)})\)-approximate group \(D\) and a left coset \(uD\) containing \(\gg K^{-O(1)}m_j\) members of \(F_j\). The exponents are absolute, independent of \(J,\theta\). Theorem 2.5 of Breuillard, Green and Tao controls \(D\) in \(\mathrm{GL}_3(\mathbb C)\) by an approximate subgroup generating a nilpotent group, with \(O(K^{O_3(1)})\) left translates. In particular a single coset of such a nilpotent group contains at least \(c K^{-C}m_j\) of our real rich maps, with absolute \(c,C>0\) since the matrix dimension is fixed. Section 2 bounds the number in that coset by \(C_{\theta_j} n\). [Tao, *Product set estimates for non-commutative groups*, Theorem 5.4(ii),(iv)](https://arxiv.org/pdf/math/0601431#page=17) [Breuillard, Green and Tao, *Approximate subgroups of linear groups*, Theorem 2.5](https://arxiv.org/pdf/1005.1881#page=27)

Using (1) yields \(m_0\le m_j\le C_{\theta,J}n^{1+2C/J}\). For prescribed \(\epsilon>0\), choose \(J>2C/\epsilon\) before choosing \(n\). The result is \(m_0=O_{\theta,\epsilon}(n^{1+\epsilon})\). The constants may deteriorate as \(\theta,\epsilon\) decrease. The near-linearity here is for a fixed positive richness fraction. The result uses polynomial control from the cited linear-group theorem, not solely a qualitative fixed-\(K\) structure theorem.

## 4. Recovering central factors from their quotient

Choose exactly one rich, nonidentity central map \(G_i=I+p_i f_i^{\mathsf T}\) at each of the \(h\) different centers. This representative uses the repeated eigenvalue \(1\) on the axis, independently of the determinant-one lift used to count general group elements. Rescaling \(p_i\) and \(f_i\) inversely leaves the matrix unchanged. Since the matrix is nonscalar and is a rank-one perturbation of \(I\), this repeated-eigenvalue representative is unique. This includes the elation case \(f_i^{\mathsf T}p_i=0\).

The common-domain argument gives at least \(\delta^2 h^2/2\) ordered pairs \((i,j)\) whose projective quotient \(G_iG_j^{-1}\) matches at least \(\delta^2n/2\) members of \(B\) into \(B\). Use \(A\) for the Cauchy–Schwarz count and \(B\) as the input and output of the quotient. Section 3 bounds the possible quotient classes by \(O_{\delta,\epsilon}(n^{1+2\epsilon})\).

For a pair with distinct axes, \(i\ne j\), the column vectors \(p_i,p_j\) are independent and so are \(f_i,f_j\). Hence

\[
 \operatorname{rank}(G_iG_j^{-1}-I)=2,\qquad
 \operatorname{im}(G_iG_j^{-1}-I)
  =\operatorname{im}\bigl((p_i f_i^{\mathsf T}-p_j f_j^{\mathsf T})G_j^{-1}\bigr)
  =\langle p_i,p_j\rangle.                                             \tag{2}
\]

For a fixed projective quotient class represented by \(M\), the actual normalization \(G_iG_j^{-1}\) is one of at most three real scalar multiples of \(M\) having \(1\) as an eigenvalue. Indeed its reciprocal scalar must be a nonzero eigenvalue of \(M\), and (2) implies that such an eigenvalue exists. For each normalization of rank two after subtracting \(I\), its image in (2) gives one projective line containing both centers. That line contains at most four centers, so there are at most \(4\cdot3\) ordered distinct center pairs on it. Because one map was selected per center, this also bounds the number of factorizations. In total at most 36 of the different-axis pairs give each fixed projective quotient class. Repeated eigenvalues can only reduce the number of possible normalizations.

Let \(M_{\rm axis}\) be the maximum number of chosen maps with one fixed axis. The total number of same-axis ordered pairs, including the diagonal, is at most \(h M_{\rm axis}\). To bound \(M_{\rm axis}\) take this axis as the line at infinity. A central matrix \(I+p f^{\mathsf T}\) with that axis then acts in the affine chart as \(x\mapsto a x+b\), \(a\ne0\), also covering translations. At most four successful outputs lie on the axis, and any such image came from the axis itself. The affine output class has at most four on a line, so the common-axis rich-homothety bound gives \(M_{\rm axis}=O_\delta(n^{1-e_\delta})\) for some \(e_\delta>0\). Removing the at most four matched points costs at most half the threshold for sufficiently large \(n\). The estimate holds uniformly in the axis. [Rich planar homotheties](rich-homotheties.md)

Combining the counts gives

\[
             h\ll_{\delta,\epsilon} M_{\rm axis}+n^{1/2+\epsilon}.
\]

Choosing, for example, \(\epsilon=1/4\) proves a fixed power saving with \(c_\delta=\min(e_\delta,1/4)>0\). If there are only \(K\) maps per axis, the displayed estimate gives \(O_{\delta,\epsilon}(K+n^{1/2+\epsilon})\).

For a **pencil of axes**, all maps fix their common point \(o\). All quotients fix it as well. Section 1 then gives \(O_\delta(n)\) possible rich quotients directly, without Section 3. The sharper error is \(O_\delta(\sqrt n)\):

\[
             h\ll_\delta M_{\rm axis}+\sqrt n .
\]

## 5. Positive characteristic counterexample with centers on a conic

Let \(q\) be any odd prime power. In \(\mathbb P^2(\mathbb F_q)\) take the affine points of the two nonsingular conics

\[
        C_0:\ XZ=Y^2,\qquad C_1:\ XZ=Y^2+Z^2 .
\]

Their affine parts each have \(q\) rational points, are disjoint, and share a unique point at infinity in their projective closures. The union of the affine parts has \(n=2q\) and is cap-four. Put \(Q(X,Y,Z)=XZ-Y^2\), with associated symmetric bilinear form \(\langle\cdot,\cdot\rangle\) normalized by \(\langle x,x\rangle=Q(x)\).

For each of the \(q\) affine centers \(p\in C_1\), use its representative with \(Z=1\), hence \(Q(p)=1\). The reflection

\[
                    v\longmapsto v-2\langle v,p\rangle p
\]

is an involution preserving \(Q\). It gives a central projectivity with center \(p\), fixed axis the polar \(p^\perp\), and preserves \(C_0(\mathbb F_q)\). Its axes are the dual conic, so no three concur.

The four-point spokes admit an exact count. Write \(p=p_s=[s^2+1:s:1]\) and \(x_t=[t^2:t:1]\). The line \(p_sx_s\) has only these two affine intersection points. For \(u=t-s\ne0\) one has \(2\langle x_t,p_s\rangle=u^2+1\), and the reflected vector has last coordinate \(-u^2\). Normalizing that coordinate to one gives a point of \(C_0\) of parameter \(s-1/u\). In affine coordinates \((Y,X)\) the line has slope \(2s+u-1/u\). The second \(C_1\) parameter is therefore \(s+u-1/u\). The two points on each conic are distinct exactly when \(u^2\notin\{-1,1\}\). With \(\chi_q\) the quadratic character, each center thus moves exactly \(q-4-\chi_q(-1)\) roots of \(C_0\) on actual four-point spokes. Every four-point line accounts for four ordered center-root choices, giving

\[
             \frac{q(q-4-\chi_q(-1))}{4}
\]

four-point lines. This gives \(n/2\) distinct centers of fixed positive richness for arbitrarily large prime characteristic, with \(n=2q\).

## Scope

The local obstruction already occurs over \(\mathbb Q\). Given \(m\ge4\), put \(p=[0:0:1]\) and take three points \([1:i:u_{ij}]\), \(1\le j\le3\), on each of the \(m\) rays indexed by the distinct integers \(1\le i\le m\). Choose

\[
             u_{ij}=B^{\,2^{\,3(i-1)+j}},\qquad  B>2m+2
\]

with \(B\) an integer. The determinant testing collinearity of points on three distinct rays is a nonzero linear polynomial in three distinct \(u\)'s, with integer coefficients of magnitude at most \(m\). Substitution above keeps it nonzero by domination of the largest power of \(B\). A line through two points on one ray equals that ray. Hence the set of \(3m+1\) rational points is cap-four, and all \(3m\) remaining points lie on four-point spokes at \(p\).

A central projectivity at \(p\) acts in these coordinates by

\[
                   u\longmapsto a u+b+ci,\qquad a\ne0 .
\]

Moving points on four distinct rays with slope indices \(i_1,i_2,i_3,i_4\) into other selected points on those rays would force the determinant with rows \((u_{\mathrm{src},k},1,i_k,u_{\mathrm{tgt},k})\) to vanish. The four pairs of variables are disjoint, and the two in each pair are distinct. The coefficient of \(u_{\mathrm{src},1}u_{\mathrm{tgt},2}\) is \(\pm(i_4-i_3)\ne0\). Every monomial is a product of two different \(u\)'s, with coefficient of magnitude at most \(m\). The binary exponents ensure different monomials yield different powers of \(B\), so domination again prevents vanishing. Any fixed central map moves at most nine selected points into the set. This excludes even a constant-fraction inference about a single completely rich center. The construction has only \(m\) four-point lines. Whether quadratic global line density forces a useful structured subfamily remains open.
