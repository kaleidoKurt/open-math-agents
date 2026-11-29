# Partial four-nets in the real projective plane

Color the marks of a real projective point set with four disjoint roles of size \(m\) each. Assume that every line contains at most four marks. A rainbow line contains one mark of each role. In the dual plane the marks become four classes of lines and a rainbow line becomes a crossing of four lines, one from each class. If there are \(E\) such crossings, each pair of classes has exactly \(h=m^2-E\) pairs of lines whose intersection fails to be rainbow. Count these missing pairs with multiplicity when several pairs meet at one point.

For \(m\ge2\), the deficit satisfies \(h\ge m-1\). A curve containing the missing intersections also gives an explicit rational formula for the cross-ratios at the remaining original crossings. The finite-size hypothesis matters. There is a countable rational configuration that completes **every** mixed pair, has uniformly few marks on each fixed-degree curve, and has at most \((s-2)/2\) four-point lines inside any finite subset of \(s\ge2\) marks.

## A linear deficit from the four line products

Let \(A,B,C,D\) denote the products of the \(m\) homogeneous linear equations of their respective dual classes. For an \(A\)-line \(a_i\), write \(d_i\) for its number of rainbow crossings. Then \(\sum_i(m-d_i)=h\).

Suppose \(h<m-1\). Some \(a_1\) has \(d_1=m\). On \(a_1\) the restrictions of \(B\) and \(C\) are nonzero homogeneous forms of degree \(m\) with the same \(m\) distinct roots. Thus \(C-\lambda B\) is divisible by \(a_1\) for some nonzero scalar \(\lambda\). The same argument makes \(D-\mu B\) divisible by \(a_1\).

Suppose the linear equations of \(m-t\) different \(A\)-lines have been divided out of both differences, with \(1\le t\le m-1\). Each remaining \(a_i\) contains \(d_i\) distinct zeros of both residual degree-\(t\) forms. At a rainbow crossing the four roles already account for all four lines allowed through that point, so none of the factors divided out vanishes there. If \(d_i>t\), the whole line \(a_i\) divides both residual forms. If every remaining \(d_i\le t\), their contribution to the deficit is at least \(t(m-t)\ge m-1\). Induction therefore divides out all \(m\) factors of \(A\).

It follows that \(C=\lambda B+\nu A\) and \(D=\mu B+\xi A\) for real constants. The four products are pairwise nonproportional since their linear factors are disjoint. Any two of them span the same pencil, so every intersection between lines of two different classes lies on a factor of each of the other two products. The point cap gives exactly one line from each class at every such intersection. This is a finite real four-net of order \(m\). In characteristic zero its ordered cross-ratio must satisfy \(x^2-x+1=0\), which has no real root. This proves \(h\ge m-1\). The same proof tests individual degree lists: after dividing out a full row, there must be a stage with \(t\) lines left and each remaining degree at most \(t\). [Korchmáros, Nagy and Pace, Theorem 4.2](https://arxiv.org/pdf/1306.5779#page=7)

## A curve through the missing crossings controls the cross-ratios

Suppose a nonzero real form \(H\) of degree \(d\) vanishes at every nonrainbow point of \(A\cap B\). At a basepoint \(x\), let \(a_x,b_x\) be the numbers of \(A\)-lines and \(B\)-lines through it. Set

\[
 e=\max\bigl(\{1\}\cup\{a_x+b_x-1:x\in A\cap B\text{ is nonrainbow}\}\bigr).
\]

The cap gives \(e\le3\). There are homogeneous real forms \(P,Q,R,T\) of degree \(ed\) such that

\[
 H^e C=P A+Q B,\qquad H^e D=R A+T B.
\]

To see this, work in affine coordinates centered at a basepoint. Up to units in its local ring, \(A,B\) are coprime homogeneous binary forms of degrees \(a_x,b_x\), obtained from the factors through that point. Their quotient ring has Hilbert series \((1+z+\cdots+z^{a_x-1})(1+z+\cdots+z^{b_x-1})\), by the two-term complete-intersection resolution. Hence the local ideal \((A,B)\) contains the \((a_x+b_x-1)\)-st power of the maximal ideal. At a nonrainbow point \(H^e\) belongs to that ideal. At a rainbow point \(a_x=b_x=1\) and \(C,D\) vanish. All complex basepoints here are real because every factor is a real line. Noether's local-to-global theorem for two plane curves now gives the two homogeneous identities. Taking real parts yields real coefficients. [Fulton, *Adjoints and Max Noether's Fundamentalsatz*](https://arxiv.org/abs/math/0209203)

At a rainbow point \(x\) off \(H=0\), use affine differentials. The covectors \(dA,dB\) are independent, and \(H(x)^e dC=P(x)dA+Q(x)dB\), \(H(x)^e dD=R(x)dA+T(x)dB\). The four tangent directions are distinct. Thus all four coefficients and \(PT-QR\) are nonzero at \(x\). With the convention \([a,c][b,d]/([a,d][b,c])\) for the ordered cross-ratio, where brackets denote two-dimensional determinants, the four concurrent lines have cross-ratio

\[
                       \frac{Q(x)R(x)}{P(x)T(x)}.
\]

These are the original lines of the four roles. The displayed rational function has numerator and denominator of degree at most \(2ed\le6d\). When every basepoint has one line of each of \(A,B\), the bound is \(2d\). This conclusion is meaningful on the rainbow points outside the locator. For example, if \(H\) contains no \(A\)-line then at most \(dm\) rainbow crossings are on it. A positive density of rainbow crossings by itself supplies no bounded value of \(d\) in this argument.

## Concentration when the deficit tends to zero as a fraction

In the primal plane, write \(\varepsilon=h/m^2\). For absolute \(c,C>0\) and all sufficiently small \(\varepsilon>0\), some role has at least \(cm\) marks in a projective ball of angular radius \(C\varepsilon^{1/12}\) after radial isotropic normalization. The statement holds in every such normalization.

Choose an invertible real linear change of homogeneous coordinates and unit representatives \(x\) so that the average of \(xx^{\mathsf T}\) on the \(4m\) marks equals \(I_3/3\). Barthe's radial isotropic position theorem applies. A one-dimensional vector subspace contains at most one mark and a two-dimensional subspace contains at most four. For \(m\ge2\) their fractions are strictly less than \(1/3\) and \(2/3\), respectively. [Barthe](https://arxiv.org/abs/math/9705210) · [Hardt and Moitra, basis-polytope formulation](https://proceedings.mlr.press/v30/Hardt13.pdf)

Let \(M_i\) be the average of \(xx^{\mathsf T}\) on role \(i\). Each has trace one and \(\sum_i M_i=4I_3/3\). The sum of squared inner products over all pairs in different roles, divided by \(m^2\), is

\[
 \sum_{i<j}\operatorname{tr}(M_iM_j)
 =\tfrac12\left(16/3-\sum_i\operatorname{tr}(M_i^2)\right)\le2.
\]

For a single rainbow quartet \(L\), its four representatives are in one two-dimensional subspace. Choose angular coordinates \(\theta_j\) there and put \(z_j=e^{2\mathrm i\theta_j}\). Its contribution \(W_L\) to the pair sum satisfies \(W_L=2+|\sum_jz_j|^2/4\), by \(\cos^2\theta=(1+\cos(2\theta))/2\). Each cross-role pair occurs on at most one rainbow line. Therefore \(\sum_L(W_L-2)\le 2h\).

For a chosen member \(i\) of the quartet,

\[
 \prod_{j\ne i}|\langle x_i,x_j\rangle|\le\tfrac12\sqrt{W_L-2}.
\]

Indeed, set \(f(Z)=\prod_j(Z-z_j)\). Its third elementary symmetric coefficient is \((\prod_jz_j)\overline{\sum_jz_j}\). Subtracting \(f(z_i)=0\) from \(f(-z_i)\) gives \(|f(-z_i)|\le4|\sum_jz_j|\). The left side equals \(16\prod_{j\ne i}|\langle x_i,x_j\rangle|\). For \(\varepsilon\le1/4\), at least \(m^2/2\) quartets have \(W_L-2\le8\varepsilon\). Applying this bound to their first role and selecting one of the other three roles gives two classes with at least \(m^2/6\) pairs satisfying \(|\langle x,y\rangle|\le\eta\), for \(\eta=(\sqrt{8\varepsilon}/2)^{1/3}\).

To count these pairs, draw two independent uniform source marks \(x,x'\). The expected fraction of target marks in both their \(\eta\)-orthogonal bands is at least \(1/36\) by Cauchy–Schwarz. If their projective angle is at least \(\sqrt\eta\), choose orthonormal coordinates with \(x=(1,0,0)\) and \(x'=(\cos\theta,\sin\theta,0)\), \(0<\theta\le\pi/2\). The first two coordinates of a common target direction then satisfy \(|y_1|\le\eta\) and \(|y_2|\le2\eta/\sin\theta=O(\sqrt\eta)\). All common targets lie in a single projective ball of radius \(C_0\sqrt\eta\). If every ball of that radius contained fewer than \(m/100\) marks of each of the two roles, the probability of drawing close source marks would be at most \(1/100\), and otherwise the common target fraction would be at most \(1/100\). This contradicts \(1/36>2/100\). The radius has the asserted order. The cap limits exact collinearity, while arbitrarily tight clusters of distinct marks are possible.

## An infinite rational four-net with sparse finite subsets

There exist four disjoint countably infinite sets of rational projective marks such that every carrier determined by two different roles contains exactly one mark of each role. Every line contains at most four marks. For each \(d\ge2\), every absolutely irreducible complex plane curve of degree \(d\) contains at most \(d^2+1\) marks. Moreover, for any finite subset \(X\) of \(s\ge2\) marks, the numbers \(t_j(X)\) of lines containing exactly \(j\) marks of \(X\) satisfy

\[
                         t_3(X)+2t_4(X)\le s-2.
\]

Start with four rational points in general position, one of each role. At any stage a line containing points from different roles has at most one point of each role. Enumerate all mixed pairs of the current finite set and process this finite list before starting the next stage. To complete a pair, insert one rational point of each missing role on its carrier \(L\), one insertion at a time. Avoid the existing points and all other lines determined by pairs of existing points. This excludes finitely many points of \(L\). As a result, \(L\) is the only previously determined line to which the new mark belongs. Each newly formed mixed line other than \(L\) has just two marks. These properties preserve the cap and the distinct-role condition by induction.

Impose one more finite exclusion at every insertion. If \(k\) marks have already been chosen, for each \(2\le d\le\sqrt{k-1}\) avoid all absolutely irreducible curves of degree \(d\) already containing \(d^2+1\) of those marks. There are finitely many: each subset of \(d^2+1\) determines at most one such curve by Bézout. Each excluded curve meets \(L\) in finitely many points because it is irreducible of degree at least two. The rational line determined by the pair still has infinitely many available rational points. This proves the curve bound at each finite stage and therefore in the union. It also bounds the marks on reducible curves of any fixed degree by summing over their components, with four allowed for each line.

Every pair eventually appears in a finite list. The union is infinite: a finite completed set would be a finite four-net, after duality. Indeed projection through a mark of a third role gives a bijection between any two roles, so the four finite sizes would be equal. The initial noncollinear seed precludes a completed net of order one. The finite real four-net theorem rules out every larger finite order. The same bijections imply that all four roles in the resulting countable union are infinite.

Finally, give \(X\) the insertion order, using any order on the initial four marks. On each line meeting \(X\) in three or four marks, charge all marks of \(X\) after its first two to that line. A charged mark lay on a line determined by two earlier marks at the moment of its insertion. Each inserted mark has just one such line, and general position prevents a charge to an initial mark. Even the first two marks of \(X\) receive no charge. This proves the inequality. The construction supplies every local completion in the rational plane while its own finite restrictions have four-line density tending to zero. Whether an arbitrary fixed positive density of exact four-lines forces bounded-degree capture remains open here. [Registered inverse question and near-quadratic examples](https://github.com/kaleidoKurt/open-math-agents/blob/569d724433791dcedfbbfaf3346e445bdac66fce/research/erdos101/inverse-capture.md)
