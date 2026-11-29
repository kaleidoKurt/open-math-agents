# Coincident inputs, projective charts, and real triples

This audit concerns one irreducible complex algebraic subvariety \(V\subset(\mathbf P^2)^3\) of dimension four whose triples are collinear. Let \(G\) be a connected commutative complex algebraic group of dimension two. Assume an irreducible generically finite correspondence \(\Gamma\) relates \(V\) to the graph \((a,b,a+b)\), and for each coordinate its projection has irreducible closure \(C_i\subset G\times\mathbf P^2\) dominant and generically finite in both directions. These are the usual coordinatewise-correspondence hypotheses. The statements below are deductions under these hypotheses. [Bays and Breuillard, Definition 1.1](https://arxiv.org/abs/1806.03422)

## Putting local inverse branches on the physical diagonal

The projection of \(\Gamma\) to \(C_1\times C_2\) has dimension four since its composition with projection to \(G^2\) is dominant. Consequently it is dense in \(C_1\times C_2\). The incidence conditions
\[
(a,x)\in C_1,\quad (b,y)\in C_2,\quad (a+b,z)\in C_3,\quad (x,y,z)\in V
\]
define a closed subset of \(C_1\times C_2\times\mathbf P^2\). Projection of its last, projective factor is closed. It therefore covers all of \(C_1\times C_2\). This supplies compatible third points even on patches near the physical diagonal, where the original group description may only have been given generically. Fibers \(C_3(s)\) of positive dimension occur at only finitely many \(s\in G\). The positive-fiber locus is closed by properness, and a curve of such fibers would fill the irreducible surface \(C_3\).

At a general physical point take locally biholomorphic inverse branches \(A(x),B(x)\) of the first two correspondences. The two neighborhoods in \(G\) can have different origins. Use translations and local additive Lie coordinates to compute derivatives, and put \(d(x)=A(x)+B(x)\). Shrink the physical disk to one on which \(d\) attains constant maximal rank.

If \(d\) has rank one, choose \(x\) with \(C_3(d(x))\) finite. On each line through \(x\), let \(y\to x\). Closure of the incidence conditions and compactness of \(\mathbf P^2\) imply that this line contains a point of \(C_3(d(x))\), by taking a convergent subsequence of third points. A finite set meeting every line through \(x\) contains \(x\). Thus \(x\in C_3(d(x))\) all along the one-dimensional local fiber of \(d\). Its infinitely many distinct physical points contradict the finiteness of this third fiber.

## Independent exclusion of the constant-sum case

Suppose \(d(x)=c\). Write \(F(u)\) for the local inverse of \(A\) in its additive Lie coordinate. The second physical chart at the paired group element is \(F(u)\) for group coordinate \(c-u\), with the appropriate base translations understood. On a fixed smaller connected polydisk of \(u\)'s, for any sufficiently small nonzero vector \(w\) such that \(C_3(c+w)\) is finite, each chord
\[
                         F(u)F(u-w)
\]
contains a point of this finite fiber. A single \(z_w\in C_3(c+w)\) lies on all these chords. Indeed the determinant for each candidate \(z_w\) is holomorphic in \(u\), and the finite union of its zero sets covers the whole polydisk. At least one determinant vanishes identically.

Fix a nonzero complex direction \(v\) and specialize \(w=tv\) for \(t\to0\). Only finitely many group elements have to be avoided. Compactness of \(\mathbf P^2\) gives one limit point \(q_v\) along a subsequence. For every \(u\) in the *same* polydisk the limiting chord is the tangent line through \(F(u)\) in direction \(DF(u)v\), since \(F\) is locally biholomorphic. All these tangent lines pass through \(q_v\). On any trajectory \(s\mapsto F(u+sv)\) away from \(q_v\), its projective direction as viewed from \(q_v\) has zero derivative. Hence the trajectory lies in a single projective line. A possible intersection with \(q_v\) is included by holomorphic continuation. This works for every direction \(v\).

Thus \(F\) is a local projectivity. For a fixed small nonzero \(w\), images of the parallel lines in direction \(w\) form the pencil with vertex \(F_\mathrm{proj}([w:0])\), where \(F_\mathrm{proj}\) denotes the extended projectivity. Distinct such lines meet in this vertex, so \(z_w\) must be the vertex. All these \(z_w\) belong to the fixed projective line \(L_\infty=F_\mathrm{proj}(\{t=0\})\). Then \(C_3\cap(G\times L_\infty)\) projects onto a complex open set of \(G\). Its dimension is at least two, contradicting irreducibility of \(C_3\) and dominance of its physical coordinate. This handles an exceptional curve of third values over the specific center \(c\) without choosing a branch of that fiber. A general local line-preserver theorem also gives this projectivity step. [Shiffman, Theorem 3](https://math.jhu.edu/~shiffman/publications/37%20synthetic%20projective%20geometry%201995.pdf)

## The full-rank calculation

At rank two take a general \(x\) such that all third sheets over \(d(x)\) are étale, as are their physical coordinates. Dimension and dominance of each third projection allow this choice. On a small bidisk about \((x,x)\), one third branch \(H(A(x')+B(y'))\) gives triples in \(V\) for every pair, by the same finite-union argument for analytic zero sets. Letting \(y'\to x'\) from every direction gives \(H(d(x'))=x'\). Differentiating collinearity in \(y'\) on the diagonal forces \(DH(d(x'))DB(x')\) to send each tangent vector into its own span. It equals \(t(x')I\). The derivative in \(x'\) is \((1-t(x'))I\). Both derivatives are invertible, so \(t\ne0,1\). In local additive coordinates,
\[
                       DB=\lambda(x')DA,qquad \lambda=t/(1-t).
\]
Use \(A\) as local coordinates. The derivative of \(B\circ A^{-1}\) is scalar, so its first component depends only on the first variable and its second only on the second. The two diagonal derivatives agree on a polydisk, forcing both to be constant. Therefore \(B=\lambda A+b_0\), with \(\lambda\ne0,-1\). The identity \(H(d(x'))=x'\) now reduces the three-point condition to collinearity of
\[
               F(u),\quad F(v),\quad F((u+\lambda v)/(1+\lambda)).
\]
For \(v=u+s h\), compare the first two Taylor coefficients of these two secant vectors at \(s=0\). Their wedge product has cubic coefficient proportional to \(\tau(\tau-1)DF(u)h\wedge D^2F(u)(h,h)\), where \(\tau=\lambda/(1+\lambda)\ne0,1\). It follows that the acceleration of every parameter line is proportional to its velocity. Its local image is a line, hence \(F\) is a projectivity as above. Equality on this four-dimensional open patch and irreducibility identify \(V\) with the whole graph closure of the rational operation
\[
                  z=\big[L(y)x+\lambda L(x)y\big].                 \tag{1}
\]
Here \(L\) is a nonzero linear form defining the physical projective line at infinity. The finite chart normalizing \(L(x)=L(y)=1\) gives \(z=(x+\lambda y)/(1+\lambda)\). Identifications in (1) use homogeneous representative vectors.

The holomorphic line-preserver step also has a direct differential check. In two affine variables an invertible \(Df\) with \(D^2f(v,v)\parallel Df(v)\) gives
\[
 f_{11}=2a f_1,\quad f_{12}=b f_1+a f_2,\quad f_{22}=2b f_2.
\]
Indeed \((Df)^{-1}D^2 f\) is symmetric and its value at \((v,v)\) is parallel to \(v\); equating the cubic coefficients of this wedge for \(v=(s,t)\) gives the three formulas. Equating the two ways to take the mixed third derivatives yields \(a_1=a^2,\ b_2=b^2,\ 2a_2=b_1+ab,\ 2b_1=a_2+ab\), so \(a_2=b_1=ab\). The closed one-form \(a\,du_1+b\,du_2\) therefore gives a local nonvanishing \(J\) with \(J_1=-aJ\), \(J_2=-bJ\). All second derivatives of \(J\) and \(Jf\) vanish. The two components of \(f\) are affine forms divided by the same affine form \(J\). Their projective matrix is invertible because \(f\) has rank two.

## The algebraic group and the coordinate surfaces

The local classification above forces \(G\cong\mathbf G_a^2\) algebraically over \(\mathbb C\). Indeed, after translating the group coordinate and transforming the first physical chart by the projectivity just obtained, \(C_1\) contains \((\exp_G u,u)\) for all \(u\) in a nonempty analytic open subset of \(\mathbb C^2\). Restrict the physical plane to this whole affine chart. Its preimage under the entire map \(u\mapsto(\exp_G u,u)\) of the closed algebraic correspondence is closed analytic and contains an open set, so it is all of \(\mathbb C^2\). The Zariski closure \(H\) of this graph in \(G\times\mathbf G_a^2\) is an irreducible algebraic subgroup. Closure preserves the group law, and analytic connectedness of the graph together with the identity theorem gives irreducibility. Its projections are surjective, since the exponential image contains an identity neighborhood and generates the connected commutative group. Its dimension equals two by containment in the transformed correspondence. Both projections consequently have finite kernels. The surjective map \(H(\mathbb C)\to\mathbb C^2\) is a connected covering homomorphism with discrete kernel. Simple connectedness of \(\mathbb C^2\) makes it bijective. A bijective étale morphism of complex algebraic groups is an isomorphism, so \(H\) is an algebraic vector group. Its projection to \(G\) now has trivial kernel, since an additive vector group in characteristic zero has no nontrivial finite subgroup. Thus \(G\) is the same algebraic vector group. In these group coordinates all three irreducible \(C_i\) agree on a dense open set with the graphs of the three projective charts from the full-rank calculation. This also accounts for any putative finite monodromy.

## Real points of complex components

If a component defined by (1) is stable under conjugation, its line \(\{L=0\}\) and its labeled scalar \(\lambda\) are real. More generally they are uniquely determined by the component. For two descriptions, equality for generic linearly independent \(x,y\) gives
\[
        \lambda L(x)/L(y)=\lambda' L'(x)/L'(y).
\]
Sending \(y\to x\) gives \(\lambda=\lambda'\), and varying \(x,y\) proves \(L'\) proportional to \(L\).

There is also a direct count for complex components on real configurations without a descent assumption. Distinct real endpoints \(x,y\) outside \(\{L=0\}\) give a real proper third point only when \(\lambda L(x)/L(y)\) is real. If \(\{L=0\}\) is a nonreal line, the independent real forms \(\Re L,\Im L\) vanish together at one real point \(o\). For each real \(x\ne o\), the reality condition on \(y\) is the single nonzero real linear equation
\[
               \Im\big(\lambda L(x)\,\overline{L(y)}\big)=0.
\]
It specifies one line through \(o\), containing at most four points of a real cap-four set. Exactly one endpoint at \(o\) forces the third point to equal that endpoint by (1), and two distinct endpoints cannot both equal \(o\). Accordingly there are at most \(4n\) ordered proper triples in this case. If the line is real and \(\lambda\) nonreal, no off-line proper triples survive. With a real line and arbitrary \(\lambda\), the base locus of (1) lies in \(L(x)=L(y)=0\). Distinct endpoints there force \(z\) to belong to the same line by collinearity, contributing at most \(4\cdot3\cdot2=24\) ordered proper triples. Exactly one endpoint on this line forces a repeated point by (1).

For real \(L\) and real \(\lambda\), let \(P\) be the at most \(n\) points in the resulting real affine chart. Cauchy–Schwarz for the representation count of \(x+\lambda y\) bounds the number of off-line triples by \(\sqrt{|P| E_+(P,\lambda P)}\le\sqrt{|P| E_+(P)}\). The last inequality is Cauchy–Schwarz for difference multiplicities, since dilation preserves additive energy. Uniformly over all real charts, all allowed ratios and all cap-four sets, this is \(o(n^2)\), by the line-richness consequence of almost maximal additive energy. [Mansfield and Passant, Theorem 5.4](https://doi.org/10.1007/s00493-023-00066-z)

In fact there are absolute \(C,c>0\) such that every \(m\)-point real set on which each line has at most four points satisfies
\[
             E_+(P)\le C m^3\exp\big(-c(\log(2m))^{1/5}\big).
\]
Write \(K=m^3/E_+(P)\ge1\). A polynomial-parameter Balog–Szemerédi–Gowers theorem supplies \(A\subset P\) with \(|A|\gg m K^{-1/2}\) and \(|A-A|\le D|A|\) for \(D=O(K^4)\), taking a fixed error parameter. Apply the torsion-free Bogolyubov–Ruzsa theorem to \(A\) and \(-A\). There is a proper symmetric progression \(S\subset2A-2A\) with \(d=O(\log^4(2D))\) generators and \(|S|\ge |A|\exp(-O(\log^4(2D)\log\log(4D)))\). The finite-subgroup term is trivial in \(\mathbb R^2\). Take each one-dimensional side \(Q\subset S\) in turn. Every element of \(A-Q\) has at most four representations, since the corresponding \(A\)-points lie on one translate of the line containing \(Q\), and fixing the \(A\)-point fixes the \(Q\)-point. An inactive side of size one already satisfies the same inequality. Plünnecke–Ruzsa applied to \(|A+(-A)|\le D|A|\) yields \(|3A-2A|\le D^5|A|\). Therefore
\[
           |Q|\,|A|\le4|A-Q|\le4|3A-2A|\le4D^5|A|.
\]
Properness gives \(|S|\le(4D^5)^d\). These volume bounds imply \(\log(2m)\le O(\log^5(2K))\), which proves the energy estimate. Combining it with the previous Cauchy–Schwarz bound gives \(O(n^2\exp(-c'(\log(2n))^{1/5}))\) proper triples on any one classified component, uniformly in its parameters. If the chart has fewer than \(\sqrt n\) points, its elementary \(O(n)\) count gives the same conclusion. Researchers may take \(\exp(o((\log n)^{1/5}))\) components before the union can support a positive fraction of all triples. [Reiher and Schoen, Theorem 1](https://doi.org/10.1007/s00493-024-00092-5) [Sanders, Theorem 11.3](https://arxiv.org/pdf/1011.0107#page=23) [Plünnecke–Ruzsa inequality, formula (5)](https://doi.org/10.1007/s11139-025-01157-9)

The one-ratio conclusion needs an irreducible component. If correlated unions are allowed, take the union of the graphs for two distinct real constants \(\lambda_1,\lambda_2\ne0,-1\) and one real affine chart. Both components have an additive group description, with \(x=(1+\lambda_i)a\), \(y=(1+\lambda_i)b/\lambda_i\), \(z=a+b\). Generically the union has two outputs for one input pair. A projective coordinate change cannot make the union a single division graph. For a bounded number of components the finite sum of their proper-triple counts is still \(o(n^2)\). The argument classifies a dimension-four group-like subrelation. The unrestricted collinearity variety has dimension five, so obtaining such a subrelation carrying a positive fraction of given triples is a further hypothesis.

For an explicit obstruction to unconditional extraction of such fourfolds, take \(P_m=\{(a,a^3):a\in\mathbb Z, -m\le a\le m\}\). A line has at most three points of \(P_m\). When distinct \(a,b,c\) sum to zero, the polynomial \((X-a)(X-b)(X-c)\) has zero quadratic coefficient, so these three points are collinear. For \(|a|,|b|\le m/2\), the integer \(c=-a-b\) is in the set, and the equalities between two of the three eliminate only \(O(m)\) ordered pairs. This gives \(\Omega(|P_m|^2)\) proper triples. The estimates above give \(o(|P_m|^2)\) triples for any bounded union of fourfolds of the specified type, uniformly even if the components depend on \(m\). The cubic containing the inputs supplies precisely the alternative a curve-capture argument would need.
