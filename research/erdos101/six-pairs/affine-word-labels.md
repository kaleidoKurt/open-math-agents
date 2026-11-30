# Three additive labels that are affine in the integer word

There are rational planar sets of \(N\) points with no five collinear and \(L=N^{2-o(1)}\) four-point lines for which the following maximum tends to zero. On each line choose any three of its four physical marks, in any order. Give each of the three roles labels in one real vector space, injective on the marks used in that role. At a given tag the role label can be any affine function of the integer word attached to the mark. The maximum is the fraction of **all** four-point lines on which the chosen labels satisfy \(a+b=c\). The target dimension, the three subsets of marks, their labels, and the ordered choices on the individual physical lines are all free.

The same sets have injective four-role labels with \(a+b=c+d\) on every four-point line. For unrestricted three-role functions, the question remains open. The examples have \(L/N^2\to0\). [Construction and four-role identity](free-endpoint-amplification.md)

## Tags, words and the counting measure

Use the integral grid from the construction above. There are \(n_0=4^k\) tags \(I\) and \(M=k4^{k-1}\) coordinate carriers, with four tags on each and exactly \(k\) carriers through each tag. Tag \(I\) has a specified vector \(z_I=(h_I,z_{I2})\in\mathbb Z^2\), with \(h_I\ne0\). Its direction is distinct from that of every other tag. Put \(x_I=z_{I2}/h_I\) and \(D_{pd}=\det(z_p,z_d)\). Each unordered pair of tags on a coordinate carrier has a prime dividing its determinant to order one and dividing none of the other listed determinants.

Use integer dimension \(s\ge10\) and integer \(m\ge2\). Choose a positive definite Gram matrix \(R\) obtained from a pair \(u,v\in\{1,\ldots,m\}^s\) for which the set \(\mathcal F\) of **all** integral ordered pairs with Gram matrix \(R\) has size

\[
 G=|\mathcal F|\ \ge\ \frac{m^{2s}}{2(sm^2+1)^3}
                \ \ge\ \frac{m^{2s-6}}{2(s+1)^3}.
\]

There are at most \(m^{s+1}\) proportional pairs in the cube and at most \((sm^2+1)^3\) possible Gram matrices, which gives this choice. Every frame in \(\mathcal F\) has all coordinates bounded by \(\sqrt{s}\,m\).

Over tag \(I\) the marks have integer words \(w\) of squared norm \(R(z_I)\). In the projective construction their affine coordinates use \(w/h_I\), which gives exactly the same class of affine functions at this fixed tag. The planar projection preserves the individual marks. Frame \(F=(u,v)\) puts the word \(Fz_I=z_{I1}u+z_{I2}v\) at tag \(I\). Every actual four-point line is determined uniquely by a tag carrier and an integral frame. Conversely every such pair gives a four-point line, so \(L=MG\). In particular, uniform sampling of physical four-point lines amounts to choosing a uniform tag carrier and a uniform frame independently. This uses the complete-copy classification in the construction. [Integral classification of all four-point lines](free-endpoint-amplification.md)

For the first input, second input and output use affine maps

\[
 A_Iw+a_I,\qquad B_Iw+b_I,\qquad C_Iw+c_I
\]

respectively. The maps may depend arbitrarily on the tag and on the whole configuration. It suffices that their restrictions give the proposed labels on the respective participating marks. The proof only needs injectivity within each fixed tag and role. The conclusion also applies to affine homomorphisms from \(\mathbb Z^s\) to any torsion-free abelian group. The finitely many translations and basis images involved generate a finitely generated torsion-free subgroup, which embeds in a real vector space.

## A uniform estimate on the frames

Write \(t_i=(u_i,v_i)\in\mathbb Z^2\) for the columns of an integral frame. Call the frame bad if some affine line contains the columns in at least ten coordinate positions, counting repeated values. Put \(a_s=2\sqrt{s}+1\), so each scalar coordinate has at most \(a_s m\) possible integer values. The fraction of bad frames in \(\mathcal F\) is at most \(B_s/m^2\), where one may take

\[
 B_s=182(s+1)^3\binom{s}{10}\,a_s^{\,2s-8}.
\]

Indeed, choose ten positions. If two of their column values are distinct, choose the two positions in at most 90 ways and the values in at most \((a_s m)^4\) ways. Their line contains at most \(a_s m\) lattice points of the coordinate box, by projection onto a nonconstant coordinate. The other eight specified columns therefore have at most \((a_s m)^8\) choices, and the remaining \(s-10\) columns have at most \((a_s m)^{2s-20}\). If all ten values agree, there are at most \((a_s m)^{2s-18}\) choices in total after specifying their positions. Summing these bounds and dividing by the lower bound for \(G\) proves the estimate. In this count one can include every frame in the coordinate box, whatever its Gram matrix.

Uniformly in the real vectors \(\lambda_i\in\mathbb R^2\), at least one nonzero, and \(b\in\mathbb R\), a uniform frame obeys

\[
 \Pr_{\mathcal F}\left[\sum_i\lambda_i\cdot t_i=b\right]\ \le\
 \epsilon_s(m):=\frac{36}{s}+\frac{3}{\sqrt{s}}+\frac{B_s}{m^2}.       \tag{1}
\]

To prove this, fix a good starting frame, apply a uniform permutation \(\pi\) and independent uniform signs \(\varepsilon_i\), and replace \(t_i\) by \(\varepsilon_i t_{\pi(i)}\). Both entries of a column receive the **same** sign, so all three entries of the Gram matrix are preserved. If \(r\le s/2\) coefficients are active, condition on all signs and the assigned columns at all but one active index. The remaining column is uniform among at least \(s-r+1\) positions. The equation requires its value to lie on one affine line, so the conditional probability is at most \(18/s\).

For \(r>s/2\) the expected number of zero coefficients \(\lambda_i\cdot t_{\pi(i)}\) among the active indices is at most \(9r/s\le9\), since each kernel is a line. With probability at least \(1-36/s\), fewer than \(r/2\) vanish. Condition on such a permutation. At least \(\ell\ge s/4\) nonzero real summands receive independent signs. After absorbing coefficient signs, the positive-index sets giving one fixed sum form an antichain. A maximal chain from a uniform permutation meets this antichain at most once, and meets a given \(j\)-element set with probability \(1/\binom{\ell}{j}\). The probability of the fixed signed sum is therefore at most \(\binom{\ell}{\lfloor\ell/2\rfloor}2^{-\ell}\le\sqrt{2/\ell}\le3/\sqrt{s}\). [Erdős, *On a lemma of Littlewood and Offord*](https://www.renyi.hu/~p_erdos/1945-04.pdf)

Finally start with a uniform frame and apply the independent signed permutation. The result is uniform on \(\mathcal F\), because each such transformation is a bijection. Starting from a bad frame costs at most \(B_s/m^2\). The argument uses goodness only before randomizing the signs.

## Constant role maps and exceptional flags

If the linear part of a role map at tag \(I\) is zero, injectivity allows at most one physical word \(w_*\) at that tag in that role. For any fixed \(w_*\), the number of frames with \(Fz_I=w_*\) is at most \((a_s m)^s\). In each coordinate, choosing \(v_i\) determines \(u_i\), since \(z_{I1}\ne0\). Hence the fraction of frames meeting any one such mark is at most

\[
 T_s m^{6-s},\qquad T_s=2(s+1)^3a_s^s.
\]

There are at most \(3n_0\) allowed marks of this kind counted with their roles. Each frame meeting one of them has exactly \(k\) carriers through its tag. Dividing by \(GM\) charges all selected lines using a constant role at a cost of at most \(3n_0 k T_s m^{6-s}/M=12T_s m^{6-s}\). This also covers labels specified only on a chosen subset of a fiber.

Fix an ordered flag \((p,q,d)\) of three distinct tags on one base carrier. Its equation at frame \((u,v)\) is

\[
 Uu+Vv+(a_p+b_q-c_d)=0,\qquad
 U=z_{p1}A_p+z_{q1}B_q-z_{d1}C_d,\quad
 V=z_{p2}A_p+z_{q2}B_q-z_{d2}C_d .
\]

Call the flag an identity if both linear maps and the constant term vanish. For a flag with a nonzero linear part, select a real linear functional on the target that is nonzero on one of its coefficient vectors. Its scalar equation has the form in (1) with at least one active coefficient. If only the constant term is nonzero, the equation has no solutions. Thus any particular flag other than an identity works on at most \(\epsilon_s(m)G\) frames. There are \(4\cdot3\cdot2=24\) ordered flags **per carrier**. Summing over them costs at most \(24\epsilon_s(m)MG\) actual lines, including choices made separately in every frame.

## Identities and the two input weights

For an identity with nonzero role maps, form \(z_{d2}U-z_{d1}V\). This cancels the output map and gives

\[
                    D_{pd}A_p+D_{qd}B_q=0.                           \tag{2}
\]

On the span of all the input maps choose one real linear functional \(\phi\) nonzero on each nonzero \(A_I,B_I\). Finitely many proper hyperplanes cannot cover its dual. At each tag put the two potential weights \(h_I\phi(A_I)\) and \(-h_I\phi(B_I)\) on its list, omitting zero entries. Whenever (2) holds, the quotient of the second input's indicated weight by the first input's indicated weight is

\[
    \frac{-h_q\phi(B_q)}{h_p\phi(A_p)}
    =\frac{h_q}{h_p}\frac{D_{pd}}{D_{qd}}
    =\frac{x_p-x_d}{x_q-x_d}.
\]

Choose one identity flag with nonzero maps on each base carrier admitting one. Draw its edge between the two witnessing list entries. A cycle would have unit weight product, with the \(h\)-factors also telescoping. The private prime of the first edge's numerator determinant occurs nowhere else, because the cycle uses distinct carriers. The resulting graph is a forest on at most \(2n_0\) vertices. At most \(2n_0-1\) tag carriers admit such an identity. Each contributes exactly \(G\) actual carriers before any restrictions. [Proof of the list bound](private-bracket-grid.md)

Combining the three counts bounds the fraction of all physical lines selected by any admissible labeling by

\[
 \frac{2n_0-1}{M}
       +24\left(\frac{36}{s}+\frac{3}{\sqrt{s}}+\frac{B_s}{m^2}\right)
       +12T_s m^{6-s}.                                                \tag{3}
\]

## One sequence of parameters

For every \(k\ge2\), fix one of the integral tag grids. Choose \(C_k\ge1\) bounding \(\max_I(|z_{I1}|+|z_{I2}|)\). Set

\[
 s=k^2+10,\qquad
 m=\left\lceil(2+n_0+C_k+s+B_s+T_s)^k\right\rceil
\]

and choose a Gram matrix by the pigeonhole argument above. The first term of (3) is below \(8/k\), the square-root term is \(O(1/k)\), and both terms involving \(m\) tend to zero. In the same sequence the physical point count satisfies \(N\le n_0(2C_km\sqrt{s}+1)^s\), while \(L=MG\ge M m^{2s-6}/[2(s+1)^3]\). Since \(\log(n_0 C_k s)=o(\log m)\) and \(s\to\infty\), these give \(\log L/\log N\to2\), using pair uniqueness for the upper bound. The fraction in (3) therefore vanishes along the asserted near-quadratic sequence.
