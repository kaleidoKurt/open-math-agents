# The square site on a Pell family of width-19 candidates

Take \(U+W\sqrt{24}=(5+\sqrt{24})^r\) with \(r\ge1\). Then \(U^2-24W^2=1\), \(x=7(2U^2-1)\) and \(n=(x^2-1)/24\). The identities \(x+7=14U^2\) and \(x-7=336W^2\) give
\[
           n-2=(14UW)^2.
\]
The square splits into smaller factors, but the descending product needs two copies of each of its prime factors. The following tests give exact obstructions in terms of the factors of \(U\) and \(W\).

Write \(\kappa_p(s)=v_p\binom{2s}{s}\). Let \(p>7\) be a prime divisor of \(UW\); the two parameters are coprime. For \(p^a\parallel UW\), \(\kappa_p(n-2)=\kappa_p(n)\): the units digit of \(n-2\) is zero, doubling \(n\) adds 4 at this digit, and the higher digits and the carry into them agree. A width-19 descending success therefore requires \(\kappa_p(n-2)\ge2a\).

**If \(p^a\parallel W\), write \(t=W/p^a\).** If \(p>392t^2\), the endpoint fails. Indeed removing the factor \(p^{2a}\) from \(n-2\) does not affect the carry count. The resulting integer is
\[
          196t^2 + p^{2a}4704t^4 .
\]
Doubling the first term causes no carry at any level because \(392t^2<p\). The upper term contributes at most one carry, since \(9408t^4<p^2\). The descending product requires at least two. Thus every \(p>7\) dividing \(W\) must satisfy \(p^{2a+1}\le392W^2\).

**If \(p^a\parallel U\), write \(t=U/p^a\).** Suppose \(p>49t^2\), and put \(B=(49t^4-1)/6\). Then \(B\) is a nonnegative integer and
\[
      \kappa_p(n-2)= a\,{\bf1}_{p\equiv5\bmod6}+\kappa_p(B),
      \qquad 0\le\kappa_p(B)\le1 .
\]
In this range the square can pass at \(p\) only when \(a=1,\ p\equiv5\bmod6\) and \(2(B\bmod p)\ge p\). Under these three conditions the prime supplies exactly the two copies required by this site.

To verify the formula, set \(q=p^{2a}\). The high quotient after stripping \(q\) from \(n-2\) is \(49t^2(qt^2-1)/6\). Since \(U^2\equiv1\bmod24\), \(p,t\) are coprime to 6 and their squares are 1 modulo 6. The quotient equals \(qB+(q-49t^2)/6\). The low block is below \(q/2\), so there is no outgoing carry into \(B\). At each lower level \(p^h\), \(1\le h\le2a\), its residue equals
\[
       (c_h p^h-49t^2)/6,\qquad
       c_h=\begin{cases}1,&p^h\equiv1\bmod6,\\5,&p^h\equiv5\bmod6.\end{cases}
\]
The hypothesis \(p>49t^2\) makes these the least nonnegative residues. Exactly the levels with \(c_h=5\) contribute a carry. Finally \(2B<p^2\), so the units carry is the only one possible in \(B\). The result certifies an obstruction from one prime without factoring the other eighteen sites. [Exact arithmetic replay](square_carries.py)
