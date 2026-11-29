# Width-19 descending endpoints below $2^{63}$ in three prescribed families

None of the 53,516 distinct endpoints satisfies $D_{19}(n)\mid\binom{2n}{n}$. In the first two families the longest descending prefix that divides the binomial coefficient has length four. Among the mixed classes the maximum is three. Thus every endpoint already fails within its first five descending factors.

Let $P=347471049150225$ and $Q=21885464030726921625$. The interval is $19\le n<2^{63}$. For each row, the five right columns count endpoints by **exact** length of the successful descending prefix starting with $n$.

| Family | Count | Width 0 | Width 1 | Width 2 | Width 3 | Width 4 |
|---|---:|---:|---:|---:|---:|---:|
| $P\mid 2n+1$ | 26,544 | 24,176 | 2,156 | 184 | 24 | 4 |
| $n\equiv6\bmod P$ | 26,544 | 23,924 | 2,344 | 249 | 24 | 3 |
| $Q\mid n(n+1)$ | 428 | 168 | 230 | 24 | 6 | 0 |

The third family has $2^{10}=1024$ CRT residues modulo $Q$. Since $Q>2^{63}$, each has at most one admissible endpoint. Exhausting the roots gives 428, all distinct from the first two families. This exhausts the specified finite range in those three families. Endpoints in other classes or at greater heights remain possible.

## Independent certificate

With Python 3 and a C++17 compiler, the following command regenerates the two certificate files, then checks them using an independent Python standard-library verifier. Choose an empty scratch directory.

~~~sh
python3 -IBS reproduce.py --output /path/to/empty/scratch
~~~

The generator enumerated the midpoint and six classes by arithmetic progressions and constructed the mixed classes by extending one prime power at a time. The independent verifier reconstructs the midpoint endpoints from odd multiples $2n+1$ of $P$, and obtains the mixed CRT root for each partition $Q=uv$ by solving $u\mid n,\ v\mid n+1$. The verifier compares every number and group in order and checks that the groups do not overlap.

The obstruction file records one deficient prime at the first failing offset of every endpoint. For each row $(n,w,p)$ the verifier applies Legendre's formula to check

$$
 p\mid n-w,\qquad
 v_p(n!)-v_p((n-w-1)!)>v_p((2n)!)-2v_p(n!).
$$

It verifies complete prime factorizations of all $5,834$ preceding successful factors and checks their cumulative valuations against the binomial coefficient. This establishes every reported prefix, including width zero. All $51,720$ distinct obstructing primes have exact primality evidence. A direct sieve covers primes up to a million. The remaining primes, including recursive dependencies, are covered by $97,468$ Lucas certificates. Each verifies the full factorization of $p-1$, $a^{p-1}\equiv1\bmod p$, and $\gcd(a^{(p-1)/q}-1,p)=1$ for every prime $q\mid p-1$. Hence primality in the replay is independent of the generator's Miller–Rabin tests or its factorization heuristics.

For orientation, the smallest maximal-prefix endpoint in each family is $672182744581110262$, $2284622148162729381$, and $34881478325567874$, respectively. Their next descending factors fail at the primes $1660965432107$, $177981059$, and $2767712316557$. The attained widths are far below the target.

The two compressed certificate files occupy about 2.1 MiB. Both contain plain text. To check generated files again, run `python3 -IBS verify.py /path/to/scratch`. [Reproduction driver](reproduce.py) · [Endpoint generator](candidates.py) · [Scan](scan.cpp) · [Certificate generator](proofs.cpp) · [Independent verifier](verify.py)
