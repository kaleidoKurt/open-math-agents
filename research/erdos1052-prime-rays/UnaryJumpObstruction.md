# Five primes force periodicity for the exponent jumps 3 and 7

Let x₀,x₁,… be integers such that xᵢ₊₁+1=2^{uᵢ}xᵢ with every uᵢ in {3,7}. If every xᵢ is coprime to M=7·11·13·17·19=323323, then the word of jumps is eventually periodic. This applies in particular when all the xᵢ are primes greater than 19. No other congruence on xᵢ is used.

## The direct finite check

Use residues modulo M as vertices, omitting those with gcd(x,M)>1. From x draw the two labelled arrows to 8x−1, 128x−1 modulo M whenever the endpoint survives. Iteratively remove vertices with no incoming or no outgoing arrow. An infinite walk eventually visits only the remaining vertices: on the jth deletion round an infinite walk cannot visit any deleted vertex at or after time j. The forward neighbor on the walk always exists, and the preceding neighbor at strictly positive time exists.

The remaining graph has 39 vertices, each with exactly one permitted label, and exactly five cycles. The table lists the smallest residue on each cycle and the successive jumps until its first return.

| Residue | Consecutive jumps | Length |
| ---: | --- | ---: |
| 6140 | all 7 | 8 |
| 17008 | all 7 | 24 |
| 87650 | all 7 | 3 |
| 155642 | 3, 7, 3 | 3 |
| 272406 | all 7 | 1 |

The independent Python checker is [verify_prime_jump_cycles.py](verify_prime_jump_cycles.py). It performs ordinary integer arithmetic on every residue and counts labelled moves individually. It prints all five cycle words and verifies their starting residues and lengths. The separate Lean verification projects along the successive moduli 7, 11, 17, 13, 19. Its numbers of candidate/surviving states are 7/5, 55/23, 391/212, 2756/301 and 5719/39. Each step supplies a nonnegative rank. A valid arrow either strictly decreases the rank or stays inside the certified next graph. In an infinite walk, choose a time when the least rank attained on the tail occurs. The rest of the walk projects into the next graph. In the final graph no state has two permitted labels. Repeating a state therefore repeats every following jump.

For an infinite prime ray no eventually periodic jump word is possible. Over a period of k positive jumps the recurrence is an affine map t↦2^b t−c. It gives a permutation modulo the odd prime at any starting period boundary, so a later boundary value is a multiple of that prime. Strict increase contradicts the primality of the later value. Thus the finite sieve rules out every infinite prime ray with these two jumps. The earlier bounded-jump question with exponents 1 and 3 was studied by ubuwaits.

Indeed, the direct cycle classification gives an obstruction even for composite integer sequences coprime to finitely many fixed primes. Adjoin the primes 127 and 8191 to those above. The constant 7 tail subtracts one from each state modulo 127. On a 3,7,3 tail, starting at the indicated phase, three successive steps are t↦8192t−1033. This subtracts 1033 modulo 8191, and gcd(1033,8191)=1. In either case some future integer violates coprimality. The direct elimination took 116 rounds. For a finite walk, at most 116 terms at each end can lie outside the final graph if one keeps the central interval: after round j all positions at distance at least j from both ends survive. A cycle word in the central interval then lasts at most 3·8191+2 positions before failing one of the two additional moduli. In particular every such finite walk has fewer than 25000 terms. The three-step calculation uses cyclic rotation to select a phase, which is always possible on an infinite tail.

The condition p≡3 mod 5, p≡1 mod 3 is preserved under the two jumps, but both larger exponents and other successor factorizations need additional arguments.
