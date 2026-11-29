# A 1,048-digit bound at five exponent 556

Let n be a unitary perfect number whose only repeated odd prime is 5. Write
a for its exponent of 2. For exponent 556 of 5, the ordinary Lean kernel
proves the existence of an integer D ≥ 10¹³ such that

    2^a · 5^556 · ((2^a+1)/5^v₅(2^a+1)) · ((1+5^556)/2) · 12403 · D  divides n.

With the binary lower bound at a ≥ 421, this gives n > 10^1047.
The least binary factor under this lower bound is 2^422(2^422+1)/5.
The numerical lower bound then begins 2.615097621797763 × 10^1047.
The endpoint optimizes over the exponent bounds. The argument needs only the lower bound at this pair.

## The new factor

The primitive cofactor Z = (5^556+1)/626 has 386 decimal digits.
The proof uses modular arithmetic on Z directly. The factor 313 of the five seed
forces 157 and then 79. The factor 12403 = 157·79 already counts both.

Since Z ≡ 2501 modulo 3125, at least one of its prime factors p has
p+1 indivisible by 3125. Otherwise the product of all prime factors,
with multiplicity, would be ±1 modulo 3125. Each prime divisor of Z is
1 modulo 8 from the order of 5, is 1 modulo 139 from the prime cyclotomic
index, and is 1 modulo 3 by the registered even-seed theorem. Thus
p ≡ 1 modulo 3336. For the selected p write p+1 = 2·5^k·d, where d is
coprime to 10 and k ≤ 4. Then d ≡ 5^(−k) modulo 1668.
For each k the kernel checks the first 8192 candidates in this progression
by reducing Z; a discarded value p=1 cannot be prime. This yields
d ≥ 13,664,257.

Next consider the other prime factors of Z. If another prime q has q+1
indivisible by 5^20, the same computation with its exponent at most
19 checks 512 candidates per exponent. Its odd factor coprime to 5 is at
least 854,017. The two roots are distinct because repeated occurrences
would square-divide n. The product of their guaranteed contributions is
at least 11,669,507,770,369.

If every other prime is −1 modulo 5^20, then p ≡ ±Z modulo 5^20.
The kernel combines this constraint with d ≡ 5^(−k) modulo 1668 and
p+1 = 2·5^k·d. Under d < 10^13, the quotient p/5^20 is at most 131.
Checking both signs and the five exponents for these 132 quotient
values gives a contradiction. This also covers a cofactor with just one
prime factor. Finally the original unitary-divisor product preserves the
new shifted factors alongside the contributions of 313 and 157, together
with both seeds.

For the other exponents e>4 that are 4 modulo 8, the registered prime
divisor sieve for e/4 yields e=556 or e≥628. Combining e≥628 with the
same binary bound already gives 1,136 digits using the original seed
product and 12,403.

## Lean reproduction

Use the four files below in dependency order. All finite arithmetic uses
ordinary kernel reduction. The local pinned compiler was Lean 4.33.1.

1. Primitive556Sieve.lean checks the five short-exponent progressions.
2. Primitive556Release.lean depends on the first module and on TwoSeedSize,
   OddFivePrimeFactors (containing ComponentOrder), EvenSeedValuation and FiveFourSmallFactors. It gives the base
   1,042-digit result and the exponent split.
3. Primitive556SecondSieve.lean is independent of the preceding two files.
   It checks the second-root progressions and the lone-root congruences.
4. Primitive556Refined.lean imports the release and the second sieve. Its
   theorems multiplier and number_digits apply to the original number.

The numerical wrapper accepts the binary comparison explicitly so the
same proof can be combined with the team's independently verified
binary-exponent cutoff. The independent combined check is [Family1048Audit.lean](Family1048Audit.lean).
