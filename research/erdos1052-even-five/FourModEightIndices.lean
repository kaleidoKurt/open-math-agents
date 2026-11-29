import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Exclusion of every odd multiple of 332, uniformly in the exponent of two.

The Cunningham Project lists the factor 2,058,554,713 in its 5+ table for
exponent 332. The unitary divisor sum equation and its forced-prime and
square-divisor lemmas are due to adammcarter. The factor chain and certificates
for this index are by kaleidoKurt's research team.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3768
-/

namespace FiveIndex332
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem root_prime : Nat.Prime 2058554713 := by
  refine lucas_primality _ (11 : ZMod 2058554713) ?_ (fun q hq hd => ?_)
  · rw [show 2058554713 - 1 = 2058554712 by decide]
    reduce_mod_char
  · have factors : 2058554713 - 1 = [2 ^ 3, 3 ^ 1, 83 ^ 1, 293 ^ 1, 3527 ^ 1].prod := by decide
    rw [factors] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2058554713 - 1) / 2 = 1029277356 by decide]
      have value : (11 : ZMod 2058554713) ^ 1029277356 = ((2058554712 : ℕ) : ZMod 2058554713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2058554713 - 1) / 3 = 686184904 by decide]
      have value : (11 : ZMod 2058554713) ^ 686184904 = ((770190637 : ℕ) : ZMod 2058554713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2058554713 - 1) / 83 = 24801864 by decide]
      have value : (11 : ZMod 2058554713) ^ 24801864 = ((838800448 : ℕ) : ZMod 2058554713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2058554713 - 1) / 293 = 7025784 by decide]
      have value : (11 : ZMod 2058554713) ^ 7025784 = ((699896473 : ℕ) : ZMod 2058554713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2058554713 - 1) / 3527 = 583656 by decide]
      have value : (11 : ZMod 2058554713) ^ 583656 = ((1645616611 : ℕ) : ZMod 2058554713) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by decide)

theorem balance_excluded {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    e % 664 ≠ 332 := by
  intro odd_multiple
  obtain ⟨follows, _, _, _, _, square, from_five, _⟩ := facts hP (hK5 e) E
  have seed : 1 + 5 ^ (332 : ℕ) ∣ 1 + 5 ^ e := one_add_pow_dvd_of_odd_mul odd_multiple
  have root : 2058554713 ∈ P := from_five _ root_prime (by decide) (by decide)
    ((show 2058554713 ∣ 1 + 5 ^ (332 : ℕ) by decide +kernel).trans seed)
  have child : 4157 ∈ P := follows _ (by norm_num) (by decide) (by decide) _ root (by decide)
  exact square 3 (by decide) (by decide) (by decide) _ child (by decide)

theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    n.factorization 5 % 664 ≠ 332 := by
  obtain ⟨hP, _, equation⟩ := setup hn hs
  exact balance_excluded hP equation
end FiveIndex332

/- Up to 151, only 139 remains possible for a prime divisor of one quarter
of the exponent. This combines the 332 chain above, the published small-index
and W9 sieves, and the Cunningham factors isolated by kaleidoKurt's research
team. The composite-residue argument uses PianothShaveck's even-exponent
residue theorem. The W9 sieve is by b-ionut-r and the small-index sieve is by adammcarter.
The 284 row also appears in kaleidoKurt's separate proof of that registered case. -/

namespace FiveFourSmallFactors
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem odd_multiple {e p : ℕ} (he : e % 8 = 4) (hd : p ∣ e / 4) :
    e % (2 * (4 * p)) = 4 * p := by
  have h := mod_of_dvd_odd hd (show (e / 4) % 2 = 1 by omega)
  calc e % (2 * (4 * p)) = (4 * (e / 4)) % (4 * (2 * p)) := by congr 1 <;> omega
       _ = 4 * ((e / 4) % (2 * p)) := Nat.mul_mod_mul_left _ _ _
       _ = 4 * p := by rw [h]

private theorem bad_factor {e d f : ℕ}
    (residue : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ e → p % 3 = 1)
    (hf : f ∣ 1 + 5 ^ d) (ho : ¬ 2 ∣ f) (hr : f % 3 = 2) :
    e % (2 * d) ≠ d := by
  intro hm
  obtain ⟨p, prime, divides, mod_three⟩ := exists_prime_mod3 f hr
  have ne : p ≠ 2 := fun eq => ho (eq ▸ divides)
  have seed : 1 + 5 ^ d ∣ 1 + 5 ^ e := one_add_pow_dvd_of_odd_mul hm
  have clash := residue p prime ne (divides.trans (hf.trans seed))
  omega

private theorem candidates : ∀ i : Fin 157, 70 < i.val → i.val.Prime → i.val ≠ 139 →
    i.val ∈ ([71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151] : List ℕ) := by decide +kernel

theorem prime_divisor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 5)
    (he : n.factorization 5 % 8 = 4) (hp : p.Prime) (hd : p ∣ n.factorization 5 / 4) :
    p = 139 ∨ 157 ≤ p := by
  by_cases h139 : p = 139
  · exact Or.inl h139
  right
  by_contra! small
  have hm := odd_multiple he hd
  obtain ⟨hP, _, equation⟩ := setup hn hs
  by_cases low : p ≤ 70
  · have two := hp.two_le
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.esieve hP equation (4*p) (by omega) (by omega) (by omega) hm
  have even_exp : Even (n.factorization 5) := ⟨n.factorization 5 / 2, by omega⟩
  have residue (q : ℕ) (prime : q.Prime) (odd : q ≠ 2) (dvd : q ∣ 1 + 5 ^ n.factorization 5) :
      q % 3 = 1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue
        hP equation even_exp prime odd dvd
  have member := candidates ⟨p, small⟩ (by simpa using (Nat.lt_of_not_ge low)) hp h139
  change p ∈ ([71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151] : List ℕ) at member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad_factor (d := 284) (f := 79054223989942445013826694675156397992474744610986129) residue
      (by decide +kernel) (by decide) (by decide) hm
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 292 (by decide) hm
  · exact bad_factor (d := 316) (f := 1195838801) residue
      (by decide +kernel) (by decide) (by decide) hm
  · exact FiveIndex332.balance_excluded hP equation hm
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 356 (by decide) hm
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 388 (by decide) hm
  · exact bad_factor (d := 404) (f := 579264071033) residue
      (by decide +kernel) (by decide) (by decide) hm
  · exact bad_factor (d := 412) (f := 143724625337) residue
      (by decide +kernel) (by decide) (by decide) hm
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 428 (by decide) hm
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 436 (by decide) hm
  · exact bad_factor (d := 452) (f := 15144597588698899509861911598885490269381956258098349523065767676425622309077158667995506200103502953) residue
      (by decide +kernel) (by decide) (by decide) hm
  · exact bad_factor (d := 508) (f := 716754837761) residue
      (by decide +kernel) (by decide) (by decide) hm
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 524 (by decide) hm
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 548 (by decide) hm
  · exact bad_factor (d := 596) (f := 1193) residue
      (by decide +kernel) (by decide) (by decide) hm

  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.w9_c0 hP equation 604 (by decide) hm

theorem exponent_lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 8 = 4) (large : 4 < n.factorization 5) :
    556 ≤ n.factorization 5 := by
  let m := n.factorization 5 / 4
  have large_m : 1 < m := by dsimp [m]; omega
  have divides := Nat.minFac_dvd m
  have alternatives := prime_divisor hn hs he (Nat.minFac_prime (by omega : m ≠ 1)) divides
  have le_m := Nat.le_of_dvd (by omega : 0 < m) divides
  change m.minFac = 139 ∨ 157 ≤ m.minFac at alternatives
  have lb : 139 ≤ m := by omega
  dsimp [m] at lb
  omega

end FiveFourSmallFactors

#print axioms FiveFourSmallFactors.prime_divisor
#print axioms FiveFourSmallFactors.exponent_lower_bound
