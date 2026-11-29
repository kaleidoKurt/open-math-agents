import EvenComponentBudget

/-! Small binary exponents in the two-modulo-four family.
The forced 13 and 7 belong to the component rooted at the five seed.
The other seed and the prime-successor uniqueness rules supply the remaining
finite contradictions. -/

namespace FiveRemainder
open TwoSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

set_option maxRecDepth 8000 in
theorem binary_at_least_42 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2) : 42≤padicValNat 2 n := by
  let a:=padicValNat 2 n
  let e:=n.factorization 5
  obtain ⟨hp,_,bal⟩ := setup hn hs
  obtain ⟨F,G,b⟩ := of_unitaryPerfect hn hs el he
  have ga := groups hp b.partition he
  have lower : 4≤a := by
    have hsub : units 2 ({7,13}:Finset ℕ) ≤ units 2 G := Finset.sum_le_sum_of_subset ga
    have fixed : units 2 ({7,13}:Finset ℕ) = 4 := by decide +kernel
    have all := b.two_total
    change units 2 F + units 2 G = a at all
    omega
  have h13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul he)
  obtain ⟨_,seed,single,spent,_,square,five,_⟩ := facts hp (hK5 _) bal
  have thirteen := five 13 (by decide) (by decide) (by decide) h13
  have separate : ¬13∣2^a+1 := fun h =>
    S_sq hp (hK5 _) bal (by decide : Nat.Prime 13) (by decide) (by decide)
      ((mul_dvd_mul h h13).mul_right _)
  have seven {p : ℕ} (pr : p.Prime) (np : p≠2) (nf : p∉({5}:Finset ℕ))
      (d : p∣2^a+1) (child : 7∣p+1) : p=13 :=
    single 7 (by decide) (by decide) (by decide) p (seed p pr np nf d)
      13 thirteen child (by decide)
  have parity : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  change 42≤a
  by_contra! small
  have options : a=6 ∨ a=10 ∨ a=14 ∨ a=18 ∨ a=22 ∨ a=26 ∨ a=30 ∨ a=34 ∨ a=38 := by omega
  rcases options with h|h|h|h|h|h|h|h|h
  · exact separate (by rw [h]; decide)
  · exact (by decide : (41:ℕ)≠13) (seven (by decide) (by decide) (by decide) (by rw [h]; decide) (by decide))
  · have p := seed 29 (by decide) (by decide) (by decide) (by change 29∣2^a+1;rw [h];decide)
    have q := seed 113 (by decide) (by decide) (by decide) (by change 113∣2^a+1;rw [h];decide)
    exact (by decide : (29:ℕ)≠113) (single 3 (by decide) (by decide) (by decide) _ p _ q (by decide) (by decide))
  · exact separate (by rw [h]; decide)
  · exact (by decide : (2113:ℕ)≠13) (seven (by decide) (by decide) (by decide) (by rw [h]; decide) (by decide))
  · have p := seed 53 (by decide) (by decide) (by decide) (by change 53∣2^a+1;rw [h];decide)
    exact square 3 (by decide) (by decide) (by decide) _ p (by decide)
  · exact separate (by rw [h]; decide)
  · have p := seed 953 (by decide) (by decide) (by decide) (by change 953∣2^a+1;rw [h];decide)
    exact square 3 (by decide) (by decide) (by decide) _ p (by decide)
  · have p := seed 457 (by decide) (by decide) (by decide) (by change 457∣2^a+1;rw [h];decide)
    exact spent 229 (by decide) (by decide) (by decide) (by change 229∣2^a+1;rw [h];decide) _ p (by decide)

end FiveRemainder
#print axioms FiveRemainder.binary_at_least_42
