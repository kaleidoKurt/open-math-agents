import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! The repeated odd prime and the size of Wall's unitary perfect number. -/
namespace WallWitnessFive

theorem only_five : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ 146361946186458562560000 ↔ p = 5 := by
  let N : ℕ := 146361946186458562560000
  let W : Finset ℕ := {2,3,5,7,11,13,19,37,79,109,157,313}
  let e (p : ℕ) := if p = 2 then 18 else if p = 5 then 4 else 1
  have factorization : N = ∏ p ∈ W, p^(e p) := by decide
  have table : ∀ q ∈ W, q.Prime ∧ (q ≠ 2 → q ≠ 5 → ¬ q^2 ∣ N) := by
    intro q hq
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  intro p
  constructor
  · rintro ⟨prime, odd, square⟩
    have divides : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans square
    rw [factorization] at divides
    obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp divides
    have eq := (Nat.prime_dvd_prime_iff_eq prime (table q hq).1).mp (prime.dvd_of_dvd_pow d)
    subst q
    by_contra ne
    exact (table p hq).2 odd ne square
  · rintro rfl
    decide

theorem small : (146361946186458562560000 : ℕ) ≤ 10^782 := by decide +kernel

end WallWitnessFive

#print axioms WallWitnessFive.only_five
#print axioms WallWitnessFive.small
