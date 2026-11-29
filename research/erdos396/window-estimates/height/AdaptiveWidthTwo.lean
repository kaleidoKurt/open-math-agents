import Mathlib

namespace AdaptiveWidthTwo

private lemma recurrence_two (a : ℕ) :
    ((a + 1) * (a + 2)) * Nat.centralBinom (a + 2) =
      4 * ((2 * a + 1) * (2 * a + 3)) * Nat.centralBinom a := by
  calc
    _ = (a + 1) * ((a + 2) * Nat.centralBinom (a + 2)) := by ring
    _ = (2 * (2 * (a + 1) + 1)) * ((a + 1) * Nat.centralBinom (a + 1)) := by
      rw [Nat.succ_mul_centralBinom_succ (a + 1)]
      ring
    _ = _ := by rw [Nat.succ_mul_centralBinom_succ a]; ring

private lemma recurrence_three (a : ℕ) :
    ((a + 1) * (a + 2) * (a + 3)) * Nat.centralBinom (a + 3) =
      8 * ((2 * a + 1) * (2 * a + 3) * (2 * a + 5)) * Nat.centralBinom a := by
  calc
    _ = ((a + 1) * (a + 2)) * ((a + 3) * Nat.centralBinom (a + 3)) := by ring
    _ = (2 * (2 * (a + 2) + 1)) * (((a + 1) * (a + 2)) * Nat.centralBinom (a + 2)) := by
      rw [Nat.succ_mul_centralBinom_succ (a + 2)]
      ring
    _ = _ := by rw [recurrence_two]; ring

private lemma small_difference {u v p : ℕ} (hu : p ∣ u) (hv : p ∣ v)
    (h : 2*u + 1 = v ∨ v + 1 = 2*u ∨ 2*u + 3 = v ∨ v + 3 = 2*u) :
    p ∣ 1 ∨ p ∣ 3 := by
  have h2 : p ∣ 2*u := dvd_mul_of_dvd_right hu 2
  rcases h with h | h | h | h
  · exact Or.inl (by simpa only [show v - 2*u = 1 by omega] using Nat.dvd_sub hv h2)
  · exact Or.inl (by simpa only [show 2*u - v = 1 by omega] using Nat.dvd_sub h2 hv)
  · exact Or.inr (by simpa only [show v - 2*u = 3 by omega] using Nat.dvd_sub hv h2)
  · exact Or.inr (by simpa only [show 2*u - v = 3 by omega] using Nat.dvd_sub h2 hv)

private lemma small_pair_coprime {u v : ℕ}
    (h : 2*u + 1 = v ∨ v + 1 = 2*u ∨ 2*u + 3 = v ∨ v + 3 = 2*u)
    (h3 : 3 ∣ u → ¬3 ∣ v) : Nat.Coprime u v := by
  apply Nat.coprime_of_dvd
  intro p hp hu hv
  rcases small_difference hu hv h with h1 | hp3
  · exact hp.not_dvd_one h1
  · have he : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3).resolve_left hp.ne_one
    subst p
    exact h3 hu hv

private lemma cancel_odd (s w o b r : ℕ) (hs : 0 < s) (hc : Nat.Coprime w o)
    (he : s * (o * b) = w^2 * r) (hd : s ∣ r) : w^2 ∣ b := by
  obtain ⟨q, rfl⟩ := hd
  have heq : s * (o * b) = s * (w^2 * q) := he.trans (by ring)
  exact (hc.pow_left 2).dvd_of_dvd_mul_left ⟨q, Nat.eq_of_mul_eq_mul_left hs heq⟩

private lemma four_in_unused (x : ℕ) : 4 ∣ (x+1)*(x+2)*(x+3)*(x+4) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact (by decide : ∀ r : ZMod 4, (r+1)*(r+2)*(r+3)*(r+4) = 0) x

private lemma eight_in_unused (x : ℕ) : 8 ∣ (x+1)*(x+2)*(x+3)*(x+6)^2 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact (by decide : ∀ r : ZMod 8, (r+1)*(r+2)*(r+3)*(r+6)^2 = 0) x

private lemma descent_six (x : ℕ) :
    (x+6).descFactorial 6 = (x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6) := by
  simp [Nat.descFactorial, Nat.mul_assoc]

private lemma two_back (x : ℕ) (h3 : ¬3 ∣ x+6)
    (hd : (x+6).descFactorial 6 ∣ Nat.centralBinom (x+6)) :
    ((x+5)*(x+6))^2 ∣ Nat.centralBinom (x+4) := by
  have hc : Nat.Coprime ((x+5)*(x+6)) ((2*x+9)*(2*x+11)) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    repeat' apply And.intro
    all_goals apply small_pair_coprime <;> omega
  obtain ⟨k, hk⟩ := hd
  rw [descent_six] at hk
  apply cancel_odd 4 _ _ _ (((x+1)*(x+2)*(x+3)*(x+4))*k) (by decide) hc
  · calc
      _ = ((x+5)*(x+6)) * Nat.centralBinom (x+6) := by
        convert (recurrence_two (x+4)).symm using 1
        ring
      _ = _ := by rw [hk]; ring
  · exact dvd_mul_of_dvd_left (four_in_unused x) k

private lemma three_back (x : ℕ) (h3 : 3 ∣ x+6)
    (hd : (x+6).descFactorial 6 ∣ Nat.centralBinom (x+6)) :
    ((x+4)*(x+5))^2 ∣ Nat.centralBinom (x+3) := by
  have hc : Nat.Coprime ((x+4)*(x+5)) ((2*x+7)*(2*x+9)*(2*x+11)) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    repeat' apply And.intro
    all_goals apply small_pair_coprime <;> omega
  obtain ⟨k, hk⟩ := hd
  rw [descent_six] at hk
  apply cancel_odd 8 _ _ _ (((x+1)*(x+2)*(x+3)*(x+6)^2)*k) (by decide) hc
  · calc
      _ = ((x+4)*(x+5)*(x+6)) * Nat.centralBinom (x+6) := by
        convert (recurrence_three (x+3)).symm using 1
        ring
      _ = _ := by rw [hk]; ring
  · exact dvd_mul_of_dvd_left (eight_in_unused x) k

/-- A six-factor descending witness yields a squared two-factor rising window.
The shift is three exactly at the multiples of three, and two elsewhere. -/
theorem square_two_of_desc_six (n : ℕ) (hn : n.descFactorial 6 ∣ n.centralBinom) :
    let a := n - (if 3 ∣ n then 3 else 2)
    (a+1).ascFactorial 2 ^ 2 ∣ a.centralBinom := by
  have hn6 : 6 ≤ n := by
    by_contra! h
    have hzero := Nat.descFactorial_eq_zero_iff_lt.mpr h
    rw [hzero, zero_dvd_iff] at hn
    exact (Nat.centralBinom_pos n).ne' hn
  obtain ⟨x, rfl⟩ : ∃ x, n = x+6 := ⟨n-6, by omega⟩
  by_cases h3 : 3 ∣ x+6
  · simpa [h3, Nat.ascFactorial, Nat.mul_comm] using three_back x h3 hn
  · simpa [h3, Nat.ascFactorial, Nat.mul_comm] using two_back x h3 hn

end AdaptiveWidthTwo

#print axioms AdaptiveWidthTwo.square_two_of_desc_six
