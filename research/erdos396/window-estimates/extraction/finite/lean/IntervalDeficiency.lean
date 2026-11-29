import Mathlib

/-! Uniform interval bounds from counts of deficient sites in initial intervals. -/
namespace Erdos396.IntervalDeficiency
open Finset

abbrev carries (p n : ℕ) := n.centralBinom.factorization p

private theorem kummer {p n b : ℕ} (hp : p.Prime) (h : Nat.log p (n+n) < b) :
    carries p n = ((Ico 1 b).filter (fun i => p^i ≤ n % p^i + n % p^i)).card := by
  rw [carries, Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp h]

/-- Truncation at any base-p digit can only decrease the total number of carries. -/
theorem carries_low_word {p : ℕ} (hp : p.Prime) (m w : ℕ) :
    carries p (m % p^w) ≤ carries p m := by
  let b := Nat.log p (m+m) + 1
  have hm := Nat.mod_le m (p^w)
  rw [kummer hp (b := b) ((Nat.log_mono_right (Nat.add_le_add hm hm)).trans_lt (Nat.lt_succ_self _)),
    kummer hp (b := b) (Nat.lt_succ_self _)]
  apply card_le_card
  intro i hi
  obtain ⟨hr, hc⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hr,?_⟩
  by_cases hw : i ≤ w
  · simpa only [Nat.mod_mod_of_dvd m (pow_dvd_pow p hw)] using hc
  have hh := Nat.pow_le_pow_right hp.pos (show w+1 ≤ i by omega)
  rw [pow_succ] at hh
  have hh' := Nat.mul_le_mul_left (p^w) hp.two_le
  have hmod := Nat.mod_lt m (pow_pos hp.pos w)
  have hm2 := Nat.mod_le (m % p^w) (p^i)
  omega

/-- Multiplication by a base power creates only trailing zero digits. -/
theorem carries_scale {p : ℕ} (hp : p.Prime) (c n : ℕ) :
    carries p (p^c*n) = carries p n := by
  by_cases hn : n = 0
  · simp [hn]
  have : Fact p.Prime := ⟨hp⟩
  have ident (m : ℕ) : (p-1)*carries p m =
      (p.digits m).sum + (p.digits m).sum - (p.digits (m+m)).sum := by
    rw [carries, Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_def _ hp,
      sub_one_mul_padicValNat_choose_eq_sub_sum_digits']
  apply Nat.eq_of_mul_eq_mul_left (show 0<p-1 by have:=hp.two_le; omega)
  rw [ident,ident, ←Nat.mul_add,
    Nat.digits_base_pow_mul hp.one_lt (Nat.pos_of_ne_zero hn),
    Nat.digits_base_pow_mul hp.one_lt (show 0<n+n by omega)]
  simp

/-- A nonzero low word keeps the exact p-adic order of the full integer. -/
theorem order_low_word {p : ℕ} (hp : p.Prime) {m w : ℕ} (hr : m % p^w ≠ 0) :
    (m % p^w).factorization p = m.factorization p := by
  have hm : m ≠ 0 := by rintro rfl; simp at hr
  have notdvd : ¬p^w ∣ m := fun h => hr (Nat.mod_eq_zero_of_dvd h)
  have hlt : m.factorization p < w := by
    by_contra! h
    exact notdvd ((pow_dvd_pow p h).trans (Nat.ordProj_dvd m p))
  have hlt' : (m % p^w).factorization p < w := by
    by_contra! h
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hr)
      ((pow_dvd_pow p h).trans (Nat.ordProj_dvd (m % p^w) p))
    exact (Nat.mod_lt m (pow_pos hp.pos w)).not_ge hle
  apply le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hm).mp
      ((Nat.dvd_mod_iff (pow_dvd_pow p hlt'.le)).mp (Nat.ordProj_dvd _ _))
  · exact (hp.pow_dvd_iff_le_factorization hr).mp
      ((Nat.dvd_mod_iff (pow_dvd_pow p hlt.le)).mpr (Nat.ordProj_dvd _ _))

/-- A translated interval of tolerated failures maps to genuine deficient sites
below p^(w+c). Only the zero residue can contribute one further exception. -/
theorem interval_to_origin {p : ℕ} (hp : p.Prime) (A H w c : ℕ) (hH : H ≤ p^w) :
    ((range H).filter (fun i => carries p (A+i) < (A+i).factorization p+c)).card ≤
      ((range (p^(w+c))).filter (fun r => carries p r < r.factorization p)).card + 1 := by
  let S := (range (p^(w+c))).filter (fun r => carries p r < r.factorization p)
  apply le_trans _ (card_insert_le 0 S)
  apply card_le_card_of_injOn (fun i : ℕ => p^c*((A+i) % p^w))
  · intro i hi
    obtain ⟨_, hc⟩ := mem_filter.mp hi
    by_cases hz : (A+i)%p^w = 0
    · simp [hz]
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · rw [Nat.add_comm w c, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (pow_pos hp.pos w)) (pow_pos hp.pos c)
    · rw [carries_scale hp, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hz,
        Finsupp.add_apply, Nat.factorization_pow_self hp, order_low_word hp hz]
      have hlo := carries_low_word hp (A+i) w
      omega
  · intro i hi j hj he
    obtain ⟨hi,_⟩ := mem_filter.mp hi
    obtain ⟨hj,_⟩ := mem_filter.mp hj
    have hmod : A+i ≡ A+j [MOD p^w] := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos c) he
    have hc : i % p^w = j % p^w := hmod.add_left_cancel' A
    simpa only [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hH),
      Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hH)] using hc

end Erdos396.IntervalDeficiency
#print axioms Erdos396.IntervalDeficiency.carries_low_word
#print axioms Erdos396.IntervalDeficiency.carries_scale
#print axioms Erdos396.IntervalDeficiency.order_low_word
#print axioms Erdos396.IntervalDeficiency.interval_to_origin
