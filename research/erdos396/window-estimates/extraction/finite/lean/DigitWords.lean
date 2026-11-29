import CarryDigits

/-! Finite word bounds for a short arithmetic progression of descending witnesses.
All bounds use natural numbers, including the exponential moment with denominator 2. -/
namespace Erdos396.ShortWindow
open Finset Erdos396.DeficientWords Erdos396.IntervalDeficiency

/-- The number of positions whose own digit forces a doubling carry,
independently of a carry arriving from below. Leading zeros are included. -/
def strong (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,x => (if p ≤ 2*(x%p) then 1 else 0)+strong p m (x/p)

def weight (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | m+1,x => (if p ≤ 2*(x%p) then 1 else 2)*weight p m (x/p)

theorem weight_identity (p m x : ℕ) : 2^(strong p m x)*weight p m x = 2^m := by
  induction m generalizing x with
  | zero => simp [strong,weight]
  | succ m ih =>
    simp only [strong,weight]
    split <;> simp [pow_succ,pow_add,ih,mul_assoc,mul_comm,mul_left_comm]

theorem strong_le_incoming {p : ℕ} (hp : p.Prime) (m x b : ℕ) (hb : b≤1) :
    strong p m x ≤ incoming p b x := by
  induction m generalizing x b with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h := incoming_step hp b (x/p) (x%p) hb (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at h
    rw [h,strong]
    apply Nat.add_le_add _ (ih _ _ (out_le_one ..))
    simp only [out]
    split <;> split <;> omega

private theorem carries_div_pow {p : ℕ} (hp : p.Prime) (e x : ℕ) :
    carries p (x/p^e) ≤ carries p x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,←Nat.div_div_eq_div_mul]
    generalize x/p^e=y at *
    have h := incoming_step hp 0 (y/p) (y%p) (by decide) (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at h
    simp [incoming] at h
    omega

/-- The selected m-digit word may start at an arbitrary height. -/
theorem strong_block_le {p : ℕ} (hp : p.Prime) (x e m : ℕ) :
    strong p m ((x/p^e)%p^m) ≤ carries p x := by
  have hs := strong_le_incoming hp m ((x/p^e)%p^m) 0 (by decide)
  simp only [incoming,if_true,Nat.add_zero] at hs
  exact hs.trans ((carries_low_word hp (x/p^e) m).trans (carries_div_pow hp e x))

private theorem digit_sum (p : ℕ) : (∑ j ∈ range p, (if p≤2*j then 1 else 2 : ℕ)) =
    p+(p+1)/2 := by
  have h (j : ℕ) : (if p≤2*j then 1 else 2 : ℕ) = 1+(if 2*j<p then 1 else 0) := by
    split <;> split <;> omega
  simp_rw [h]
  rw [sum_add_distrib]
  have hfilter : (range p).filter (fun j => 2*j<p) = range ((p+1)/2) := by
    ext j; simp; omega
  simp [hfilter]

private theorem group_sum (f : ℕ → ℕ) (p t : ℕ) :
    ∑ x ∈ range (t*p), f x = ∑ i ∈ range t, ∑ j ∈ range p, f (i*p+j) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, sum_range_add, ih,sum_range_succ]

/-- Exact finite generating moment of all p^m digit words. -/
theorem word_sum {p : ℕ} (hp : 0<p) (m : ℕ) :
    ∑ x ∈ range (p^m), weight p m x = (p+(p+1)/2)^m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [pow_succ,group_sum]
    have row (i : ℕ) :
        ∑ j ∈ range p, weight p (m+1) (i*p+j) = (p+(p+1)/2)*weight p m i := by
      rw [←digit_sum, sum_mul]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hdiv : (i*p+j)/p = i := by
        rw [mul_comm i p,Nat.mul_add_div hp,Nat.div_eq_of_lt hj',Nat.add_zero]
      simp [weight,Nat.mod_eq_of_lt hj',hdiv]
    simp_rw [row]
    rw [←mul_sum,ih,pow_succ']
    
def weakWords (p m b : ℕ) := (range (p^m)).filter (fun w => strong p m w < b)

/-- Uniform rational bound (5/6)^m for relative word counts, up to 2^b.
Applies without primality for any base p≥3. -/
theorem weak_words_bound {p : ℕ} (hp : 3≤p) (m b : ℕ) :
    6^m*(weakWords p m b).card ≤ 2^b*(5*p)^m := by
  have small (x : ℕ) (hx : x∈weakWords p m b) : 2^m ≤ 2^b*weight p m x := by
    rw [←weight_identity p m x]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (mem_filter.mp hx).2.le)
  have hw : 2^m*(weakWords p m b).card ≤ 2^b*(p+(p+1)/2)^m := by
    calc
      _ = ∑ _ ∈ weakWords p m b, 2^m := by simp [mul_comm]
      _ ≤ ∑ x ∈ weakWords p m b, 2^b*weight p m x := sum_le_sum small
      _ ≤ ∑ x ∈ range (p^m), 2^b*weight p m x := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; exact Nat.zero_le _)
      _ = _ := by rw [←mul_sum,word_sum (by omega)]
  have hfactor : 3*(p+(p+1)/2) ≤ 5*p := by omega
  have hpow := Nat.pow_le_pow_left hfactor m
  calc
    _ = 3^m*(2^m*(weakWords p m b).card) := by rw [←mul_assoc,←mul_pow]; rfl
    _ ≤ 3^m*(2^b*(p+(p+1)/2)^m) := Nat.mul_le_mul_left _ hw
    _ = 2^b*(3*(p+(p+1)/2))^m := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.strong_block_le
#print axioms Erdos396.ShortWindow.word_sum
#print axioms Erdos396.ShortWindow.weak_words_bound
