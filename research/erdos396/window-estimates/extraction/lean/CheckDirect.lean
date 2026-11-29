import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1

/-!
# Weighted transfer for all odd primes above the run length

The ratio of successive central binomial coefficients gives a single exact
correction in the intermediate prime range. If an endpoint (x=a+i+1) is a
multiple of the odd prime (p>L), the only possible contributing odd numerator
in its prefix is (2x-p), and it occurs exactly when ((p+1)/2 ≤ i+1).
This gives weighted tests at every endpoint using the central binomial
coefficient at the single origin. The submitted step follows by specialization
to primes above `2*L`, when every correction vanishes.
-/

namespace OMA.Erdos396RunTransfer

/-- The odd factors in the central-binomial recurrence over `h` successive steps. -/
private def oddProduct (n h : ℕ) := ∏ i ∈ Finset.range h, (2 * (n + i) + 1)

/-- The product of the `h` new window factors. -/
private def newFactors (n h : ℕ) := (n + h).descFactorial h

private theorem newFactors_succ (n h : ℕ) :
    newFactors n (h + 1) = (n+h+1)*newFactors n h := by
  exact Nat.succ_descFactorial_succ (n+h) h

private theorem newFactors_pos (n h : ℕ) : 0 < newFactors n h :=
  Nat.descFactorial_pos.mpr (by omega)

private theorem advance_central (n h : ℕ) :
    newFactors n h * (n+h).centralBinom = 2^h * oddProduct n h * n.centralBinom := by
  induction h with
  | zero => simp [newFactors, oddProduct]
  | succ h ih =>
    rw [newFactors_succ]
    change ((n+h+1)*newFactors n h)*(n+h+1).centralBinom = _
    rw [show ((n+h+1)*newFactors n h)*(n+h+1).centralBinom =
      newFactors n h * ((n+h+1)*(n+h+1).centralBinom) by ring, Nat.succ_mul_centralBinom_succ,
      show newFactors n h * (2 * (2*(n+h)+1) * (n+h).centralBinom) =
        2*(2*(n+h)+1) * (newFactors n h * (n+h).centralBinom) by ring, ih]
    simp only [oddProduct, Finset.prod_range_succ, pow_succ]
    ring

private theorem newFactors_eq_product (a L : ℕ) :
    newFactors a L = ∏ i ∈ Finset.range L, (a+i+1) := by
  induction L with
  | zero => simp [newFactors]
  | succ L ih => rw [newFactors_succ, Finset.prod_range_succ, ih, mul_comm]

private theorem unique_hit {a L p i j : ℕ} (hcut : L < p) (hi : i < L) (hj : j < L)
    (hit : p ∣ a+i+1) (hpj : p ∣ a+j+1) : j = i := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (show 0 < (a+i+1)-(a+j+1) by omega) (Nat.dvd_sub hit hpj)
    omega
  · have := Nat.le_of_dvd (show 0 < (a+j+1)-(a+i+1) by omega) (Nat.dvd_sub hpj hit)
    omega

private theorem weighted_at_hit {a L p i : ℕ} (w : ℕ → ℕ) (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (∑ j ∈ Finset.range L, w j * (a+j+1).factorization p) =
      w i * (a+i+1).factorization p := by
  apply Finset.sum_eq_single i
  · intro j hj hne
    have no : ¬p ∣ a+j+1 := fun h =>
      hne (unique_hit hcut hi (Finset.mem_range.mp hj) hit h)
    simp [Nat.factorization_eq_zero_of_not_dvd no]
  · simp [hi]

/-- The unique multiple of a large prime supplies its entire exponent in the run. -/
private theorem valuation_at_hit {a L p i : ℕ} (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (newFactors a L).factorization p = (a+i+1).factorization p := by
  rw [newFactors_eq_product, Nat.factorization_prod (show ∀ j ∈ Finset.range L, a+j+1 ≠ 0 by intro j _; omega)]
  rw [Finsupp.finsetSum_apply]
  simpa only [one_mul] using weighted_at_hit (fun _ => 1) hcut hi hit

/-- Only one odd numerator in the prefix can repay a factor of p, and it must
be the term separated from twice the crossing integer by exactly p. -/
private theorem numerator_offset {a i j p L : ℕ} (hcut : L < p) (hi : i < L)
    (hj : j ≤ i) (hit : p ∣ a+i+1) (hjhit : p ∣ 2*(a+j)+1) :
    2*(i-j)+1 = p := by
  have hdbl : p ∣ 2*(a+i+1) := dvd_mul_of_dvd_right hit _
  have hd := Nat.dvd_sub hdbl hjhit
  rw [show 2*(a+i+1)-(2*(a+j)+1) = 2*(i-j)+1 by omega] at hd
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)

/-- Correction for an odd prime p>L at offset i (the first offset is zero). -/
def correction (a i p : ℕ) : ℕ :=
  if (p+1)/2 ≤ i+1 then (2*(a+i+1)-p).factorization p else 0

private theorem odd_prefix_valuation {a i p L : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hcut : L < p) (hi : i < L) (hit : p ∣ a+i+1) :
    (oddProduct a (i+1)).factorization p = correction a i p := by
  obtain ⟨q,hq⟩ := hp.odd_of_ne_two hodd
  rw [oddProduct, Nat.factorization_prod
    (show ∀ j ∈ Finset.range (i+1), 2*(a+j)+1 ≠ 0 by intro j _; omega), Finsupp.finsetSum_apply]
  by_cases ht : (p+1)/2 ≤ i+1
  · let t := i+1-(p+1)/2
    have ht' : t ≤ i := by dsimp [t]; omega
    have hx : 2*(a+t)+1 = 2*(a+i+1)-p := by dsimp [t]; omega
    rw [correction, if_pos ht, ← hx]
    apply Finset.sum_eq_single t
    · intro j hj hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hjp
      have hj' : j ≤ i := by have := Finset.mem_range.mp hj; omega
      have h := numerator_offset hcut hi hj' hit hjp
      exact hne (by dsimp [t]; omega)
    · simp [Finset.mem_range, show t < i+1 by omega]
  · rw [correction, if_neg ht]
    apply Finset.sum_eq_zero
    intro j hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hjp
    have hj' : j ≤ i := by have := Finset.mem_range.mp hj; omega
    have h := numerator_offset hcut hi hj' hit hjp
    omega

/-- Exact change in supply at the unique multiple, including the middle-prime correction. -/
theorem corrected_crossing {a i p L : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (a+i+1).factorization p + (a+i+1).centralBinom.factorization p =
      a.centralBinom.factorization p + correction a i p := by
  have no2 : ¬p ∣ 2^(i+1) := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    have := hp.two_le
    omega
  have ho : oddProduct a (i+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro _ _; omega)
  have eq := congrArg (fun x : ℕ => x.factorization p) (advance_central a (i+1))
  change (newFactors a (i+1) * (a+i+1).centralBinom).factorization p =
    ((2^(i+1)*oddProduct a (i+1)) * a.centralBinom).factorization p at eq
  rw [Nat.factorization_mul (newFactors_pos _ _).ne' (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (by positivity) ho) (Nat.centralBinom_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_mul (by positivity) ho,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd no2, zero_add,
    valuation_at_hit (i := i) (by omega) (by omega) hit,
    odd_prefix_valuation hp hodd hcut hi hit] at eq
  omega

private theorem corrected_sum_at_hit {a i L p : ℕ} (e : ℕ → ℕ) (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (∑ j ∈ Finset.range L, ((e j+1)*(a+j+1).factorization p - correction a j p)) =
      (e i+1)*(a+i+1).factorization p - correction a i p := by
  apply Finset.sum_eq_single i
  · intro j hj hne
    have no : ¬p ∣ a+j+1 := fun h =>
      hne (unique_hit hcut hi (Finset.mem_range.mp hj) hit h)
    simp [Nat.factorization_eq_zero_of_not_dvd no]
  · simp [hi]

/-- All weighted endpoint tests at an odd p>L reduce to one test at C_a. The
correction is only present at late indices, and truncated subtraction discards surplus. -/
theorem weighted_iff (a L p : ℕ) (e : ℕ → ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hcut : L < p) :
    ((∀ i ∈ Finset.range L, e i*(a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p) ↔
      (∑ i ∈ Finset.range L, ((e i+1)*(a+i+1).factorization p - correction a i p)) ≤
        a.centralBinom.factorization p) := by
  constructor
  · intro individual
    by_cases hd : ∃ i < L, p ∣ a+i+1
    · obtain ⟨i, hi, hit⟩ := hd
      have hcross := corrected_crossing hp hodd hcut hi hit
      have htest := individual i (Finset.mem_range.mpr hi)
      rw [corrected_sum_at_hit e hcut hi hit, Nat.add_mul, one_mul]
      omega
    · have hz : ∀ i ∈ Finset.range L, (e i+1)*(a+i+1).factorization p - correction a i p = 0 := by
        intro i hi
        have hno : ¬p ∣ a+i+1 := fun hit => hd ⟨i, Finset.mem_range.mp hi, hit⟩
        simp [Nat.factorization_eq_zero_of_not_dvd hno]
      rw [Finset.sum_eq_zero hz]
      exact Nat.zero_le _
  · intro anchor i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hit : p ∣ a+i+1
    · have hcross := corrected_crossing hp hodd hcut hi' hit
      rw [corrected_sum_at_hit e hcut hi' hit, Nat.add_mul, one_mul] at anchor
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hit]

/-- At a late crossing with at least two powers of p in the endpoint, the
numerator returns exactly one power. Only a simple multiple can earn more. -/
theorem correction_of_square_dvd {a i p : ℕ} (hp : p.Prime)
    (ht : (p+1)/2 ≤ i+1) (hx : p^2 ∣ a+i+1) : correction a i p = 1 := by
  obtain ⟨t,ht'⟩ := hx
  have htpos : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at ht'
  have hpt : 1 ≤ p*t := Nat.mul_pos hp.pos htpos
  have hr : 2*(a+i+1)-p = p*(2*(p*t)-1) := by
    rw [ht', Nat.mul_sub_left_distrib, mul_one]
    congr 1
    ring
  have hno : ¬p ∣ 2*(p*t)-1 := by
    intro hd
    have hdiv : p ∣ 2*(p*t) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hh : p ∣ (2*(p*t)-1)+1 := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*(p*t))]
    exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp hh)
  rw [correction, if_pos ht, hr, Nat.factorization_mul hp.ne_zero (by omega),
    Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hno,
    add_zero]

end OMA.Erdos396RunTransfer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H1 := by
  intro a L p e hp hcut
  by_cases hzero : L = 0
  · subst L
    simp
  · have hodd : p ≠ 2 := by omega
    have hl : L < p := by omega
    have sum_eq :
        (∑ i ∈ Finset.range L, ((e i+1)*(a+i+1).factorization p -
          OMA.Erdos396RunTransfer.correction a i p)) =
        ∑ i ∈ Finset.range L, (e i+1)*(a+i+1).factorization p := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hn : ¬ (p+1)/2 ≤ i+1 := by omega
      simp [OMA.Erdos396RunTransfer.correction, hn]
    exact sum_eq ▸ OMA.Erdos396RunTransfer.weighted_iff a L p e hp hodd hl

example : _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H1 := @_root_.OMA.solution
#print axioms OMA.solution
