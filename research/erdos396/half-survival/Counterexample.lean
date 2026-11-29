import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1

/-! # An exact counterexample to the half-failure bound

At width one the terms are 3(t+1)-1. Factor the term and test only the
finitely many powers which can witness the requested carry. -/

namespace Erdos396.HalfFailure
abbrev Claim := OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1.H2

def smooth (B n : ℕ) : Bool :=
  n.primeFactorsList.all fun p => decide (p ≤ B ∨ p ^ 2 ≤ 2*n)

def hasCarry (p m : ℕ) : Bool :=
  (List.range (Nat.log p (2*m) + 1)).any fun j =>
    decide (1 ≤ j ∧ p^j ≤ 2*(m % p^j))

def bad (B n : ℕ) : Bool :=
  n.primeFactorsList.any fun p => decide (B < p) && !hasCarry p (n/p)

theorem smooth_iff {B n : ℕ} (hn : n ≠ 0) : smooth B n = true ↔
    ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ 0 →
      n % p = i → p^2 ≤ 2*n := by
  simp only [smooth, List.all_eq_true, decide_eq_true_eq, Nat.mem_primeFactorsList hn]
  constructor
  · intro h p hp hBp i hi he
    have hd := Nat.dvd_of_mod_eq_zero (show n%p=0 by omega)
    exact (h p ⟨hp, hd⟩).resolve_left (by omega)
  · intro h p hh
    by_cases hb : p ≤ B
    · exact Or.inl hb
    · exact Or.inr (h p hh.1 (by omega) 0 (by omega) (Nat.mod_eq_zero_of_dvd hh.2))

theorem hasCarry_iff {p m : ℕ} (hp : p.Prime) : hasCarry p m = true ↔
    ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(m % p^j) := by
  simp only [hasCarry, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j,hj⟩
  · rintro ⟨j, h1, h2⟩
    have h3 := Nat.le_log_of_pow_le hp.one_lt
      (h2.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m (p^j))))
    exact ⟨j, by omega, h1, h2⟩

theorem bad_iff {B n : ℕ} (hn : n ≠ 0) : bad B n = true ↔
    ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ 0 → n%p=i →
      ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(((n-i)/p) % p^j) := by
  simp only [bad, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Nat.mem_primeFactorsList hn]
  constructor
  · rintro ⟨p, ⟨hp,hd⟩, hBp, hno⟩ h
    have hc := h p hp hBp 0 (by omega) (Nat.mod_eq_zero_of_dvd hd)
    simp only [Nat.sub_zero] at hc
    have hyes := (hasCarry_iff hp).2 hc
    simp_all
  · intro h
    by_contra! ha
    apply h
    intro p hp hBp i hi he
    have hz : i=0 := by omega
    rcases hz with rfl
    simp only [Nat.sub_zero]
    apply (hasCarry_iff hp).1
    have hd := Nat.dvd_of_mod_eq_zero he
    have hh := ha p ⟨hp, hd⟩ hBp
    simpa using hh

def term (M t : ℕ) := M*(t+1)-1

def smoothCount (B M T : ℕ) := (List.range T).countP fun t => smooth B (term M t)
def badCount (B M T : ℕ) := (List.range T).countP fun t =>
  smooth B (term M t) && bad B (term M t)

private theorem card_bool (f : ℕ → Bool) (T : ℕ) :
    ((Finset.range T).filter (fun t => f t = true)).card = (List.range T).countP f := by
  rw [← List.toFinset_range, List.nodup_range.card_eq_countP]
  simp

theorem counterexample_of_counts {B M T : ℕ} (hB : 2 ≤ B) (hM : 1 < M)
    (hMfac : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (hs : 2*(T/B+Nat.sqrt (M*T)+1) < smoothCount B M T)
    (hb : smoothCount B M T / 2 < badCount B M T) : ¬ Claim := by
  classical
  intro h
  have hn (t : ℕ) : term M t ≠ 0 := by
    unfold term
    rw [Nat.mul_add]
    omega
  let S := (Finset.range T).filter fun t => smooth B (term M t) = true
  have hSc : S.card = smoothCount B M T := card_bool _ _
  have hbc : (S.filter (fun t => bad B (term M t) = true)).card = badCount B M T := by
    dsimp only [S, badCount]
    rw [Finset.filter_filter, ← card_bool]
    congr 1
    ext t
    simp
  have hbound := h 0 B hB (by omega) M (by omega) hMfac T
  dsimp only at hbound
  have sm (t : ℕ) := (smooth_iff (B := B) (hn t)).symm
  have bd (t : ℕ) := (bad_iff (B := B) (hn t)).symm
  dsimp only [term] at sm bd
  simp only [sm, bd] at hbound
  change 2*(0+1)*(T/B+Nat.sqrt (M*T)+1) < S.card →
      (S.filter (fun t => bad B (term M t) = true)).card ≤ S.card/2 at hbound
  rw [hbc, hSc] at hbound
  exact (Nat.not_le_of_gt hb) (hbound (by simpa using hs))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_smooth : smoothCount 10 3 2344 = 651 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_bad : badCount 10 3 2344 = 326 := by decide +kernel

theorem refutation : ¬ Claim := by
  apply counterexample_of_counts (B := 10) (M := 3) (T := 2344) (by decide) (by decide)
  · intro p _ hp
    exact (Nat.le_of_dvd (by decide) hp).trans (by decide)
  · rw [exact_smooth]
    decide +kernel
  · rw [exact_smooth, exact_bad]
    decide +kernel

end Erdos396.HalfFailure

#print axioms Erdos396.HalfFailure.refutation
