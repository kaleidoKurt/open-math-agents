import FormalConjectures.ErdosProblems.«727»
import Mathlib

/-! Reduced denominators for adjacent factorial-square windows. -/

namespace WindowDenominators

def denominator (n k : ℕ) : ℕ :=
  (n + k).factorial ^ 2 / Nat.gcd ((n + k).factorial ^ 2) (2*n).factorial

theorem denominator_ne_zero (n k : ℕ) : denominator n k ≠ 0 := by
  unfold denominator
  exact (Nat.div_pos (Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _)
    (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos _))).ne'

theorem valuation (n k p : ℕ) :
    (denominator n k).factorization p =
      ((n+k).factorial^2).factorization p - (2*n).factorial.factorization p := by
  have ha : (n+k).factorial ^ 2 ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  unfold denominator
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd ha (Nat.factorial_ne_zero _)]
  change ((n+k).factorial^2).factorization p -
    min (((n+k).factorial^2).factorization p) ((2*n).factorial.factorization p) = _
  omega

theorem denominator_eq_one_iff (n k : ℕ) :
    denominator n k = 1 ↔ (n+k).factorial^2 ∣ (2*n).factorial := by
  have h := Nat.factorization_le_iff_dvd (denominator_ne_zero n k) (by decide : (1:ℕ) ≠ 0)
  rw [Nat.dvd_one] at h
  rw [← h, ← Nat.factorization_le_iff_dvd
    (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)]
  constructor <;> intro h' p
  · have hp := h' p
    rw [valuation] at hp
    simpa using (Nat.sub_eq_zero_iff_le.mp (by simpa using hp))
  · rw [valuation, Nat.sub_eq_zero_of_le (h' p)]
    exact Nat.zero_le _

private theorem monotone_val {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p := (Nat.factorization_le_iff_dvd ha hb).mpr h p

theorem adjacent_dvd (n k l : ℕ) :
    denominator n k * denominator (n+k) l ∣ denominator n (k+l) := by
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (denominator_ne_zero _ _) (denominator_ne_zero _ _))
    (denominator_ne_zero _ _)).mp
  intro p
  rw [Nat.factorization_mul (denominator_ne_zero _ _) (denominator_ne_zero _ _)]
  simp only [Finsupp.add_apply, valuation, Nat.add_assoc]
  have hhalf : (n+k).factorial ^ 2 ∣ (2*(n+k)).factorial := by
    simpa [pow_two, two_mul] using
      (Nat.factorial_mul_factorial_dvd_factorial_add (n+k) (n+k))
  have hm := monotone_val (pow_ne_zero 2 (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _) hhalf p
  have hlow := monotone_val (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
    (Nat.factorial_dvd_factorial (show 2*n ≤ 2*(n+k) by omega)) p
  have hhigh := monotone_val (pow_ne_zero 2 (Nat.factorial_ne_zero _))
    (pow_ne_zero 2 (Nat.factorial_ne_zero _))
    (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (show n+k ≤ n+(k+l) by omega)) 2) p
  omega

theorem partition_dvd (n l t : ℕ) :
    (∏ j ∈ Finset.range t, denominator (n+j*l) l) ∣ denominator n (t*l) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul ih (dvd_refl _)).trans (adjacent_dvd n (t*l) l)

theorem subwindow_dvd (n u l v : ℕ) :
    denominator (n+u) l ∣ denominator n (u+l+v) :=
  ((dvd_mul_left _ _).trans (adjacent_dvd n u l)).trans
    ((dvd_mul_right _ _).trans (adjacent_dvd n (u+l) v))

theorem multiplier_iff {n k t : ℕ} (ht : t ≠ 0) :
    (n+k).factorial^2 ∣ t*(2*n).factorial ↔ denominator n k ∣ t := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.factorial_ne_zero _))
    (mul_ne_zero ht (Nat.factorial_ne_zero _)),
    ← Nat.factorization_le_iff_dvd (denominator_ne_zero _ _) ht,
    Nat.factorization_mul ht (Nat.factorial_ne_zero _)]
  constructor <;> intro h p
  · have := h p
    rw [valuation]
    simp only [Finsupp.add_apply] at this
    omega
  · have e := h p
    rw [valuation] at e
    simp only [Finsupp.add_apply]
    omega

theorem one_of_adjacent {n k p : ℕ} (hp : p.Prime) (h : denominator n (k+k) ∣ p) :
    (n+k).factorial^2 ∣ (2*n).factorial ∨
    (n+k+k).factorial^2 ∣ (2*(n+k)).factorial := by
  rw [← denominator_eq_one_iff, ← denominator_eq_one_iff]
  have hd := (adjacent_dvd n k k).trans h
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he
  · apply Or.inl
    apply Nat.dvd_one.mp
    rw [← he]
    exact dvd_mul_right _ _
  · have hprime := Nat.prime_mul_iff.mp (he ▸ hp : (denominator n k * denominator (n+k) k).Prime)
    rcases hprime with h₁ | h₂
    · exact Or.inr h₁.2
    · exact Or.inl h₂.2

/-- A single unbounded prime correction at cofinal widths suffices for the original conjecture. -/
theorem cofinal_one_prime_iff :
    (∀ B : ℕ, ∃ K ≥ B, ∃ n p : ℕ, p.Prime ∧ (n+K).factorial^2 ∣ p*(2*n).factorial) ↔
      (type_of% @Erdos727.erdos_727) := by
  constructor
  · intro supply l _
    apply Set.infinite_of_forall_exists_gt
    intro a
    let u := a+1
    obtain ⟨K, hK, n, p, hp, h⟩ := supply (u+(l+l))
    have hs := subwindow_dvd n u (l+l) (K-(u+(l+l)))
    rw [show u+(l+l)+(K-(u+(l+l)))=K by omega] at hs
    rcases one_of_adjacent hp (hs.trans ((multiplier_iff hp.ne_zero).mp h)) with left | right
    · exact ⟨n+u, left, by dsimp [u]; omega⟩
    · exact ⟨n+u+l, right, by dsimp [u]; omega⟩
  · intro full B
    obtain ⟨n, hn⟩ := (full (max B 2) (le_max_right _ _)).nonempty
    exact ⟨max B 2, le_max_left _ _, n, 2, Nat.prime_two, hn.trans (dvd_mul_left _ _)⟩

end WindowDenominators

#print axioms WindowDenominators.denominator_eq_one_iff
#print axioms WindowDenominators.adjacent_dvd
#print axioms WindowDenominators.partition_dvd
#print axioms WindowDenominators.subwindow_dvd
#print axioms WindowDenominators.cofinal_one_prime_iff
