import FormalConjectures.ErdosProblems.«727»

/-! Finite minorants for sieving factorial windows. The list contains the marked
primes in decreasing order. Each retained ordered pair contributes one minus
the number of marked primes below its smaller member. -/

namespace OrderedWindow

variable {α : Type*}

def pairCredit (keep : α → α → Bool) (p : α) : List α → ℤ
  | [] => 0
  | q :: qs =>
    (if keep p q then 1 - (qs.length : ℤ) else 0) + pairCredit keep p qs

theorem pairCredit_le_one (keep : α → α → Bool) (p : α) (s : List α) :
    pairCredit keep p s ≤ 1 := by
  induction s with
  | nil => change (0 : ℤ) ≤ 1; decide
  | cons q qs ih =>
    cases qs with
    | nil => simp [pairCredit]; split <;> omega
    | cons r rs =>
      simp only [pairCredit, List.length_cons, Nat.cast_add, Nat.cast_one] at ⊢
      simp only [pairCredit] at ih
      split <;> omega

def lower (keep : α → α → Bool) : List α → ℤ
  | [] => 1
  | p :: ps => lower keep ps - 1 + pairCredit keep p ps

theorem ordered_minorant (keep : α → α → Bool) (s : List α) :
    lower keep s ≤ (if s.isEmpty then 1 else 0) := by
  induction s with
  | nil => simp [lower]
  | cons p ps ih =>
    cases ps with
    | nil => simp [lower, pairCredit]
    | cons q qs =>
      have h := pairCredit_le_one keep p (q :: qs)
      change lower keep (q :: qs) - 1 + pairCredit keep p (q :: qs) ≤ 0
      change lower keep (q :: qs) ≤ 0 at ih
      omega

theorem square_minorant (f : ℕ → ℝ) (n : ℕ) :
    (1 - (n : ℝ)) * (f n)^2 ≤ (if n = 0 then (f 0)^2 else 0) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, Nat.cast_succ]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      (sq_nonneg _)

#print axioms ordered_minorant
#print axioms square_minorant

end OrderedWindow
