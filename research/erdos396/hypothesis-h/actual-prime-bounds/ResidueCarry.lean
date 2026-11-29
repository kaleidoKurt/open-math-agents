import Mathlib

namespace Erdos396.Hypothesis

/-- The integer residual coordinate of the candidate quotient determines exactly
when this quotient occurs with a carry. Both errors and quotients can be signed. -/
theorem exact_margin {M P s c q : ℤ} (hM : 0 < M) (hP : 0 < P) :
    (s / P = q ∧ P ≤ 2 * (s % P)) ↔
      P*(M-2*(c-M*q)) ≤ 2*(M*s-P*c) ∧ M*s-P*c < P*(M-(c-M*q)) := by
  have hdecomp := Int.emod_add_ediv_mul s P
  constructor
  · rintro ⟨hq,hcarry⟩
    rw [hq] at hdecomp
    have hlow : P ≤ 2*(s-q*P) := by omega
    have hhigh : s-q*P < P := by have := Int.emod_lt_of_pos s hP; omega
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hlow hM.le]
    · nlinarith only [mul_lt_mul_of_pos_left hhigh hM]
  · rintro ⟨hlo,hhi⟩
    have hlow : P ≤ 2*(s-q*P) := by
      apply (mul_le_mul_iff_right₀ hM).mp
      nlinarith only [hlo]
    have hhigh : s-q*P < P := by
      apply (mul_lt_mul_iff_right₀ hM).mp
      nlinarith only [hhi]
    have hrem : s % P = s-q*P := calc
      s % P = ((s-q*P)+q*P) % P := by rw [sub_add_cancel]
      _ = s-q*P := by rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) hhigh]
    rw [hrem] at hdecomp ⊢
    refine ⟨?_,hlow⟩
    apply mul_right_cancel₀ hP.ne'
    linarith only [hdecomp]

theorem strict_upper_half {M P s c : ℤ} (hM : 0 < M) (hP : 0 < P)
    (hres : M < 2*(c%M)) (herr : 2*|M*s-P*c| ≤ P) :
    s/P=c/M ∧ P ≤ 2*(s%P) := by
  apply (exact_margin hM hP).mpr
  have heq : c-M*(c/M)=c%M := by linarith only [Int.emod_add_mul_ediv c M]
  rw [heq]
  have hr := Int.emod_lt_of_pos c hM
  constructor
  · have h := mul_le_mul_of_nonneg_left (show M-2*(c%M) ≤ -1 by omega) hP.le
    nlinarith only [h,herr,neg_abs_le (M*s-P*c)]
  · have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ M-c%M by omega) hP.le
    nlinarith only [h,herr,le_abs_self (M*s-P*c),hP]

theorem midpoint {M P s c : ℤ} (hM : 0 < M) (hP : 0 < P)
    (hres : 2*(c%M)=M) (hlo : 0 ≤ M*s-P*c) (hhi : 2*(M*s-P*c)<M*P) :
    s/P=c/M ∧ P ≤ 2*(s%P) := by
  apply (exact_margin hM hP).mpr
  have heq : c-M*(c/M)=c%M := by linarith only [Int.emod_add_mul_ediv c M]
  rw [heq]
  have h := congrArg (fun z : ℤ => P*z) hres
  constructor <;> nlinarith only [hlo,hhi,h]

theorem zero_from_below {M P s c : ℤ} (hM : 0 < M) (hP : 0 < P)
    (hres : c%M=0) (hlo : -(M*P) ≤ 2*(M*s-P*c)) (hhi : M*s-P*c < 0) :
    s/P=c/M-1 ∧ P ≤ 2*(s%P) := by
  apply (exact_margin hM hP).mpr
  have heq : c-M*(c/M-1)=M := by nlinarith only [Int.emod_add_mul_ediv c M,hres]
  rw [heq]
  constructor <;> nlinarith only [hlo,hhi]

/-- A single Kummer level pays one copy of the prime. -/
theorem supplies_one {s p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hc : p^e ≤ 2*(s%p^e)) : 1 ≤ s.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply Finset.card_pos.mpr
  refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he,?_⟩,?_⟩⟩
  · apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le hp.one_lt
    have := Nat.mod_le s (p^e)
    omega
  · omega

/-- Evaluation of a signed Euclidean quotient and remainder at one parameter.
The same identity applies to any quotient, and to a composite H(z) = b*p. -/
theorem evaluated_quotient {s p e : ℕ} {M A b H Q R f : ℤ}
    (hp : p.Prime) (he : 0<e) (hM : 0<M) (hsite : M*s=A*f)
    (hdiv : f=H^e*Q+R) (hH : H=b*p) (hres : M < 2*((A*b^e*Q)%M))
    (herr : 2*|A*R| ≤ (p:ℤ)^e) :
    p^e ≤ 2*(s%p^e) ∧ 1 ≤ s.centralBinom.factorization p := by
  have hdelta : M*s-(p:ℤ)^e*(A*b^e*Q)=A*R := by
    rw [hsite,hdiv,hH,mul_pow]
    ring
  have h := (strict_upper_half (s := (s:ℤ)) hM (pow_pos (by exact_mod_cast hp.pos) e)
    hres (hdelta ▸ herr)).2
  have hnat : p^e ≤ 2*(s%p^e) := by exact_mod_cast h
  exact ⟨hnat,supplies_one hp he hnat⟩

#print axioms exact_margin
#print axioms strict_upper_half
#print axioms midpoint
#print axioms zero_from_below
#print axioms evaluated_quotient
end Erdos396.Hypothesis
