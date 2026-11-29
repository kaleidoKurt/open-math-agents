import Mathlib

/-! A short negative residue in a composite polynomial row pays distinct Kummer levels at its actual prime factors. -/

open Finset Polynomial
namespace Erdos396.PrimeRemainder

/-- Exactly the upper-half residue at one scale, including the midpoint. -/
theorem short_negative {s : ℕ} {P r : ℤ} (hP : 0 < P)
    (hcong : P ∣ (s : ℤ) - r) (hr : r < 0) (hs : 2 * |r| ≤ P) :
    (s : ℤ) % P = P + r ∧ P ≤ 2 * ((s : ℤ) % P) := by
  rw [abs_of_neg hr] at hs
  have h : r ≡ (s:ℤ) [ZMOD P] := Int.modEq_iff_dvd.mpr hcong
  have hres : r%P = (P+r)%P := by simp
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ P+r) (by omega : P+r<P)] at hres
  change r%P = (s:ℤ)%P at h
  omega

/-- Any finite set of eligible scales supplies its cardinality in the prime valuation. -/
theorem levels_supply {s p : ℕ} (hp : p.Prime) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 0 < j ∧ p^j ≤ 2*(s%p^j)) :
    J.card ≤ s.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply card_le_card
  intro j hj
  obtain ⟨hj',hc⟩ := hJ j hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj',Nat.lt_succ_of_le ?_⟩, by omega⟩
  apply Nat.le_log_of_pow_le hp.one_lt
  have := Nat.mod_le s (p^j)
  omega

/-- If p^e divides the *value of the composite row*, every scale j≤ke at
    which the signed error has size at most half a period is a carry. -/
theorem prime_level {p e k j s : ℕ} {H Q r : ℤ} (hp : p.Prime)
    (hd : (p:ℤ)^e ∣ H) (hf : (s:ℤ) = Q*H^k+r)
    (hj : j ≤ e*k) (hr : r<0) (hsize : 2*|r| ≤ (p:ℤ)^j) :
    p^j ≤ 2*(s%p^j) := by
  have hpow : (p:ℤ)^j ∣ H^k := by
    apply dvd_trans (pow_dvd_pow (p:ℤ) hj)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hd k
  have hsr : (p:ℤ)^j ∣ (s:ℤ)-r := by
    rw [hf,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right hpow _
  have h := (short_negative (s:=s) (pow_pos (by exact_mod_cast hp.pos) j) hsr hr hsize).2
  exact_mod_cast h

/-- A whole consecutive block of w carries, useful for repeated prime factors.
    The signed shift is absorbed in r and may vary with the parameter. -/
theorem carry_block {p e k lo w s : ℕ} {H Q r : ℤ} (hp : p.Prime)
    (hd : (p:ℤ)^e ∣ H) (hf : (s:ℤ) = Q*H^k+r) (hlo : 0<lo)
    (hhi : lo+w ≤ e*k+1) (hr : r<0) (hs : 2*|r|≤(p:ℤ)^lo) :
    w ≤ s.centralBinom.factorization p := by
  have c := levels_supply (s:=s) hp (Ico lo (lo+w)) (by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    exact ⟨by omega, prime_level hp hd hf (by omega) hr
      (hs.trans (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) h1))⟩)
  simpa using c

/-- Evaluated division by a power of a monic polynomial, allowing fixed scalar
    and signed shift.  The prime is an arbitrary divisor of the row. -/
theorem polynomial_carry_block {p e k lo w s : ℕ} (f H : ℤ[X]) (hH : H.Monic)
    (z A shift : ℤ) (hp : p.Prime) (hd : (p:ℤ)^e ∣ H.eval z)
    (hf : (s:ℤ) = A*f.eval z + shift) (hlo : 0 < lo) (hhi : lo+w ≤ e*k+1)
    (hneg : A * (f %ₘ H^k).eval z + shift < 0)
    (hs : 2 * |A * (f %ₘ H^k).eval z + shift| ≤ (p:ℤ)^lo) :
    w ≤ s.centralBinom.factorization p := by
  apply carry_block hp hd (Q:=A*(f /ₘ H^k).eval z) (r:=A*(f %ₘ H^k).eval z+shift) ?_ hlo hhi hneg hs
  have h := congrArg (Polynomial.eval z) (modByMonic_add_div f (H^k))
  simp only [eval_add, eval_mul, eval_pow] at h
  rw [hf, ← h]
  ring

end Erdos396.PrimeRemainder

#print axioms Erdos396.PrimeRemainder.polynomial_carry_block
