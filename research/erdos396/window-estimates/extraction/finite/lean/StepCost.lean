import RelativeAlignment

/-! A limitation for forcing small-prime success along arbitrary progressions. -/
namespace Erdos396.Relative
abbrev carries (p n : ℕ) := n.centralBinom.factorization p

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

/-- Every positive multiple d*u with 2u<d, d=p^e, fails its own p test.
This lower bound concerns digit forcing on an unrestricted AP. -/
theorem initial_multiples_fail {p e u : ℕ} (hp : p.Prime) (hu : 0 < u) (h : 2*u < p^e) :
    (p^e*u).centralBinom.factorization p < (p^e*u).factorization p := by
  change carries p (p^e*u) < _
  rw [carries_scale hp,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu.ne',
    Finsupp.add_apply,Nat.factorization_pow_self hp]
  have hb : carries p u ≤ Nat.log p (2*u) := by
    rw [carries,Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose_le_log
  have hl := Nat.log_lt_of_lt_pow (by positivity : 2*u ≠ 0) h
  omega

/-- Explicit constant in the uniform width-19 bound. -/
theorem width_nineteen_constant :
    Nat.lcmUpto 19^2 * primorial 38 = 402147431134999538351178816000 := by decide

end Erdos396.Relative
#print axioms Erdos396.Relative.initial_multiples_fail
#print axioms Erdos396.Relative.width_nineteen_constant
