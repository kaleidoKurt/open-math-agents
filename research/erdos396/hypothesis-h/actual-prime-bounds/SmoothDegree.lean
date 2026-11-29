import Mathlib

/-! A degree bound forced by a prime-power bound holding on every positive
parameter of an aligned monomial progression. -/

namespace AnnularDensity

/-- A power bound valid at every positive parameter cannot have exponent greater
than the degree. Only the first shifted site is required. -/
theorem uniform_primary_degree {w u A R : ℕ} (hw : 2 ≤ w) (hR : 0 < R)
    (big : ∀ t : ℕ, 0 < t → w < A*t^R)
    (paid : ∀ t : ℕ, 0 < t → ∀ p : ℕ, p.Prime → w < p → p ∣ A*t^R-1 →
       u*(A*t^R-1).factorization p ≤ Nat.log p (A*t^R-1)) : u ≤ R := by
  let t := (max A w).factorial
  have ht : 0 < t := Nat.factorial_pos _
  have hb := big t ht
  obtain ⟨p, hp, hh⟩ := Nat.exists_prime_and_dvd (by omega : A*t^R-1 ≠ 1)
  have hnt : ¬p ∣ t := by
    intro dv
    have hy : p ∣ A*t^R := dv.trans ((dvd_pow_self _ hR.ne').trans (dvd_mul_left _ _))
    have one := Nat.dvd_sub hy hh
    rw [show A*t^R-(A*t^R-1)=1 by omega] at one
    exact hp.not_dvd_one one
  have hlarge : max A w < p := by
    by_contra! h
    exact hnt (Nat.dvd_factorial hp.pos h)
  let s := t % p
  have hs : 0 < s := by
    by_contra! h
    exact hnt (Nat.dvd_of_mod_eq_zero (by change s=0; omega))
  have hbs := big s hs
  have hmod : A*s^R ≡ A*t^R [MOD p] :=
    (Nat.ModEq.refl A).mul ((Nat.mod_modEq t p).pow R)
  have hsdiv : p ∣ A*s^R-1 := (Nat.modEq_iff_dvd' (by omega)).mp
    (((Nat.modEq_iff_dvd' (by omega)).mpr hh).trans hmod.symm)
  have pos := hp.factorization_pos_of_dvd (by omega : A*s^R-1 ≠ 0) hsdiv
  have hv := paid s hs p hp (lt_of_le_of_lt (le_max_right _ _) hlarge) hsdiv
  have hcap : A*s^R-1 < p^(R+1) := by
    have hslt : s < p := Nat.mod_lt _ hp.pos
    have qa : A < p := lt_of_le_of_lt (le_max_left _ _) hlarge
    calc A*s^R-1 ≤ A*s^R := Nat.sub_le _ _
      _ ≤ A*p^R := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hslt.le _)
      _ < p*p^R := Nat.mul_lt_mul_of_pos_right qa (pow_pos hp.pos _)
      _ = p^(R+1) := (pow_succ' _ _).symm
  have hl := Nat.log_lt_of_lt_pow (by omega : A*s^R-1 ≠ 0) hcap
  have low : u ≤ u*(A*s^R-1).factorization p := by
    simpa using Nat.mul_le_mul_left u (show 1 ≤ (A*s^R-1).factorization p by omega)
  omega

#print axioms uniform_primary_degree
end AnnularDensity
