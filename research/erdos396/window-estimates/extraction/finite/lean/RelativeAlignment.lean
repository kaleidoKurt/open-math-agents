import RelativeBounds

namespace Erdos396.Relative
open Finset

/-- Any prescribed index modulus H can force all its prime blocks at the
first nonconstant digits simultaneously along the original AP. -/
theorem force_given_period (H a d : ℕ) (hH : 0 < H) (hd : 0 < d) :
    ∃ u < H, ∀ s p : ℕ, p.Prime →
      p^(H.factorization p) ∣ (a+d*(u+H*s))/p^(d.factorization p)+1 := by
  obtain ⟨u,hu,h⟩ := force_quotients H.primeFactors d.factorization H.factorization
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) a d hd (by simp)
  rw [← Nat.prod_primeFactors_pow_factorization hH.ne'] at hu h
  refine ⟨u,hu,?_⟩
  intro s p hp
  by_cases hmem : p ∈ H.primeFactors
  · exact h s p hmem
  · have hnd : ¬p ∣ H := fun hdiv => hmem (Nat.mem_primeFactors.mpr ⟨hp,hdiv,hH.ne'⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]

private theorem succ_eq_mul_quotient {x q : ℕ} (hq : 0 < q) (h : q ∣ x+1) :
    x+1=q*(x/q+1) := by
  have hh : x+1 ≡ (q-1)+1 [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have hr₀ : x%q=(q-1)%q := Nat.ModEq.add_right_cancel' 1 hh
  have hr := hr₀.trans (Nat.mod_eq_of_lt (by omega : q-1<q))
  have he := Nat.mod_add_div x q
  rw [hr] at he
  rw [Nat.mul_succ]
  omega

private theorem aligned_of_blocks {D d H n : ℕ} (hD : 0 < D) (hd : 0 < d) (hH : 0 < H)
    (hcompat : d.gcd D ∣ n+1) (hdiv : D ∣ d*H)
    (hb : ∀ p : ℕ, p.Prime → p^(H.factorization p) ∣ n/p^(d.factorization p)+1) :
    D ∣ n+1 := by
  apply (Nat.factorization_prime_le_iff_dvd hD.ne' (Nat.succ_ne_zero n)).mp
  intro p hp
  let e := d.factorization p
  let f := D.factorization p
  let h := H.factorization p
  have he : p^e ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl
  have hf : p^f ∣ D := (hp.pow_dvd_iff_le_factorization hD.ne').mpr le_rfl
  have hmin : p^(min e f) ∣ n+1 := (Nat.dvd_gcd
    ((Nat.pow_dvd_pow p (min_le_left e f)).trans he)
    ((Nat.pow_dvd_pow p (min_le_right e f)).trans hf)).trans hcompat
  apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp
  by_cases hfe : f ≤ e
  · simpa only [min_eq_right hfe] using hmin
  · rw [min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hfe))] at hmin
    have hsum := (Nat.factorization_le_iff_dvd hD.ne' (Nat.mul_pos hd hH).ne').mpr hdiv p
    rw [Nat.factorization_mul hd.ne' hH.ne',Finsupp.add_apply] at hsum
    have hpow : p^f ∣ p^(e+h) := Nat.pow_dvd_pow p hsum
    rw [pow_add] at hpow
    have heq := succ_eq_mul_quotient (pow_pos hp.pos e) hmin
    apply hpow.trans
    change p^e * p^h ∣ n+1
    rw [heq]
    exact Nat.mul_dvd_mul_left (p^e) (hb p hp)

/-- The exact compatibility condition allows extraction and alignment on one
index class modulo lcm(Q, D/gcd(d,D)). -/
theorem exact_width_aligned_class (M a d D : ℕ) (hd : 0 < d) (hD : 0 < D)
    (hcompat : d.gcd D ∣ a+1) :
    let H := (period M d).lcm (D/(d.gcd D))
    ∃ u < H, ∀ s : ℕ, let n := a+d*(u+H*s)
      D ∣ n+1 ∧ (M ≤ n → n.descFactorial M ∣ n.centralBinom → ∀ j < M, n-j ∣ (n-j).centralBinom) := by
  intro H
  have hg : 0 < d.gcd D := Nat.gcd_pos_of_pos_left D hd
  have hre : 0 < D/(d.gcd D) := Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_right d D)) hg
  have hH : 0 < H := Nat.lcm_pos (period_pos M d) hre
  have hRH : D/(d.gcd D) ∣ H := Nat.dvd_lcm_right ..
  have hQH : period M d ∣ H := Nat.dvd_lcm_left ..
  have hDH : D ∣ d*H := by
    have hmult := Nat.mul_dvd_mul (Nat.gcd_dvd_left d D) hRH
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right d D)] at hmult
  obtain ⟨u,hu,hb⟩ := force_given_period H a d hH hd
  refine ⟨u,hu,?_⟩
  intro s n
  have hbase : d.gcd D ∣ n+1 := by
    change d.gcd D ∣ a+d*(u+H*s)+1
    rw [show a+d*(u+H*s)+1=(a+1)+d*(u+H*s) by ring]
    exact dvd_add hcompat (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d D) _)
  refine ⟨aligned_of_blocks hD hd hH hbase hDH (hb s),?_⟩
  apply full_run_of_blocks (d:=d)
  intro p hmem
  have hp := Nat.prime_of_mem_primesLE hmem
  have hpow : p^(bandExponent M d p) ∣ period M d := dvd_prod_of_mem _ hmem
  have hle := (hp.pow_dvd_iff_le_factorization hH.ne').mp (hpow.trans hQH)
  exact (Nat.pow_dvd_pow p hle).trans (hb s p hp)

/-- The gcd obstruction is necessary even for obtaining a single aligned endpoint. -/
theorem compatible_of_hit {a d D t : ℕ} (h : D ∣ a+d*t+1) : d.gcd D ∣ a+1 := by
  have hh := (Nat.gcd_dvd_right d D).trans h
  have hd : d.gcd D ∣ d*t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left d D) _
  have hs := Nat.dvd_sub hh hd
  rwa [show a+d*t+1-d*t=a+1 by omega] at hs

end Erdos396.Relative
#print axioms Erdos396.Relative.exact_width_aligned_class
#print axioms Erdos396.Relative.compatible_of_hit
