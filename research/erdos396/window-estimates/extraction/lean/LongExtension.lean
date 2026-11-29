import Extension

/-! Exact extension at any forward shift, with a cutoff for primes from the odd numerator. -/

namespace WindowExtension

/-- The odd factors in the central-binomial recurrence over `h` successive steps. -/
def oddProduct (n h : ℕ) := ∏ i ∈ Finset.range h, (2 * (n + i) + 1)

/-- The product of the `h` new window factors. -/
def newFactors (n h : ℕ) := (n + h).descFactorial h

private theorem newFactors_succ (n h : ℕ) :
    newFactors n (h + 1) = (n+h+1)*newFactors n h := by
  exact Nat.succ_descFactorial_succ (n+h) h

private theorem newFactors_pos (n h : ℕ) : 0 < newFactors n h :=
  Nat.descFactorial_pos.mpr (by omega)

private theorem advance_window (n k h : ℕ) :
    (n+h).descFactorial (k+h) = newFactors n h * n.descFactorial k := by
  induction h with
  | zero => simp [newFactors]
  | succ h ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.succ_descFactorial_succ, ih, newFactors_succ, mul_assoc]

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

/-- Exact test from an arbitrary center, including one whose old window fails. -/
theorem advance_iff_unconditional (n k h : ℕ) :
    (n+h).descFactorial (k+h) ∣ (n+h).centralBinom ↔
    (newFactors n h)^2 * n.descFactorial k ∣ 2^h * oddProduct n h * n.centralBinom := by
  rw [advance_window, ← Nat.mul_dvd_mul_iff_left (newFactors_pos n h), advance_central,
    show newFactors n h * (newFactors n h * n.descFactorial k) =
      (newFactors n h)^2 * n.descFactorial k by ring]

/-- Full right-extension criterion for a previously certified seed of any width. -/
theorem advance_iff (n k h : ℕ) (hs : n.descFactorial k ∣ n.centralBinom) :
    (n+h).descFactorial (k+h) ∣ (n+h).centralBinom ↔
      (newFactors n h)^2 ∣ oddProduct n h * (2^h * (n.centralBinom / n.descFactorial k)) := by
  have hD := Nat.pos_of_dvd_of_pos hs (Nat.centralBinom_pos n)
  have hQ := Nat.div_mul_cancel hs
  rw [advance_window, ← Nat.mul_dvd_mul_iff_left (newFactors_pos n h), advance_central]
  conv_lhs => rhs; rw [← hQ]
  rw [show newFactors n h * (newFactors n h*n.descFactorial k) =
      (newFactors n h)^2*n.descFactorial k by ring,
    show 2^h * oddProduct n h * (n.centralBinom / n.descFactorial k * n.descFactorial k) =
      (oddProduct n h*(2^h*(n.centralBinom / n.descFactorial k)))*n.descFactorial k by ring,
    Nat.mul_dvd_mul_iff_right hD]

private theorem hit_new_factor {p n h : ℕ} (hp : p.Prime) (hd : p ∣ newFactors n h) :
    ∃ j < h, p ∣ n+j+1 := by
  induction h with
  | zero => simp [newFactors, hp.not_dvd_one] at hd
  | succ h ih =>
    rw [newFactors_succ, hp.dvd_mul] at hd
    rcases hd with h0 | h0
    · exact ⟨h, by omega, h0⟩
    · obtain ⟨j,hj,hj'⟩ := ih h0
      exact ⟨j, by omega, hj'⟩

/-- Any prime common to the new window and its odd numerator is at most `2*h-1`. -/
theorem common_prime_small {p n h : ℕ} (hp : p.Prime)
    (hd : p ∣ newFactors n h) (ho : p ∣ oddProduct n h) : p < 2*h := by
  obtain ⟨j,hj,hpj⟩ := hit_new_factor hp hd
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => 2*(n+i)+1)).mp ho
  have hi' : i < h := Finset.mem_range.mp hi
  have hdbl : p ∣ 2*(n+j+1) := dvd_mul_of_dvd_right hpj _
  have he : 2*(n+j+1) ≠ 2*(n+i)+1 := by omega
  rcases lt_or_gt_of_ne he with hl | hl
  · have hz := Nat.le_of_dvd (show 0 < (2*(n+i)+1) - 2*(n+j+1) by omega)
      (Nat.dvd_sub hpi hdbl)
    omega
  · have hz := Nat.le_of_dvd (show 0 < 2*(n+j+1) - (2*(n+i)+1) by omega)
      (Nat.dvd_sub hdbl hpi)
    omega

/-- For large primes in the new factors, the odd numerator cannot supply any exponent. -/
theorem large_prime_required {p n k h e : ℕ} (hp : p.Prime) (hcut : 2*h ≤ p)
    (hnew : p ∣ newFactors n h) (hpow : p^e ∣ (newFactors n h)^2)
    (hseed : n.descFactorial k ∣ n.centralBinom)
    (hnext : (n+h).descFactorial (k+h) ∣ (n+h).centralBinom) :
    p^e ∣ 2^h * (n.centralBinom / n.descFactorial k) := by
  have hnodd : ¬p ∣ oddProduct n h :=
    fun ho => (Nat.not_lt_of_ge hcut) (common_prime_small hp hnew ho)
  exact (hp.coprime_pow_of_not_dvd (m := e) hnodd).symm.dvd_mul_left.mp
    (hpow.trans ((advance_iff n k h hseed).mp hnext))

/-- A prime deficiency in the old window persists at every extension with
`2*(k+h) ≤ p`, even if other primes had already made the starting window invalid. -/
theorem deficiency_persists {p n k h e : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hkn : k ≤ n) (hcut : 2*(k+h) ≤ p) (hnew : p^e ∣ n.descFactorial k)
    (hmiss : ¬p^e ∣ n.centralBinom) :
    ¬(n+h).descFactorial (k+h) ∣ (n+h).centralBinom := by
  intro hnext
  have he : 0 < e := by
    by_contra! z
    simp [show e = 0 by omega] at hmiss
  have hbase : p ∣ n.descFactorial k := (dvd_pow_self _ (by omega : e ≠ 0)).trans hnew
  have hbase' : p ∣ newFactors (n-k) k := by simpa [newFactors, Nat.sub_add_cancel hkn] using hbase
  obtain ⟨i,hi,hpi⟩ := hit_new_factor hp hbase'
  have ho : ¬p ∣ oddProduct n h := by
    intro bad
    obtain ⟨j,hj,hpj⟩ := (hp.prime.dvd_finsetProd_iff (fun j => 2*(n+j)+1)).mp bad
    have hj' : j < h := Finset.mem_range.mp hj
    have hdbl : p ∣ 2*(n-k+i+1) := dvd_mul_of_dvd_right hpi _
    have hsmall := Nat.le_of_dvd (show 0 < (2*(n+j)+1)-2*(n-k+i+1) by omega)
      (Nat.dvd_sub hpj hdbl)
    omega
  have h2 : ¬p ∣ 2^h := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simpa using hp.not_dvd_one
    · intro hpow
      have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
      have := Nat.le_of_dvd (by decide : 0 < 2) hp2
      omega
  have hnum : ¬p ∣ 2^h * oddProduct n h := by simpa only [hp.dvd_mul, not_or] using And.intro h2 ho
  apply hmiss
  apply (hp.coprime_pow_of_not_dvd (m := e) hnum).symm.dvd_mul_left.mp
  exact (hnew.trans (dvd_mul_left _ _)).trans ((advance_iff_unconditional n k h).mp hnext)

/-- A deficient prime power at a single fixed factor rejects the entire width-`w`
interval of endpoints whose windows contain that factor, once `2*w ≤ p`. -/
theorem reject_covering_windows {p u w e : ℕ} (hp : p.Prime) (hu : 0 < u)
    (hc : 2*w ≤ p) (hd : p^e ∣ u) (hm : ¬p^e ∣ u.centralBinom) :
    ∀ i < w, ¬(u+i).descFactorial w ∣ (u+i).centralBinom := by
  intro i hi hfull
  have hshort : (u+i).descFactorial (1+i) ∣ (u+i).descFactorial w :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (by omega))
  exact deficiency_persists (k := 1) hp (by omega) (by omega) (by omega)
    (by simpa using hd) hm (hshort.trans hfull)

end WindowExtension
#print axioms WindowExtension.advance_iff
#print axioms WindowExtension.common_prime_small

#print axioms WindowExtension.large_prime_required

#print axioms WindowExtension.advance_iff_unconditional
#print axioms WindowExtension.deficiency_persists

#print axioms WindowExtension.reject_covering_windows
