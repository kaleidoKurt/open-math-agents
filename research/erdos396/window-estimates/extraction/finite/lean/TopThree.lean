import ReflectedSelf

/-! The exact ternary obstruction to recovering the three sites at the top. -/

namespace Erdos396.ReflectedSelf
open Finset Erdos396.AnchorCrossing Erdos396.TopWindow

private theorem pass_zero (n : ℕ) (E : ℕ → ℕ) : LocalPass n 0 E := by simp [LocalPass]
private theorem pass_one (n : ℕ) (E : ℕ → ℕ) : LocalPass n 1 E := by
  intro b hb p hp
  have h := mem_range.mp hb
  have h0 : b=0 := by omega
  simp [h0] at hp

private theorem pass_two (n e : ℕ) (hn : 2 ≤ n) : LocalPass n 2 (fun _ => e) ↔
    ¬3^e ∣ 2*n-1 ∨ 3 ∣ (n-1).centralBinom := by
  have heq : n-2+1=n-1 := by omega
  have hodd : 2*(n-2+1)+1=2*n-1 := by omega
  have hc : carries 3 1=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hord : (2*1+1 : ℕ).factorization 3 = 1 := Nat.prime_three.factorization_self
  constructor
  · intro h
    by_cases hd : 3^e ∣ 2*n-1
    · right
      have hpass := h 1 (by decide) 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dvd_refl 3,by decide⟩) (hodd ▸ hd)
      rw [hord,heq,hc,add_zero] at hpass
      have hpow := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr hpass
      simpa only [pow_one] using hpow
    · exact Or.inl hd
  · intro h b hb p hp hd
    have hb' := mem_range.mp hb
    interval_cases b
    · simp at hp
    · have h3 : p=3 := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
        Nat.prime_three).mp (Nat.dvd_of_mem_primeFactors hp)
      subst p
      rw [hodd] at hd
      rw [hord,heq,hc,add_zero]
      exact Nat.prime_three.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) (h.resolve_left (by simpa using hd))

/-- Exact criterion at the top of a genuine descending window. Any e between
2 and 1+v₃((M−3)!) can be used, so the obstruction forces a progressively
stronger congruence as M increases. -/
theorem top_three_iff_at_exponent {M n e : ℕ} (hM : 6 ≤ M) (hn : M ≤ n)
    (hw : n.descFactorial M ∣ n.centralBinom) (he : 2 ≤ e)
    (hmax : e ≤ 1+(M-3).factorial.factorization 3) :
    (∀ j < 3, n-j ∣ (n-j).centralBinom) ↔ ¬3^e ∣ 2*n-1 ∨ 3 ∣ (n-1).centralBinom := by
  have hwidth : Width 3 M := ⟨by omega,Or.inr (by omega),fun _ _ _ hp => by omega⟩
  have h2 := site_iff_local hwidth hn (by decide : 2<3) hw (fun _ => e) (by
    intro p hp ho hpmax
    have h3 : p=3 := by have := hp.two_le; omega
    subst p
    have hl : Nat.log 3 (2*2-1)=1 := by decide
    have ha : M-1-2=M-3 := by omega
    rw [hl,ha]
    omega)
  constructor
  · intro h
    exact (pass_two n e (by omega)).mp (h2.mp (h 2 (by decide)))
  · intro h j hj
    interval_cases j
    · exact (site_iff_fixed_test hwidth hn (by decide : 0<3) hw).mpr (pass_zero n _)
    · exact (site_iff_fixed_test hwidth hn (by decide : 1<3) hw).mpr (pass_one n _)
    · exact h2.mpr ((pass_two n e (by omega)).mpr h)

/-- At width at least six, the sole obstacle to the top three self-dividing
indices is the joint test 9∣2n−1 and a carry-free n−1 in base three. -/
theorem top_three_iff {M n : ℕ} (hM : 6 ≤ M) (hn : M ≤ n)
    (hw : n.descFactorial M ∣ n.centralBinom) :
    (∀ j < 3, n-j ∣ (n-j).centralBinom) ↔ ¬9 ∣ 2*n-1 ∨ 3 ∣ (n-1).centralBinom := by
  have ha := Nat.prime_three.factorization_pos_of_dvd (Nat.factorial_ne_zero (M-3))
    (Nat.dvd_factorial (by decide : 0<3) (by omega : 3≤M-3))
  exact top_three_iff_at_exponent hM hn hw (le_rfl (a:=2)) (by omega)

/-- An actual obstruction supplies the full factorial-order anchor at the
specific location y=n, with no freedom to move it within the window. -/
theorem failed_top_three_anchor {M n : ℕ} (hM : 6 ≤ M) (hn : M ≤ n)
    (hw : n.descFactorial M ∣ n.centralBinom)
    (hbad : ¬ ∀ j < 3, n-j ∣ (n-j).centralBinom) :
    3^(1+(M-3).factorial.factorization 3) ∣ 2*n-1 ∧ ¬3 ∣ (n-1).centralBinom := by
  have hpos := Nat.prime_three.factorization_pos_of_dvd (Nat.factorial_ne_zero (M-3))
    (Nat.dvd_factorial (by decide : 0<3) (by omega : 3≤M-3))
  have h := (top_three_iff_at_exponent hM hn hw (by omega : 2≤1+(M-3).factorial.factorization 3) le_rfl).not.mp hbad
  push Not at h
  exact h

end Erdos396.ReflectedSelf
#print axioms Erdos396.ReflectedSelf.top_three_iff
#print axioms Erdos396.ReflectedSelf.failed_top_three_anchor
