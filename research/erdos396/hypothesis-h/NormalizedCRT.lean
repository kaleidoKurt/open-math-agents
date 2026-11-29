import Mathlib

/-! Prescribing the quotient of an integer polynomial by a squarefree modulus,
while excluding an arbitrary coprime collection of auxiliary prime divisors. -/
namespace Erdos396.NormalizedCRT
open Polynomial Finset Filter Topology

theorem eval_modEq (F : ℤ[X]) {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    F.eval a ≡ F.eval b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr ((Int.modEq_iff_dvd.mp h).trans (Polynomial.sub_dvd_eval_sub b a F))

/-- Newton's single step, valid over a composite modulus if the derivative is a unit there. -/
theorem simple_lift (F : ℤ[X]) {a m v : ℤ} (h : m∣v-F.eval a)
    (hunit : IsCoprime (F.derivative.eval a) m) :
    ∃ x : ℤ, x ≡ a [ZMOD m] ∧ F.eval x ≡ v [ZMOD m^2] := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨u,w,hw⟩ := hunit
  obtain ⟨r,hr⟩ := F.binomExpansion a (m*(u*k))
  refine ⟨a+m*(u*k),Int.modEq_iff_dvd.mpr ⟨-(u*k),by ring⟩,Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨w*k-r*(u*k)^2,?_⟩
  rw [hr]
  linear_combination hk - m*k*hw

private theorem nat_representative (x : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ a : ℕ, (a:ℤ) ≡ x [ZMOD (m:ℤ)] := by
  refine ⟨(x%(m:ℤ)).toNat,?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))]
  exact Int.emod_emod _ _

/-- One residue modulo M² realizes the prescribed target at every prime square
over M. No splitting field or distribution of rational primes is used. -/
theorem normalized_class (F : ℤ[X]) {M : ℕ} (hsq : Squarefree M)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) : ∃ r : ℕ, F.eval (r:ℤ) ≡ (M:ℤ)*u [ZMOD (M:ℤ)^2] := by
  classical
  have localRoot (p : ℕ) (hp : p∈M.primeFactors) : ∃ a : ℕ,
      F.eval (a:ℤ) ≡ (M:ℤ)*u [ZMOD ((p^2:ℕ):ℤ)] := by
    obtain ⟨s,hfs,hdf⟩ := hroot p hp
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hcast : (p:ℤ)∣(M:ℤ) := by exact_mod_cast hd
    have hunit : IsCoprime (F.derivative.eval s) (p:ℤ) := by
      apply IsCoprime.symm
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using hprime.coprime_iff_not_dvd.mpr (by simpa [Int.natCast_dvd] using hdf)
    obtain ⟨x,_,hx⟩ := simple_lift F (dvd_sub (dvd_mul_of_dvd_left hcast u) hfs) hunit
    obtain ⟨a,ha⟩ := nat_representative x (p^2) (pow_pos hprime.pos _)
    exact ⟨a,(eval_modEq F ha).trans (by exact_mod_cast hx)⟩
  choose a ha using localRoot
  let residue (p : ℕ) := if hp : p∈M.primeFactors then a p hp else 0
  have hpair {p q : ℕ} (hp : p∈M.primeFactors) (hq : q∈M.primeFactors) (hne : p≠q) :
      (p^2).Coprime (q^2) := by
    exact (((Nat.mem_primeFactors.mp hp).1.coprime_iff_not_dvd.mpr
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mp h))).pow_left _).pow_right _
  let crt := Nat.chineseRemainderOfFinset residue (fun p : ℕ => p^2) M.primeFactors
    (fun _ hp => pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero) (fun _ hp _ hq hne => hpair hp hq hne)
  refine ⟨crt.val,Int.modEq_iff_dvd.mpr ?_⟩
  have hs : ∏ p ∈ M.primeFactors, (p:ℤ)^2 = (M:ℤ)^2 := by
    rw [Finset.prod_pow]
    exact congrArg (fun x : ℤ => x^2) (by simpa only [Nat.cast_prod] using congrArg (fun x : ℕ => (x:ℤ)) (Nat.prod_primeFactors_of_squarefree hsq))
  rw [← hs]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    simpa only [Nat.cast_pow] using (hpair hp hq hne).isCoprime
  · intro p hp
    have hr := crt.property p hp
    have hc := (eval_modEq F (Int.natCast_modEq_iff.mpr hr)).trans
      (show F.eval (residue p:ℤ) ≡ (M:ℤ)*u [ZMOD ((p^2:ℕ):ℤ)] by rw [show residue p=a p hp by simp only [residue,dif_pos hp]]; exact ha p hp)
    exact_mod_cast Int.modEq_iff_dvd.mp hc

#print axioms simple_lift
#print axioms normalized_class
end Erdos396.NormalizedCRT
