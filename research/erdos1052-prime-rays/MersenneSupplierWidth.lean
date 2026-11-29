import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! # One binary-seed prime can supply every terminal in a prescribed finite set

For the product D of the chosen Mersenne primes above 3, the Chinese remainder
theorem gives a reduced residue class equal to 13 modulo 24 and −1 modulo D.
Michael Stoll's Mathlib proof of Dirichlet's theorem
(`Nat.infinite_setOfPred_prime_and_modEq`) supplies infinitely many primes in
this class. Each is 5 modulo 8, so the supplement to quadratic reciprocity
and Euler's criterion give the stated binary-seed divisibility. -/
namespace MersenneSupplierWidth

theorem infinitely_many (S : Finset ℕ)
    (terminals : ∀ p ∈ S, p.Prime ∧ 3<p ∧ ∃ t : ℕ, p+1=2^t) :
    {q : ℕ | q.Prime ∧ q ≡ 13 [MOD 24] ∧ (∀ p ∈ S, p ∣ q+1) ∧
      q ∣ 2^((q-1)/2)+1}.Infinite := by
  let D := ∏p∈S,p
  have dpos : 0<D := Finset.prod_pos fun p hp => (terminals p hp).1.pos
  have cop : D.Coprime 24 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨prime,large,_⟩ := terminals p hp
    have c2 : p.Coprime 2 := prime.coprime_iff_not_dvd.mpr fun h =>
      (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h)
    have c3 : p.Coprime 3 := prime.coprime_iff_not_dvd.mpr fun h =>
      (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) h)
    exact (c2.pow_right 3).mul_right c3
  obtain ⟨r,r24,rD⟩ := Nat.chineseRemainder cop.symm 13 (D-1)
  have cop24 : r.Coprime 24 := r24.gcd_eq.trans (by decide : Nat.gcd 13 24 = 1)
  have pred : (D-1).Coprime D := by
    change Nat.gcd (D-1) D=1
    conv_lhs => rhs; rw [←Nat.sub_add_cancel dpos]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).gcd_eq_one
  have copD : r.Coprime D := rD.gcd_eq.trans pred.gcd_eq_one
  apply (Nat.infinite_setOfPred_prime_and_modEq (by positivity : 24*D≠0)
    (cop24.mul_right copD)).mono
  intro q hq
  obtain ⟨prime,progression⟩ := hq
  have mod24 := (progression.of_dvd (dvd_mul_right 24 D)).trans r24
  have modD := (progression.of_dvd (dvd_mul_left D 24)).trans rD
  have roots : D∣q+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have step := modD.add_right 1
    rw [Nat.sub_add_cancel dpos] at step
    exact step.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D))
  refine ⟨prime,mod24,fun p hp => (Finset.dvd_prod_of_mem id hp).trans roots,?_⟩
  let : Fact q.Prime := ⟨prime⟩
  have h24 : q%24=13 := mod24
  have h8 : q%8=5 := by omega
  have nz : (2:ZMod q)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have nonSquare : ¬IsSquare (2:ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : q≠2)]
    omega
  have minus := (ZMod.pow_div_two_eq_neg_one_or_one q nz).resolve_left
    (fun h => nonSquare ((ZMod.euler_criterion q nz).mpr h))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [show (q-1)/2=q/2 by omega,minus,neg_add_cancel]

#print axioms infinitely_many
end MersenneSupplierWidth
