import Certificate
import Originals

/-! # Actual prime factors of the normalized polynomial family -/
namespace Erdos396.BalancedRows
open Finset Polynomial Filter
open scoped Topology

/-- A precise family supplied by the existing unconditional arithmetic certificate. -/
structure Family (L d : ℕ) where
  E : ℤ[X]
  fs : Finset ℤ[X]
  K : ℕ
  T : ℕ
  positiveDegree : 0 < E.natDegree
  positiveK : 0 < K
  bun : ∀ f ∈ fs, BunyakovskyCondition f
  admissible : SchinzelCondition fs
  data : ∀ t ≥ T, let n := (E.eval (t:ℤ)).natAbs
                  let U := fs.image (fun f => (f.eval (t:ℤ)).natAbs)
                  L ≤ n ∧ d ∣ n+1 ∧ n.descFactorial L ∣ K * U.prod id ∧
                  (∀ p ∈ K.primeFactors, L < p → K.factorization p ≤ n.centralBinom.factorization p) ∧
                  ∀ u ∈ U, K < u ∧ u^2 ≤ 2*(n%u^2)

private theorem primeProduct {P : Finset ℕ} (h : ∀ p ∈ P, p.Prime) (q : ℕ) :
    (P.prod id).factorization q = if q ∈ P then 1 else 0 := by
  rw [Nat.factorization_prod_apply (g := id) (fun p hp => (h p hp).ne_zero)]
  calc
    ∑ u ∈ P, u.factorization q = ∑ u ∈ P, (if u = q then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(h u hu).factorization]
      by_cases he : u=q <;> simp [he]
    _ = _ := by simp

/-- The product may contain any number of actual primes per row. Distinctness
across rows makes one carry per prime sufficient. -/
theorem marked_endpoint {L n K : ℕ} {U : Finset ℕ} (hn : L≤n) (hK : 0<K)
    (cover : n.descFactorial L ∣ K*U.prod id)
    (fixed : ∀ p ∈ K.primeFactors, L<p → K.factorization p ≤ n.centralBinom.factorization p)
    (parts : ℕ → Finset ℕ) (disj : Set.PairwiseDisjoint (↑U) parts)
    (fact : ∀ u ∈ U, u=(parts u).prod id)
    (marks : ∀ u ∈ U, ∀ p ∈ parts u, p.Prime ∧ K<p ∧ ∃ j>0, p^j≤2*(n%p^j)) :
    ∀ p : ℕ, p.Prime → L<p → (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  classical
  let P := U.biUnion parts
  have hpP (p : ℕ) (hp : p∈P) : p.Prime ∧ K<p ∧ ∃ j>0, p^j ≤ 2*(n%p^j) := by
    obtain ⟨u,hu,hp⟩ := Finset.mem_biUnion.mp hp
    exact marks u hu p hp
  have he : U.prod id = P.prod id := by
    rw [Finset.prod_biUnion disj]
    exact Finset.prod_congr rfl (fun u h => fact u h)
  rw [he] at cover
  have hpos : P.prod id ≠ 0 := (Finset.prod_pos (fun p h => (hpP p h).1.pos)).ne'
  intro p hp hL
  have hv := (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr hn).ne'
    (Nat.mul_ne_zero hK.ne' hpos)).mpr cover p
  rw [Nat.factorization_mul hK.ne' hpos, Finsupp.add_apply, primeProduct (fun q h => (hpP q h).1)] at hv
  by_cases hk : p∣K
  · have hnot : p∉P := fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd hK hk)) (hpP p h).2.1
    rw [if_neg hnot, add_zero] at hv
    exact hv.trans (fixed p (Nat.mem_primeFactors.mpr ⟨hp,hk,hK.ne'⟩) hL)
  · rw [Nat.factorization_eq_zero_of_not_dvd hk, zero_add] at hv
    by_cases hm : p∈P
    · rw [if_pos hm] at hv
      obtain ⟨j,hj,hc⟩ := (hpP p hm).2.2
      exact hv.trans (Erdos396.Hypothesis.supplies_one hp hj hc)
    · rw [if_neg hm] at hv
      exact hv.trans (Nat.zero_le _)

#print axioms marked_endpoint
end Erdos396.BalancedRows
