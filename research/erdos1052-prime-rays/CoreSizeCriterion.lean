import CoreSaturation

/-! Finiteness from control of the prime factors of the binary exponent.
The arithmetic input bounds the odd factors with multiplicity at a fixed core.
-/
namespace CoreSizeCriterion
open CorePair CoreNormalForm

def numbers (c : ℕ) := {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ core n=c}

def exponent_bounds (c : ℕ) := ∃ H P : ℕ, ∀ n∈numbers c,
  (n.factorization 2).factorization 2≤H ∧
  ∀p : ℕ, p.Prime → p≠2 → p∣n.factorization 2 → p≤P

private theorem positive_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0<n.factorization 2 := by
  by_contra! low
  have z : n.factorization 2=0 := by omega
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl
  all_goals revert z;decide +kernel

private theorem exponent_le (n : ℕ) : n.factorization 2≤n := by
  rw [Nat.factorization_def n Nat.prime_two]
  exact Nat.padicValNat_le_self n

private theorem bounded_factors {b P : ℕ} (hb : 0<b)
    (h : ∀p∈b.primeFactorsList,p≤P) : b≤P^b.primeFactorsList.length := by
  have by_list (l : List ℕ) (hh : ∀p∈l,p≤P) : l.prod≤P^l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.prod_cons,List.length_cons,pow_succ']
      exact Nat.mul_le_mul (hh p (by simp)) (ih (fun q hq=>hh q (by simp [hq])))
  simpa only [Nat.prod_primeFactorsList hb.ne'] using by_list b.primeFactorsList h

theorem fixed_iff (c M : ℕ)
    (count : ∀n∈numbers c,(ordCompl[2] (n.factorization 2)).primeFactorsList.length≤M) :
    (numbers c).Finite ↔ exponent_bounds c := by
  constructor
  · intro finite
    obtain ⟨B,bound⟩ := finite.bddAbove
    refine ⟨B,B,?_⟩
    intro n hn
    have small := (exponent_le n).trans (bound hn)
    refine ⟨(exponent_le _).trans small,fun p _ _ dv=>(Nat.le_of_dvd (positive_exponent hn.1) dv).trans small⟩
  rintro ⟨H,P,h⟩
  let A := 2^H*(P+1)^M
  apply ((Set.finite_Iic A).image (candidate c)).subset
  intro n hn
  let a := n.factorization 2
  let b := ordCompl[2] a
  have ap : 0<a := positive_exponent hn.1
  have bp : 0<b := Nat.ordCompl_pos 2 ap.ne'
  have hs := h n hn
  have no := Nat.not_dvd_ordCompl Nat.prime_two ap.ne'
  have lim : b≤(P+1)^b.primeFactorsList.length := by
    apply bounded_factors bp
    intro p hp
    have df := Nat.dvd_of_mem_primeFactorsList hp
    have ne : p≠2 := by rintro rfl;exact no df
    exact (hs.2 p (Nat.prime_of_mem_primeFactorsList hp) ne (df.trans (Nat.ordCompl_dvd a 2))).trans (by omega)
  have bb := lim.trans (Nat.pow_le_pow_right (by omega : 0<P+1) (count n hn))
  have aa : a≤A := by
    calc
      a = 2^(a.factorization 2)*b := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
      _ ≤ A := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hs.1) bb
  refine ⟨a,aa,?_⟩
  have eq := (balance hn.1 (a:=a) rfl ap).1
  rw [hn.2] at eq
  exact eq.symm

theorem root_iff (M : ℕ→ℕ)
    (count : ∀c,∀n∈numbers c,(ordCompl[2] (n.factorization 2)).primeFactorsList.length≤M c) :
    (type_of% @_root_.Erdos1052.erdos_1052) ↔
    (∃B : ℕ,∀n,Erdos1052.IsUnitaryPerfect n → core n≤B) ∧ (∀c,exponent_bounds c) := by
  constructor
  · intro finite
    have ci := finite.image core
    obtain ⟨B,hb⟩ := ci.bddAbove
    refine ⟨⟨B,fun n hn=>hb ⟨n,hn,rfl⟩⟩,fun c=>(fixed_iff c (M c) (count c)).1 ?_⟩
    exact finite.subset (fun _ h=>h.1)
  rintro ⟨⟨B,bd⟩,bounds⟩
  have finite (c : ℕ) := (fixed_iff c (M c) (count c)).2 (bounds c)
  apply ((Set.finite_Iic B).biUnion (fun c _=>finite c)).subset
  intro n hn
  exact Set.mem_iUnion.mpr ⟨core n,Set.mem_iUnion.mpr ⟨bd n hn,hn,rfl⟩⟩

end CoreSizeCriterion
#print axioms CoreSizeCriterion.fixed_iff
#print axioms CoreSizeCriterion.root_iff
