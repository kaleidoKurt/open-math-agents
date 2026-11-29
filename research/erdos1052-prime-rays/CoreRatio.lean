import FixedCoreTriplingRelease
import BinaryQuotientIndex
import GrahamSquarefree

/-! # Restrictions on odd ratios of binary exponents at fixed odd powerful core

Graham's squarefree classification is used in the stronger three-divisibility
corollary. The imported formal proof is credited to @adammcarter. For the
cyclotomic descent at large indices, compare @ubuwaits's earlier theorems
`nonneutral_cubic` and `no_prime_chain_before`. The fixed-core comparison
here starts with two actual unitary perfect numbers and covers all indices.
https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/OddExponent.lean#L730-L748
https://github.com/lefttosolve2/open-math-agents/blob/36df9241280cbc55c0ca48939d7a0a87ce37780b/proofs/Erdos1052.erdos_1052.R1.H1.lean
-/
namespace CoreRatio
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

private theorem two_positive {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n.factorization 2 := by
  by_contra! no
  have z : n.factorization 2=0 := by omega
  rcases small_two_exponent hn (by omega) with rfl|rfl|rfl
  all_goals revert z;decide +kernel

private theorem squarefree_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (core : CorePair.core n=1) :
    Squarefree (n/2^padicValNat 2 n) := by
  obtain ⟨_,_,S,_,pr,_,eq,_⟩ := decompose hn
  change n=2^n.factorization 2*CorePair.core n*(∏p∈S,p) at eq
  rw [core,Nat.mul_one,Nat.factorization_def n Nat.prime_two] at eq
  have quotient : n/2^padicValNat 2 n=∏p∈S,p :=
    Nat.div_eq_of_eq_mul_right (by positivity) (by simpa only [Nat.mul_comm] using eq)
  rw [quotient]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (pr p hp).1.squarefree)
  simp only [←Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (pr p hp).1 (pr q hq).1).mpr hpq

/-- All odd ratios divisible by three are classified, including the multiplier. -/
theorem triple_multiple {n m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : CorePair.core n=CorePair.core m)
    (mb : m.factorization 2=3*n.factorization 2*k) (hk : Odd k) :
    n=60 ∧ m=87360 ∧ k=1 := by
  have two := CorePair.odd_triple_multiple hn hm same (two_positive hn) rfl mb hk
  have original : n=60 := by
    rcases small_two_exponent hn (by omega) with rfl|rfl|rfl
    · revert two;decide +kernel
    · rfl
    · revert two;decide +kernel
  have empty : CorePair.core m=1 := same.symm.trans (by rw [original];decide +kernel)
  have six : 6 ≤ m.factorization 2 := by rw [mb,two];have := hk.pos;omega
  have largest : m=87360 := by
    rcases graham_H1 m hm (squarefree_odd hm empty) with rfl|rfl|last
    · exfalso; exact (by decide +kernel : ¬6≤(6:ℕ).factorization 2) six
    · exfalso; exact (by decide +kernel : ¬6≤(60:ℕ).factorization 2) six
    · exact last
  refine ⟨original,largest,?_⟩
  rw [largest,two,show (87360:ℕ).factorization 2=6 by decide +kernel] at mb
  omega

theorem only_pair (n m : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ Erdos1052.IsUnitaryPerfect m ∧
      CorePair.core n=CorePair.core m ∧ ∃ k : ℕ, Odd k ∧ m.factorization 2=3*n.factorization 2*k) ↔
      n=60 ∧ m=87360 := by
  constructor
  · rintro ⟨hn,hm,same,k,hk,eq⟩
    obtain ⟨a,b,_⟩ := triple_multiple hn hm same eq hk
    exact ⟨a,b⟩
  · intro result
    obtain ⟨hn,hm,core,eq⟩ := (CorePair.classification n m).mpr result
    exact ⟨hn,hm,core,1,by decide,by simpa using eq⟩

/-- Remove all factors of 2 and d from the lower binary exponent. -/
theorem index_bound {n m k d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : CorePair.core n=CorePair.core m)
    (ratio : m.factorization 2=n.factorization 2*k) (ok : Odd k)
    (prime : d.Prime) (od : Odd d) (dk : d∣k) :
    ordCompl[d] (ordCompl[2] (n.factorization 2)) ≤ d-2 := by
  let a := n.factorization 2
  have ha : 0<a := two_positive hn
  have k2 : 1<k := prime.one_lt.trans_le (Nat.le_of_dvd ok.pos dk)
  have ab : a<a*k := by simpa using Nat.mul_lt_mul_of_pos_left k2 ha
  have seed : 2^a+1∣2^(a*k)+1 := by
    simpa only [one_pow,←pow_mul] using ok.nat_add_dvd_pow_add_pow ((2:ℕ)^a) 1
  obtain ⟨V,ext⟩ := CorePair.ordinary_extension hn hm same rfl ratio ha ab seed
  exact BinaryQuotientIndex.odd_coprime_part_bound ha ok prime od dk
    (fun p hp div => ext.large p (ext.seed p hp div))

end CoreRatio
#print axioms CoreRatio.only_pair
#print axioms CoreRatio.triple_multiple
#print axioms CoreRatio.index_bound
