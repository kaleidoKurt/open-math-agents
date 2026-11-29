import VariableCoreMarks
import VariableExponentFinite
import IntrinsicPrimeCount

/-! Finitely many unitary perfect numbers with bounded repeated odd
multiplicity and bounded count of selected ordinary primes. The global
argument uses complete odd prime powers as vertices and the constant 1/2
in the product over all vertices. -/
namespace VariableCoreFiniteness
open VariableCoreComponents ArithmeticFunction
open LiftedPrimes (part exponent)
open IntrinsicPrimeCount (selected)

def ordinaryCount (n : ℕ) := ((simple n).filter (selected 32)).card
def cost (n : ℕ) := (CorePair.core n).primeFactorsList.length + ordinaryCount n
def family (H J : ℕ) : Set ℕ := {n | Erdos1052.IsUnitaryPerfect n ∧
    (CorePair.core n).primeFactorsList.length≤H ∧ ordinaryCount n≤J}

private theorem start_dvd {p : ℕ} (gt : 3<p) (u : part p=1) : 8∣1+p := by
  let k := (1+p).factorization 2
  have pow := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  change 2^k*part p=1+p at pow
  rw [u,mul_one] at pow
  have big : 3≤k := by
    by_contra! small
    interval_cases k <;> norm_num at pow <;> omega
  simpa only [pow] using Nat.pow_dvd_pow 2 big

private theorem starts (n : ℕ) : ((simple n).filter (fun q=>part q=1)).card≤ordinaryCount n+1 := by
  have sub : (simple n).filter (fun q=>part q=1)⊆insert 3 ((simple n).filter (selected 32)) := by
    intro p h
    obtain ⟨pm,u⟩ := Finset.mem_filter.mp h
    by_cases eq : p=3
    · simp [eq]
    have data := mem_simple.mp pm
    have gt := data.1.two_le
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨pm,Or.inl ⟨start_dvd (by omega) u,u⟩⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le ..)

private theorem kept (n : ℕ) : ((simple n).filter (fun q=>part q∈simple n ∧ 32∣1+q ∧
    ShiftPotential.same_phase q (part q) ∧ ¬ShiftPotential.lifted (exponent q))).card≤ordinaryCount n := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨pm,rm,rest⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨pm,Or.inr ⟨(mem_simple.mp rm).1,rest⟩⟩

private theorem uniform_marks (H J : ℕ) : ∃K : ℕ,∀n∈family H J,∃E : Finset ℕ,
    E⊆vertices n ∧ E.card≤K ∧
    (∀q∈vertices n\E,part q∈vertices n ∧ FixedCore128.PrimeStep q (part q)) ∧
    Set.InjOn part (↑(vertices n\E) : Set ℕ) := by
  obtain ⟨C,h,hb,rank⟩ := OriginalFiniteness.residue_bound
  let B := (2*H+2*(J+1)+J+2*(H+8193))*(C+4)
  refine ⟨5*H+2*(J+1)+B+14,?_⟩
  intro n hn
  obtain ⟨perf,hc,hj⟩ := hn
  let c := CorePair.core n
  have co : c≠0 := (OMA.R_Erdos1052_erdos_1052_R2.decompose perf).1.pos.ne'
  have hC : cardFactors c≤H := by simpa only [cardFactors_apply] using hc
  have th : c.factorization 3≤H := by
    rw [←Nat.primeFactorsList_count_eq]
    exact (List.count_le_length ..).trans hc
  have sa := (starts n).trans (Nat.add_le_add_right hj 1)
  have sb := (kept n).trans hj
  have large := LiftedPrimes.pointwise_count co (v:=32) (by decide) (fun q hq=>(mem_simple.mp hq).1)
    (simple_avoids_core n) (simple_odd_demand_dvd perf) sa sb h hb rank
  have tail : ((simple n).filter (fun q=>part q∈simple n ∧ 32∣1+q ∧ q+1≠128*part q)).card≤B := by
    have sub : (simple n).filter (fun q=>part q∈simple n ∧ 32∣1+q ∧ q+1≠128*part q)⊆
        (simple n).filter (fun q=>part q∈simple n ∧ 32∣1+q) := by
      intro q m
      obtain ⟨qm,rm,div,_⟩ := Finset.mem_filter.mp m
      exact Finset.mem_filter.mpr ⟨qm,rm,div⟩
    apply ((Finset.card_le_card sub).trans large).trans
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨E,sub,_,cap,edges,inj⟩ := VariableCoreMarks.cover perf hC sa tail
  exact ⟨E,sub,cap,edges,inj⟩

/-- The core can vary across this entire finite family. Neither the prime
bases of its repeated powers nor the sizes of the selected primes are bounded
in the hypotheses. -/
theorem finite_family (H J : ℕ) : (family H J).Finite := by
  classical
  obtain ⟨K,cover⟩ := uniform_marks H J
  let P (a : ℕ) (E : Finset ℕ) : Prop := E.card≤K ∧ ∃n∈family H J,n.factorization 2=a ∧
    E⊆vertices n ∧ (∀q∈vertices n\E,part q∈vertices n ∧ FixedCore128.PrimeStep q (part q)) ∧
    Set.InjOn part (↑(vertices n\E) : Set ℕ)
  have finite := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.finite_of_mark_intervals P (fun a E h=>h.1) (by
    intro M
    obtain ⟨L,A,ml,hit⟩ := FixedCore128.witness_interval PrimeRayCounts.three_jump_wellFounded K M (1/2) (by norm_num)
    refine ⟨L,A,ml,?_⟩
    rintro a E ⟨cap,n,hn,rfl,sub,edges,inj⟩ ha
    exact hit _ _ _ part sub cap edges inj (inverse_balance hn.1) ha)
  apply (finite.biUnion (fun a _=>VariableExponentFinite.fixed a)).subset
  intro n hn
  obtain ⟨E,sub,cap,edges,inj⟩ := cover n hn
  exact Set.mem_iUnion.mpr ⟨n.factorization 2,Set.mem_iUnion.mpr
    ⟨⟨E,cap,n,hn,rfl,sub,edges,inj⟩,hn.1,rfl⟩⟩

/-- The original conjecture is equivalent to one count bound with no
upper bound on the numerical size of any repeated odd prime power. -/
theorem root_iff : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃K : ℕ,∀n,Erdos1052.IsUnitaryPerfect n → cost n≤K := by
  constructor
  · intro finite
    obtain ⟨K,bound⟩ := (finite.image cost).bddAbove
    exact ⟨K,fun n hn=>bound ⟨n,hn,rfl⟩⟩
  · rintro ⟨K,bound⟩
    apply (finite_family K K).subset
    intro n hn
    have h := bound n hn
    unfold cost at h
    exact ⟨hn,by omega,by omega⟩

/-- A simpler sufficient bound uses every simple prime congruent to seven
modulo eight. Every prime in the smaller selected class has this residue. -/
theorem finite_seven (H J : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    (CorePair.core n).primeFactorsList.length≤H ∧ ((simple n).filter (fun p=>p%8=7)).card≤J}.Finite := by
  apply (finite_family H J).subset
  rintro n ⟨hn,core,seven⟩
  refine ⟨hn,core,(Finset.card_le_card ?_).trans seven⟩
  intro p hp
  obtain ⟨pm,hit⟩ := Finset.mem_filter.mp hp
  apply Finset.mem_filter.mpr
  refine ⟨pm,?_⟩
  rcases hit with h|h
  · have := h.1;omega
  · have := h.2.1;omega

/-- A congruence-only formulation of the single count criterion. -/
theorem seven_iff : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃K : ℕ,∀n,Erdos1052.IsUnitaryPerfect n →
      (CorePair.core n).primeFactorsList.length + ((simple n).filter (fun p=>p%8=7)).card≤K := by
  let total (n : ℕ) := (CorePair.core n).primeFactorsList.length + ((simple n).filter (fun p=>p%8=7)).card
  constructor
  · intro finite
    obtain ⟨K,bound⟩ := (finite.image total).bddAbove
    exact ⟨K,fun n hn=>bound ⟨n,hn,rfl⟩⟩
  · rintro ⟨K,bound⟩
    apply (finite_seven K K).subset
    intro n hn
    have h := bound n hn
    exact ⟨hn,by omega,by omega⟩

end VariableCoreFiniteness
#print axioms VariableCoreFiniteness.finite_family
#print axioms VariableCoreFiniteness.root_iff
#print axioms VariableCoreFiniteness.finite_seven
#print axioms VariableCoreFiniteness.seven_iff
