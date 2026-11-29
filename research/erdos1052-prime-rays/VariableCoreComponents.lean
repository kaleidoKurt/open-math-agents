import FixedCoreTriplingRelease
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Full odd components of an actual unitary perfect number. The construction
by imaging odd prime divisors by their full powers and its two integer product
identities are those of @ubuwaits's accepted R2 odd_component_data, using
@adammcarter's unitary-divisor product formula. Here the simple primes and
composite powers are separately named, and the number of composite vertices
is bounded by the repeated odd core with multiplicity. -/

namespace VariableCoreComponents
open CorePair
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

def simple (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
def bases (n : ℕ) := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
def marked (n : ℕ) := (bases n).image (fun p=>p^n.factorization p)
def vertices (n : ℕ) := simple n ∪ marked n

private theorem mem_of_pos {p n : ℕ} (pos : 0<n.factorization p) : p∈n.primeFactors :=
  Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr pos.ne'

private theorem pos_of_mem {p n : ℕ} (m : p∈n.primeFactors) : 0<n.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ m))

theorem mem_simple {p n : ℕ} : p∈simple n ↔ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
  constructor
  · intro h
    obtain ⟨m,ne,eq⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors m,ne,eq⟩
  · rintro ⟨_,ne,eq⟩
    exact Finset.mem_filter.mpr ⟨mem_of_pos (by omega),ne,eq⟩

theorem mem_bases {p n : ℕ} : p∈bases n ↔ p.Prime ∧ p≠2 ∧ 2≤n.factorization p := by
  constructor
  · intro h
    obtain ⟨m,ne,neq⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors m,ne,by have hz := pos_of_mem m;omega⟩
  · rintro ⟨_,ne,gt⟩
    exact Finset.mem_filter.mpr ⟨mem_of_pos (by omega),ne,by omega⟩

theorem mem_marked {q n : ℕ} : q∈marked n ↔
    ∃p,p.Prime ∧ p≠2 ∧ 2≤n.factorization p ∧ p^n.factorization p=q := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact ⟨p,(mem_bases.mp hp).1,(mem_bases.mp hp).2.1,(mem_bases.mp hp).2.2,rfl⟩
  · rintro ⟨p,pr,ne,gt,rfl⟩
    exact Finset.mem_image.mpr ⟨p,mem_bases.mpr ⟨pr,ne,gt⟩,rfl⟩

theorem disjoint (n : ℕ) : Disjoint (simple n) (marked n) := by
  apply Finset.disjoint_left.mpr
  intro p hs hm
  obtain ⟨q,qp,_,gt,eq⟩ := mem_marked.mp hm
  have pp := (mem_simple.mp hs).1
  have dq : q∣p := eq ▸ dvd_pow_self q (by omega)
  have same := (Nat.prime_dvd_prime_iff_eq qp pp).mp dq
  have one := (mem_simple.mp hs).2.2
  rw [same] at gt
  omega

private theorem comp_injective {n : ℕ} : Set.InjOn (fun p=>p^n.factorization p) (n.primeFactors : Set ℕ) := by
  intro p hp q hq eq
  have a := Nat.primeFactors_prime_pow (pos_of_mem hp).ne' (Nat.prime_of_mem_primeFactors hp)
  have b := Nat.primeFactors_prime_pow (pos_of_mem hq).ne' (Nat.prime_of_mem_primeFactors hq)
  change p^n.factorization p=q^n.factorization q at eq
  rw [eq,b] at a
  exact (Finset.singleton_inj.mp a).symm

theorem simple_avoids_core (n : ℕ) : ∀q∈simple n, ¬q∣core n := by
  have sub : bases n ⊆ n.primeFactors := Finset.filter_subset ..
  have exactBases : (core n).primeFactors=bases n := primeFactors_ppart sub
  intro q h d
  have m : q∈(core n).primeFactors := Nat.mem_primeFactors.mpr ⟨(mem_simple.mp h).1,d,ppart_ne_zero sub⟩
  rw [exactBases] at m
  have high := (mem_bases.mp m).2.2
  have one := (mem_simple.mp h).2.2
  omega

theorem marked_product (n : ℕ) : (∏q∈marked n,q)=core n := by
  have sub : bases n ⊆ n.primeFactors := Finset.filter_subset ..
  rw [marked,Finset.prod_image (comp_injective.mono sub)]
  rfl

theorem marked_card (n : ℕ) : (marked n).card=(core n).primeFactors.card := by
  have sub : bases n ⊆ n.primeFactors := Finset.filter_subset ..
  have exactBases : (core n).primeFactors=bases n := primeFactors_ppart sub
  rw [marked,Finset.card_image_of_injOn (comp_injective.mono sub),exactBases]

theorem marked_card_twice_le (n : ℕ) : 2*(marked n).card≤(core n).primeFactorsList.length := by
  have sub : bases n ⊆ n.primeFactors := Finset.filter_subset ..
  have exactBases : (core n).primeFactors=bases n := primeFactors_ppart sub
  have side (p : ℕ) (hp : p∈(core n).primeFactors) : 2≤(core n).factorization p := by
    rw [exactBases] at hp
    rw [show (core n).factorization p=if p∈bases n then n.factorization p else 0 from factorization_ppart sub p,if_pos hp]
    exact (mem_bases.mp hp).2.2
  rw [marked_card]
  have le := Finset.sum_le_sum side
  simp only [Finset.sum_const,smul_eq_mul] at le
  change _≤ArithmeticFunction.cardFactors (core n)
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  simpa [Nat.mul_comm] using le

theorem marked_card_le (n : ℕ) : (marked n).card≤(core n).primeFactorsList.length := by
  have := marked_card_twice_le n;omega

theorem vertices_eq_image (n : ℕ) :
    vertices n=(n.primeFactors.erase 2).image (fun p=>p^n.factorization p) := by
  ext q
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨_,ne,eq⟩ := mem_simple.mp h
      exact Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr ⟨ne,(Finset.mem_filter.mp h).1⟩,by rw [eq,pow_one]⟩
    · obtain ⟨p,pr,ne,gt,rfl⟩ := mem_marked.mp h
      exact Finset.mem_image.mpr ⟨p,Finset.mem_erase.mpr ⟨ne,mem_of_pos (by omega)⟩,rfl⟩
  · intro h
    obtain ⟨p,mp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp mp
    by_cases eq : n.factorization p=1
    · exact Finset.mem_union_left _ (by rw [eq,pow_one];exact mem_simple.mpr ⟨Nat.prime_of_mem_primeFactors m,ne,eq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨m,ne,eq⟩,rfl⟩)

theorem odd_vertices {n q : ℕ} (hq : q∈vertices n) : Odd q ∧ 3≤q := by
  rw [vertices_eq_image] at hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp hp
  have pr := Nat.prime_of_mem_primeFactors m
  have powpos := Nat.le_pow (a:=p) (pos_of_mem m)
  exact ⟨(pr.odd_of_ne_two ne).pow,by have := pr.two_le;omega⟩

/-- The two integer identities use the actual component set and retain the
power of 2 as a separate factor. -/
theorem component_products {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n=2^n.factorization 2*(∏q∈vertices n,q) ∧
    (1+2^n.factorization 2)*(∏q∈vertices n,(1+q))=2*n := by
  have h2 : 2∈n.primeFactors := by
    by_contra no
    have z : n.factorization 2=0 := Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ no)
    rcases small_two_exponent hn (by omega) with rfl|rfl|rfl
    all_goals revert z;decide +kernel
  have sub : n.primeFactors.erase 2⊆n.primeFactors := Finset.erase_subset ..
  have inj := comp_injective.mono sub
  rw [vertices_eq_image,Finset.prod_image inj,Finset.prod_image inj]
  refine ⟨(prod_primeFactors_pow_self hn.2.ne').symm.trans (Finset.mul_prod_erase _ (fun p=>p^n.factorization p) h2).symm,?_⟩
  obtain ⟨pos,hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at hs
  exact (Finset.mul_prod_erase _ (fun p=>1+p^n.factorization p) h2).trans hs

theorem number_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n=2^n.factorization 2*core n*∏q∈simple n,q := by
  have e := (component_products hn).1
  rw [vertices,Finset.prod_union (disjoint n),marked_product] at e
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using e

/-- The odd parts of the simple successors consume only the odd core and
the squarefree ordinary support. This is the canonical-support version
of the divisibility used in FixedCore128. -/
theorem simple_odd_demand_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏q∈simple n,ordCompl[2] (1+q))∣core n*∏q∈simple n,q := by
  let D := ∏q∈simple n,ordCompl[2] (1+q)
  have odd : D∣∏q∈simple n,(1+q) := Finset.prod_dvd_prod_of_dvd (s:=simple n)
    (fun q=>ordCompl[2] (1+q)) (fun q=>1+q) (fun q _=>Nat.ordCompl_dvd (1+q) 2)
  have raw : D∣∏q∈vertices n,(1+q) := odd.trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (show simple n⊆vertices n from Finset.subset_union_left))
  have both : D∣2*n := (component_products hn).2 ▸ dvd_mul_of_dvd_right raw _
  have eq : 2*n=2^(n.factorization 2+1)*(core n*∏q∈simple n,q) := by
    calc 2*n = 2*(2^n.factorization 2*core n*∏q∈simple n,q) := congrArg (2*·) (number_simple hn)
         _ = _ := by rw [pow_succ];ring
  rw [eq] at both
  have cop : D.Coprime 2 := Nat.coprime_prod_left_iff.mpr fun q _=>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (cop.pow_right _).dvd_of_dvd_mul_left both

theorem inverse_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏q∈vertices n,(q:ℚ)/(q+1))=(1/2:ℚ)*(1+1/(2:ℚ)^n.factorization 2) := by
  obtain ⟨num,den⟩ := component_products hn
  have eq : ((2:ℚ)^n.factorization 2+1)*(∏q∈vertices n,((q:ℚ)+1))=
      2*((2:ℚ)^n.factorization 2)*(∏q∈vertices n,(q:ℚ)) := by
    have e : (1+2^n.factorization 2)*(∏q∈vertices n,(1+q))=2*(2^n.factorization 2*(∏q∈vertices n,q)) :=
      den.trans (congrArg (2*·) num)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,Nat.cast_one,
      add_comm (1:ℚ),mul_assoc] using congrArg (Nat.cast : ℕ→ℚ) e
  have nz : (∏q∈vertices n,((q:ℚ)+1))≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _=>by positivity)
  rw [Finset.prod_div_distrib]
  field_simp
  nlinarith

end VariableCoreComponents
