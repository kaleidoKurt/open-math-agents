import CoreAllExponents
import CorePetals
import BinarySeedCoprime

/-! Counterexample shapes at a fixed repeated odd core. After the total
multiplicity bound, the elementary delta-system argument applies to the
odd part of the binary exponents at any one scale. -/
namespace CoreInfiniteSeeds
open CorePair CoreNormalForm CoreSizeCriterion BinarySeedCoprime

def expTwo (n : ℕ) := n.factorization 2
def scale (n : ℕ) := (expTwo n).factorization 2
def oddPart (n : ℕ) := ordCompl[2] (expTwo n)
def slice (c v : ℕ) : Set ℕ := {b | ∃n∈numbers c,scale n=v ∧ oddPart n=b}

private theorem positive_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0<expTwo n := by
  by_contra! low
  have z : n.factorization 2=0 := Nat.eq_zero_of_le_zero low
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl
  all_goals revert z; decide +kernel

private theorem split_exp (n : ℕ) : expTwo n=2^(scale n)*oddPart n :=
  (Nat.ordProj_mul_ordCompl_eq_self (expTwo n) 2).symm

private theorem odd_part_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : Odd (oddPart n) := by
  have no := Nat.not_dvd_ordCompl Nat.prime_two (positive_exp hn).ne'
  change Odd (ordCompl[2] (expTwo n))
  exact Nat.not_even_iff_odd.mp (fun ev=>no (even_iff_two_dvd.mp ev))

/-- An infinite family at one fixed scale contains pairwise coprime odd
multipliers, with pairwise coprime fresh portions of the binary seed. -/
def separate (c : ℕ) : Prop := ∃g>0,∃t : ℕ→ℕ,
  StrictMono (fun i=>g*t i) ∧
  (∀i,Odd (t i) ∧ 1<t i ∧ ∃n∈numbers c,expTwo n=g*t i) ∧
  Pairwise (fun i j=>(t i).Coprime (t j)) ∧
  Pairwise (fun i j=>(quotient g (t i)).Coprime (quotient g (t j)))

theorem extract_at_scale {c v : ℕ} (inf : (slice c v).Infinite) : separate c := by
  have odd_b (b : ℕ) (hb : b∈slice c v) : Odd b := by
    obtain ⟨n,hn,_,rfl⟩ := hb
    exact odd_part_odd hn.1
  have count (b : ℕ) (hb : b∈slice c v) : b.primeFactorsList.length≤2*c.primeFactorsList.length+2 := by
    obtain ⟨n,hn,_,rfl⟩ := hb
    exact hn.2 ▸ CoreAllExponents.count hn.1
  obtain ⟨d,dp,t,mono,mem,cop,_⟩ := CorePetals.extract _ inf (fun b hb=>(odd_b b hb).pos) _ count
  let g := 2^v*d
  have ot (i : ℕ) := (Nat.odd_mul.mp (odd_b _ (mem i).1)).2
  refine ⟨g,Nat.mul_pos (by positivity) dp,t,?_,?_,cop,fun i j ne=>quotient_coprime g (ot i) (ot j) (cop ne)⟩
  · intro i j lt
    change 2^v*d*t i<2^v*d*t j
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left (mono lt) (by positivity : 0<2^v)
  · intro i
    obtain ⟨n,hn,vn,bn⟩ := (mem i).1
    refine ⟨ot i,(mem i).2,n,hn,?_⟩
    rw [split_exp n,vn,bn]
    exact (Nat.mul_assoc ..).symm

/-- Infinite multiplicity at one core has one of two explicit forms. -/
theorem fixed_iff (c : ℕ) : (numbers c).Infinite ↔
    (∀H : ℕ,∃n∈numbers c,H<scale n) ∨ separate c := by
  classical
  constructor
  · intro inf
    by_cases unbounded : ∀H : ℕ,∃n∈numbers c,H<scale n
    · exact Or.inl unbounded
    right
    push Not at unbounded
    obtain ⟨H,limit⟩ := unbounded
    by_contra no
    have finite (v : ℕ) : (slice c v).Finite := by
      by_contra hn
      exact no (extract_at_scale hn)
    apply inf
    apply ((Set.finite_Iic H).biUnion (fun v _=>(finite v).image (fun b=>candidate c (2^v*b)))).subset
    intro n hn
    refine Set.mem_iUnion.mpr ⟨scale n,Set.mem_iUnion.mpr ⟨limit n hn,oddPart n,⟨n,hn,rfl,rfl⟩,?_⟩⟩
    change candidate c (2^(scale n)*oddPart n)=n
    rw [←split_exp n]
    have eq := (balance hn.1 (a:=expTwo n) rfl (positive_exp hn.1)).1
    rw [hn.2] at eq
    exact eq.symm
  · rintro (unbounded|petals) finite
    · obtain ⟨H,hH⟩ := (finite.image scale).bddAbove
      obtain ⟨n,hn,gt⟩ := unbounded H
      exact (not_lt_of_ge (hH ⟨n,hn,rfl⟩)) gt
    · obtain ⟨g,_,t,mono,actual,_,_⟩ := petals
      apply Set.infinite_of_injective_forall_mem mono.injective (s:=expTwo '' numbers c) _ (finite.image expTwo)
      intro i
      obtain ⟨n,hn,eq⟩ := (actual i).2.2
      exact ⟨n,hn,eq⟩

end CoreInfiniteSeeds
#print axioms CoreInfiniteSeeds.extract_at_scale
#print axioms CoreInfiniteSeeds.fixed_iff
