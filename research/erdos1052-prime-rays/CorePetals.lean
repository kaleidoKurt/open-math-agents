import Mathlib

/-! # Extracting coprime quotients from a set with bounded prime multiplicity

This is the elementary delta-system argument for prime factors, with
multiplicity retained. Divide out a prime common to infinitely many members.
If every prime occurs only finitely often, the next member can be chosen
with its least prime factor larger than the previous member. -/
namespace CorePetals

private theorem sparse_sequence {S : Set ℕ} (inf : S.Infinite)
    (finite : ∀p : ℕ, p.Prime → {x : ℕ | x∈S ∧ p∣x}.Finite) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀i, t i∈S ∧ 1<t i) ∧
      Pairwise (fun i j => (t i).Coprime (t j)) := by
  classical
  have next (N : ℕ) : ∃ x∈S, 1<x ∧ N<x.minFac := by
    let P := (Finset.range (N+1)).filter Nat.Prime
    let bad := ⋃ p∈(P : Set ℕ), {x : ℕ | x∈S ∧ p∣x}
    have small : bad.Finite := P.finite_toSet.biUnion (fun p hp=>finite p (Finset.mem_filter.mp hp).2)
    obtain ⟨x,hx,out⟩ := (inf.sdiff (small.union (Set.finite_Iic 1))).nonempty
    have large : 1<x := lt_of_not_ge fun h=>out (Or.inr h)
    refine ⟨x,hx,large,?_⟩
    by_contra! le
    have member : x.minFac∈P := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),Nat.minFac_prime (by omega)⟩
    apply out
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨x.minFac,member,hx,Nat.minFac_dvd x⟩)
  choose f hf using next
  let t : ℕ → ℕ := Nat.rec (f 0) (fun _ prev=>f prev)
  have values (i : ℕ) : t i∈S ∧ 1<t i := by
    cases i with
    | zero => exact ⟨(hf 0).1,(hf 0).2.1⟩
    | succ j => exact ⟨(hf (t j)).1,(hf (t j)).2.1⟩
  have gap (j : ℕ) : t j < (t (j+1)).minFac := (hf (t j)).2.2
  have mono : StrictMono t := strictMono_nat_of_lt_succ fun i=>
    (gap i).trans_le (Nat.minFac_le (by have := (values (i+1)).2; omega))
  have forward {i j : ℕ} (h : i<j) : (t i).Coprime (t j) := by
    cases j with
    | zero => omega
    | succ j =>
      exact (Nat.coprime_of_lt_minFac (by have := (values i).2; omega)
        ((mono.monotone (by omega : i≤j)).trans_lt (gap j))).symm
  refine ⟨t,mono,values,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with h|h
  exacts [forward h,(forward h).symm]

private theorem divide_common (k : ℕ) (S : Set ℕ) (inf : S.Infinite)
    (pos : ∀x∈S, 0<x) (bound : ∀x∈S, x.primeFactorsList.length≤k) :
    ∃ d>0, ∃ t : ℕ → ℕ, StrictMono t ∧ (∀i, d*t i∈S ∧ 1<t i) ∧
      Pairwise (fun i j => (t i).Coprime (t j)) := by
  classical
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases common : ∃p : ℕ, p.Prime ∧ {x : ℕ | x∈S ∧ p∣x}.Infinite
    · obtain ⟨p,prime,many⟩ := common
      let U : Set ℕ := {y | p*y∈S}
      have uinf : U.Infinite := by
        intro fin
        apply many
        apply ((fin.image (p*·))).subset
        rintro x ⟨hx,y,rfl⟩
        exact ⟨y,hx,rfl⟩
      have upos (y : ℕ) (hy : y∈U) : 0<y := Nat.pos_of_mul_pos_left (pos _ hy)
      have charged (y : ℕ) (hy : y∈U) : y.primeFactorsList.length+1≤k := by
        have len := (Nat.perm_primeFactorsList_mul prime.ne_zero (upos y hy).ne').length_eq
        rw [Nat.primeFactorsList_prime prime,List.length_append,List.length_singleton] at len
        have le := bound (p*y) hy
        omega
      obtain ⟨y,hy⟩ := uinf.nonempty
      have cost := charged y hy
      obtain ⟨d,dp,t,mono,mem,cop⟩ := ih (k-1) (by omega) U uinf upos
        (fun x hx=>by have := charged x hx; omega)
      refine ⟨p*d,Nat.mul_pos prime.pos dp,t,mono,?_,cop⟩
      intro i
      obtain ⟨hi,gt⟩ := mem i
      change p*(d*t i)∈S at hi
      exact ⟨by simpa only [Nat.mul_assoc] using hi,gt⟩
    · obtain ⟨t,mono,mem,cop⟩ := sparse_sequence inf (fun p hp=>by
        by_contra hn
        exact common ⟨p,hp,hn⟩)
      exact ⟨1,by decide,t,mono,by simpa only [one_mul] using mem,cop⟩

/-- Infinitely many distinct members have a common divisor d and pairwise
coprime quotients greater than one. Their pairwise gcd is exactly d.
The members are given in strictly increasing order. -/
theorem extract (S : Set ℕ) (inf : S.Infinite) (pos : ∀x∈S, 0<x)
    (k : ℕ) (bound : ∀x∈S, x.primeFactorsList.length≤k) :
    ∃ d>0, ∃ t : ℕ → ℕ, StrictMono (fun i=>d*t i) ∧
      (∀i, d*t i∈S ∧ 1<t i) ∧ Pairwise (fun i j=>(t i).Coprime (t j)) ∧
      Pairwise (fun i j=>Nat.gcd (d*t i) (d*t j)=d) := by
  obtain ⟨d,dp,t,mono,mem,cop⟩ := divide_common k S inf pos bound
  refine ⟨d,dp,t,fun _ _ h=>Nat.mul_lt_mul_of_pos_left (mono h) dp,mem,cop,?_⟩
  intro i j ne
  rw [Nat.gcd_mul_left,show (t i).gcd (t j)=1 from cop ne,mul_one]

#print axioms extract
end CorePetals
