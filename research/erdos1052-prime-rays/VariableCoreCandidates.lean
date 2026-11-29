import VariableCoreComponents
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! One repeated cubic prime power can supply any prescribed finite set of
odd factors. MersenneSupplierWidth used the same reduced-progression method
for prescribed Mersenne terminals, and MarkedSupply established their
contribution to the balance of an actual number. Here we count all prime
divisors congruent to seven modulo eight of the single unitary source p³+1.
Dirichlet's theorem is Michael Stoll's Mathlib formalization. -/

namespace VariableCoreCandidates
open VariableCoreComponents CorePair

/-- The list can contain any positive integers. All divide p+1 and p³+1
simultaneously for infinitely many primes p congruent to 7 modulo 8. -/
theorem prescribed (S : Finset ℕ) (pos : ∀q∈S,0<q) :
    {p : ℕ | p.Prime ∧ p%8=7 ∧ ArithmeticFunction.cardFactors (p^3)=3 ∧
      ∀q∈S,q∣p+1 ∧ q∣p^3+1}.Infinite := by
  let M := 8*(∏q∈S,q)
  have pm : 0 < M := Nat.mul_pos (by decide) (Finset.prod_pos pos)
  have cop : (M-1).Coprime M := by
    change Nat.gcd (M-1) M=1
    conv_lhs => rhs;rw [←Nat.sub_add_cancel pm]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).gcd_eq_one
  apply (Nat.infinite_setOfPred_prime_and_modEq pm.ne' cop).mono
  rintro p ⟨hp,h⟩
  have step := h.add_right 1
  rw [Nat.sub_add_cancel pm] at step
  have full : M∣p+1 := Nat.modEq_zero_iff_dvd.mp (step.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)))
  have eight := (show 8∣M from dvd_mul_right _ _).trans full
  have cube : p+1∣p^3+1 := by
    simpa only [one_pow] using (show Odd 3 by decide).nat_add_dvd_pow_add_pow p 1
  refine ⟨hp,by omega,ArithmeticFunction.cardFactors_apply_prime_pow hp,?_⟩
  intro q hq
  have d := (Finset.dvd_prod_of_mem id hq).trans ((dvd_mul_left _ _).trans full)
  exact ⟨d,d.trans cube⟩

/-- The number of distinct 7 mod 8 prime factors of a single cubic source
is unbounded although the core has precisely three prime factors counted
with multiplicity. The sources may themselves have prime base 7 modulo 8. -/
theorem unbounded_sevens (J : ℕ) :
    {p : ℕ | p.Prime ∧ p%8=7 ∧ ArithmeticFunction.cardFactors (p^3)=3 ∧
      J≤((p^3+1).primeFactors.filter (fun q=>q%8=7)).card}.Infinite := by
  let Q := {q : ℕ | q.Prime ∧ q ≡ 7 [MOD 8]}
  have inf : Q.Infinite := Nat.infinite_setOfPred_prime_and_modEq (by decide) (by decide : Nat.Coprime 7 8)
  have chooseSet (j : ℕ) : ∃S : Finset ℕ,S.card=j ∧ ∀q∈S,q∈Q := by
    induction j with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ j ih =>
      obtain ⟨S,sz,good⟩ := ih
      obtain ⟨q,hq,out⟩ := inf.exists_notMem_finset S
      exact ⟨insert q S,by simp [out,sz],by intro r hr;rcases Finset.mem_insert.mp hr with rfl|mem;exact hq;exact good r mem⟩
  obtain ⟨S,sz,good⟩ := chooseSet J
  apply (prescribed S (fun q h=>(good q h).1.pos)).mono
  rintro p ⟨hp,rp,three,div⟩
  refine ⟨hp,rp,three,sz ▸ Finset.card_le_card ?_⟩
  intro q hq
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(good q hq).1,(div q hq).2,by positivity⟩,(good q hq).2⟩

/-- If the odd powerful core of an actual unitary perfect number is p³,
every odd prime dividing p³+1 is one of its simple odd primes. -/
theorem simple_of_cube_factor {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core_eq : core n=p^3) (pp : p.Prime) (pq : q.Prime) (q2 : q≠2) (src : q∣p^3+1) :
    q∈simple n := by
  have copy : bases n⊆n.primeFactors := Finset.filter_subset ..
  have bases_eq : (core n).primeFactors=bases n := OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart copy
  have bs : bases n={p} := by rw [←bases_eq,core_eq,Nat.primeFactors_prime_pow (by decide) pp]
  have bi : p∈bases n := by simp [bs]
  have vp : n.factorization p=3 := by
    have eq := OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart copy p
    change (core n).factorization p=(if p∈bases n then n.factorization p else 0) at eq
    rw [core_eq,pp.factorization_pow,Finsupp.single_eq_same,if_pos bi] at eq
    exact eq.symm
  have vertex : p^3∈vertices n := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,bi,by rw [vp]⟩)
  have factor := Finset.dvd_prod_of_mem (fun x : ℕ=>1+x) vertex
  have qn2 : q∣2*n := (component_products hn).2 ▸ dvd_mul_of_dvd_right ((by simpa [Nat.add_comm] using src : q∣1+p^3).trans factor) _
  have qn := (pq.dvd_mul.mp qn2).resolve_left (fun d=>q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp d))
  have m : q∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pq,qn,hn.2.ne'⟩
  by_cases eq : n.factorization q=1
  · exact mem_simple.mpr ⟨pq,q2,eq⟩
  have qb : q∈bases n := Finset.mem_filter.mpr ⟨m,q2,eq⟩
  rw [bs,Finset.mem_singleton] at qb
  subst q
  exact (pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p (by decide : 3≠0))).mpr src)).elim

/-- The count transfers to the simple support conditional on realization
of this core. Existence of such a unitary perfect number is not assumed by
the independent source theorem unbounded_sevens. -/
theorem count_if_realized {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core_eq : core n=p^3) (pp : p.Prime) :
    ((p^3+1).primeFactors.filter (fun q=>q%8=7)).card≤
      ((simple n).filter (fun q=>q%8=7)).card := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨m,hseven⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨simple_of_cube_factor hn core_eq pp
    (Nat.prime_of_mem_primeFactors m) (by omega) (Nat.dvd_of_mem_primeFactors m),hseven⟩

/-- A square source cannot supply a 7 mod 8 prime. This applies to any
even exponent of a repeated prime. -/
theorem no_even_power {q x e : ℕ} (pq : q.Prime) (r : q%8=7) (he : Even e) : ¬q∣x^e+1 := by
  let : Fact q.Prime := ⟨pq⟩
  rintro d
  obtain ⟨j,rfl⟩ := he
  have z := (ZMod.natCast_eq_zero_iff (x^(j+j)+1) q).mpr d
  push_cast at z
  rw [pow_add] at z
  have sq : IsSquare (-1 : ZMod q) := ⟨(x:ZMod q)^j,(eq_neg_of_add_eq_zero_left z).symm⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp sq) (by omega)

end VariableCoreCandidates
