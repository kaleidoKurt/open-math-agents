import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1
import FixedCoreEquivalence
import OddCoreOmegaExact

/-! An independent research corollary for @sarrazola's #51620. Its existential
claim already follows from merged #52600, as documented in withdrawn #59324.
The order-divisibility observation appears in the parent and in @defvs's note.
Here the stronger odd exponent estimate gives the explicit witness Ω(c).
The completion-to-number implication uses the unitary-divisor formula of
@adammcarter and @ubuwaits's decomposition. The parameter reconstruction below
is the squarefree-part lemma from CoreTerminalTest. -/
namespace SeedOrderCorollary
open Erdos1052.CoreBounds
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

private theorem outside {x p : ℕ} (nm : p∉x.primeFactors) : x.factorization p=0 := by
  by_contra ne
  exact nm (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr ne)

private theorem candidate_parts {c a t : ℕ} (odd : Odd c)
    (power : ∀p∈c.primeFactors,2≤c.factorization p) (sq : Squarefree t)
    (cp : (2*c).Coprime t) : core (2^a*c*t)=c ∧ (2^a*c*t).factorization 2=a := by
  have oc : ¬2∣c := Nat.not_even_iff_odd.mpr odd ∘ even_iff_two_dvd.mpr
  have tc := Nat.coprime_mul_iff_left.mp cp
  have nt : ¬2∣t := Nat.prime_two.coprime_iff_not_dvd.mp tc.1
  have ex (p : ℕ) : (2^a*c*t).factorization p =
      (if 2=p then a else 0)+c.factorization p+t.factorization p := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) odd.pos.ne') sq.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) odd.pos.ne',Finsupp.add_apply,Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Finsupp.single_apply]
  have two : (2^a*c*t).factorization 2=a := by
    rw [ex,if_pos rfl,Nat.factorization_eq_zero_of_not_dvd oc,Nat.factorization_eq_zero_of_not_dvd nt];omega
  have ce (p : ℕ) (hp : p∈c.primeFactors) : (2^a*c*t).factorization p=c.factorization p := by
    have ne : 2≠p := fun h=>oc (h ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [ex,if_neg ne,outside (Finset.disjoint_left.mp tc.2.disjoint_primeFactors hp)];omega
  have sup : (2^a*c*t).primeFactors.filter (fun p=>p≠2 ∧ (2^a*c*t).factorization p≠1)=c.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨m,np,ne⟩ := Finset.mem_filter.mp hp
      by_contra noc
      have pos := (Nat.prime_of_mem_primeFactors m).dvd_iff_one_le_factorization (Nat.mem_primeFactors.mp m).2.2 |>.mp (Nat.dvd_of_mem_primeFactors m)
      rw [ex,if_neg np.symm,outside noc] at ne pos
      have := sq.natFactorization_le_one p
      omega
    · intro hp
      apply Finset.mem_filter.mpr
      have gt := power p hp
      have ve := ce p hp
      refine ⟨Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr (by omega),?_,by omega⟩
      rintro rfl
      exact oc (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨?_,two⟩
  rw [core,sup]
  exact (Finset.prod_congr rfl (fun p hp=>congrArg (p^·) (ce p hp))).trans (prod_primeFactors_pow_self odd.pos.ne')


/-- The registered balance predicts an order bound for every seed prime and every q. -/
theorem order_valuation {c a p q : ℕ} {S : Finset ℕ}
    (oc : Odd c) (power : ∀t∈c.primeFactors,2≤c.factorization t) (oa : Odd a)
    (primes : ∀t∈S,t.Prime ∧ ¬t∣2^a*c)
    (balance : sigmaU (2^a*c)*(∏t∈S,(1+t))=(2*(2^a*c))*(∏t∈S,t))
    (mem : p∈S) (seed : p∣2^a+1) :
    (orderOf (-2 : ZMod p)).factorization q ≤ c.primeFactorsList.length := by
  let t := ∏i∈S,i
  have sq : Squarefree t := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun k h=>(primes k h).1.squarefree)
    intro k hk l hl ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes k hk).1 (primes l hl).1).mpr ne)
  have db : 2*c∣2^a*c := Nat.mul_dvd_mul (dvd_pow_self 2 oa.pos.ne') (dvd_refl c)
  have cp : (2*c).Coprime t := Nat.coprime_prod_right_iff.mpr
    (fun k h=>((primes k h).1.coprime_iff_not_dvd.mpr (fun dv=>(primes k h).2 (dv.trans db))).symm)
  obtain ⟨hc,ha⟩ := candidate_parts (a:=a) oc power sq cp
  have un := FixedCoreEquivalence.unitaryPerfect_of_balance (Nat.mul_pos (by positivity : 0<2^a) oc.pos) S primes balance
  have odd : Odd ((2^a*c*t).factorization 2) := by rw [ha];exact oa
  have bound := OddCoreOmega.exact_odd_exponent_bound un odd
  change ((2^a*c*t).factorization 2).primeFactorsList.length≤(core (2^a*c*t)).primeFactorsList.length at bound
  rw [ha,hc] at bound
  have pp := primes p mem
  have p2 : p≠2 := fun eq=>pp.2 (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 oa.pos.ne') c)
  have dv := (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index oa pp.1 p2 seed).1
  have fac := (Nat.primeFactorsList_sublist_of_dvd dv oa.pos.ne').length_le
  rw [←Nat.primeFactorsList_count_eq]
  exact (List.count_le_length ..).trans (fac.trans bound)

/-- The exact child as registered, with the uniform witness Ω(c). -/
theorem registered : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.H2 := by
  intro c oc power m L
  refine ⟨c.primeFactorsList.length,?_⟩
  intro a S
  dsimp only
  intro _ _ _ primes balance parity _ _ p r mem _ seed _ _ q _ _ _ _ _
  exact order_valuation oc power (Nat.odd_iff.mpr parity) primes balance mem ((dvd_mul_right p r).trans seed)

#print axioms order_valuation
#print axioms registered
end SeedOrderCorollary
