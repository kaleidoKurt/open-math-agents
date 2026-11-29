import VariableCoreComponents
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

/-! # Ordinary prime factors of shifts avoiding the repeated core

The full odd demand and the ordinary-predecessor injection follow the
fixed-core work of @ubuwaits and the unitary divisor formula of @adammcarter.
Restricting to shifts coprime to the core removes it from the divisible
product. Only the number of shifts meeting the core enters the surplus count.
All primes in the conclusions are distinct ordinary components of the number. -/
namespace DistinctOrdinary
open VariableCoreComponents ArithmeticFunction

abbrev part (q : ℕ) := ordCompl[2] (1+q)
def clean (n : ℕ) := (simple n).filter (fun q=>Nat.gcd (1+q) (CorePair.core n)=1)
def dirty (n : ℕ) := (simple n).filter (fun q=>Nat.gcd (1+q) (CorePair.core n)≠1)

private theorem nonzero (q : ℕ) : part q≠0 :=
  (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'

/-- The product over clean sources divides the squarefree ordinary component. -/
theorem clean_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ q∈clean n,part q) ∣ ∏ r∈simple n,r := by
  have sub : clean n⊆simple n := Finset.filter_subset ..
  have dv := (Finset.prod_dvd_prod_of_subset _ _ part sub).trans (simple_odd_demand_dvd hn)
  have cop : (∏q∈clean n,part q).Coprime (CorePair.core n) :=
    Nat.coprime_prod_left_iff.mpr fun q h=>Nat.Coprime.coprime_dvd_left
      (Nat.ordCompl_dvd (1+q) 2) (Finset.mem_filter.mp h).2
  exact cop.dvd_of_dvd_mul_left dv

theorem prime_mem {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q∈clean n)
    (pr : p.Prime) (dv : p∣part q) : p∈simple n := by
  have hd := dv.trans ((Finset.dvd_prod_of_mem part hq).trans (clean_product hn))
  obtain ⟨r,hr,dr⟩ := (pr.prime.dvd_finsetProd_iff id).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq pr (mem_simple.mp hr).1).mp dr
  rwa [eq]

/-- Even an ordinary predecessor of a source meeting the core is not reused. -/
theorem ordinary_inj {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    Set.InjOn part (↑((simple n).filter (fun q=>part q∈simple n)) : Set ℕ) := by
  intro q hq r hr eq
  have hc : CorePair.core n≠0 := OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero
    (S:=bases n) (n:=n) (Finset.filter_subset ..)
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_inj hc
    (fun t h=>(mem_simple.mp h).1) (simple_avoids_core n) (fun t _=>nonzero t)
    (simple_odd_demand_dvd hn) (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1
    (Finset.mem_filter.mp hq).2 eq

theorem prime_inj {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    Set.InjOn part (↑((clean n).filter (fun q=>(part q).Prime)) : Set ℕ) := by
  apply (ordinary_inj hn).mono
  intro q hq
  obtain ⟨cleanq,pr⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp cleanq).1,prime_mem hn cleanq pr dvd_rfl⟩

private theorem count_prod (s : Finset ℕ) (d : ℕ→ℕ) (nz : ∀x∈s,d x≠0) :
    cardFactors (∏x∈s,d x)=∑x∈s,cardFactors (d x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,
      cardFactors_mul (nz q (by simp)) (Finset.prod_ne_zero_iff.mpr fun r hr=>nz r (by simp [hr])),
      ih (fun r hr=>nz r (by simp [hr]))]

/-- Each clean source with a composite odd part needs one ordinary prime
beyond its first. At most one such extra prime is available per source
meeting the core or per source with trivial odd part. -/
theorem composite_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ((clean n).filter (fun q=>part q≠1 ∧ ¬(part q).Prime)).card ≤
      (dirty n).card + ((simple n).filter (fun q=>part q=1)).card := by
  have nzS : (∏q∈simple n,q)≠0 := Finset.prod_ne_zero_iff.mpr fun _ h=>(mem_simple.mp h).1.ne_zero
  have move := (Nat.primeFactorsList_sublist_of_dvd (clean_product hn) nzS).length_le
  change cardFactors (∏q∈clean n,part q) ≤ cardFactors (∏q∈simple n,q) at move
  rw [count_prod _ part (fun q _=>nonzero q),count_prod (simple n) (fun x=>x) (fun _ h=>(mem_simple.mp h).1.ne_zero)] at move
  have ones : (∑q∈simple n,cardFactors q)=(simple n).card :=
    (Finset.sum_congr rfl (fun q h=>cardFactors_apply_prime (mem_simple.mp h).1)).trans (by simp)
  rw [ones] at move
  have point (q : ℕ) :
      1+(if part q≠1 ∧ ¬(part q).Prime then 1 else 0) ≤
        cardFactors (part q)+(if part q=1 then 1 else 0) := by
    by_cases unit : part q=1
    · simp [unit]
    have positive : 0<cardFactors (part q) := cardFactors_pos_iff_one_lt.mpr
      (lt_of_le_of_ne (Nat.pos_of_ne_zero (nonzero q)) (Ne.symm unit))
    by_cases pr : (part q).Prime
    · simp [unit,pr]
    have not_one : cardFactors (part q)≠1 := fun eq=>pr (cardFactors_eq_one_iff_prime.mp eq)
    rw [if_pos ⟨unit,pr⟩,if_neg unit,add_zero]
    omega
  have sum := Finset.sum_le_sum (s:=clean n) (fun q _=>point q)
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,←Finset.card_filter] at sum
  have U : ((clean n).filter (fun q=>part q=1)).card ≤ ((simple n).filter (fun q=>part q=1)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset ..))
  have partition : (clean n).card+(dirty n).card=(simple n).card :=
    Finset.card_filter_add_card_filter_not ..
  omega

#print axioms clean_product
#print axioms prime_mem
#print axioms ordinary_inj
#print axioms prime_inj
#print axioms composite_count
end DistinctOrdinary
