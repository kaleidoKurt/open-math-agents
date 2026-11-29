import DistinctDonorCover

/-! # Simple primes when there are no core donors or primes seven modulo eight

The clean-product divisibility and ordinary-predecessor injection use
@ubuwaits's registered fixed-core argument, following @adammcarter's
unitary-divisor product. The largest ordinary prime cannot divide any shift.
With only the possible terminal 3, that unused prime accounts for the entire
degree surplus. Each other odd part is therefore a single ordinary prime. -/
namespace NoDonorChains
open VariableCoreComponents DistinctOrdinary ArithmeticFunction
open DistinctModFour (donors)
open DistinctDonorCover (seven)

private theorem all_clean {n : ℕ} (donor : donors n=∅) : clean n=simple n := by
  apply Finset.Subset.antisymm (Finset.filter_subset ..)
  intro q h
  apply Finset.mem_filter.mpr
  refine ⟨h,?_⟩
  by_contra dirty
  have m : q∈donors n := Finset.mem_filter.mpr ⟨h,dirty⟩
  simp [donor] at m

/-- Every simple successor is twice or four times its odd part. -/
private theorem shift {n q : ℕ} (empty : seven n=∅) (hq : q∈simple n) :
    1+q=2*part q ∨ 1+q=4*part q := by
  let u := (1+q).factorization 2
  have v : 2^u*part q=1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
  obtain ⟨p,ne,_⟩ := mem_simple.mp hq
  obtain ⟨k,hk⟩ := p.odd_of_ne_two ne
  have pos : 0<u := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have low : u≤2 := by
    by_contra! hi
    have eight : 8∣1+q := v ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hi) _
    have m : q∈seven n := Finset.mem_filter.mpr ⟨hq,by omega⟩
    simp [empty] at m
  rcases (show u=1 ∨ u=2 by omega) with e|e
  · left;simpa [e] using v.symm
  · right;simpa [e] using v.symm

private theorem count_prod (T : Finset ℕ) (d : ℕ→ℕ) (nz : ∀x∈T,d x≠0) :
    cardFactors (∏x∈T,d x)=∑x∈T,cardFactors (d x) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,
      cardFactors_mul (nz q (by simp)) (Finset.prod_ne_zero_iff.mpr fun r hr=>nz r (by simp [hr])),
      ih (fun r hr=>nz r (by simp [hr]))]

/-- The largest simple prime is unused. Every other one is needed for a
nonterminal, ruling out all composite odd parts. -/
theorem unary {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (donor : donors n=∅) (empty : seven n=∅) (hq : q∈simple n) :
    q=3 ∨ (part q).Prime := by
  classical
  let S:=simple n
  let D:=∏x∈S,part x
  have non : S.Nonempty := ⟨q,hq⟩
  let p:=S.max' non
  have inside : p∈S := S.max'_mem non
  have prime (r : ℕ) (hr : r∈S) := (mem_simple.mp hr).1
  have nz (r : ℕ) : part r≠0 := (Nat.ordCompl_pos 2 (by omega : 1+r≠0)).ne'
  have no : ¬p∣D := by
    intro dv
    apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift non
      (fun r hr=>⟨prime r hr,(mem_simple.mp hr).2.1⟩)
    exact dv.trans (Finset.prod_dvd_prod_of_dvd _ _ (fun r _=>Nat.ordCompl_dvd (1+r) 2))
  have cp : D.Coprime p := ((prime p inside).coprime_iff_not_dvd.mpr no).symm
  have full : D∣∏r∈S,r := by simpa only [all_clean donor] using clean_product hn
  have factor : p*(∏r∈S.erase p,r)=∏r∈S,r := Finset.mul_prod_erase S id inside
  rw [←factor] at full
  have less := cp.dvd_of_dvd_mul_left full
  have nzt : (∏r∈S.erase p,r)≠0 := Finset.prod_ne_zero_iff.mpr
    (fun r hr=>(prime r (Finset.mem_of_mem_erase hr)).ne_zero)
  have work := (Nat.primeFactorsList_sublist_of_dvd less nzt).length_le
  change cardFactors (∏r∈S,part r) ≤ cardFactors (∏r∈S.erase p,r) at work
  rw [count_prod S _ (fun r _=>nz r),count_prod (S.erase p) (fun r=>r)
    (fun r hr=>(prime r (Finset.mem_of_mem_erase hr)).ne_zero)] at work
  have ones : (∑r∈S.erase p,cardFactors r)=(S.erase p).card :=
    (Finset.sum_congr rfl (fun r hr=>cardFactors_apply_prime (prime r (Finset.mem_of_mem_erase hr)))).trans (by simp)
  rw [ones] at work
  have rem := Finset.card_erase_add_one inside
  have unit (x : ℕ) (hx : x∈S) (h : part x=1) : x=3 := by
    have pr:= (prime x hx).two_le
    rcases shift empty hx with g|g <;> rw [h,mul_one] at g <;> omega
  by_contra! bad
  have point (x : ℕ) (hx : x∈S) :
      1+(if x=q then 1 else 0) ≤ cardFactors (part x)+(if x=3 then 1 else 0) := by
    by_cases three : x=3
    · simp [three,Ne.symm bad.1]
    have large : 0<cardFactors (part x) := cardFactors_pos_iff_one_lt.mpr
      (lt_of_le_of_ne (Nat.pos_of_ne_zero (nz x)) (fun e=>three (unit x hx e.symm)))
    by_cases eq : x=q
    · have np : cardFactors (part x)≠1 := fun w=>bad.2 (eq ▸ cardFactors_eq_one_iff_prime.mp w)
      rw [if_pos eq,if_neg three,add_zero];omega
    · rw [if_neg eq,if_neg three,add_zero,add_zero];exact large
  have total := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_ite_eq',
    if_pos (show q∈S from hq)] at total
  split_ifs at total <;> omega

private abbrev leftPath : Finset ℕ := {3,5,19,37,73}
private abbrev rightPath : Finset ℕ := {3,11,43}

private theorem propagate (T : Finset ℕ) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (donor : donors n=∅) (empty : seven n=∅) (root : 3∈T)
    (step : ∀p∈T, ∀q∈simple n, (1+q=2*p ∨ 1+q=4*p) → q∈T) : simple n⊆T := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    rcases unary hn donor empty hq with e|pr
    · simpa [e] using root
    have member := prime_mem hn (all_clean donor ▸ hq) pr dvd_rfl
    have g := shift empty hq
    have small : part q<q := by have := pr.two_le;rcases g with h|h <;> omega
    exact step _ (ih _ small member) q hq g

/-- The complete simple support belongs to one of two disjoint continuations
above 3. Prefixes and the empty support are permitted. -/
theorem paths {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (donor : donors n=∅) (empty : seven n=∅) :
    simple n⊆({3,5,19,37,73}:Finset ℕ) ∨ simple n⊆({3,11,43}:Finset ℕ) := by
  classical
  by_cases five : 5∈simple n
  · have pf : part 5=3 := Nat.ordCompl_pow_mul_of_not_dvd (m:=3) 1 Nat.prime_two (by decide)
    have pe : part 11=3 := Nat.ordCompl_pow_mul_of_not_dvd (m:=3) 2 Nat.prime_two (by decide)
    have three : 3∈simple n := prime_mem hn (all_clean donor ▸ five) Nat.prime_three (by rw [pf])
    have no : 11∉simple n := by
      intro eleven
      have f : 5∈((simple n).filter (fun q=>part q∈simple n)) :=
        Finset.mem_filter.mpr ⟨five,show part 5∈simple n from (by rwa [pf])⟩
      have e : 11∈((simple n).filter (fun q=>part q∈simple n)) :=
        Finset.mem_filter.mpr ⟨eleven,show part 11∈simple n from (by rwa [pe])⟩
      have eq : 5=11 := ordinary_inj hn f e (pf.trans pe.symm)
      omega
    left
    apply propagate leftPath hn donor empty (by decide)
    intro p hp q hq step
    have table : ∀r∈leftPath, ∀x : Fin 300, x.val.Prime → x.val≠11 →
        (1+x.val=2*r ∨ 1+x.val=4*r) → x.val∈leftPath := by decide +kernel
    have cap : p≤73 := by
      simp only [leftPath,Finset.mem_insert,Finset.mem_singleton] at hp
      omega
    exact table p hp ⟨q,by rcases step with h|h <;> omega⟩ (mem_simple.mp hq).1 (fun eq=>no (eq ▸ hq)) step
  · right
    apply propagate rightPath hn donor empty (by decide)
    intro p hp q hq step
    have table : ∀r∈rightPath, ∀x : Fin 180, x.val.Prime → x.val≠5 →
        (1+x.val=2*r ∨ 1+x.val=4*r) → x.val∈rightPath := by decide +kernel
    have cap : p≤43 := by
      simp only [rightPath,Finset.mem_insert,Finset.mem_singleton] at hp
      omega
    exact table p hp ⟨q,by rcases step with h|h <;> omega⟩ (mem_simple.mp hq).1 (fun eq=>five (eq ▸ hq)) step

#print axioms unary
#print axioms paths
end NoDonorChains
