import Mathlib

/-! Ordinary width-six descending witnesses with an actual failed site,
found by the structural search. The prime-product and Kummer certificate follows
the method used by Genbox for Justin Dehorty's consecutive-window verification.
All finite tables are checked by the kernel. Only the short descending product
and residues at prime powers are evaluated. -/
namespace Erdos396.ActualSix
open Finset

private abbrev carryCount (p n : ℕ) :=
  ((Ico 1 48).filter (fun k => p^k≤n%p^k+n%p^k)).card

private abbrev certificate (s : Finset ℕ) (n x : ℕ) : Prop :=
  x=(∏ p∈s, p^(padicValNat p x)) ∧
    ∀ p∈s, Nat.log p (n+n)<48 ∧ padicValNat p x ≤ carryCount p n

private theorem carry_value {p n : ℕ} (hp : p.Prime) (hlog : Nat.log p (n+n)<48) :
    n.centralBinom.factorization p=carryCount p n := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hlog]

private theorem certificate_sound {s : Finset ℕ} {n x : ℕ} (hprime : ∀ p∈s,p.Prime)
    (h : certificate s n x) : x∣n.centralBinom := by
  obtain ⟨hprod,hrows⟩ := h
  conv_lhs => rw [hprod]
  rw [←Finset.lcm_eq_prod (f:=fun p => p^(padicValNat p x))]
  · apply Finset.lcm_dvd
    intro p hmem
    obtain ⟨hlog,hcnt⟩ := hrows p hmem
    apply ((hprime p hmem).pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    rwa [carry_value (hprime p hmem) hlog]
  · intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)

private def factorsFirst : Finset ℕ :=
  {2,3,5,13,29,41,43,47,53,73,89,163,229,283,311,2089,5501,6029,8741,13873}
private def factorsSecond : Finset ℕ :=
  {2,3,5,13,17,19,37,109,137,139,239,337,409,479,1193,1307,1543,11807,26347,
    55717,308137,310397}
private def factorsThird : Finset ℕ :=
  {2,3,5,7,11,13,17,31,67,71,83,89,131,151,281,317,491,2083,2707,8161,10321,46957}

/-- The descending product divides at all primes. The failed site misses one copy
of p, and all the other five sites satisfy their own central-binomial divisibility. -/
structure Witness (n j p demand supply alignment : ℕ) : Prop where
  descending : n.descFactorial 6 ∣ n.centralBinom
  aligned : alignment ∣ n*(n+1)
  squarefree_aligned : 3*5*7 ∣ n*(n+1)
  actual_demand : (n-j).factorization p=demand
  actual_supply : (n-j).centralBinom.factorization p=supply
  failure : ¬n-j ∣ (n-j).centralBinom
  repaired : (n-j)/p ∣ (n-j).centralBinom
  other_sites : ∀ i<6, i≠j → n-i∣(n-i).centralBinom

private theorem certify {n j p dem sup align : ℕ} {P : Finset ℕ}
    (hP : ∀ r∈P, r.Prime) (hp : p.Prime) (hj : j<6)
    (hwindow : certificate P n (n.descFactorial 6))
    (hsites : ∀ i∈range 6, certificate P (n-i) ((n-i)/(if i=j then p else 1)))
    (hval : padicValNat p (n-j)=dem ∧ Nat.log p ((n-j)+(n-j))<48 ∧ carryCount p (n-j)=sup)
    (hnum : align ∣ n*(n+1) ∧ 105∣n*(n+1) ∧ n-j≠0 ∧ sup<dem) :
    Witness n j p dem sup align := by
  have hdem : (n-j).factorization p=dem := by rw [Nat.factorization_def _ hp,hval.1]
  have hsup := (carry_value hp hval.2.1).trans hval.2.2
  refine ⟨certificate_sound hP hwindow,hnum.1,hnum.2.1,hdem,hsup,?_,?_,?_⟩
  · intro hd
    have hh := (Nat.factorization_le_iff_dvd hnum.2.2.1 (Nat.centralBinom_ne_zero _)).mpr hd p
    rw [hdem,hsup] at hh
    exact (not_lt_of_ge hh) hnum.2.2.2
  · simpa using certificate_sound hP (hsites j (mem_range.mpr hj))
  · intro i hi hne
    simpa [hne] using certificate_sound hP (hsites i (mem_range.mpr hi))

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

theorem failed_at_three : Witness 138064100 5 3 5 4 (3*5^2*7) := by
  apply certify (P:=factorsFirst)
  · norm_num [factorsFirst]
  all_goals decide +kernel

theorem failed_at_five : Witness 48499531254 4 5 7 6 (3^2*5*7) := by
  apply certify (P:=factorsSecond)
  · norm_num [factorsSecond]
  all_goals decide +kernel

theorem failed_at_five_higher_alignment : Witness 1235485629 4 5 4 3 (3^5*5*7) := by
  apply certify (P:=factorsThird)
  · norm_num [factorsThird]
  all_goals decide +kernel

/-- Isolating p=5 leaves a genuine counterexample even if the other two odd
primes satisfy the width-six endpoint modulus with all their prescribed powers. -/
theorem squarefree_insufficient :
    ∃ n : ℕ, 6≤n ∧ n.descFactorial 6 ∣ n.centralBinom ∧
      3^3*5*7 ∣ n*(n+1) ∧ ¬25∣n*(n+1) ∧ ¬∀ j<6, n-j∣(n-j).centralBinom := by
  have h := failed_at_five_higher_alignment
  refine ⟨1235485629,by decide,h.descending,by decide,by decide,?_⟩
  exact fun hh => h.failure (hh 4 (by decide))

/-- A modulus that admits a genuine descending witness with a failed site. -/
def admitsFailure (q : ℕ) : Prop := ∃ n : ℕ, 6≤n ∧ n.descFactorial 6∣n.centralBinom ∧
  q∣n*(n+1) ∧ ¬∀ j<6, n-j∣(n-j).centralBinom

private theorem critical {P : Finset ℕ} {n j p dem sup align : ℕ} (hP : ∀ r∈P, r.Prime)
    (hp : p.Prime) (ha : align∣n*(n+1)) (hs : 6≤n ∧ j<6 ∧ n-j≠0 ∧ sup<dem)
    (hw : certificate P n (n.descFactorial 6))
    (hv : padicValNat p (n-j)=dem ∧ Nat.log p ((n-j)+(n-j))<48 ∧ carryCount p (n-j)=sup) :
    admitsFailure align := by
  refine ⟨n,hs.1,certificate_sound hP hw,ha,?_⟩
  intro hg
  have hle := (Nat.factorization_le_iff_dvd hs.2.2.1 (Nat.centralBinom_ne_zero _)).mpr (hg j hs.2.1) p
  rw [Nat.factorization_def _ hp,hv.1,carry_value hp hv.2.1,hv.2.2] at hle
  exact (not_lt_of_ge hle) hs.2.2.2

private def criticalThreePrimes : Finset ℕ :=
  {2,3,5,7,23,37,43,113,157,223,1789,2879,8237,8753,23677,67021,191413,216947,226621,1440773,3421669,3503407}
private def criticalSevenPrimes : Finset ℕ :=
  {2,3,5,7,11,13,23,29,61,71,83,113,139,317,617,881,1013,1103,2221,5479,9811,21433,27109,151343,519247}

theorem missing_one_three : admitsFailure 1575 := by
  apply critical (P:=criticalThreePrimes) (n:=7939455977474) (j:=5) (p:=3) (dem:=1) (sup:=0)
  · norm_num [criticalThreePrimes]
  all_goals decide +kernel

theorem missing_one_five : admitsFailure 945 :=
  ⟨1235485629,by decide,failed_at_five_higher_alignment.descending,by decide,
    fun h => failed_at_five_higher_alignment.failure (h 4 (by decide))⟩

theorem missing_seven : admitsFailure 675 := by
  apply critical (P:=criticalSevenPrimes) (n:=250355979549) (j:=4) (p:=7) (dem:=5) (sup:=4)
  · norm_num [criticalSevenPrimes]
  all_goals decide +kernel

/-- Every proper divisor of 27*25*7 admits an actual all-prime counterexample. -/
theorem every_proper_divisor_fails (q : ℕ) (hd : q∣4725) (hne : q≠4725) : admitsFailure q := by
  have classify : ∀ d∈Nat.divisors 4725, d≠4725 → d∣1575 ∨ d∣945 ∨ d∣675 := by decide +kernel
  have mono {d : ℕ} (hqd : q∣d) (h : admitsFailure d) : admitsFailure q := by
    obtain ⟨n,hn,hw,ha,hf⟩ := h
    exact ⟨n,hn,hw,hqd.trans ha,hf⟩
  obtain h|h|h := classify q (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hne
  · exact mono h missing_one_three
  · exact mono h missing_one_five
  · exact mono h missing_seven

end Erdos396.ActualSix
#print axioms Erdos396.ActualSix.failed_at_three
#print axioms Erdos396.ActualSix.failed_at_five
#print axioms Erdos396.ActualSix.failed_at_five_higher_alignment
#print axioms Erdos396.ActualSix.squarefree_insufficient

#print axioms Erdos396.ActualSix.every_proper_divisor_fails
