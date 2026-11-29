import PrimeRayCounts

/-! # An equivalence for the finiteness of unitary perfect numbers

The registered fixed-core reduction of ubuwaits and the three-step
prime-path theorem supply the sufficient direction. Conversely every
balanced set of distinct primes coprime to the base produces an actual
unitary perfect number. We use the registered unitary-divisor product
formula due to adammcarter and bound the size of each candidate support
by the size of its permitted interval. -/

namespace FixedCoreEquivalence

open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

private abbrev sigma (b : ℕ) := ∏q∈b.primeFactors,(1+q^b.factorization q)

theorem fixed_core_iff :
    OMA.R_Erdos1052_erdos_1052_R2.H2 ↔
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ FixedCore128.LongShiftCount := by
  classical
  constructor
  · intro finite
    have sizes (c : ℕ) (odd : Odd c) (power : ∀p∈c.primeFactors,2≤c.factorization p) :
        ∃K : ℕ, ∀a : ℕ, ∀S : Finset ℕ,
          let b := 2^a*c
          5≤a → 4≤S.card → S ⊆ Finset.Icc 3 (sigma b) →
          (∀p∈S,p.Prime ∧ ¬p∣b) →
          sigma b*(∏p∈S,(1+p))=(2*b)*∏p∈S,p → S.card≤K := by
      let sz (a : ℕ) := (Finset.Icc 3 (sigma (2^a*c))).card
      have H := finite c odd power
      obtain ⟨K,hK⟩ := (H.image sz).bddAbove
      refine ⟨K,?_⟩
      intro a S
      dsimp only
      intro ha count sub primes balance
      exact (Finset.card_le_card sub).trans (hK ⟨a,⟨ha,S,count,sub,primes,balance⟩,rfl⟩)
    constructor <;> intro c hc hp <;> obtain ⟨K,bound⟩ := sizes c hc hp <;>
      refine ⟨K,?_⟩ <;> intro a S <;> dsimp only <;> intro ha count sub primes balance <;>
      exact (Finset.card_filter_le ..).trans (bound a S ha count sub primes balance)
  · exact fun ⟨start,exceptions⟩ => PrimeRayCounts.fixed_core_exponent_finiteness start exceptions

/-- A squarefree completion passing the exact balance test is unitary perfect. -/
theorem unitaryPerfect_of_balance {b : ℕ} (hb : 0<b) (S : Finset ℕ)
    (ps : ∀p∈S,p.Prime ∧ ¬p∣b)
    (balance : (∏q∈b.primeFactors,(1+q^b.factorization q))*(∏p∈S,(1+p)) =
      (2*b)*∏p∈S,p) :
    Erdos1052.IsUnitaryPerfect (b*∏p∈S,p) := by
  classical
  let z := ∏p∈S,p
  have zp : 0<z := Finset.prod_pos (fun p h => (ps p h).1.pos)
  have np := Nat.mul_pos hb zp
  have support : z.primeFactors = S := Nat.primeFactors_prod (fun p h => (ps p h).1)
  have separated : Disjoint b.primeFactors S := Finset.disjoint_left.mpr fun q hq hs =>
    (ps q hs).2 (Nat.dvd_of_mem_primeFactors hq)
  have exp (q : ℕ) : z.factorization q = if q∈S then 1 else 0 := by
    dsimp [z]
    rw [Nat.factorization_prod (fun p hp => (ps p hp).1.ne_zero),Finsupp.finsetSum_apply]
    calc ∑p∈S,p.factorization q = ∑p∈S,(if p=q then 1 else 0) := by
           exact Finset.sum_congr rfl (fun p hp => by rw [(ps p hp).1.factorization,Finsupp.single_apply])
         _ = _ := by simp
  have full : (∏p∈(b*z).primeFactors,(1+p^(b*z).factorization p)) =
      (∏p∈b.primeFactors,(1+p^b.factorization p))*(∏p∈S,(1+p)) := by
    rw [Nat.primeFactors_mul hb.ne' zp.ne',support,Finset.prod_union separated]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul hb.ne' zp.ne',Finsupp.add_apply,exp,
        if_neg (Finset.disjoint_left.mp separated hp),add_zero]
    · apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul hb.ne' zp.ne',Finsupp.add_apply,exp,if_pos hp,
        Nat.factorization_eq_zero_of_not_dvd (ps p hp).2,zero_add,pow_one]
  have sum := sum_udiv_eq_prod np.ne'
  rw [sum_udiv_eq_sum_proper_add np.ne',full,balance,Nat.mul_assoc] at sum
  exact ⟨by change (∑i∈Erdos1052.properUnitaryDivisors (b*z),i)=b*z; change _+(b*z)=2*(b*z) at sum;omega, np⟩

theorem root_iff :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ FixedCore128.LongShiftCount := by
  constructor
  · intro finite
    obtain ⟨B,upper⟩ := finite.bddAbove
    have up (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) : n≤B := upper hn
    have coreBound : OMA.R_Erdos1052_erdos_1052_R2.H1 := by
      refine ⟨B,?_⟩
      intro n hn _
      have div : (∏p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),
          p^n.factorization p) ∣ n := (mem_udiv.mp (ppart_mem_udiv hn.2.ne' (Finset.filter_subset ..))).1
      exact (Nat.le_of_dvd hn.2 div).trans (up n hn)
    refine ⟨coreBound,fixed_core_iff.mp ?_⟩
    intro c odd _
    apply (Set.finite_Iic B).subset
    rintro a ⟨_,S,_,_,primes,balance⟩
    let b := 2^a*c
    have bp : 0<b := Nat.mul_pos (by positivity) odd.pos
    have perfect := unitaryPerfect_of_balance bp S primes balance
    have ale : a≤2^a := (Nat.lt_two_pow_self (n:=a)).le
    have base : 2^a ∣ b := dvd_mul_right _ _
    have dn : b ∣ b*∏p∈S,p := dvd_mul_right _ _
    exact (ale.trans (Nat.le_of_dvd bp base)).trans ((Nat.le_of_dvd perfect.2 dn).trans (up _ perfect))
  · rintro ⟨core,counts⟩
    exact OMA.R_Erdos1052_erdos_1052_R2.main core (fixed_core_iff.mpr counts)

end FixedCoreEquivalence
