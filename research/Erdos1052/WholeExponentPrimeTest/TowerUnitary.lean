import TowerPhysical

/-! Reverse the fixed-prime cancellations in PR 43647. The resulting prime
support gives an actual unitary perfect integer with exactly the recorded
valuations at 2 and 3. -/
namespace OMA.ElevenUnitaryWitness
open Finset ElevenTowerMass

abbrev fixed : Finset ℕ := {5,7,11,17,19,43,67,83,257,331,661}
abbrev Support (T : Finset ℕ) := ∀p∈T,p.Prime ∧ p≠2 ∧ p∉exclusions
abbrev Balance (a : ℕ) (T : Finset ℕ) :=
  (2^a+1)*2^21*(∏p∈T,(p+1))=2^(a+1)*(3^5*257*19)*(∏p∈T,p)
abbrev Ordinary (P : Finset ℕ) := ∀p∈P,p.Prime ∧ p≠2
abbrev FullBalance (a : ℕ) (P : Finset ℕ) :=
  (2^a+1)*(1+3^11)*(∏p∈P,(p+1))=2^(a+1)*3^11*(∏p∈P,p)

set_option maxRecDepth 12000 in
theorem restore {a : ℕ} {T : Finset ℕ} (pr : Support T) (bal : Balance a T) :
    Ordinary (fixed∪T) ∧ 3∉fixed∪T ∧ FullBalance a (fixed∪T) := by
  have disj : Disjoint fixed T := disjoint_left.mpr (fun f h ht=>
    (pr f ht).2.2 ((show fixed⊆exclusions by decide) h))
  have old : ∀p∈fixed,p.Prime ∧ p≠2 := by
    intro p member
    simp only [fixed,mem_insert,mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  refine ⟨fun p h=>(mem_union.mp h).elim (old p) (fun ht=>⟨(pr p ht).1,(pr p ht).2.1⟩),?_,?_⟩
  · intro mem
    exact (mem_union.mp mem).elim (by decide : 3∉fixed) (fun h=>(pr 3 h).2.2 (by decide))
  · change (2^a+1)*(1+3^11)*(∏p∈fixed∪T,(p+1))=2^(a+1)*3^11*(∏p∈fixed∪T,p)
    rw [prod_union disj,prod_union disj]
    let c:ℕ:=249624945535792365
    have left : (1+3^11)*(∏p∈fixed,(p+1))=c*2^21 := by decide +kernel
    have right : 3^11*(∏p∈fixed,p)=c*(3^5*257*19) := by decide +kernel
    calc _ = (2^a+1)*((1+3^11)*(∏p∈fixed,(p+1)))*(∏p∈T,(p+1)) := by ring
         _ = c*((2^a+1)*2^21*(∏p∈T,(p+1))) := by rw [left];ring
         _ = c*(2^(a+1)*(3^5*257*19)*(∏p∈T,p)) := congrArg (c*·) bal
         _ = 2^(a+1)*(3^11*(∏p∈fixed,p))*(∏p∈T,p) := by rw [right];ring
         _ = _ := by ring

abbrev Repeated (n : ℕ) := ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3

theorem from_balance {a : ℕ} {P : Finset ℕ} (positive : 0<a) (pr : Ordinary P)
    (no3 : 3∉P) (bal : FullBalance a P) :
    ∃n : ℕ,n=2^a*3^11*(∏p∈P,p) ∧ Erdos1052.IsUnitaryPerfect n ∧
      padicValNat 2 n=a ∧ n.factorization 3=11 ∧ Repeated n ∧
      n.primeFactors=insert 2 (insert 3 P) := by
  classical
  let S:=insert 2 (insert 3 P)
  let e:ℕ→ℕ:=fun p=>if p=2 then a else if p=3 then 11 else 1
  let n:=∏p∈S,p^(e p)
  have no2 : 2∉P := fun h=>(pr 2 h).2 rfl
  have two_out : 2∉insert 3 P := by simp [no2]
  have primes : ∀p∈S,p.Prime := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact Nat.prime_two
    rcases mem_insert.mp h with rfl|h
    · exact Nat.prime_three
    · exact (pr p h).1
  have nz : n≠0 := prod_ne_zero_iff.mpr (fun p h=>pow_ne_zero _ (primes p h).ne_zero)
  have vals (q : ℕ) : n.factorization q=if q∈S then e q else 0 := by
    dsimp only [n]
    rw [Nat.factorization_prod (fun p hp=>pow_ne_zero _ (primes p hp).ne_zero),Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp=>by rw [(primes p hp).factorization_pow,Finsupp.single_apply])]
    exact sum_ite_eq' S q _
  have factors : n.primeFactors=S := by
    ext q
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,vals]
    by_cases h : q∈S
    · rw [if_pos h]
      exact iff_of_true (by dsimp only [e];split_ifs <;> omega) h
    · simp [h]
  have expOrd (q : ℕ) (h : q∈P) : e q=1 := by
    simp [e,(pr q h).2,show q≠3 from fun eq=>no3 (eq ▸ h)]
  have prodExp : ∏p∈P,p^(e p)=∏p∈P,p := by
    apply prod_congr rfl;intro p h;rw [expOrd p h,pow_one]
  have prodSum : ∏p∈P,(1+p^(e p))=∏p∈P,(p+1) := by
    apply prod_congr rfl;intro p h;rw [expOrd p h,pow_one,add_comm]
  have form : n=2^a*3^11*(∏p∈P,p) := by
    dsimp only [n,S]
    rw [prod_insert two_out,prod_insert no3,prodExp]
    simp [e,mul_assoc]
  have sum : (∏p∈n.primeFactors,(1+p^n.factorization p))=2*n := by
    rw [factors]
    have all : (∏p∈S,(1+p^n.factorization p))=∏p∈S,(1+p^(e p)) :=
      prod_congr rfl (fun p mem=>by rw [vals,if_pos mem])
    rw [all]
    dsimp only [S]
    rw [prod_insert two_out,prod_insert no3,prodSum,form]
    change FullBalance a P at bal
    simpa [FullBalance,e,add_comm,pow_succ,mul_assoc,mul_comm,mul_left_comm] using bal
  have actual : Erdos1052.IsUnitaryPerfect n := by
    have s:=OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add nz
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod nz,sum] at s
    exact ⟨by omega,Nat.pos_of_ne_zero nz⟩
  have s2 : 2∈S := mem_insert_self _ _
  have s3 : 3∈S := mem_insert_of_mem (mem_insert_self _ _)
  have at2 : n.factorization 2=a := by simp [vals,s2,e]
  have at3 : n.factorization 3=11 := by simp [vals,s3,e]
  refine ⟨n,form,actual,(Nat.factorization_def n Nat.prime_two).symm.trans at2,at3,?_,factors⟩
  intro p
  constructor
  · rintro ⟨prime,np,div⟩
    have high:=(prime.pow_dvd_iff_le_factorization nz).mp div
    by_contra off
    rw [vals] at high
    by_cases mem : p∈S <;> simp [mem,e,np,off] at high
  · rintro rfl
    exact ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩

theorem normalized {a : ℕ} {T : Finset ℕ} (positive : 0<a) (pr : Support T) (bal : Balance a T) :
    ∃n : ℕ,n=2^a*3^11*(∏p∈fixed∪T,p) ∧ Erdos1052.IsUnitaryPerfect n ∧
      padicValNat 2 n=a ∧ n.factorization 3=11 ∧ Repeated n ∧
      n.primeFactors=insert 2 (insert 3 (fixed∪T)) := by
  obtain ⟨support,no3,eq⟩:=restore pr bal
  exact from_balance positive support no3 eq

theorem from_test {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {d : ℕ} (odd : Odd d) (high : 7≤d) (pass : eligible v (256^d+1)) :
    ∃n : ℕ,Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n=8*d ∧
      n.factorization 3=11 ∧ Repeated n ∧ 37∈n.primeFactors := by
  obtain ⟨T,h⟩:=physical_of_good vm vt vs odd high pass
  obtain ⟨n,_,actual,at2,at3,single,factors⟩:=normalized (by omega) h.support h.balance
  refine ⟨n,actual,at2,at3,single,?_⟩
  rw [factors]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h.present))

end OMA.ElevenUnitaryWitness
#print axioms OMA.ElevenUnitaryWitness.restore
#print axioms OMA.ElevenUnitaryWitness.from_balance
#print axioms OMA.ElevenUnitaryWitness.normalized
#print axioms OMA.ElevenUnitaryWitness.from_test
