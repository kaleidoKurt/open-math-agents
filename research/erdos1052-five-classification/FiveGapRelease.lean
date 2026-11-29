import OddFiveThreshold
import EvenTwoSieve
import FiveFourSmallFactors

/-! Bounds on the whole number from the five component and its forced
successors. The exponent sieves build on adammcarter, PianothShaveck,
b-ionut-r and the Cunningham Project. -/
namespace FiveGap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem seed_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    5^(n.factorization 5)*(1+5^(n.factorization 5)) ∣ 2*n := by
  let e:=n.factorization 5
  have mem : 5∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(simple_of_unique_repeated hn.2.ne' hs).1,hn.2.ne'⟩
  have seed : 1+5^e∣2*n := by
    rw [←prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) mem
  have power : 5^e∣n := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl
  have cp : Nat.Coprime (5^e) (1+5^e) := by simp [Nat.add_comm 1,Nat.coprime_self_add_right]
  exact cp.mul_dvd_of_dvd_of_dvd (power.trans (dvd_mul_left n 2)) seed

set_option maxRecDepth 12000 in
theorem four_seed_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : n.factorization 5%8=4) :
    5^(n.factorization 5)*(396896*(1+5^(n.factorization 5))) ∣ n := by
  let e:=n.factorization 5
  obtain ⟨hp,_,eqn⟩ := setup hn hs
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hp (hK5 _) eqn
  have first := seed 313 (by norm_num) (by decide) (by decide)
    ((by decide : 313∣1+5^4).trans (one_add_pow_dvd_of_odd_mul he))
  have second := child 157 (by norm_num) (by decide) (by decide) 313 first (by decide)
  have third := child 79 (by norm_num) (by decide) (by decide) 157 second (by decide)
  obtain ⟨d5,simples⟩ := simple_of_unique_repeated hn.2.ne' hs
  have m5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d5,hn.2.ne'⟩
  have m313:=Finset.mem_of_mem_erase (Finset.mem_filter.mp first).1
  have m157:=Finset.mem_of_mem_erase (Finset.mem_filter.mp second).1
  have m79:=Finset.mem_of_mem_erase (Finset.mem_filter.mp third).1
  have subset : ({5,313,157,79} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) subset
  rw [prod_eq_two_mul hn] at prod
  simp [Finset.prod_insert,simples 313 m313 (by decide) (by decide),
    simples 157 m157 (by decide) (by decide),simples 79 m79 (by decide) (by decide)] at prod
  have raw : (1+5^e)*314*158*80∣2*n := by
    change (1+5^n.factorization 5)*314*158*80∣2*n
    obtain ⟨k,hk⟩ := prod
    exact ⟨k,by rw [hk]; ring⟩
  have unit : 396896*(1+5^e)∣n :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
      ((show 2*(396896*(1+5^e)) ∣ (1+5^e)*314*158*80 from ⟨5,by ring⟩).trans raw)
  have cp : Nat.Coprime (5^e) (1+5^e) := by simp [Nat.add_comm 1,Nat.coprime_self_add_right]
  have cop := ((show Nat.Coprime 5 396896 by decide).pow_left e).mul_right cp
  exact cop.mul_dvd_of_dvd_of_dvd
    (((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl) unit

theorem high_promote {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (hd : 8∣n.factorization 5) :
    1024∣n.factorization 5 := by
  let e:=n.factorization 5
  change 8∣e at hd
  obtain ⟨hP,_,eqn⟩ := setup hn hs
  have sieve := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.esieve hP eqn
  have promote (d : ℕ) (pos : 0<d) (s : d∣e) (h : e%(2*d)≠d) : 2*d∣e := by
    obtain ⟨k,hk⟩ := s
    rcases Nat.even_or_odd' k with ⟨j,hj|hj⟩
    · exact ⟨j,by rw [hk,hj]; ring⟩
    · apply False.elim (h ?_)
      rw [hk,hj,show d*(2*j+1)=(2*d)*j+d by ring,Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
  have d16 := promote 8 (by decide) hd (sieve _ (by decide) (by decide) (by decide))
  have d32 := promote 16 (by decide) d16 (sieve _ (by decide) (by decide) (by decide))
  have d64 := promote 32 (by decide) d32 (sieve _ (by decide) (by decide) (by decide))
  have d128 := promote 64 (by decide) d64 (sieve _ (by decide) (by decide) (by decide))
  have d256 := promote 128 (by decide) d128 (sieve _ (by decide) (by decide) (by decide))
  have d512 := promote 256 (by decide) d256 (sieve _ (by decide) (by decide) (by decide))
  apply promote 512 (by decide) d512
  intro hm
  have factor : 19457∣1+5^(512:ℕ) := by decide +kernel
  have ev : Even e := ⟨e/2,by omega⟩
  have ob := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue
    hP eqn ev (by norm_num : Nat.Prime 19457) (by decide)
    (factor.trans (one_add_pow_dvd_of_odd_mul hm))
  exact (by decide : (19457:ℕ)%3≠1) ob

set_option maxRecDepth 12000 in
set_option exponentiation.threshold 2000 in
theorem large_number {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (larger : 4<n.factorization 5) : 10^782<n := by
  let e:=n.factorization 5
  change 4<e at larger
  by_cases large : 600≤e
  · have lower := Nat.le_of_dvd (by have := hn.2; omega : 0<2*n) (seed_product hn hs)
    have pow := Nat.pow_le_pow_right (by decide : 0<5) large
    have m := Nat.mul_le_mul pow (Nat.add_le_add_left pow 1)
    have finite : 2*10^782 < 5^600*(1+5^600) := by decide +kernel
    change 5^e*(1+5^e)≤2*n at lower
    omega
  have four : e%8=4 := by
    by_contra hh
    by_cases oo : Odd e
    · have := OddFiveGlobal.odd_large_five hn hs oo
      change 601≤e at this
      omega
    by_cases tw : e%4=2
    · have := EvenTwoSieve.lower_bound hn hs tw (by omega : 2<e)
      change 674≤e at this
      omega
    have ev := Nat.odd_iff.not.mp oo
    have hi := high_promote hn hs (by omega : 8∣e)
    change 1024∣e at hi
    omega
  have lo := FiveFourSmallFactors.exponent_lower_bound hn hs four larger
  change 556≤e at lo
  have pow := Nat.pow_le_pow_right (by decide : 0<5) lo
  have m := Nat.mul_le_mul pow (Nat.mul_le_mul_left 396896 (Nat.add_le_add_left pow 1))
  have low := Nat.le_of_dvd hn.2 (four_seed_product hn hs four)
  change 5^e*(396896*(1+5^e))≤n at low
  exact (by decide +kernel : 10^782 < 5^556*(396896*(1+5^556))).trans_le (m.trans low)

end FiveGap
#print axioms FiveGap.seed_product
#print axioms FiveGap.four_seed_product
#print axioms FiveGap.high_promote
#print axioms FiveGap.large_number
