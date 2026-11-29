import OddFiveSizeComplete
import FiveAdjacent
import FiveFourSmallFactors

/-! All exponent classes other than four modulo eight.
The two divisor and promotion lemmas below come from FiveGapRelease.
This file uses the full odd-exponent sieve. The earlier publication of
FiveGapRelease uses an abbreviated version with overlapping declaration names.
The registered prime-propagation lemmas are due to @adammcarter.
-/
namespace FamilyOtherCases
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

set_option exponentiation.threshold 4000 in
theorem other_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%8≠4) : 10^1176<n := by
  let e := n.factorization 5
  by_cases odd : Odd e
  · exact (Nat.pow_le_pow_right (by decide : 0<10) (by decide : 1176≤2066)).trans_lt
      (OddFiveSizeComplete.number_lower_bound hn hs odd)
  have lower : 842≤e := by
    by_cases twice : e%4=2
    · exact FiveAdjacent.lower_bound hn hs twice el
    have even := Nat.odd_iff.not.mp odd
    change e%8≠4 at he
    have high : 1024∣e := high_promote hn hs (by omega : 8∣e)
    change 2<e at el
    omega
  have low := Nat.le_of_dvd (by have := hn.2; omega : 0<2*n) (seed_product hn hs)
  change 5^e*(1+5^e)≤2*n at low
  have five := Nat.pow_le_pow_right (by decide : 0<5) lower
  have lowerprod := Nat.mul_le_mul five (Nat.add_le_add_left five 1)
  have large : 2*10^1176 < 5^842*(1+5^842) := by decide +kernel
  omega

end FamilyOtherCases
#print axioms FamilyOtherCases.other_exponents
