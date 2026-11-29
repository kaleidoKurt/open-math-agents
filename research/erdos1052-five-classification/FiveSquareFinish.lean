import FiveSquareArchive

/-! When five is the only repeated odd prime, its exponent cannot equal two.

This combines adammcarter's registered prime-factor restrictions with the bounds
of aroth01 and SlipstreamAI. For the branch divisible by four, their certificate
also uses the reduction of ChristFollower873461. The concrete prime 7 eliminates
the two small exponents of two that the prime-factor restrictions leave.
-/

namespace FiveSquareClassified

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem two_exponent_gt_two {a : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^2)*∏p∈P,(p+1) = 2^(a+1)*5^2*∏p∈P,p) : 2<a := by
  obtain ⟨follows,_,_,_,_,_,seed,_⟩ := facts hP (hK5 2) E
  have h13 := seed 13 (by decide) (by decide) (by decide) (by decide)
  have h7 := follows 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have pv : 8∣∏p∈P,(p+1) := Finset.dvd_prod_of_mem (fun p : ℕ=>p+1) h7
  have whole : 16∣(2^a+1)*(1+5^2)*∏p∈P,(p+1) := by
    rw [Nat.mul_assoc]
    exact (mul_dvd_mul (by decide : 2∣1+5^2) pv).mul_left _
  rw [E,Nat.mul_assoc] at whole
  by_contra! small
  have sub : 2^(a+1)*2 ∣ 16 :=
    Nat.mul_dvd_mul_right (pow_dvd_pow 2 (show a+1≤3 by omega)) 2
  have bad := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(a+1)) (sub.trans whole)
  rcases Nat.prime_two.dvd_mul.mp bad with u | v
  · exact (by decide : ¬2∣5^2) u
  · obtain ⟨p,pm,div⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
    exact (hP p pm).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p pm).1).mp div).symm


private theorem odd_min {a : ℕ} (a3 : 2<a)
    (mins : ∀p : ℕ, p.Prime → p∣a → 43≤p) : 43≤a ∧ ¬3∣a := by
  obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd (show a≠1 by omega)
  exact ⟨(mins p prime dv).trans (Nat.le_of_dvd (by omega) dv),
    fun d => (by decide : ¬43≤3) (mins 3 Nat.prime_three d)⟩

private theorem two_mod_min {a : ℕ} (a3 : 2<a) (two : a%4=2)
    (mins : ∀p : ℕ, p.Prime → p≠2 → p∣a → 101≤p) : 101≤a := by
  obtain ⟨p,prime,dv⟩ := Nat.exists_prime_and_dvd (show a/2≠1 by omega)
  have ne2 : p≠2 := by rintro rfl;omega
  have whole : p∣a := dv.trans (Nat.div_dvd_of_dvd (show 2∣a by omega))
  exact (mins p prime ne2 whole).trans (Nat.le_of_dvd (by omega) whole)

private theorem four_power {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (h4 : padicValNat 2 n%4=0) :
    2^19∣padicValNat 2 n := by
  let a:=padicValNat 2 n
  obtain ⟨_,_,_,_,_,_,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r15,r16,r17,r18,_⟩ :=
    H2_two_adic_classes hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  have r14 := H2_two_adic_r14 hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  have h2 : a%2^2=0 := h4
  have h3 := OMA.FiveSquareFourDivides.lift_exp (r:=2) h2 (r2 (by decide))
  have h4 := OMA.FiveSquareFourDivides.lift_exp (r:=3) h3 (r3 (by decide) (by decide) (by decide))
  have h5 := OMA.FiveSquareFourDivides.lift_exp (r:=4) h4 r4
  have h6 := OMA.FiveSquareFourDivides.lift_exp (r:=5) h5 r5
  have h7 := OMA.FiveSquareFourDivides.lift_exp (r:=6) h6 r6
  have h8 := OMA.FiveSquareFourDivides.lift_exp (r:=7) h7 r7
  have h9 := OMA.FiveSquareFourDivides.lift_exp (r:=8) h8 r8
  have h10 := OMA.FiveSquareFourDivides.lift_exp (r:=9) h9 r9
  have h11 := OMA.FiveSquareFourDivides.lift_exp (r:=10) h10 r10
  have h12 := OMA.FiveSquareFourDivides.lift_exp (r:=11) h11 (r11 (by decide))
  have h13 := OMA.FiveSquareFourDivides.lift_exp (r:=12) h12 r12
  have h14 := OMA.FiveSquareFourDivides.lift_exp (r:=13) h13 r13
  have h15 := OMA.FiveSquareFourDivides.lift_exp (r:=14) h14 r14
  have h16 := OMA.FiveSquareFourDivides.lift_exp (r:=15) h15 r15
  have h17 := OMA.FiveSquareFourDivides.lift_exp (r:=16) h16 r16
  have h18 := OMA.FiveSquareFourDivides.lift_exp (r:=17) h17 r17
  have h19 := OMA.FiveSquareFourDivides.lift_exp (r:=18) h18 r18
  exact Nat.dvd_of_mod_eq_zero h19

private theorem four_false {a : ℕ} {P : Finset ℕ} (hp : ∀p∈P,p.Prime ∧ p≠2)
    (h5 : 5∉P) (E : (2^a+1)*(1+5^2)*∏p∈P,(p+1) = 2^(a+1)*5^2*∏p∈P,p)
    (pos : 0<a) (high : 2^19∣a) : False := by
  have low := Nat.le_of_dvd pos high
  obtain ⟨h3,large,p13,p7⟩ := OMA.FiveSquareFourDivides.core25_data hp E high ((by decide : 13≤(2:ℕ)^19).trans low)
  obtain ⟨p19,p79⟩ := OMA.FiveSquareFourDivides.force_pair five_divisible_leaf_bound hp h5 E high ((by decide : 43≤(2:ℕ)^19).trans low)
  have small := OMA.FiveSquareSpentLedger.saturated_five_ledger_bound a _ hp h5 high h3 p7 p13 p19 p79 large E
  exact (by decide : ¬(2:ℕ)^19≤63) (low.trans small)

theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) : n.factorization 5≠2 := by
  intro e
  let a:=padicValNat 2 n
  obtain ⟨hp,h5,E⟩ := setup hn hs
  rw [e] at E
  have a3 : 2<a := two_exponent_gt_two hp E
  by_cases odd : a%2=1
  · have high := odd_min a3 (fun _ prime dv => five_two_odd_prime_factor hn hs e odd prime dv)
    exact o25_final hp h5 E odd high.1 high.2
  by_cases two : a%4=2
  · have small : a≤63 := OMA.P_Erdos1052_z5_e2.step_proof hn hs e two
    have high := two_mod_min a3 two (fun _ prime ne dv => five_two_two_mod_four_prime_factor hn hs e two prime ne dv)
    exact (by decide : ¬101≤63) (high.trans small)
  have h4 : a%4=0 := by clear * - odd two;omega
  exact four_false hp h5 E ((by decide : 0<2).trans a3) (four_power hn hs h4)

end FiveSquareClassified
#print axioms FiveSquareClassified.excluded
