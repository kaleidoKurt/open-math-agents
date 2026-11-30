import OneSeed
import Mathlib.Algebra.BigOperators.ModEq

/-! A binary divisor can be chosen whose predecessor is not divisible by 512.
Follow prime halves of successors from that divisor. At most seven such steps
are possible and each preserves divisibility of the predecessor by a/8. -/
namespace OMA.ElevenShortPath
open Finset ElevenOneSeed

private theorem seed_product {a : ℕ} {T : Finset ℕ} (m : a%16=8) (hi : 262≤a)
    (sieve : Sieve a) (pr : Support T) (bal : Balance a T) :
    2^a+1=257*(∏q∈T.filter (fun q=>q∣2^a+1),q) := by
  have d257:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) (e0:=8) m
  have no {q : ℕ} (prime : q.Prime) (two : q≠2) (small : q<257) : ¬q∣2^a+1 := by
    intro hit
    obtain ⟨_,_,_,_,_,large⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.large_seed
      m prime two (by omega) sieve hit
    omega
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.seed_product
    (fun p hp=>⟨(pr p hp).1,by rintro rfl; exact (pr 257 hp).2.2 (by decide)⟩) bal
  · have := dvd_pow_self (2:ℕ) (by omega : a≠0)
    omega
  · exact no Nat.prime_three (by decide) (by decide)
  · exact no (by decide : Nat.Prime 19) (by decide) (by decide)
  · norm_num [Nat.add_comm 1] at d257
    exact d257

theorem shallow_seed {a : ℕ} {T : Finset ℕ} (m : a%16=8) (hi : 262≤a)
    (sieve : Sieve a) (pr : Support T) (bal : Balance a T) (cost : Cost T) :
    ∃q∈T,q∣2^a+1 ∧ 4*a∣q-1 ∧ ¬512∣q-1 := by
  let Q:=T.filter (fun q=>q∣2^a+1)
  have product:=seed_product m hi sieve pr bal
  by_contra! absent
  have all (q : ℕ) (h : q∈Q) : q≡1 [MOD 512] := by
    obtain ⟨mem,hit⟩:=mem_filter.mp h
    have yes:=absent q mem hit (dividesGap m hi sieve pr bal cost mem hit)
    exact ((Nat.modEq_iff_dvd' (pr q mem).1.one_le).mpr yes).symm
  have congr:=Nat.ModEq.prod_one all
  have exp : 512∣2^a := by
    change 2^9∣2^a
    exact pow_dvd_pow 2 (by omega)
  have e:=Nat.modEq_zero_iff_dvd.mpr exp
  have left : 2^a+1≡1 [MOD 512] := by simpa using e.add_right 1
  have right : 257*(∏q∈Q,q)≡257 [MOD 512] := by simpa using congr.mul_left 257
  rw [product] at left
  exact (by decide : ¬(257≡1 [MOD 512])) (right.symm.trans left)

private theorem member_of_successor {a p r d : ℕ} {T : Finset ℕ}
    (pr : Support T) (bal : Balance a T) (mem : p∈T) (rp : r.Prime)
    (dvd : r∣p+1) (dp : d.Prime) (large : 53≤d) (gap : d∣r-1) : r∈T := by
  have r2:=rp.two_le
  have le:=Nat.le_of_dvd (show 0<r-1 by omega) gap
  have n257 : r≠257 := by
    rintro rfl
    change d∣2^8 at gap
    have := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp (dp.dvd_of_dvd_pow gap)
    omega
  have left : r∣(2^a+1)*2^21*(∏x∈T,(x+1)) :=
    (dvd.trans (dvd_prod_of_mem (fun x : ℕ=>x+1) mem)).mul_left _
  change (2^a+1)*2^21*(∏x∈T,(x+1))=2^(a+1)*(3^5*257*19)*(∏x∈T,x) at bal
  rw [bal] at left
  rcases rp.dvd_mul.mp left with bad|yes
  · rcases rp.dvd_mul.mp bad with two|etc
    · have := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two)
      omega
    · rcases rp.dvd_mul.mp etc with more|nineteen
      · rcases rp.dvd_mul.mp more with three|z
        · have := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow three)
          omega
        · exact (n257 ((Nat.prime_dvd_prime_iff_eq rp (by norm_num : Nat.Prime 257)).mp z)).elim
      · have := Nat.le_of_dvd (by decide : 0<19) nineteen
        omega
  · obtain ⟨s,h,link⟩ := (Prime.dvd_finsetProd_iff (S:=T) rp.prime (fun x=>x)).mp yes
    exact ((Nat.prime_dvd_prime_iff_eq rp (pr s h).1).mp link).symm ▸ h

private theorem descend {a d : ℕ} {T : Finset ℕ} (pr : Support T) (bal : Balance a T)
    (dp : d.Prime) (large : 53≤d) (q : ℕ) (mem : q∈T) (dv : d∣q-1) :
    ∃r∈T,∃k : ℕ,q-1=2^k*(r-1) ∧ d∣r-1 ∧ ¬((r+1)/2).Prime := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have qodd:=Nat.odd_iff.mp ((pr q mem).1.odd_of_ne_two (pr q mem).2.1)
    have q2:=(pr q mem).1.two_le
    let r:=(q+1)/2
    by_cases prime : r.Prime
    · have form : q+1=2*r := by dsimp [r];omega
      have equal : q-1=2*(r-1) := by omega
      have rd : d∣r-1 := by
        rw [equal] at dv
        exact (dp.dvd_mul.mp dv).resolve_left (fun t=>by have := Nat.le_of_dvd (by decide : 0<2) t;omega)
      have member := member_of_successor pr bal mem prime (form ▸ dvd_mul_left _ _) dp large rd
      obtain ⟨s,hs,k,hk,keep,last⟩:=ih r (by dsimp [r];omega) member rd
      refine ⟨s,hs,k+1,?_,keep,last⟩
      rw [equal,hk,pow_succ];ring
    · exact ⟨q,mem,0,by simp,dv,prime⟩

/-- Both cases of PR 43647 have a binary prime leading in at most seven prime
halvings to an ordinary prime whose half-successor is composite. The prime
index divides the predecessor at both ends of this path. -/
theorem short_path {a : ℕ} {T : Finset ℕ} (m : a%16=8) (hi : 262≤a)
    (sieve : Sieve a) (pr : Support T) (bal : Balance a T) (cost : Cost T) :
    ∃q∈T,∃r∈T,∃k : ℕ,q∣2^a+1 ∧ 4*a∣q-1 ∧ ¬512∣q-1 ∧ k≤7 ∧
      q-1=2^k*(r-1) ∧ (a/8)∣r-1 ∧ ¬((r+1)/2).Prime := by
  let d:=a/8
  have prime:=residualPrime m hi sieve pr bal cost
  have ad : a=8*d := by dsimp [d]; omega
  obtain ⟨q,mem,hit,gap,shallow⟩:=shallow_seed m hi sieve pr bal cost
  have q257 : q≠257 := by rintro rfl; exact (pr 257 mem).2.2 (by decide)
  obtain ⟨v,vp,big,vd,_,_⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.large_seed
    m (pr q mem).1 (pr q mem).2.1 q257 sieve hit
  have rough : 53≤d := by simpa only [(Nat.prime_dvd_prime_iff_eq vp prime).mp vd] using big
  have from_d : d∣q-1 := dvd_trans (show d∣4*a by rw [ad];exact (dvd_mul_left d 8).mul_left 4) gap
  obtain ⟨r,member,k,link,dv,composite⟩:=descend pr bal prime rough q mem from_d
  refine ⟨q,mem,r,member,k,hit,gap,shallow,?_,link,dv,composite⟩
  by_contra! long
  have even := Nat.odd_iff.mp ((pr r member).1.odd_of_ne_two (pr r member).2.1)
  have div : 2∣r-1 := by omega
  have power : 2^8∣2^k := pow_dvd_pow 2 (by omega)
  apply shallow
  rw [link]
  exact Nat.mul_dvd_mul power div

end OMA.ElevenShortPath
#print axioms OMA.ElevenShortPath.shallow_seed
#print axioms OMA.ElevenShortPath.short_path
