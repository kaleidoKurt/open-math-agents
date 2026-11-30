import TowerWhole
import OneSeed

/-! The fixed-prime cancellations below are from kaleidoKurt's registered
PR 43647. Its structural input was proved in PR 47574. Retaining the
residual set in the proof gives a pointwise statement for the original
unitary perfect integer. -/
namespace OMA.ElevenWhole
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (h8 : a%16=8) : ({7,17,67,83,331,661,257,43,11} : Finset ℕ) ⊆ P ∧ (∀ p∈P, ¬257 ∣ p+1) := by
  have hd := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=8) h8
  norm_num [Nat.add_comm 1] at hd
  obtain ⟨child,seed2,_,consumed,_,_,seed3,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed3 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed3 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  have p257 := seed2 257 (by norm_num) (by decide) (by decide) hd
  have p43 := child 43 (by norm_num) (by decide) (by decide) _ p257 (by decide)
  have p11 := child 11 (by norm_num) (by decide) (by decide) _ p43 (by decide)
  refine ⟨?_,consumed 257 (by norm_num) (by decide) (by decide) hd⟩
  simp [insert_subset_iff, *]

private theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^18*∏ p ∈ R,(p+1) = 2^(a+1)*(3^6*257)*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*(3^6*257)*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, show ((3^6*257 : ℕ).factorization 3) = 6 by decide +kernel, htwo, hz] at v
  simpa using v

private theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h8 : padicValNat 2 n % 16 = 8) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) ∧
      (∀ p∈R, ¬257 ∣ p+1) ∧
      ((2^(padicValNat 2 n)+1)*2^18*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*(3^6*257)*∏ p ∈ R,p) ∧
      (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨sub,consumed⟩ := forced_subset hP bal h8
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ ({7,17,67,83,331,661,257,43,11} : Finset ℕ)
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*257)*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),(p+1)) = 24626369560117248 := by decide +kernel
    have den : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),p) = 17600441976049009 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*24626369560117248) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*17600441976049009) at bal
    nlinarith only [bal]
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,hR,(fun p hp => consumed p (sdiff_subset hp)),E,
    saturated_three_budget (fun q hq => ⟨(hR q hq).1,
      fun eq => (hR q hq).2.2 (mem_insert.mpr (Or.inl eq))⟩) E⟩


private theorem eleven_tail {a : ℕ} {R : Finset ℕ} (h19 : 19 ∈ R) (h8 : a%16=8)
    (hR : ∀ p∈R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (bal : (2^a+1)*2^18*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R,p))
    :
    let T := R \ {5,19}
    (5 ∈ R ∧ 19 ∈ R) ∧
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) ∧
    (∀ p∈T, ¬5 ∣ p+1) ∧ (∃! p, p∈T ∧ 19 ∣ p+1) ∧
    (∑ p ∈ T,(p+1).factorization 3) = 5 := by
  let T := R \ {5,19}
  have hp (q : ℕ) (h : q∈R) := And.intro (hR q h).1 (hR q h).2.1
  have denom (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^6*257) : c ∈ ({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h]
  obtain ⟨child,_,unique,_,_,_,_,_⟩ := facts hp denom bal
  have h5 := child 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have sub : ({5,19}:Finset ℕ) ⊆ R := by simp [insert_subset_iff,h5,h19]
  have newbal : (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) := by
    have b := bal
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at b
    have num : (∏ p ∈ ({5,19}:Finset ℕ),(p+1))=120 := by decide
    have den : (∏ p ∈ ({5,19}:Finset ℕ),p)=95 := by decide
    rw [num,den] at b
    change (2^a+1)*2^18*((∏ p ∈ T,(p+1))*120) = 2^(a+1)*(3^6*257)*((∏ p ∈ T,p)*95) at b
    nlinarith only [b]
  have evenA : Even a := Nat.even_iff.mpr (by omega)
  have noSeed {p : ℕ} (pp : p.Prime) (hne : p ≠ 2) (hm : p%4 ≠ 1) : ¬p ∣ 2^a+1 := by
    intro h
    exact hm (mod_four_of_dvd_one_add_pow_even (p:=2) pp hne evenA (by simpa [add_comm] using h))
  refine ⟨⟨h5,h19⟩,newbal,?_,?_,?_⟩
  · intro p hpt hdiv
    have ep := unique 5 (by decide) (by decide) (by decide) p (sdiff_subset hpt) 19 h19 hdiv (by decide)
    exact (mem_sdiff.mp hpt).2 (by simp [ep])
  · have hdiv : 19 ∣ (2^a+1)*2^21*(∏ p ∈ T,(p+1)) := by
      rw [newbal]
      exact ((dvd_mul_left 19 (3^5*257)).mul_left _).mul_right _
    have pr19 : Nat.Prime 19 := by decide
    rcases pr19.dvd_mul.mp hdiv with h|h
    · rcases pr19.dvd_mul.mp h with s|tw
      · exact False.elim (noSeed pr19 (by decide) (by decide) s)
      · exact False.elim ((by decide : ¬19 ∣ 2) (pr19.dvd_of_dvd_pow tw))
    · obtain ⟨p,hm,dp⟩ := (Prime.dvd_finsetProd_iff pr19.prime _).mp h
      exact ⟨p,⟨hm,dp⟩,fun y hy => unique 19 pr19 (by decide) (by decide)
        y (sdiff_subset hy.1) p (sdiff_subset hm) hy.2 dp⟩
  · have seed3 := noSeed Nat.prime_three (by decide) (by decide)
    have zn (p : ℕ) (_ : p∈T) : p+1 ≠ 0 := by omega
    have zp (p : ℕ) (h : p∈T) : p ≠ 0 := (hp p (sdiff_subset h)).1.ne_zero
    have fzero (p : ℕ) (h : p∈T) : p.factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (sdiff_subset h)).1).mp d
      exact (hR p (sdiff_subset h)).2.2 (mem_insert.mpr (Or.inl eq.symm))
    have ztwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
    have fv := congrArg (fun x : ℕ => x.factorization 3) newbal
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr zn),
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply zn,Nat.factorization_eq_zero_of_not_dvd seed3,
      show (2^21 : ℕ).factorization 3 = 0 by exact Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)),
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr zp),
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply zp,ztwo, show (3^5*257*19:ℕ).factorization 3 = 5 by decide +kernel,
      sum_eq_zero fzero] at fv
    simpa [T] using fv


theorem from_unitary (structure19 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H1)
    {n : ℕ} (actual : Erdos1052.IsUnitaryPerfect n) (repeated : ElevenUnitaryWitness.Repeated n)
    (exponent : n.factorization 3=11) (mod16 : padicValNat 2 n%16=8)
    (high : 262≤padicValNat 2 n) (sieve : ElevenOneSeed.Sieve (padicValNat 2 n)) :
    passes (padicValNat 2 n) ∧ ((padicValNat 2 n)/8).Prime := by
  obtain ⟨R,_,pr,used,bal,budget⟩:=saturated actual repeated exponent mod16
  obtain ⟨in19,_⟩:=structure19 _ R high pr used bal budget
  let T:=R \ {5,19}
  obtain ⟨_,newbal,_,_,cost⟩:=eleven_tail in19 mod16 pr bal
  have support : ElevenUnitaryWitness.Support T := by
    intro p hp
    obtain ⟨hr,out⟩:=mem_sdiff.mp hp
    obtain ⟨prime,two,off⟩:=pr p hr
    refine ⟨prime,two,?_⟩
    simp only [ElevenTowerMass.exclusions,mem_insert,mem_singleton,not_or] at off out ⊢
    tauto
  exact ⟨(passes_iff _).mpr ⟨T,support,newbal⟩,ElevenOneSeed.residualPrime mod16 high sieve support newbal cost⟩

private abbrev rough (d : ℕ) := ∀p,p.Prime → p∣d → 53≤p

private theorem sieve {d : ℕ} (clean : rough d) : ElevenOneSeed.Sieve (8*d) := by
  intro m positive upper off equal
  let k:=(8*d)/(2*m)
  have rem:=Nat.mod_add_div (8*d) (2*m)
  rw [equal] at rem
  have form : 8*d=m*(2*k+1) := by dsimp [k];nlinarith only [rem]
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  have cop : (8:ℕ).Coprime (2*k+1) := (Nat.coprime_two_left.mpr odd).pow_left 3
  have eight : 8∣m := cop.dvd_of_dvd_mul_right (form ▸ dvd_mul_right 8 d)
  obtain ⟨f,eq⟩:=eight
  have product : d=f*(2*k+1) := by rw [eq] at form;nlinarith only [form]
  have one : f=1 := by
    by_contra no
    obtain ⟨p,pr,hit⟩:=Nat.exists_prime_and_dvd no
    have pf:=Nat.le_of_dvd (show 0<f by omega) hit
    have pd : p∣d := product ▸ hit.mul_right _
    have high:=clean p pr pd
    omega
  apply off
  rw [eq,one]; decide


theorem prime_sieve {q : ℕ} (pr : q.Prime) (large : 53≤q) : ElevenOneSeed.Sieve (8*q) :=
  sieve (fun _ pp div=>((Nat.prime_dvd_prime_iff_eq pp pr).mp div) ▸ large)

def boundOnPrimes : Prop := ∃B : ℕ,∀q : ℕ,q.Prime → 53≤q → passes (8*q) → q≤B

def witness (a : ℕ) := 2^a*3^11*(∏p∈(ElevenUnitaryWitness.fixed∪candidate a),p)

theorem witness_of_pass {a : ℕ} (pos : 0<a) (yes : passes a) :
    Erdos1052.IsUnitaryPerfect (witness a) ∧ padicValNat 2 (witness a)=a ∧
      (witness a).factorization 3=11 ∧ ElevenUnitaryWitness.Repeated (witness a) ∧
      (witness a).primeFactors=insert 2 (insert 3 (ElevenUnitaryWitness.fixed∪candidate a)) := by
  obtain ⟨n,eq,rest⟩:=ElevenUnitaryWitness.normalized pos (candidate_support a) yes
  change n=witness a at eq
  rwa [←eq]

theorem existence_at_prime (structure19 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H1) {q : ℕ} (pr : q.Prime) (large : 53≤q) :
    passes (8*q) ↔ ∃n : ℕ,Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n=8*q ∧
      n.factorization 3=11 ∧ ElevenUnitaryWitness.Repeated n := by
  constructor
  · intro yes
    obtain ⟨actual,at2,at3,repeated,_⟩:=witness_of_pass (by omega : 0<8*q) yes
    exact ⟨_,actual,at2,at3,repeated⟩
  · rintro ⟨n,actual,at2,at3,repeated⟩
    obtain ⟨j,hj⟩:=pr.odd_of_ne_two (by omega)
    have got:=from_unitary structure19 actual repeated at3 (by omega) (by omega) (by rw [at2];exact prime_sieve pr large)
    simpa only [at2] using got.1

theorem conditional_parent (structure19 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H1) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 ↔ boundOnPrimes := by
  constructor
  · rintro ⟨A,cap⟩
    refine ⟨A/8,?_⟩
    intro q pr large yes
    obtain ⟨n,actual,at2,at3,rep⟩:=(existence_at_prime structure19 pr large).mp yes
    obtain ⟨j,hj⟩:=pr.odd_of_ne_two (by omega)
    have hi:=cap n actual rep at3 (by omega) (by omega) (by rw [at2];exact prime_sieve pr large)
    omega
  · rintro ⟨B,cap⟩
    refine ⟨8*(max B 52),?_⟩
    intro n actual rep at3 mod16 large free
    obtain ⟨yes,pr⟩:=from_unitary structure19 actual rep at3 mod16 large free
    by_cases big : 53≤padicValNat 2 n/8
    · have form : 8*(padicValNat 2 n/8)=padicValNat 2 n := by omega
      have limit:=cap _ pr big (by rwa [form])
      omega
    · omega

end OMA.ElevenWhole
#print axioms OMA.ElevenWhole.from_unitary
#print axioms OMA.ElevenWhole.existence_at_prime
#print axioms OMA.ElevenWhole.witness_of_pass
#print axioms OMA.ElevenWhole.conditional_parent
