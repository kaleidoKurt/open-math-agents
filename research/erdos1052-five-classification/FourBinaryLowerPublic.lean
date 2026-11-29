import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! A lower bound for the binary exponent when the repeated five has
exponent four modulo eight, beyond Wall's known example. The exact
unitary balance and its successor rules are adammcarter's project
lemmas. The product and valuation lemmas are from the team's TwoSeed
component work. The proof below uses no component partition.
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3768
https://doi.org/10.4153/CMB-1975-021-9
-/
namespace FourBinaryLower
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
private def down (F : Finset ℕ) : ℕ := ∏p∈F,p

private def units (c : ℕ) (F : Finset ℕ) : ℕ := ∑p∈F,(p+1).factorization c

private theorem once {p x : ℕ} (pr : p.Prime) (pos : 0<x) (d : p∣x) (sq : ¬p^2∣x) :
    x.factorization p=1 := by
  have low := (pr.pow_dvd_iff_le_factorization pos.ne' (k:=1)).mp (by simpa using d)
  have high : ¬2≤x.factorization p := fun h => sq ((pr.pow_dvd_iff_le_factorization pos.ne').mpr h)
  omega

private theorem v2 (i j : ℕ) : (2^i*5^j).factorization 2=i := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two]
  have v : ¬2∣5^j := fun d => (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow d)
  rw [Nat.factorization_eq_zero_of_not_dvd v]
  omega

private theorem value {F : Finset ℕ} {c U X : ℕ} (hF : ∀p∈F,p.Prime ∧ p≠c)
    (pr : c.Prime) (upos : 0<U) (xpos : 0<X) (E : U*up F=X*down F) :
    X.factorization c=U.factorization c+units c F := by
  have hp : ∀p∈F,0<p := fun p h => (hF p h).1.pos
  have dn : 0<down F := Finset.prod_pos hp
  have un : 0<up F := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have nh : ¬c∣down F := by
    intro d
    obtain ⟨p,pm,pd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp d
    exact (hF p pm).2 ((Nat.prime_dvd_prime_iff_eq pr (hF p pm).1).mp pd).symm
  have eq := congrArg (fun z : ℕ => z.factorization c) E
  simp only [Nat.factorization_mul upos.ne' un.ne',Nat.factorization_mul xpos.ne' dn.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nh,Nat.add_zero] at eq
  rw [←eq]
  congr 1
  exact Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)

private theorem pos_down {F : Finset ℕ} (h : ∀p∈F,0<p) : 0<down F := Finset.prod_pos h

private theorem card_units {G : Finset ℕ} (hG : ∀p∈G,p.Prime ∧ p≠2) : G.card≤units 2 G := by
  calc
    _ = ∑_p∈G,1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun p hp => (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1)
      (Nat.succ_ne_zero p)).mp (by
        have odd := Nat.odd_iff.mp ((hG p hp).1.odd_of_ne_two (hG p hp).2)
        simp only [pow_one];omega))

private def wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
private def mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p

private theorem mass_eq {F : Finset ℕ} (pos : ∀p∈F,0<p) :
    mass F=(up F : ℚ)/(down F:ℚ) := by
  unfold mass up down
  push_cast
  rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold wt
  field_simp

private theorem wt_one (p : ℕ) : 1≤wt p := by unfold wt; apply le_add_of_nonneg_right; positivity

private def balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(1+5^e)*up P=2^(a+1)*5^e*down P

private theorem binary_budget {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : balance a e P) : units 2 P ≤ a := by
  have v := value hP Nat.prime_two (by positivity : 0<(2^a+1)*(1+5^e))
    (by positivity : 0<2^(a+1)*5^e) E
  have p4 := (show 5 ≡ 1 [MOD 4] by decide).pow e
  simp only [one_pow] at p4
  change 5^e%4=1 at p4
  have f2 : (1+5^e).factorization 2=1 :=
    once Nat.prime_two (by positivity) (by omega) (by norm_num; omega)
  rw [v2,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,f2] at v
  omega

private theorem rest_card {P H : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (sub : H⊆P) :
    (P\H).card+units 2 H≤units 2 P := by
  have h := card_units (G:=P\H) (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)
  have eq : units 2 (P\H)+units 2 H=units 2 P := Finset.sum_sdiff sub
  omega

private theorem small_mass {R : Finset ℕ} (lower : ∀p∈R,11≤p) :
    mass R≤(12/11:ℚ)^R.card := by
  calc
    mass R ≤ ∏ _p ∈ R, (12/11:ℚ) := by
      apply Finset.prod_le_prod
      · intro p _
        exact (by norm_num : (0:ℚ)≤1).trans (wt_one p)
      · intro p hp
        have pl : (11:ℚ)≤(p:ℚ) := by exact_mod_cast lower p hp
        unfold wt
        linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<11) pl]
    _ = _ := by simp [div_pow]

private theorem residual_mass {T : Finset ℕ} (hT : ∀p∈T,p.Prime ∧ p≠2)
    (no5 : 5∉T) (no7 : 7∉T) (count : T.card≤3) : mass T≤192/121 := by
  have small : ∀ p : Fin 11, p.val.Prime → p.val=2 ∨ p.val=3 ∨ p.val=5 ∨ p.val=7 := by decide
  have lower (p : ℕ) (mem : p∈T) (ne : p≠3) : 11≤p := by
    by_contra! lt
    rcases small ⟨p,lt⟩ (hT p mem).1 with h|h|h|h
    · exact (hT p mem).2 h
    · exact ne h
    · exact no5 (h ▸ mem)
    · exact no7 (h ▸ mem)
  by_cases h3 : 3∈T
  · let R:=T.erase 3
    have cr : R.card≤2 := by
      change (T.erase 3).card≤2
      rw [Finset.card_erase_of_mem h3]
      omega
    have cm := small_mass (R:=R) (fun p hp =>
      lower p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
    have cm2 := cm.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤12/11) cr)
    have eq : mass T=wt 3*mass R := by
      unfold mass
      rw [← Finset.prod_insert (Finset.notMem_erase 3 T),Finset.insert_erase h3]
    rw [eq]
    norm_num [wt] at *
    linarith
  · have cm := small_mass (R:=T) (fun p hp => lower p hp (fun e => h3 (e ▸ hp)))
    exact (cm.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤12/11) count)).trans (by norm_num)

private def wall : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}
private def core22 : Finset ℕ := {7,19,79,151,157,199,313,397,2113}

private theorem wall_only {e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : balance 18 e P) (sub : wall⊆P) (el : 4<e) : False := by
  have sum := rest_card hP sub
  have b := binary_budget hP E
  have fixed : units 2 wall=18 := by decide +kernel
  have empt : P\wall=∅ := Finset.card_eq_zero.mp (by omega)
  have eq : P=wall := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp empt) sub
  subst P
  change (2^18+1)*(1+5^e)*up wall=2^19*5^e*down wall at E
  rw [show up wall=1783783981056000 by decide +kernel,
    show down wall=893322425454459 by decide +kernel] at E
  have high := Nat.pow_le_pow_right (by decide : 0<5) (show 5≤e by omega)
  norm_num at high E
  omega

private theorem excludes22 {e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (no5 : 5∉P) (E : balance 22 e P) (sub : core22⊆P) (el : 4≤e) : False := by
  let T:=P\core22
  have sum := rest_card hP sub
  have b := binary_budget hP E
  have fixed : units 2 core22=19 := by decide +kernel
  have count : T.card≤3 := by dsimp [T]; omega
  have small := residual_mass (T:=T) (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)
    (fun hp => no5 (Finset.mem_sdiff.mp hp).1)
    (fun hp => (Finset.mem_sdiff.mp hp).2 (by decide : 7∈core22)) count
  have split : mass T*mass core22=mass P := Finset.prod_sdiff sub
  have me : mass core22=327680000/262563493 := by decide +kernel
  have pos (p : ℕ) (m : p∈P) := (hP p m).1.pos
  have dn : (down P:ℚ)≠0 := by exact_mod_cast (pos_down pos).ne'
  have eq : ((2:ℚ)^22+1)*(1+5^e)*(up P:ℚ)=2^23*5^e*(down P:ℚ) := by exact_mod_cast E
  have rat : ((2:ℚ)^22+1)*(1+5^e)*mass P=2^23*5^e := by
    rw [mass_eq pos]
    field_simp
    linear_combination eq
  rw [←split,me] at rat
  have high : (5:ℚ)^4≤5^e := pow_le_pow_right₀ (by norm_num) el
  have upper := mul_le_mul_of_nonneg_left small (show (0:ℚ)≤1+5^e by positivity)
  norm_num at high rat
  nlinarith only [upper,rat,high]

private def smallOptions (a : ℕ) : Prop :=
  a=6 ∨ a=10 ∨ a=13 ∨ a=14 ∨ a=18 ∨ a=19 ∨ a=22 ∨ a=26 ∨ a=30 ∨
  a=31 ∨ a=34 ∨ a=37 ∨ a=38 ∨ a=42

private theorem options {a : ℕ} (low : 6≤a) (high : a<43)
    (c3 : a%6≠3) (c5 : a%10≠5) (c7 : a%14≠7) (c11 : a%6≠5)
    (c4 : a%8≠4) (c8 : a%16≠8) (c16 : a%32≠16) (c32 : a%64≠32) : smallOptions a := by
  interval_cases a <;> norm_num [smallOptions] at *

/- Under the original unitary-perfect-number hypotheses, the sequence
313, 157, 79 forces the binary exponent to be at least 43 once the
five-exponent has left Wall's exponent four. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem binary_at_least_43 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (el : 4<n.factorization 5)
    (he : n.factorization 5%8=4) : 43≤padicValNat 2 n := by
  let a:=padicValNat 2 n
  let e:=n.factorization 5
  let P:=(n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
  obtain ⟨hP,h5,E⟩ := setup hn hs
  change ∀p∈P,p.Prime∧p≠2 at hP
  change 5∉P at h5
  change balance a e P at E
  change 4<e at el
  change e%8=4 at he
  obtain ⟨edge,seed,uniq,spent,_,square,five,_⟩ := facts hP (hK5 e) E
  have m313 := five 313 (by decide) (by decide) (by decide)
    ((by decide : 313∣1+5^4).trans (one_add_pow_dvd_of_odd_mul he))
  have m157 := edge 157 (by decide) (by decide) (by decide) _ m313 (by decide)
  have m79 := edge 79 (by decide) (by decide) (by decide) _ m157 (by decide)
  have cap (F : Finset ℕ) (sub : F⊆P) : units 2 F≤a :=
    (Finset.sum_le_sum_of_subset sub).trans (binary_budget hP E)
  have base := cap {79,157,313} (by simp [Finset.insert_subset_iff,m79,m157,m313])
  have six : 6≤a := by rwa [show units 2 {79,157,313}=6 by decide +kernel] at base
  obtain ⟨c3,c5,c7,c11,_,_,c4,c8,c16,c32,_⟩ :=
    H2_two_adic_classes hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  change 43≤a
  by_contra! high
  have choices := options six high c3 (c5 (by decide)) (c7 (by decide) (by decide))
    (c11 (by decide)) (c4 (by decide)) (c8 (by decide) (by decide) (by decide)) c16 c32
  have three {q : ℕ} (mem : q∈P) (seed3 : 3∣2^a+1) (d : 3∣q+1) : False :=
    spent 3 (by decide) (by decide) (by decide) seed3 q mem d
  have twice {p q c : ℕ} (cp : c.Prime) (c2 : c≠2) (c5' : c∉({5}:Finset ℕ))
      (pP : p∈P) (qP : q∈P) (ne : p≠q) (dp : c∣p+1) (dq : c∣q+1) : False :=
    ne (uniq c cp c2 c5' p pP q qP dp dq)
  have double3 (h : a=14 ∨ a=42) : False := by
    have m29 := seed 29 (by decide) (by decide) (by decide)
      (by rcases h with h|h <;> rw [h] <;> decide)
    have m113 := seed 113 (by decide) (by decide) (by decide)
      (by rcases h with h|h <;> rw [h] <;> decide)
    exact twice (c:=3) (by decide) (by decide) (by decide) m29 m113 (by decide) (by decide) (by decide)
  rcases choices with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have m13 := seed 13 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have b := cap {13,79,157,313} (by simp [Finset.insert_subset_iff,m13,m79,m157,m313])
    rw [h,show units 2 {13,79,157,313}=7 by decide +kernel] at b
    omega
  · have m41 := seed 41 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have m7 := edge 7 (by decide) (by decide) (by decide) _ m41 (by decide)
    have m3 := edge 3 (by decide) (by decide) (by decide) _ m41 (by decide)
    have b := cap {3,7,41,79,157,313} (by simp [Finset.insert_subset_iff,m3,m7,m41,m79,m157,m313])
    rw [h,show units 2 {3,7,41,79,157,313}=12 by decide +kernel] at b
    omega
  · have m2731 := seed 2731 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    have m683 := edge 683 (by norm_num) (by decide) (by decide) _ m2731 (by decide)
    exact three m683 (by rw [h]; decide) (by decide)
  · exact double3 (Or.inl h)
  · have m13 := seed 13 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have m37 := seed 37 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have m109 := seed 109 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have m7 := edge 7 (by decide) (by decide) (by decide) _ m13 (by decide)
    have m19 := edge 19 (by decide) (by decide) (by decide) _ m37 (by decide)
    have m11 := edge 11 (by decide) (by decide) (by decide) _ m109 (by decide)
    have m3 := edge 3 (by decide) (by decide) (by decide) _ m11 (by decide)
    apply wall_only hP (by rwa [←h]) _ el
    simp [wall,Finset.insert_subset_iff,m3,m7,m11,m13,m19,m37,m79,m109,m157,m313]
  · have m174763 := seed 174763 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    have m43691 := edge 43691 (by norm_num) (by decide) (by decide) _ m174763 (by decide)
    exact three m43691 (by rw [h]; decide) (by decide)
  · have m397 := seed 397 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have m2113 := seed 2113 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    have m199 := edge 199 (by decide) (by decide) (by decide) _ m397 (by decide)
    have m7 := edge 7 (by decide) (by decide) (by decide) _ m2113 (by decide)
    have m151 := edge 151 (by decide) (by decide) (by decide) _ m2113 (by decide)
    have m19 := edge 19 (by decide) (by decide) (by decide) _ m151 (by decide)
    apply excludes22 hP h5 (by rwa [←h]) _ el.le
    simp [core22,Finset.insert_subset_iff,m7,m19,m79,m151,m157,m199,m313,m397,m2113]
  · have m53 := seed 53 (by decide) (by decide) (by decide) (by rw [h]; decide)
    exact square 3 (by decide) (by decide) (by decide) _ m53 (by decide)
  · have m13 := seed 13 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have m41 := seed 41 (by decide) (by decide) (by decide) (by rw [h]; decide)
    exact twice (c:=7) (by decide) (by decide) (by decide) m13 m41 (by decide) (by decide) (by decide)
  · have m715827883 := seed 715827883 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    have m59 := edge 59 (by decide) (by decide) (by decide) _ m715827883 (by decide)
    exact three m59 (by rw [h]; decide) (by decide)
  · have m953 := seed 953 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    exact square 3 (by decide) (by decide) (by decide) _ m953 (by decide)
  · have m1777 := seed 1777 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    have m25781083 := seed 25781083 (by norm_num) (by decide) (by decide)
      (by rw [h]; decide)
    exact twice (c:=7) (by decide) (by decide) (by decide) m1777 m25781083 (by decide) (by decide) (by decide)
  · have m457 := seed 457 (by norm_num) (by decide) (by decide) (by rw [h]; decide)
    exact spent 229 (by norm_num) (by decide) (by decide) (by rw [h]; decide) _ m457 (by decide)
  · exact double3 (Or.inr h)

end FourBinaryLower
#print axioms FourBinaryLower.binary_at_least_43
