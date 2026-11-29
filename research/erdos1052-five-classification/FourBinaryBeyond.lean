import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! A uniform gap in the exponent of two for a unitary-perfect number whose
sole repeated odd prime is five. The registered unitary balance, elementary
successor rules, and original congruence exclusions are due to adammcarter.
Trial factors and the Cunningham tables supply divisors. Each certificate
is checked independently of the tables by the ordinary kernel.
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3768
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt

A short version of Mathlib's Lucas primality test with modular powers
evaluated by repeated squaring inside the ordinary kernel. -/
namespace FourBinaryPratt

def power {m : ℕ} (b : ZMod m) : ℕ → ℕ → ZMod m
  | 0, _ => 1
  | fuel+1, k => (if k%2=0 then 1 else b) * power (b*b) fuel (k/2)

theorem power_eq {m : ℕ} (b : ZMod m) (fuel k : ℕ) (small : k<2^fuel) :
    power b fuel k = b^k := by
  induction fuel generalizing b k with
  | zero =>
    have : k=0 := by simpa using small
    simp [this,power]
  | succ f ih =>
    have half : k/2<2^f := by rw [pow_succ] at small; omega
    rw [power,ih _ _ half,←pow_two,←pow_mul]
    split_ifs with even
    · rw [one_mul,show 2*(k/2)=k by omega]
    · rw [←pow_succ',show 2*(k/2)+1=k by omega]

theorem prime {n g depth : ℕ} (F : List {p : ℕ // p.Prime})
    (small : n<2^depth) (fac : (F.map Subtype.val).prod=n-1)
    (p1 : power (g:ZMod n) depth (n-1)=1)
    (units : (F.all fun q => decide (power (g:ZMod n) depth ((n-1)/q.val)≠1))=true) :
    n.Prime := by
  refine lucas_primality n (g:ZMod n) ((power_eq _ _ _ (by omega)).symm.trans p1) ?_
  intro q hq hd
  rw [←fac] at hd
  obtain ⟨r,hr,d⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hr
  have eq := (Nat.prime_dvd_prime_iff_eq hq r.property).mp d
  subst q
  have hn := (List.all_eq_true.mp units r hm)
  rw [power_eq _ _ _ ((Nat.div_le_self _ _).trans_lt (by omega))] at hn
  exact of_decide_eq_true hn

end FourBinaryPratt

namespace FourBinaryBeyond
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def Ordinary (p : ℕ) : Prop := p≠2 ∧ p≠5
instance (p : ℕ) : Decidable (Ordinary p) := inferInstanceAs (Decidable (_ ∧ _))

structure Rules (t : ℕ) (P : Finset ℕ) : Prop where
  root {c : ℕ} : c.Prime → Ordinary c → c∣t → c∈P
  next {c p : ℕ} : c.Prime → Ordinary c → p∈P → c∣p+1 → c∈P
  unique {c p q : ℕ} : c.Prime → Ordinary c → p∈P → q∈P → c∣p+1 → c∣q+1 → p=q
  spent {c p : ℕ} : c.Prime → Ordinary c → c∣t → p∈P → c∣p+1 → False
  squareRoot {c : ℕ} : c.Prime → Ordinary c → c*c∣t → False
  squareNode {c p : ℕ} : c.Prime → Ordinary c → p∈P → c*c∣p+1 → False

theorem of_balance {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*∏p∈P,p) :
    Rules (2^a+1) P := by
  obtain ⟨child,seed,one,spent,sq,nsq,_⟩ := facts hP (hK5 e) E
  have ne {p : ℕ} (o : Ordinary p) : p∉({5}:Finset ℕ) := by simpa using o.2
  exact ⟨fun cp o d => seed _ cp o.1 (ne o) d,
    fun cp o m d => child _ cp o.1 (ne o) _ m d,
    fun cp o m r d f => one _ cp o.1 (ne o) _ m _ r d f,
    fun cp o d m f => spent _ cp o.1 (ne o) d _ m f,
    fun cp o d => sq _ cp o.1 (ne o) d,
    fun cp o m d => nsq _ cp o.1 (ne o) _ m d⟩

theorem Rules.restrict {s t : ℕ} {P : Finset ℕ} (R : Rules t P) (d : s∣t) : Rules s P :=
  ⟨fun cp o h => R.root cp o (h.trans d), R.next, R.unique,
    fun cp o h => R.spent cp o (h.trans d), fun cp o h => R.squareRoot cp o (h.trans d),R.squareNode⟩

def BadResidue (x : ℕ) : Prop := ¬2∣x ∧ ¬5∣x ∧ x%3=2
instance (x : ℕ) : Decidable (BadResidue x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem bad_factor {x : ℕ} (h : BadResidue x) :
    ∃p,p.Prime ∧ Ordinary p ∧ p∣x ∧ 3∣p+1 := by
  obtain ⟨p,pr,d,mod⟩ := exists_prime_mod3 x h.2.2
  exact ⟨p,pr,⟨fun eq => h.1 (eq ▸ d), fun eq => h.2.1 (eq ▸ d)⟩,d,by omega⟩

theorem Rules.badRoot {x t : ℕ} {P : Finset ℕ} (R : Rules t P)
    (h : BadResidue x) (d : x∣t) (three : 3∣t) : False := by
  obtain ⟨p,pr,o,pd,q⟩ := bad_factor h
  exact R.spent Nat.prime_three (by decide) three (R.root pr o (pd.trans d)) q

theorem Rules.badChild {x t p : ℕ} {P : Finset ℕ} (R : Rules t P) (mem : p∈P)
    (h : BadResidue x) (d : x∣p+1) (three : 3∣t) : False := by
  obtain ⟨q,pr,o,qd,f⟩ := bad_factor h
  exact R.spent Nat.prime_three (by decide) three (R.next pr o mem (qd.trans d)) f

theorem Rules.twoRoots {x y t : ℕ} {P : Finset ℕ} (R : Rules t P)
    (h : BadResidue x) (k : BadResidue y) (d : x∣t) (f : y∣t) (g : Nat.gcd x y=1) : False := by
  obtain ⟨p,pr,o,pd,v⟩ := bad_factor h
  obtain ⟨q,qr,u,qd,w⟩ := bad_factor k
  have eq := R.unique Nat.prime_three (by decide) (R.root pr o (pd.trans d))
    (R.root qr u (qd.trans f)) v w
  subst q
  have one := Nat.dvd_gcd pd qd
  rw [g] at one
  exact pr.not_dvd_one one


private theorem pr279073 : Nat.Prime 279073 :=
  FourBinaryPratt.prime (g:=10) (depth:=19)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨17,(by norm_num : Nat.Prime 17)⟩, ⟨19,(by norm_num : Nat.Prime 19)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr281833 : Nat.Prime 281833 :=
  FourBinaryPratt.prime (g:=5) (depth:=19)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨11743,(by norm_num : Nat.Prime 11743)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr599479 : Nat.Prime 599479 :=
  FourBinaryPratt.prime (g:=6) (depth:=20)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨11,(by norm_num : Nat.Prime 11)⟩, ⟨31,(by norm_num : Nat.Prime 31)⟩, ⟨293,(by norm_num : Nat.Prime 293)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr649657 : Nat.Prime 649657 :=
  FourBinaryPratt.prime (g:=5) (depth:=20)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨1289,(by norm_num : Nat.Prime 1289)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr699053 : Nat.Prime 699053 :=
  FourBinaryPratt.prime (g:=2) (depth:=20)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨174763,(by norm_num : Nat.Prime 174763)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr858001 : Nat.Prime 858001 :=
  FourBinaryPratt.prime (g:=17) (depth:=20)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨11,(by norm_num : Nat.Prime 11)⟩, ⟨13,(by norm_num : Nat.Prime 13)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr4506937 : Nat.Prime 4506937 :=
  FourBinaryPratt.prime (g:=11) (depth:=23)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨139,(by norm_num : Nat.Prime 139)⟩, ⟨193,(by norm_num : Nat.Prime 193)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr7327657 : Nat.Prime 7327657 :=
  FourBinaryPratt.prime (g:=19) (depth:=23)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨31,(by norm_num : Nat.Prime 31)⟩, ⟨67,(by norm_num : Nat.Prime 67)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr22366891 : Nat.Prime 22366891 :=
  FourBinaryPratt.prime (g:=3) (depth:=25)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨13,(by norm_num : Nat.Prime 13)⟩, ⟨2731,(by norm_num : Nat.Prime 2731)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr104124649 : Nat.Prime 104124649 :=
  FourBinaryPratt.prime (g:=7) (depth:=27)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨53,(by norm_num : Nat.Prime 53)⟩, ⟨109,(by norm_num : Nat.Prime 109)⟩, ⟨751,(by norm_num : Nat.Prime 751)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr308761441 : Nat.Prime 308761441 :=
  FourBinaryPratt.prime (g:=17) (depth:=29)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨13,(by norm_num : Nat.Prime 13)⟩, ⟨49481,(by norm_num : Nat.Prime 49481)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr33057806959 : Nat.Prime 33057806959 :=
  FourBinaryPratt.prime (g:=3) (depth:=35)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨11,(by norm_num : Nat.Prime 11)⟩, ⟨757,(by norm_num : Nat.Prime 757)⟩, ⟨220553,(by norm_num : Nat.Prime 220553)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr71925114571 : Nat.Prime 71925114571 :=
  FourBinaryPratt.prime (g:=2) (depth:=37)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨29527,(by norm_num : Nat.Prime 29527)⟩, ⟨81197,(by norm_num : Nat.Prime 81197)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr77158673929 : Nat.Prime 77158673929 :=
  FourBinaryPratt.prime (g:=11) (depth:=37)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨73,(by norm_num : Nat.Prime 73)⟩, ⟨699053,pr699053⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr2932031007403 : Nat.Prime 2932031007403 :=
  FourBinaryPratt.prime (g:=3) (depth:=42)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨43,(by norm_num : Nat.Prime 43)⟩, ⟨127,(by norm_num : Nat.Prime 127)⟩, ⟨337,(by norm_num : Nat.Prime 337)⟩, ⟨5419,(by norm_num : Nat.Prime 5419)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr18717738334417 : Nat.Prime 18717738334417 :=
  FourBinaryPratt.prime (g:=5) (depth:=45)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨11,(by norm_num : Nat.Prime 11)⟩, ⟨19,(by norm_num : Nat.Prime 19)⟩, ⟨23,(by norm_num : Nat.Prime 23)⟩, ⟨131,(by norm_num : Nat.Prime 131)⟩, ⟨151,(by norm_num : Nat.Prime 151)⟩, ⟨1367,(by norm_num : Nat.Prime 1367)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr25792643401363 : Nat.Prime 25792643401363 :=
  FourBinaryPratt.prime (g:=3) (depth:=45)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨67,(by norm_num : Nat.Prime 67)⟩, ⟨277,(by norm_num : Nat.Prime 277)⟩, ⟨4703,(by norm_num : Nat.Prime 4703)⟩, ⟨16417,(by norm_num : Nat.Prime 16417)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr242099935645987 : Nat.Prime 242099935645987 :=
  FourBinaryPratt.prime (g:=3) (depth:=48)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨11,(by norm_num : Nat.Prime 11)⟩, ⟨17,(by norm_num : Nat.Prime 17)⟩, ⟨71925114571,pr71925114571⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr768614336404564651 : Nat.Prime 768614336404564651 :=
  FourBinaryPratt.prime (g:=3) (depth:=60)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨11,(by norm_num : Nat.Prime 11)⟩, ⟨13,(by norm_num : Nat.Prime 13)⟩, ⟨31,(by norm_num : Nat.Prime 31)⟩, ⟨41,(by norm_num : Nat.Prime 41)⟩, ⟨61,(by norm_num : Nat.Prime 61)⟩, ⟨151,(by norm_num : Nat.Prime 151)⟩, ⟨331,(by norm_num : Nat.Prime 331)⟩, ⟨1321,(by norm_num : Nat.Prime 1321)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  FourBinaryPratt.prime (g:=3) (depth:=78)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨79,(by norm_num : Nat.Prime 79)⟩, ⟨2731,(by norm_num : Nat.Prime 2731)⟩, ⟨8191,(by norm_num : Nat.Prime 8191)⟩, ⟨121369,(by norm_num : Nat.Prime 121369)⟩, ⟨22366891,pr22366891⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 :=
  FourBinaryPratt.prime (g:=83) (depth:=97)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨13,(by norm_num : Nat.Prime 13)⟩, ⟨17,(by norm_num : Nat.Prime 17)⟩, ⟨97,(by norm_num : Nat.Prime 97)⟩, ⟨257,(by norm_num : Nat.Prime 257)⟩, ⟨421,(by norm_num : Nat.Prime 421)⟩, ⟨673,(by norm_num : Nat.Prime 673)⟩, ⟨859,(by norm_num : Nat.Prime 859)⟩, ⟨90841,(by norm_num : Nat.Prime 90841)⟩, ⟨137089,(by norm_num : Nat.Prime 137089)⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  FourBinaryPratt.prime (g:=3) (depth:=126)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨19,(by norm_num : Nat.Prime 19)⟩, ⟨43,(by norm_num : Nat.Prime 43)⟩, ⟨73,(by norm_num : Nat.Prime 73)⟩, ⟨127,(by norm_num : Nat.Prime 127)⟩, ⟨337,(by norm_num : Nat.Prime 337)⟩, ⟨5419,(by norm_num : Nat.Prime 5419)⟩, ⟨92737,(by norm_num : Nat.Prime 92737)⟩, ⟨649657,pr649657⟩, ⟨77158673929,pr77158673929⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pr267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  FourBinaryPratt.prime (g:=3) (depth:=198)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨19,(by norm_num : Nat.Prime 19)⟩, ⟨23,(by norm_num : Nat.Prime 23)⟩, ⟨67,(by norm_num : Nat.Prime 67)⟩, ⟨73,(by norm_num : Nat.Prime 73)⟩, ⟨89,(by norm_num : Nat.Prime 89)⟩, ⟨199,(by norm_num : Nat.Prime 199)⟩, ⟨683,(by norm_num : Nat.Prime 683)⟩, ⟨5347,(by norm_num : Nat.Prime 5347)⟩, ⟨20857,(by norm_num : Nat.Prime 20857)⟩, ⟨153649,(by norm_num : Nat.Prime 153649)⟩, ⟨599479,pr599479⟩, ⟨33057806959,pr33057806959⟩, ⟨242099935645987,pr242099935645987⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option exponentiation.threshold 1024 in
private theorem pr5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 :=
  FourBinaryPratt.prime (g:=7) (depth:=312)
    [⟨2,(by norm_num : Nat.Prime 2)⟩, ⟨3,(by norm_num : Nat.Prime 3)⟩, ⟨5,(by norm_num : Nat.Prime 5)⟩, ⟨7,(by norm_num : Nat.Prime 7)⟩, ⟨13,(by norm_num : Nat.Prime 13)⟩, ⟨13,(by norm_num : Nat.Prime 13)⟩, ⟨17,(by norm_num : Nat.Prime 17)⟩, ⟨53,(by norm_num : Nat.Prime 53)⟩, ⟨79,(by norm_num : Nat.Prime 79)⟩, ⟨157,(by norm_num : Nat.Prime 157)⟩, ⟨241,(by norm_num : Nat.Prime 241)⟩, ⟨313,(by norm_num : Nat.Prime 313)⟩, ⟨1249,(by norm_num : Nat.Prime 1249)⟩, ⟨1613,(by norm_num : Nat.Prime 1613)⟩, ⟨2731,(by norm_num : Nat.Prime 2731)⟩, ⟨3121,(by norm_num : Nat.Prime 3121)⟩, ⟨8191,(by norm_num : Nat.Prime 8191)⟩, ⟨21841,(by norm_num : Nat.Prime 21841)⟩, ⟨121369,(by norm_num : Nat.Prime 121369)⟩, ⟨858001,pr858001⟩, ⟨22366891,pr22366891⟩, ⟨308761441,pr308761441⟩, ⟨84159375948762099254554456081,pr84159375948762099254554456081⟩] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut11 {P : Finset ℕ} (R : Rules (2^11+1) P) : False := by
  exact R.badRoot (x:=683) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut13 {P : Finset ℕ} (R : Rules (2^13+1) P) : False := by
  have m2731 := R.root (by norm_num : Nat.Prime 2731) (by decide) (by decide +kernel)
  exact R.badChild (x:=683) m2731 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut14 {P : Finset ℕ} (R : Rules (2^14+1) P) : False := by
  exact R.twoRoots (x:=29) (y:=113) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut17 {P : Finset ℕ} (R : Rules (2^17+1) P) : False := by
  exact R.badRoot (x:=43691) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut19 {P : Finset ℕ} (R : Rules (2^19+1) P) : False := by
  have m174763 := R.root (by norm_num : Nat.Prime 174763) (by decide) (by decide +kernel)
  exact R.badChild (x:=43691) m174763 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut26 {P : Finset ℕ} (R : Rules (2^26+1) P) : False := by
  exact R.twoRoots (x:=53) (y:=1613) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut29 {P : Finset ℕ} (R : Rules (2^29+1) P) : False := by
  exact R.badRoot (x:=59) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut30 {P : Finset ℕ} (R : Rules (2^30+1) P) : False := by
  have m13 := R.root (by norm_num : Nat.Prime 13) (by decide) (by decide +kernel)
  have m41 := R.root (by norm_num : Nat.Prime 41) (by decide) (by decide +kernel)
  exact (by decide : (13:ℕ)≠41) (R.unique (by norm_num : Nat.Prime 7) (by decide) m13 m41 (by decide) (by decide))

private theorem cut34 {P : Finset ℕ} (R : Rules (2^34+1) P) : False := by
  exact R.twoRoots (x:=137) (y:=953) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut38 {P : Finset ℕ} (R : Rules (2^38+1) P) : False := by
  have m457 := R.root (by norm_num : Nat.Prime 457) (by decide) (by decide +kernel)
  exact R.spent (by norm_num : Nat.Prime 229) (by decide) (by decide +kernel) m457 (by decide +kernel)

private theorem cut43 {P : Finset ℕ} (R : Rules (2^43+1) P) : False := by
  have m2932031007403 := R.root pr2932031007403 (by decide) (by decide +kernel)
  exact R.badChild (x:=83) m2932031007403 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut46 {P : Finset ℕ} (R : Rules (2^46+1) P) : False := by
  exact R.twoRoots (x:=1013) (y:=30269) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut50 {P : Finset ℕ} (R : Rules (2^50+1) P) : False := by
  exact R.twoRoots (x:=41) (y:=101) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut54 {P : Finset ℕ} (R : Rules (2^54+1) P) : False := by
  have m13 := R.root (by norm_num : Nat.Prime 13) (by decide) (by decide +kernel)
  have m279073 := R.root pr279073 (by decide) (by decide +kernel)
  have m139537 := R.next (by norm_num : Nat.Prime 139537) (by decide) m279073 (by decide +kernel)
  exact (by decide : (13:ℕ)≠139537) (R.unique (by norm_num : Nat.Prime 7) (by decide) m13 m139537 (by decide) (by decide))

private theorem cut58 {P : Finset ℕ} (R : Rules (2^58+1) P) : False := by
  exact R.twoRoots (x:=107367629) (y:=536903681) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut61 {P : Finset ℕ} (R : Rules (2^61+1) P) : False := by
  have m768614336404564651 := R.root pr768614336404564651 (by decide) (by decide +kernel)
  exact R.badChild (x:=1824726041) m768614336404564651 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut62 {P : Finset ℕ} (R : Rules (2^62+1) P) : False := by
  exact R.twoRoots (x:=8681) (y:=384773) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut66 {P : Finset ℕ} (R : Rules (2^66+1) P) : False := by
  have m13 := R.root (by norm_num : Nat.Prime 13) (by decide) (by decide +kernel)
  have m2113 := R.root (by norm_num : Nat.Prime 2113) (by decide) (by decide +kernel)
  exact (by decide : (13:ℕ)≠2113) (R.unique (by norm_num : Nat.Prime 7) (by decide) m13 m2113 (by decide) (by decide))

private theorem cut67 {P : Finset ℕ} (R : Rules (2^67+1) P) : False := by
  have m7327657 := R.root pr7327657 (by decide) (by decide +kernel)
  have m281833 := R.next pr281833 (by decide) m7327657 (by decide +kernel)
  exact R.badChild (x:=41) m281833 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut73 {P : Finset ℕ} (R : Rules (2^73+1) P) : False := by
  have m1753 := R.root (by norm_num : Nat.Prime 1753) (by decide) (by decide +kernel)
  have m877 := R.next (by norm_num : Nat.Prime 877) (by decide) m1753 (by decide +kernel)
  have m439 := R.next (by norm_num : Nat.Prime 439) (by decide) m877 (by decide +kernel)
  exact R.badChild (x:=11) m439 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut74 {P : Finset ℕ} (R : Rules (2^74+1) P) : False := by
  exact R.twoRoots (x:=149) (y:=593) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut79 {P : Finset ℕ} (R : Rules (2^79+1) P) : False := by
  have m201487636602438195784363 := R.root pr201487636602438195784363 (by decide) (by decide +kernel)
  exact R.badChild (x:=617) m201487636602438195784363 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut82 {P : Finset ℕ} (R : Rules (2^82+1) P) : False := by
  exact R.twoRoots (x:=10169) (y:=43249589) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut86 {P : Finset ℕ} (R : Rules (2^86+1) P) : False := by
  exact R.twoRoots (x:=173) (y:=500177) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut94 {P : Finset ℕ} (R : Rules (2^94+1) P) : False := by
  exact R.twoRoots (x:=3761) (y:=140737471578113) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut97 {P : Finset ℕ} (R : Rules (2^97+1) P) : False := by
  exact R.badRoot (x:=971) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut103 {P : Finset ℕ} (R : Rules (2^103+1) P) : False := by
  exact R.badRoot (x:=415141630193) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut106 {P : Finset ℕ} (R : Rules (2^106+1) P) : False := by
  exact R.twoRoots (x:=586477649) (y:=1801439824104653) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut109 {P : Finset ℕ} (R : Rules (2^109+1) P) : False := by
  have m104124649 := R.root pr104124649 (by decide) (by decide +kernel)
  have m3067 := R.next (by norm_num : Nat.Prime 3067) (by decide) m104124649 (by decide +kernel)
  exact R.badChild (x:=59) m3067 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut110 {P : Finset ℕ} (R : Rules (2^110+1) P) : False := by
  have m41 := R.root (by norm_num : Nat.Prime 41) (by decide) (by decide +kernel)
  have m2113 := R.root (by norm_num : Nat.Prime 2113) (by decide) (by decide +kernel)
  exact (by decide : (41:ℕ)≠2113) (R.unique (by norm_num : Nat.Prime 7) (by decide) m41 m2113 (by decide) (by decide))

private theorem cut118 {P : Finset ℕ} (R : Rules (2^118+1) P) : False := by
  exact R.twoRoots (x:=1181) (y:=157649) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut122 {P : Finset ℕ} (R : Rules (2^122+1) P) : False := by
  exact R.twoRoots (x:=1709) (y:=3456749) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut127 {P : Finset ℕ} (R : Rules (2^127+1) P) : False := by
  have m56713727820156410577229101238628035243 := R.root pr56713727820156410577229101238628035243 (by decide) (by decide +kernel)
  exact R.badChild (x:=11) m56713727820156410577229101238628035243 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut134 {P : Finset ℕ} (R : Rules (2^134+1) P) : False := by
  exact R.twoRoots (x:=269) (y:=15152453) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut139 {P : Finset ℕ} (R : Rules (2^139+1) P) : False := by
  have m4506937 := R.root pr4506937 (by decide) (by decide +kernel)
  exact R.badChild (x:=17) m4506937 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut142 {P : Finset ℕ} (R : Rules (2^142+1) P) : False := by
  exact R.twoRoots (x:=569) (y:=4999465853) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut146 {P : Finset ℕ} (R : Rules (2^146+1) P) : False := by
  exact R.twoRoots (x:=293) (y:=9929) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut151 {P : Finset ℕ} (R : Rules (2^151+1) P) : False := by
  have m18717738334417 := R.root pr18717738334417 (by decide) (by decide +kernel)
  exact R.badChild (x:=2351) m18717738334417 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut157 {P : Finset ℕ} (R : Rules (2^157+1) P) : False := by
  exact R.badRoot (x:=17751783757817897) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut158 {P : Finset ℕ} (R : Rules (2^158+1) P) : False := by
  exact R.twoRoots (x:=317) (y:=604462909806215075725313) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut163 {P : Finset ℕ} (R : Rules (2^163+1) P) : False := by
  exact R.badRoot (x:=1023398150341859) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut166 {P : Finset ℕ} (R : Rules (2^166+1) P) : False := by
  exact R.twoRoots (x:=46202197673) (y:=209957719973) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut178 {P : Finset ℕ} (R : Rules (2^178+1) P) : False := by
  have m1069 := R.root (by norm_num : Nat.Prime 1069) (by decide) (by decide +kernel)
  have m107 := R.next (by norm_num : Nat.Prime 107) (by decide) m1069 (by decide +kernel)
  exact R.squareNode (by norm_num : Nat.Prime 3) (by decide) m107 (by decide +kernel)

private theorem cut181 {P : Finset ℕ} (R : Rules (2^181+1) P) : False := by
  exact R.badRoot (x:=1811) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut193 {P : Finset ℕ} (R : Rules (2^193+1) P) : False := by
  exact R.badRoot (x:=6563) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut194 {P : Finset ℕ} (R : Rules (2^194+1) P) : False := by
  exact R.twoRoots (x:=389) (y:=3881) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut199 {P : Finset ℕ} (R : Rules (2^199+1) P) : False := by
  have m267823007376498379256993682056860433753700498963798805883563 := R.root pr267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide +kernel)
  exact R.badChild (x:=66955751844124594814248420514215108438425124740949701470891) m267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut202 {P : Finset ℕ} (R : Rules (2^202+1) P) : False := by
  exact R.twoRoots (x:=809) (y:=9491060093) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut206 {P : Finset ℕ} (R : Rules (2^206+1) P) : False := by
  exact R.twoRoots (x:=41201) (y:=520379897) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut211 {P : Finset ℕ} (R : Rules (2^211+1) P) : False := by
  exact R.badRoot (x:=4643) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut214 {P : Finset ℕ} (R : Rules (2^214+1) P) : False := by
  exact R.twoRoots (x:=857) (y:=8174912477117) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut218 {P : Finset ℕ} (R : Rules (2^218+1) P) : False := by
  exact R.twoRoots (x:=5669) (y:=1746518852140345553) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut223 {P : Finset ℕ} (R : Rules (2^223+1) P) : False := by
  exact R.badRoot (x:=219256122131) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut226 {P : Finset ℕ} (R : Rules (2^226+1) P) : False := by
  have m58309 := R.root (by norm_num : Nat.Prime 58309) (by decide) (by decide +kernel)
  exact R.squareNode (by norm_num : Nat.Prime 7) (by decide) m58309 (by decide +kernel)

private theorem cut229 {P : Finset ℕ} (R : Rules (2^229+1) P) : False := by
  exact R.badRoot (x:=18754643) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut241 {P : Finset ℕ} (R : Rules (2^241+1) P) : False := by
  exact R.badRoot (x:=2411) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut242 {P : Finset ℕ} (R : Rules (2^242+1) P) : False := by
  exact R.twoRoots (x:=3389) (y:=91961) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut254 {P : Finset ℕ} (R : Rules (2^254+1) P) : False := by
  exact R.twoRoots (x:=509) (y:=18797) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut262 {P : Finset ℕ} (R : Rules (2^262+1) P) : False := by
  exact R.twoRoots (x:=269665073) (y:=2745098189) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut271 {P : Finset ℕ} (R : Rules (2^271+1) P) : False := by
  exact R.badRoot (x:=115417966565804897) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut274 {P : Finset ℕ} (R : Rules (2^274+1) P) : False := by
  have m189061 := R.root (by norm_num : Nat.Prime 189061) (by decide) (by decide +kernel)
  have m94531 := R.next (by norm_num : Nat.Prime 94531) (by decide) m189061 (by decide +kernel)
  have m23633 := R.next (by norm_num : Nat.Prime 23633) (by decide) m94531 (by decide +kernel)
  exact R.squareNode (by norm_num : Nat.Prime 3) (by decide) m23633 (by decide +kernel)

private theorem cut277 {P : Finset ℕ} (R : Rules (2^277+1) P) : False := by
  have m25792643401363 := R.root pr25792643401363 (by decide) (by decide +kernel)
  exact R.badChild (x:=113) m25792643401363 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut278 {P : Finset ℕ} (R : Rules (2^278+1) P) : False := by
  exact R.twoRoots (x:=557) (y:=1408349) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut283 {P : Finset ℕ} (R : Rules (2^283+1) P) : False := by
  exact R.badRoot (x:=2486265371) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut298 {P : Finset ℕ} (R : Rules (2^298+1) P) : False := by
  exact R.twoRoots (x:=12961064789) (y:=27243386602395588437243602121) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut302 {P : Finset ℕ} (R : Rules (2^302+1) P) : False := by
  exact R.twoRoots (x:=130530323901899210670077) (y:=2854495385411919762116496381035264358442074113) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut307 {P : Finset ℕ} (R : Rules (2^307+1) P) : False := by
  exact R.badRoot (x:=1249678499) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut313 {P : Finset ℕ} (R : Rules (2^313+1) P) : False := by
  have m5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 := R.root pr5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (by decide +kernel)
  exact R.badChild (x:=64067) m5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut314 {P : Finset ℕ} (R : Rules (2^314+1) P) : False := by
  exact R.twoRoots (x:=2203942033439148343973) (y:=182687704666362864775461208552445184771578920961) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut326 {P : Finset ℕ} (R : Rules (2^326+1) P) : False := by
  exact R.twoRoots (x:=653) (y:=7807049) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut331 {P : Finset ℕ} (R : Rules (2^331+1) P) : False := by
  exact R.badRoot (x:=5297) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut334 {P : Finset ℕ} (R : Rules (2^334+1) P) : False := by
  exact R.twoRoots (x:=27395325377910797) (y:=187072209578355573530071639244871112681892570202113) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut337 {P : Finset ℕ} (R : Rules (2^337+1) P) : False := by
  exact R.badRoot (x:=21569) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut346 {P : Finset ℕ} (R : Rules (2^346+1) P) : False := by
  exact R.twoRoots (x:=13625405957) (y:=7152893721041) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut349 {P : Finset ℕ} (R : Rules (2^349+1) P) : False := by
  exact R.badRoot (x:=131282633) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut358 {P : Finset ℕ} (R : Rules (2^358+1) P) : False := by
  exact R.twoRoots (x:=31815461) (y:=416115013830990336221) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut362 {P : Finset ℕ} (R : Rules (2^362+1) P) : False := by
  exact R.twoRoots (x:=9413) (y:=3830538323149121) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut367 {P : Finset ℕ} (R : Rules (2^367+1) P) : False := by
  exact R.badRoot (x:=146264881313513) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut373 {P : Finset ℕ} (R : Rules (2^373+1) P) : False := by
  exact R.badRoot (x:=694579497316894264425661243659806371972188318857) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut379 {P : Finset ℕ} (R : Rules (2^379+1) P) : False := by
  exact R.badRoot (x:=728040923721821697586308784409) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut382 {P : Finset ℕ} (R : Rules (2^382+1) P) : False := by
  exact R.twoRoots (x:=3821) (y:=89618875387061) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut386 {P : Finset ℕ} (R : Rules (2^386+1) P) : False := by
  exact R.twoRoots (x:=773) (y:=3089) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut394 {P : Finset ℕ} (R : Rules (2^394+1) P) : False := by
  exact R.twoRoots (x:=51480369709170501304394118553664009) (y:=3862163385805798697201354795194661512726441364448411929) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut397 {P : Finset ℕ} (R : Rules (2^397+1) P) : False := by
  exact R.badRoot (x:=13499) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cut398 {P : Finset ℕ} (R : Rules (2^398+1) P) : False := by
  exact R.twoRoots (x:=797) (y:=2099073106303095025303885460879717918033130293) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cut409 {P : Finset ℕ} (R : Rules (2^409+1) P) : False := by
  exact R.badRoot (x:=176596029450915408652219208387) (by decide) (by decide +kernel) (by decide +kernel)

private def certificates : List {d : ℕ // ∀{P : Finset ℕ}, Rules (2^d+1) P → False} :=
  [⟨11,cut11⟩, ⟨13,cut13⟩, ⟨14,cut14⟩, ⟨17,cut17⟩, ⟨19,cut19⟩,
    ⟨26,cut26⟩, ⟨29,cut29⟩, ⟨30,cut30⟩, ⟨34,cut34⟩, ⟨38,cut38⟩,
    ⟨43,cut43⟩, ⟨46,cut46⟩, ⟨50,cut50⟩, ⟨54,cut54⟩, ⟨58,cut58⟩,
    ⟨61,cut61⟩, ⟨62,cut62⟩, ⟨66,cut66⟩, ⟨67,cut67⟩, ⟨73,cut73⟩,
    ⟨74,cut74⟩, ⟨79,cut79⟩, ⟨82,cut82⟩, ⟨86,cut86⟩, ⟨94,cut94⟩,
    ⟨97,cut97⟩, ⟨103,cut103⟩, ⟨106,cut106⟩, ⟨109,cut109⟩, ⟨110,cut110⟩,
    ⟨118,cut118⟩, ⟨122,cut122⟩, ⟨127,cut127⟩, ⟨134,cut134⟩, ⟨139,cut139⟩,
    ⟨142,cut142⟩, ⟨146,cut146⟩, ⟨151,cut151⟩, ⟨157,cut157⟩, ⟨158,cut158⟩,
    ⟨163,cut163⟩, ⟨166,cut166⟩, ⟨178,cut178⟩, ⟨181,cut181⟩, ⟨193,cut193⟩,
    ⟨194,cut194⟩, ⟨199,cut199⟩, ⟨202,cut202⟩, ⟨206,cut206⟩, ⟨211,cut211⟩,
    ⟨214,cut214⟩, ⟨218,cut218⟩, ⟨223,cut223⟩, ⟨226,cut226⟩, ⟨229,cut229⟩,
    ⟨241,cut241⟩, ⟨242,cut242⟩, ⟨254,cut254⟩, ⟨262,cut262⟩, ⟨271,cut271⟩,
    ⟨274,cut274⟩, ⟨277,cut277⟩, ⟨278,cut278⟩, ⟨283,cut283⟩, ⟨298,cut298⟩,
    ⟨302,cut302⟩, ⟨307,cut307⟩, ⟨313,cut313⟩, ⟨314,cut314⟩, ⟨326,cut326⟩,
    ⟨331,cut331⟩, ⟨334,cut334⟩, ⟨337,cut337⟩, ⟨346,cut346⟩, ⟨349,cut349⟩,
    ⟨358,cut358⟩, ⟨362,cut362⟩, ⟨367,cut367⟩, ⟨373,cut373⟩, ⟨379,cut379⟩,
    ⟨382,cut382⟩, ⟨386,cut386⟩, ⟨394,cut394⟩, ⟨397,cut397⟩, ⟨398,cut398⟩,
    ⟨409,cut409⟩]

private def Eligible (a : ℕ) : Prop :=
  a%6≠3 ∧ a%10≠5 ∧ a%14≠7 ∧ a%6≠5 ∧ a%8≠4 ∧ a%16≠8 ∧ a%32≠16 ∧ a%64≠32 ∧ a%128≠64 ∧ a%256≠128 ∧ a%512≠256 ∧ a%1024≠512

instance (a : ℕ) : Decidable (Eligible a) := inferInstanceAs (Decidable (a%6≠3 ∧ a%10≠5 ∧ a%14≠7 ∧ a%6≠5 ∧ a%8≠4 ∧ a%16≠8 ∧ a%32≠16 ∧ a%64≠32 ∧ a%128≠64 ∧ a%256≠128 ∧ a%512≠256 ∧ a%1024≠512))

set_option maxRecDepth 15000 in
private theorem coverage : ∀ i : Fin 421, (42 ≤ i.val) → Eligible i.val →
    (certificates.any (fun d => decide (i.val%(2*d.val)=d.val)))=true := by decide +kernel

/-- The result is uniform in the exponent of five. -/
theorem binary_gap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    padicValNat 2 n<42 ∨ 421≤padicValNat 2 n := by
  let a:=padicValNat 2 n
  by_cases h : a<42
  · exact Or.inl h
  right
  by_contra! lt
  obtain ⟨h3,h5,h7,h11,_,_,h4,h8,h16,h32,h64,h128,h256,h512,_⟩ :=
    H2_two_adic_classes hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  have v : Eligible a := ⟨h3,h5 (by decide),h7 (by decide) (by decide),h11 (by decide),
    h4 (by decide),h8 (by decide) (by decide) (by decide),h16,h32,h64,h128,h256,h512⟩
  obtain ⟨d,_,r⟩ := List.any_eq_true.mp (coverage ⟨a,lt⟩ (Nat.le_of_not_gt h) v)
  obtain ⟨hP,_,E⟩ := setup hn hs
  have dvd : 2^d.val+1∣2^a+1 := by
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z:=2) (of_decide_eq_true r))
  exact d.property ((of_balance hP E).restrict dvd)

end FourBinaryBeyond

#print axioms FourBinaryBeyond.binary_gap
