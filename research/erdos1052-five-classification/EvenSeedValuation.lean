import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-! # An exact binary valuation among the divisors of a five seed

The registered even-seed residue theorem is due to PianothShaveck and
uses Adam M. Carter's prime-source lemmas. The arithmetic below uses
Euler's criterion and quadratic reciprocity, both formalized in Mathlib.
-/
namespace FiveSeedValuation

def oddPart (e : ℕ) := (1+5^e)/2
def nonresidue (p : ℕ) : Bool := decide (p%5=2 ∨ p%5=3)
private def chi (p : ℕ) : ℕ := if nonresidue p then 1 else 0

private theorem mul_chi {a b : ℕ} (ha : a%5≠0) (hb : b%5≠0) :
    chi (a*b)=(chi a+chi b)%2 := by
  have tab : ∀i j : Fin 5,i.val≠0 → j.val≠0 → chi (i.val*j.val)=(chi i.val+chi j.val)%2 := by decide +kernel
  have z := tab ⟨a%5,Nat.mod_lt _ (by decide)⟩ ⟨b%5,Nat.mod_lt _ (by decide)⟩ ha hb
  change chi (a%5*(b%5))=(chi (a%5)+chi (b%5))%2 at z
  have eq : (a%5*(b%5))%5=(a*b)%5 := (Nat.mul_mod a b 5).symm
  simpa [chi,nonresidue,eq] using z

private theorem list_chi (L : List ℕ) (h : L.prod%5≠0) : L.countP nonresidue%2=chi L.prod := by
  induction L with
  | nil => decide
  | cons p T ih =>
    simp only [List.prod_cons] at h ⊢
    have pp : p%5≠0 := by intro z; apply h; simp [Nat.mul_mod,z]
    have tt : T.prod%5≠0 := by intro z; apply h; simp [Nat.mul_mod,z]
    have ht := ih tt
    clear ih
    rw [List.countP_cons,mul_chi pp tt]
    change (T.countP nonresidue+chi p)%2=(chi p+chi T.prod)%2
    omega

theorem odd_character_count {e : ℕ} (he : 0<e) :
    Odd ((oddPart e).primeFactorsList.countP nonresidue) := by
  have e5 : 5∣5^e := dvd_pow_self 5 he.ne'
  have odd := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).pow (n:=e))
  have de : 2*oddPart e=1+5^e := by unfold oddPart;omega
  have m : oddPart e%5=3 := by omega
  have pos : 0<oddPart e := by omega
  have prod := Nat.prod_primeFactorsList pos.ne'
  have h := list_chi (oddPart e).primeFactorsList (by rw [prod];omega)
  rw [prod] at h
  apply Nat.odd_iff.mpr
  simpa [chi,nonresidue,m] using h

private theorem square_five_table :
    ∀i : Fin 5, (¬∃x : ZMod 5, (i.val : ZMod 5)=x*x) ↔ i.val=2 ∨ i.val=3 := by decide +kernel

private theorem five_symbol {p : ℕ} (prime : p.Prime) (p2 : p≠2) :
    letI : Fact p.Prime := ⟨prime⟩
    legendreSym p 5=-1 ↔ p%5=2 ∨ p%5=3 := by
  let : Fact p.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have reci := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) p2
  change legendreSym p 5=-1 ↔ _
  norm_num only [Nat.cast_ofNat] at reci
  rw [reci,legendreSym.eq_neg_one_iff']
  have rem : (p:ZMod 5) = ((p%5:ℕ):ZMod 5) := (ZMod.natCast_mod _ _).symm
  rw [rem]
  exact square_five_table ⟨p%5,Nat.mod_lt _ (by decide)⟩

theorem order_of_seed {p r u : ℕ} (prime : p.Prime) (p2 : p≠2)
    (div : p∣1+5^(2^r*u)) :
    orderOf ((5:ZMod p)^u)=2^(r+1) ∧ 2^(r+1)∣p-1 := by
  have : Fact p.Prime := ⟨prime⟩
  have hz : ((1+5^(2^r*u):ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hz
  have neg : ((5:ZMod p)^u)^(2^r)=-1 := by
    rw [←pow_mul,Nat.mul_comm u];linear_combination hz
  have two : (2:ZMod p)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have no : ((5:ZMod p)^u)^(2^r)≠1 := by
    rw [neg];intro h;apply two;linear_combination -h
  have yes : ((5:ZMod p)^u)^(2^(r+1))=1 := by rw [pow_succ,pow_mul,neg];norm_num
  have eq := orderOf_eq_prime_pow no yes
  refine ⟨eq,?_⟩
  rw [←eq]
  apply ZMod.orderOf_dvd_card_sub_one
  intro z
  rw [z,zero_pow (by positivity)] at neg
  exact zero_ne_one (by linear_combination -neg : (0:ZMod p)=1)

/-- On a five seed, exactness of the binary valuation is equivalent to being
a quadratic nonresidue modulo five. -/
theorem exact_iff {p r u : ℕ} (prime : p.Prime) (p2 : p≠2) (hu : Odd u)
    (div : p∣1+5^(2^r*u)) :
    (p-1).factorization 2=r+1 ↔ p%5=2 ∨ p%5=3 := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨_,⟨t,ht⟩⟩ := order_of_seed prime p2 div
  have tpos : t≠0 := by
    rintro rfl
    simp at ht
    have := prime.two_le
    omega
  have val : (p-1).factorization 2=r+1 ↔ Odd t := by
    rw [ht,Nat.factorization_mul (by positivity) tpos,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two]
    constructor
    · intro h
      have nd : ¬2∣t := fun d => (by omega : ¬0 < t.factorization 2) (Nat.prime_two.factorization_pos_of_dvd tpos d)
      exact Nat.odd_iff.mpr (by omega)
    · intro h
      have o := Nat.odd_iff.mp h
      rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣t),add_zero]
  have hz : ((1+5^(2^r*u):ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hz
  have neg : (5:ZMod p)^(2^r*u)=-1 := by linear_combination hz
  have htwo : (2:ZMod p)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  have pm : p/2=2^r*t := by
    have eq : p-1=2*(2^r*t) := by rw [ht,pow_succ];ring
    have pp := prime.two_le
    omega
  have eps : ((5:ZMod p)^(p/2))^u=(-1)^t := by
    calc
      _ = ((5:ZMod p)^(2^r*u))^t := by rw [pm,←pow_mul,←pow_mul];congr 1;ring
      _ = _ := by rw [neg]
  have coh : ((legendreSym p 5 : ℤ):ZMod p)=(5:ZMod p)^(p/2) := by
    simpa using legendreSym.eq_pow p (5:ℤ)
  have nz : ((5:ℤ):ZMod p)≠0 := by
    intro zero
    have z : (5:ZMod p)=0 := by simpa using zero
    have up : 0<u := by obtain ⟨l,hl⟩ := hu;omega
    rw [z,zero_pow (by positivity : 2^r*u≠0)] at neg
    exact zero_ne_one (by linear_combination -neg : (0:ZMod p)=1)
  rw [val,←five_symbol prime p2]
  constructor
  · intro ot
    apply (legendreSym.eq_neg_one_iff_not_one p nz).mpr
    intro one
    rw [←coh,one,Int.cast_one,one_pow,ot.neg_one_pow] at eps
    apply htwo
    linear_combination eps
  · intro char
    by_contra no
    have et : Even t := (Nat.even_or_odd t).resolve_right no
    rw [←coh,char,Int.cast_neg,Int.cast_one,hu.neg_one_pow,et.neg_one_pow] at eps
    apply htwo
    linear_combination -eps

private theorem half_spec (e : ℕ) : 2*oddPart e=1+5^e ∧ Odd (oddPart e) := by
  have mod4 := (show 5 ≡ 1 [MOD 4] by decide).pow e
  simp only [one_pow] at mod4
  change 5^e%4=1 at mod4
  unfold oddPart
  exact ⟨by omega,Nat.odd_iff.mpr (by omega)⟩

theorem odd_exact_count {r u : ℕ} (odd : Odd u) :
    Odd (((oddPart (2^r*u)).primeFactorsList).countP
      (fun p => decide ((p-1).factorization 2=r+1))) := by
  have hu : 0<u := by obtain ⟨k,h⟩ := odd;omega
  have ec := odd_character_count (show 0<2^r*u by positivity)
  have spec := half_spec (2^r*u)
  have ecnt := List.countP_congr (l:=(oddPart (2^r*u)).primeFactorsList)
    (p:=nonresidue) (q:=fun p => decide ((p-1).factorization 2=r+1)) (fun p hp => by
      have pr := Nat.prime_of_mem_primeFactorsList hp
      have d := Nat.dvd_of_mem_primeFactorsList hp
      have p2 : p≠2 := by rintro rfl;have := Nat.odd_iff.mp spec.2;omega
      have seed : p∣1+5^(2^r*u) := spec.1 ▸ d.mul_left 2
      simpa only [nonresidue,decide_eq_true_eq] using (exact_iff pr p2 odd seed).symm)
  rwa [←ecnt]

private theorem general_blocks {r u : ℕ} (odd : Odd u) :
    1+5^(2^r)∣1+5^(2^r*u) := by
  simpa only [one_pow,pow_mul] using odd.nat_add_dvd_pow_add_pow (x:=1) (y:=5^(2^r))

theorem generalized_witness (r : ℕ) :
    ∃p : ℕ, p.Prime ∧ p≠2 ∧ p∣1+5^(2^r) ∧ (p-1).factorization 2=r+1 ∧
      orderOf (5:ZMod p)=2^(r+1) ∧ (p%5=2 ∨ p%5=3) ∧ ¬IsSquare (5:ZMod p) := by
  let e : ℕ := 2^r
  have par := odd_character_count (show 0<e by dsimp [e];positivity)
  have pos : 0<(oddPart e).primeFactorsList.countP nonresidue := by obtain ⟨k,h⟩ := par;omega
  obtain ⟨p,mem,cls⟩ := List.countP_pos_iff.mp pos
  have prime := Nat.prime_of_mem_primeFactorsList mem
  have dv := Nat.dvd_of_mem_primeFactorsList mem
  have hz := half_spec e
  have p2 : p≠2 := by rintro rfl;have := Nat.odd_iff.mp hz.2;omega
  have seed : p∣1+5^e := hz.1 ▸ dv.mul_left 2
  have seed1 : p∣1+5^(2^r*1) := by simpa [e] using seed
  have ch : p%5=2 ∨ p%5=3 := of_decide_eq_true cls
  let : Fact p.Prime := ⟨prime⟩
  have leg := (five_symbol prime p2).mpr ch
  exact ⟨p,prime,p2,seed,(exact_iff prime p2 (by decide : Odd 1) seed1).mpr ch,
    by simpa using (order_of_seed prime p2 seed1).1,ch,
    (by simpa using (legendreSym.eq_neg_one_iff (p:=p)).mp leg)⟩

private theorem all_one {L : List ℕ} (h : ∀q∈L,q%5=1) : L.prod%5=1 := by
  induction L with
  | nil => decide
  | cons q T ih =>
    rw [List.prod_cons,Nat.mul_mod,h q (by simp),ih (fun p hp => h p (by simp [hp]))]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem children {a e p : ℕ} {P : Finset ℕ} (hP : ∀q∈P,q.Prime ∧ q≠2)
    (E : (2^a+1)*(1+5^e)*∏q∈P,(q+1)=2^(a+1)*5^e*∏q∈P,q)
    (pp : p∈P) (m3 : p%3=1) (m4 : p%4=1) (m5 : p%5=2 ∨ p%5=3) :
    (∀q, q.Prime → q≠2 → q∣p+1 → q∈P ∧ q%3=1 ∧ q≠5) ∧
    ∃q∈P, q.Prime ∧ q∣p+1 ∧ q%3=1 ∧ q≠5 ∧ q%5≠1 := by
  let w := (p+1)/2
  have eq : 2*w=p+1 := by dsimp [w];omega
  have w2 : ¬2∣w := by dsimp [w];omega
  have w3 : w%3=1 := by omega
  have w5 : w%5=4 ∨ w%5=2 := by omega
  have p5 : ¬5∣p+1 := by omega
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts hP (hK5 e) E
  have wc {q : ℕ} (qp : q.Prime) (qd : q∣w) : q∈P := by
    have df : q∣p+1 := eq ▸ qd.mul_left 2
    exact child q qp (fun e => w2 (e ▸ qd)) (by simpa using (fun e => p5 (e ▸ df) : q≠5)) p pp df
  have good {q : ℕ} (qp : q.Prime) (qd : q∣w) : q%3=1 := by
    have m0 : q%3≠0 := fun m => (by omega : ¬3∣w) ((Nat.dvd_of_mod_eq_zero m).trans qd)
    by_contra bad
    have qm : q%3=2 := by omega
    obtain ⟨v,hv⟩ := qd
    have vm : v%3=2 := by
      have u : (q*v)%3=1 := hv ▸ w3
      rw [Nat.mul_mod,qm] at u
      omega
    obtain ⟨t,tpr,td,tm⟩ := exists_prime_mod3 v vm
    have tdw : t∣w := hv ▸ td.mul_left q
    have qdw : q∣w := ⟨v,hv⟩
    have same := unique 3 (by decide) (by decide) (by decide) q (wc qp qdw) t (wc tpr tdw) (by omega) (by omega)
    subst t
    have sqw : q*q∣w := hv ▸ Nat.mul_dvd_mul_left q td
    exact square q qp (fun e => w2 (e ▸ qdw)) (by simpa using (fun e => p5 (e ▸ (eq ▸ qdw.mul_left 2)) : q≠5))
      p pp (eq ▸ sqw.mul_left 2)
  refine ⟨?_,?_⟩
  · intro q qp q2 qd
    have df : q∣2*w := eq ▸ qd
    have qw := (qp.dvd_mul.mp df).resolve_left (fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d))
    exact ⟨wc qp qw,good qp qw,fun e => p5 (e ▸ qd)⟩
  · have product := Nat.prod_primeFactorsList (show w≠0 by omega)
    have ex : ∃q∈w.primeFactorsList,q%5≠1 := by
      by_contra! all
      have rem := all_one all
      rw [product] at rem
      omega
    obtain ⟨q,hm,m⟩ := ex
    have qp := Nat.prime_of_mem_primeFactorsList hm
    have qw := Nat.dvd_of_mem_primeFactorsList hm
    have d : q∣p+1 := eq ▸ qw.mul_left 2
    exact ⟨q,wc qp qw,qp,d,good qp qw,fun e => p5 (e ▸ d),m⟩

structure Root (n r p : ℕ) : Prop where
  prime : p.Prime
  simple_prime : p∣n ∧ ¬p^2∣n
  primitive_seed : p∣1+5^(2^r)
  full_seed : p∣1+5^(n.factorization 5)
  order : orderOf (5:ZMod p)=2^(r+1)
  exact_twos : (p-1).factorization 2=r+1
  nonsquare : ¬IsSquare (5:ZMod p)
  mod_five : p%5=2 ∨ p%5=3
  mod_three : p%3=1
  lower : 3*2^(r+1)+1≤p
  no_five : ¬5∣p+1
  all_children : ∀q, q.Prime → q≠2 → q∣p+1 → q∣n ∧ ¬q^2∣n ∧ q%3=1 ∧ q≠5
  child : ∃q, q.Prime ∧ q∣n ∧ ¬q^2∣n ∧ q∣p+1 ∧ q%3=1 ∧ q≠5 ∧ q%5≠1

/-- With r the exact exponent of two in the exponent of five, take a root
already present in the primitive generalized Fermat factor. The parity
statement includes multiplicity and applies to the whole five seed. -/
theorem unitary_witness {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (even : Even (n.factorization 5)) :
    let r := (n.factorization 5).factorization 2
    (∃p, Root n r p) ∧ Odd ((oddPart (n.factorization 5)).primeFactorsList.countP
      (fun p => decide ((p-1).factorization 2=r+1))) := by
  let e := n.factorization 5
  have e2 : 2≤e := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 5).mpr rfl).2.2
  obtain ⟨r,u,ou,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show e≠0 by omega)
  have upos : u≠0 := by obtain ⟨k,h⟩ := ou;omega
  have odd := Nat.odd_iff.mp ou
  have val : e.factorization 2=r := by
    rw [eq,Nat.factorization_mul (by positivity) upos,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣u),add_zero]
  change (∃p, Root n (e.factorization 2) p) ∧ _
  rw [val]
  constructor
  · have rpos : 0<r := by
      by_contra! h
      have z : r=0 := by omega
      have eu : e=u := by simpa only [z,pow_zero,one_mul] using eq
      have ev : Even e := even
      exact (Nat.not_even_iff_odd.mpr ou) (eu ▸ ev)
    obtain ⟨p,pr,p2,seed,v,ord,ch,ns⟩ := generalized_witness r
    have full : p∣1+5^e := eq ▸ seed.trans (general_blocks ou)
    obtain ⟨hP,h5,E⟩ := setup hn hs
    have p5 : p≠5 := by rintro rfl;norm_num at ch
    obtain ⟨_,_,_,_,_,_,root,_⟩ := facts hP (hK5 e) E
    have pm := root p pr p2 (by simpa using p5) full
    have m3 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP E even pr p2 full
    have full1 : p∣1+5^(2^r*1) := by simpa using seed
    obtain ⟨t,ht⟩ := (order_of_seed pr p2 full1).2
    have div4 : 4∣p-1 := (pow_dvd_pow 2 (by omega : 2≤r+1)).trans ⟨t,ht⟩
    have pl := pr.two_le
    have m4 : p%4=1 := by omega
    have d3 : 3∣2^(r+1)*t := ht ▸ (by omega : 3∣p-1)
    have td3 := (Nat.prime_three.dvd_mul.mp d3).resolve_left
      (fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d))
    have tp : t≠0 := by rintro rfl;simp at ht;omega
    have high := Nat.mul_le_mul_left (2^(r+1)) (Nat.le_of_dvd (by omega) td3)
    have low : 3*2^(r+1)+1≤p := by rw [Nat.mul_comm 3];omega
    obtain ⟨all,⟨q,qm,qp,qd,q3,q5,qm5⟩⟩ := children hP E pm m3 m4 ch
    have divides {t : ℕ} (tm : t∈(n.primeFactors.erase 2).filter (fun q => q∉({5}:Finset ℕ))) : t∣n :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp tm).1)
    have simple {t : ℕ} (tp : t.Prime) (t2 : t≠2) (t5 : t≠5) : ¬t^2∣n := fun d => t5 ((hs t).mp ⟨tp,t2,d⟩)
    exact ⟨p,pr,⟨divides pm,simple pr p2 p5⟩,seed,full,ord,v,ns,ch,m3,low,(by omega),
      fun t tp t2 td => by
        obtain ⟨tm,m,t5⟩ := all t tp t2 td
        exact ⟨divides tm,simple tp t2 t5,m,t5⟩,
      q,qp,divides qm,simple qp (hP q qm).2 q5,qd,q3,q5,qm5⟩
  · change Odd ((oddPart e).primeFactorsList.countP _)
    rw [eq]
    exact odd_exact_count ou

private theorem val_two_of_mod {x k : ℕ} (pos : 0<x) (low : 2^k∣x) (high : ¬2^(k+1)∣x) :
    x.factorization 2=k := by
  have lo := (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp low
  have hi : ¬k+1≤x.factorization 2 := fun h => high ((Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr h)
  omega

private theorem subone {u : ℕ} (ou : Odd u) (r : ℕ) :
    (5^(2^r*u)-1).factorization 2=r+2 := by
  have hu : 0<u := by obtain ⟨k,h⟩ := ou;omega
  induction r with
  | zero =>
    change (5^(1*u)-1).factorization 2=2
    rw [one_mul]
    obtain ⟨k,hk⟩ := ou
    have po : 5^u ≡ 5 [MOD 8] := by
      rw [hk,pow_add,pow_mul,pow_one]
      simpa using ((show 5^2 ≡ 1 [MOD 8] by decide).pow k).mul_right 5
    change 5^u%8=5 at po
    have z := Nat.mod_add_div (5^u) 8
    rw [po] at z
    have nn : 0≤5^u/8 := Nat.zero_le _
    apply val_two_of_mod
    · omega
    · change 4∣5^u-1
      omega
    · change ¬8∣5^u-1
      omega
  | succ r ih =>
    let x := 5^(2^r*u)
    have low : 5≤x := Nat.le_self_pow (by positivity) 5
    have four := (show 5 ≡ 1 [MOD 4] by decide).pow (2^r*u)
    simp only [one_pow] at four
    change x%4=1 at four
    have val : (x+1).factorization 2=1 := val_two_of_mod (by omega) (by norm_num;omega) (by norm_num;omega)
    have power : 5^(2^(r+1)*u)=x*x := by
      rw [show 2^(r+1)*u=2^r*u+2^r*u by rw [pow_succ];ring,pow_add]
    have eq : 5^(2^(r+1)*u)-1=(x-1)*(x+1) := by
      rw [power]
      have hx : x-1+1=x := by omega
      have hp : x*x-1+1=x*x := Nat.sub_add_cancel (by nlinarith)
      nlinarith only [hx,hp,congrArg (·*(x+1)) hx]
    rw [eq,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,val]
    change (5^(2^r*u)-1).factorization 2+1=r+1+2
    omega

/-- The exact valuation of (5^e+1)/2 minus 1 for e = 2^r u and odd u. -/
theorem half_seed_minus_one {r u : ℕ} (ou : Odd u) :
    (oddPart (2^r*u)-1).factorization 2=r+1 := by
  let e := 2^r*u
  have hu : 0<u := by obtain ⟨k,h⟩ := ou;omega
  have low : 5≤5^e := Nat.le_self_pow (by dsimp [e];positivity) _
  have hz := (half_spec e).1
  have eq : 2*(oddPart e-1)=5^e-1 := by omega
  have va := congrArg (fun x : ℕ => x.factorization 2) eq
  simp only [Nat.factorization_mul (by decide : 2≠0) (show oddPart e-1≠0 by omega),
    Finsupp.add_apply,Nat.prime_two.factorization_self] at va
  have vb : (5^e-1).factorization 2=r+2 := subone ou r
  change (oddPart e-1).factorization 2=r+1
  omega


theorem Root.symbol {n r p : ℕ} (root : Root n r p) :
    letI : Fact p.Prime := ⟨root.prime⟩
    legendreSym p 5=-1 := by
  have m := root.mod_three
  exact (five_symbol root.prime (by omega)).mpr root.mod_five

/-- The nonresidue condition improves the least available odd multiple of
three in two of the four classes of the binary valuation. -/
theorem Root.lower_by_residue {n r p : ℕ} (root : Root n r p) :
    (r%4=2 → 9*2^(r+1)+1≤p) ∧ (r%4=3 → 21*2^(r+1)+1≤p) := by
  let D : ℕ := 2^(r+1)
  have prime := root.prime.two_le
  have pos : p-1≠0 := by omega
  have v := root.exact_twos
  obtain ⟨t,ht⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization pos).mpr v.ge
  change p-1=D*t at ht
  have m := root.mod_three
  have td3 : 3∣D*t := ht ▸ (by omega : 3∣p-1)
  have t3 := (Nat.prime_three.dvd_mul.mp td3).resolve_left
    (fun z => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow z))
  have t2 : ¬2∣t := by
    rintro ⟨k,hk⟩
    have more : 2^(r+1+1)∣p-1 := ⟨k,by rw [ht,hk,pow_succ 2 (r+1)];dsimp [D];ring⟩
    have z := (Nat.prime_two.pow_dvd_iff_le_factorization pos).mp more
    omega
  have cycle (a : ℕ) : 2^a ≡ 2^(a%4) [MOD 5] := by
    calc
      _ = 2^(a%4)*(2^4)^(a/4) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%4)*1^(a/4) [MOD 5] := (Nat.ModEq.refl _).mul ((show 2^4 ≡ 1 [MOD 5] by decide).pow _)
      _ = _ := by simp
  have cm := cycle (r+1)
  change D%5=2^((r+1)%4)%5 at cm
  have cp := root.mod_five
  constructor
  · intro r2
    rw [show (r+1)%4=3 by omega] at cm
    norm_num at cm
    have tl : 9≤t := by
      by_contra! h
      have tt : t=3 := by omega
      rw [tt] at ht
      omega
    have h := Nat.mul_le_mul_left D tl
    change 9*D+1≤p
    rw [Nat.mul_comm 9]
    omega
  · intro r3
    rw [show (r+1)%4=0 by omega] at cm
    norm_num at cm
    have tl : 21≤t := by
      by_contra! h
      have tt : t=3 ∨ t=9 ∨ t=15 := by omega
      rcases tt with z|z|z <;> rw [z] at ht <;> omega
    have h := Nat.mul_le_mul_left D tl
    change 21*D+1≤p
    rw [Nat.mul_comm 21]
    omega

end FiveSeedValuation
