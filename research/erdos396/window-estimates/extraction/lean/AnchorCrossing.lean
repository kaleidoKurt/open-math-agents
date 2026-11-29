import Mathlib

/-! A large gain of base-p carries forces an odd linear factor of large p-adic order. -/
namespace Erdos396.AnchorCrossing
open Finset

abbrev carries (p x : ℕ) := x.centralBinom.factorization p

/-- Across any odd modulus q, an interval from its lower half to its upper half
contains an integer y with 2y≡1 mod q, strictly after the left endpoint. -/
theorem half_period_crossing {q x n : ℕ} (hq : Odd q) (hxn : x≤n)
    (hx : x%q+x%q<q) (hn : q≤n%q+n%q) : ∃ y, x<y ∧ y≤n ∧ q ∣ 2*y-1 := by
  obtain ⟨k,hk⟩ := hq
  let y := q*(x/q)+(k+1)
  have hxx := Nat.mod_add_div x q
  have hnn := Nat.mod_add_div n q
  have hblocks := Nat.mul_le_mul_left q (Nat.div_le_div_right hxn (c:=q))
  refine ⟨y,by dsimp [y]; omega,by dsimp [y]; omega,?_⟩
  refine ⟨2*(x/q)+1,?_⟩
  dsimp [y]
  have he : 2*(q*(x/q)+(k+1))=q*(2*(x/q))+2*k+2 := by ring
  rw [he,Nat.mul_add,Nat.mul_one]
  omega

private def levels (p b x : ℕ) := (Ico 1 b).filter (fun h => p^h≤x%p^h+x%p^h)

private theorem count_levels {p b x : ℕ} (hp : p.Prime) (hb : Nat.log p (x+x)<b) :
    carries p x = (levels p b x).card := by
  rw [carries,Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hb]
  rfl

/-- The strongest exponent certified by the gain alone is available at one
crossing, with both half-period inequalities at that same level. -/
theorem carry_gain_anchor {p x n : ℕ} (hp : p.Prime) (hp2 : p≠2) (hxn : x≤n)
    (hg : carries p x < carries p n) :
    ∃ h y : ℕ, carries p n-carries p x ≤ h ∧ x<y ∧ y≤n ∧ p^h ∣ 2*y-1 ∧
      2*(x%p^h)<p^h ∧ p^h≤2*(n%p^h) := by
  let b := Nat.log p (n+n)+1
  let X := levels p b x
  let N := levels p b n
  let m := carries p n - carries p x
  have hX : carries p x = X.card := count_levels hp ((Nat.log_mono_right (Nat.add_le_add hxn hxn)).trans_lt (Nat.lt_succ_self _))
  have hN : carries p n = N.card := count_levels hp (Nat.lt_succ_self _)
  have hm : m ≤ (N\X).card := by simpa only [m,hN,hX] using le_card_sdiff X N
  obtain ⟨h,hh,hhm⟩ : ∃ h ∈ N\X, m≤h := by
    by_contra! hsmall
    have hs : N\X ⊆ Ico 1 m := by
      intro i hi
      have hn : i ∈ (Ico 1 b).filter _ := (mem_sdiff.mp hi).1
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hn).1).1,hsmall i hi⟩
    have hc := card_le_card hs
    rw [Nat.card_Ico] at hc
    have hpos : 0 < m := Nat.sub_pos_of_lt hg
    omega
  obtain ⟨hn,hx⟩ := mem_sdiff.mp hh
  obtain ⟨hr,hn⟩ := mem_filter.mp hn
  have hlow : x%p^h+x%p^h<p^h := by
    by_contra! h
    exact hx (mem_filter.mpr ⟨hr,h⟩)
  obtain ⟨y,hxy,hyn,hy⟩ := half_period_crossing ((hp.odd_of_ne_two hp2).pow) hxn hlow hn
  exact ⟨h,y,hhm,hxy,hyn,hy,by simpa only [two_mul] using hlow,by simpa only [two_mul] using hn⟩

private theorem factorial_demand {p n K : ℕ} (hd : n.descFactorial K ∣ n.centralBinom) :
    K.factorial.factorization p ≤ carries p n :=
  (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.centralBinom_ne_zero _)).mpr
    ((Nat.factorial_dvd_descFactorial n K).trans hd) p

private theorem floor_le_factorial_order {p K : ℕ} (hp : p.Prime) : K/p ≤ K.factorial.factorization p := by
  let b := Nat.log p K + 2
  have hlog : Nat.log p K < b := by dsimp [b]; omega
  rw [Nat.factorization_factorial hp hlog]
  have h1 : 1 ∈ Ico 1 b := mem_Ico.mpr ⟨le_rfl,by dsimp [b]; omega⟩
  simpa using (single_le_sum (fun j _ => Nat.zero_le (K/p^j)) h1)

/-- A zero-carry starting point forces the full factorial order, which is at
least ⌊K/p⌋. The point x can be anywhere up to n. -/
theorem descending_zero_carry_anchor {p K x n : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hpK : p≤K) (hxn : x≤n) (hd : n.descFactorial K ∣ n.centralBinom) (hx : ¬p ∣ x.centralBinom) :
    ∃ y, x<y ∧ y≤n ∧ p^(K.factorial.factorization p) ∣ 2*y-1 ∧ p^(K/p) ∣ 2*y-1 := by
  have hx0 : carries p x=0 := Nat.factorization_eq_zero_of_not_dvd hx
  have hdemand := factorial_demand (p:=p) hd
  have hfloor := floor_le_factorial_order (K:=K) hp
  have hpos : 0 < K/p := Nat.div_pos hpK hp.pos
  obtain ⟨h,y,hh,hxy,hyn,hy,_,_⟩ := carry_gain_anchor hp hp2 hxn (by omega : carries p x < carries p n)
  refine ⟨y,hxy,hyn,(pow_dvd_pow _ (by omega)).trans hy,(pow_dvd_pow _ (by omega)).trans hy⟩

private theorem member_dvd_descending {n K x : ℕ} (hk : K≤n) (hx : n-K<x) (hxn : x≤n) : x∣n.descFactorial K := by
  rw [Nat.descFactorial_eq_prod_range]
  simpa only [Nat.sub_sub_self hxn] using dvd_prod_of_mem (fun j => n-j) (mem_range.mpr (show n-x<K by omega))

/-- For a truly deficient window member, one crossing carries the full gain,
and its location excludes every prime p>2(n-x)-1. -/
theorem deficient_member_anchor {p K x n : ℕ} (hp : p.Prime) (hp2 : p≠2) (hk : K≤n)
    (hx : n-K<x) (hxn : x≤n) (hd : n.descFactorial K ∣ n.centralBinom)
    (hbad : carries p x < x.factorization p) :
    ∃ y, x<y ∧ y≤n ∧ p^(carries p n - carries p x) ∣ 2*y-1 ∧
      p ∣ 2*(y-x)-1 ∧ p ≤ 2*(n-x)-1 := by
  have hv : x.factorization p ≤ carries p n :=
    (Nat.factorization_le_iff_dvd (by omega : x≠0) (Nat.centralBinom_ne_zero _)).mpr
      ((member_dvd_descending hk hx hxn).trans hd) p
  obtain ⟨h,y,hh,hxy,hyn,hy,_,_⟩ := carry_gain_anchor hp hp2 hxn (hbad.trans_le hv)
  have hh0 : 0<h := by omega
  have hpy : p∣2*y-1 := (dvd_pow_self _ hh0.ne').trans hy
  have hpx : p∣x := by
    have hz : p^1 ∣ x := (hp.pow_dvd_iff_le_factorization (by omega : x≠0)).mpr (by omega)
    simpa using hz
  have hdiff : (2*y-1)-2*x = 2*(y-x)-1 := by omega
  have hpdist : p ∣ 2*(y-x)-1 := hdiff ▸ Nat.dvd_sub hpy (dvd_mul_of_dvd_right hpx 2)
  have hle := Nat.le_of_dvd (by omega : 0<2*(y-x)-1) hpdist
  exact ⟨y,hxy,hyn,(pow_dvd_pow _ hh).trans hy,hpdist,by omega⟩

/-- Removing the marked window factor leaves factorials on both sides. -/
theorem punctured_factorial_demand {p K x n : ℕ} (hk : K≤n) (hx : n-K<x) (hxn : x≤n)
    (hd : n.descFactorial K ∣ n.centralBinom) :
    let r := n-x
    let l := K-1-r
    x.factorization p+l.factorial.factorization p+r.factorial.factorization p ≤ carries p n := by
  let r := n-x
  let l := K-1-r
  have hlen : l+r+1=K := by dsimp [l,r]; omega
  have hsplit : x.descFactorial (l+1)=x*(x-1).descFactorial l := by
    have h := Nat.succ_descFactorial_succ (x-1) l
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤x by omega)] using h
  have hprod : x*l.factorial*r.factorial ∣ n.descFactorial K := by
    rw [←Nat.descFactorial_mul_descFactorial (n:=n) (k:=r) (m:=K) (by omega),
      show n-r=x by dsimp [r]; omega, show K-r=l+1 by omega, hsplit]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left x (Nat.factorial_dvd_descFactorial (x-1) l))
      (Nat.factorial_dvd_descFactorial n r)
  have hx0 : x≠0 := by omega
  have hh := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hx0 (Nat.factorial_ne_zero l)) (Nat.factorial_ne_zero r))
    (Nat.centralBinom_ne_zero n)).mpr (hprod.trans hd) p
  rw [Nat.factorization_mul (mul_ne_zero hx0 (Nat.factorial_ne_zero l)) (Nat.factorial_ne_zero r),
    Finsupp.add_apply,Nat.factorization_mul hx0 (Nat.factorial_ne_zero l),Finsupp.add_apply] at hh
  change x.factorization p+l.factorial.factorization p+r.factorial.factorization p ≤ carries p n at hh
  exact hh

/-- No squarefreeness or zero-carry condition is needed for the floor K/p
anchor. The factorials on both sides of the deficient point give a stronger exponent. -/
theorem all_deficiencies_anchor {p K x n : ℕ} (hp : p.Prime) (hp2 : p≠2) (hk : K≤n)
    (hx : n-K<x) (hxn : x≤n) (hd : n.descFactorial K ∣ n.centralBinom)
    (hbad : carries p x < x.factorization p) :
    let r := n-x
    let l := K-1-r
    ∃ y, x<y ∧ y≤n ∧ p^(1+l.factorial.factorization p+r.factorial.factorization p) ∣ 2*y-1 ∧
      p^(K/p) ∣ 2*y-1 ∧ p ∣ 2*(y-x)-1 ∧ p≤2*(n-x)-1 := by
  let r := n-x
  let l := K-1-r
  have hlen : l+r+1=K := by dsimp [l,r]; omega
  have hh := punctured_factorial_demand (p:=p) hk hx hxn hd
  change x.factorization p+l.factorial.factorization p+r.factorial.factorization p ≤ carries p n at hh
  have horder : 1+l.factorial.factorization p+r.factorial.factorization p ≤ carries p n-carries p x := by omega
  have hbound : K/p ≤ l/p+r/p+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    have hl := Nat.div_add_mod l p
    have hr := Nat.div_add_mod r p
    have hml := Nat.mod_lt l hp.pos
    have hmr := Nat.mod_lt r hp.pos
    calc
      K = p*(l/p)+p*(r/p)+(l%p+r%p+1) := by omega
      _ < p*(l/p)+p*(r/p)+(p+p) := by omega
      _ = _ := by simp only [Nat.succ_eq_add_one]; ring
  have hl := floor_le_factorial_order (K:=l) hp
  have hr := floor_le_factorial_order (K:=r) hp
  obtain ⟨y,hxy,hyn,hy,hpd,hlim⟩ := deficient_member_anchor hp hp2 hk hx hxn hd hbad
  exact ⟨y,hxy,hyn,(pow_dvd_pow _ horder).trans hy,(pow_dvd_pow _ (by omega)).trans hy,hpd,hlim⟩

/-- The binary carry count complements the factorial order in its index. -/
private theorem binary_balance (m : ℕ) : carries 2 m+m.factorial.factorization 2=m := by
  have he : m.factorial*m.factorial*m.centralBinom=(2*m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial m m
  have h := congrArg (fun z : ℕ => z.factorization 2) he
  rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.centralBinom_ne_zero _),Finsupp.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply,
    Nat.factorization_factorial_mul Nat.prime_two] at h
  change m.centralBinom.factorization 2+_=_
  omega

private theorem binary_subadd (x r : ℕ) : carries 2 (x+r) ≤ carries 2 x+carries 2 r := by
  have hd : x.factorial*r.factorial ∣ (x+r).factorial := by
    refine ⟨(x+r).choose r,?_⟩
    simpa only [mul_comm,mul_left_comm,mul_assoc] using (Nat.add_choose_mul_factorial_mul_factorial x r).symm
  have h := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.factorial_ne_zero x) (Nat.factorial_ne_zero r))
    (Nat.factorial_ne_zero _)).mpr hd 2
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply] at h
  have hx := binary_balance x
  have hr := binary_balance r
  have hxr := binary_balance (x+r)
  omega

private theorem binary_factorial_lower (r : ℕ) : r/2+r/4 ≤ r.factorial.factorization 2 := by
  have h := padicValNat_mul_div_factorial (p:=2) r
  rw [padicValNat_factorial_mul] at h
  rw [Nat.factorization_def _ Nat.prime_two]
  have hq := floor_le_factorial_order (K:=r/2) Nat.prime_two
  rw [Nat.factorization_def _ Nat.prime_two] at hq
  omega

/-- At two only four left/right locations can ever cause a self-site failure
inside a genuine descending witness. In particular none occurs at width ≥6. -/
theorem binary_deficient_positions {K x n : ℕ} (hk : K≤n) (hx : n-K<x) (hxn : x≤n)
    (hd : n.descFactorial K ∣ n.centralBinom) (hbad : carries 2 x < x.factorization 2) :
    let r := n-x
    let l := K-1-r
    l≤1 ∧ (r=1 ∨ r=3) ∧ K≤5 := by
  let r := n-x
  let l := K-1-r
  have hlen : l+r+1=K := by dsimp [l,r]; omega
  have h := punctured_factorial_demand (p:=2) hk hx hxn hd
  change x.factorization 2 + l.factorial.factorization 2 + r.factorial.factorization 2 ≤ carries 2 n at h
  have hgain := binary_subadd x r
  rw [show x+r=n by dsimp [r]; omega] at hgain
  have hl := floor_le_factorial_order (K:=l) Nat.prime_two
  have hr := binary_factorial_lower r
  have hsum := binary_balance r
  change l≤1 ∧ (r=1 ∨ r=3) ∧ K≤5
  omega

/-- Every failed self-dividing site inside a genuine descending window of width
at least six supplies an odd-prime anchor at a strictly later position. -/
theorem failed_site_anchor {K x n : ℕ} (hK : 6≤K) (hk : K≤n) (hx : n-K<x) (hxn : x≤n)
    (hd : n.descFactorial K ∣ n.centralBinom) (hfail : ¬x∣x.centralBinom) :
    ∃ p y : ℕ, p.Prime ∧ p≠2 ∧ carries p x < x.factorization p ∧ p∣x ∧
      x<y ∧ y≤n ∧ p^(max 1 (K/p)) ∣ 2*y-1 ∧ p ∣ 2*(y-x)-1 ∧ p≤2*(n-x)-1 := by
  rw [←Nat.factorization_prime_le_iff_dvd (by omega : x≠0) (Nat.centralBinom_ne_zero _)] at hfail
  push Not at hfail
  obtain ⟨p,hp,hbad⟩ := hfail
  have hp2 : p≠2 := by
    rintro rfl
    have h := (binary_deficient_positions hk hx hxn hd hbad).2.2
    omega
  obtain ⟨y,hxy,hyn,hpos,hy,hpd,hpl⟩ := all_deficiencies_anchor hp hp2 hk hx hxn hd hbad
  have hpx : p∣x := by
    have h1 : p^1∣x := (hp.pow_dvd_iff_le_factorization (by omega : x≠0)).mpr (by omega)
    simpa using h1
  have hpower : p^(max 1 (K/p)) ∣ 2*y-1 := by
    by_cases he : 1≤K/p
    · simpa only [max_eq_right he] using hy
    · rw [max_eq_left (by omega : K/p≤1)]
      exact (pow_dvd_pow _ (show 1≤1+(K-1-(n-x)).factorial.factorization p+(n-x).factorial.factorization p by omega)).trans hpos
  exact ⟨p,y,hp,hp2,hbad,hpx,hxy,hyn,hpower,hpd,hpl⟩

end Erdos396.AnchorCrossing
#print axioms Erdos396.AnchorCrossing.half_period_crossing
#print axioms Erdos396.AnchorCrossing.carry_gain_anchor
#print axioms Erdos396.AnchorCrossing.descending_zero_carry_anchor
#print axioms Erdos396.AnchorCrossing.deficient_member_anchor
#print axioms Erdos396.AnchorCrossing.all_deficiencies_anchor
#print axioms Erdos396.AnchorCrossing.binary_deficient_positions
#print axioms Erdos396.AnchorCrossing.failed_site_anchor
