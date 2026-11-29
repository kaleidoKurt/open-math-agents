import Aligned727

/-! Two descending endpoints at distance d and width 4d give a square window
of width d at the lower endpoint. The factorial-square equivalences used below
are from kaleidoKurt's Aligned727, building on GlobalARB and mattdorman. -/

namespace Erdos396.PairedEndpoints
open Finset

private theorem val_le {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    a.factorization p ≤ b.factorization p :=
  (Nat.factorization_le_iff_dvd ha hb).mpr h p

private theorem left_sum (j p : ℕ) :
    (∑ i ∈ range j, (j-i).factorization p) = j.factorial.factorization p := by
  have h := Nat.factorization_prod_apply (p := p) (S := range j)
    (g := fun i => j-i) (by intro i hi; have := mem_range.mp hi; omega)
  simpa only [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self] using h.symm

private theorem right_sum (k p : ℕ) :
    (∑ i ∈ range k, (i+1).factorization p) = k.factorial.factorization p := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply (by simp)]

/-- Remove one entry of maximal p-adic order from an interval. The remaining
orders are bounded by those of the distances to the removed entry. -/
private theorem remove_max {p x k : ℕ} (hp : p.Prime) (hx : 0 < x) (hk : 0 < k) :
    ∃ j < k, (∏ i ∈ range k, (x+i)).factorization p ≤
      (x+j).factorization p + (k-1).factorial.factorization p := by
  classical
  obtain ⟨j,hj,hm⟩ := (range k).exists_max_image (fun i => (x+i).factorization p)
    ⟨0,mem_range.mpr hk⟩
  have hjk := mem_range.mp hj
  refine ⟨j,hjk,?_⟩
  have hd (i) (hi : i<k) : p^((x+i).factorization p) ∣ x+j :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (hm i (mem_range.mpr hi))
  have hs (i) : p^((x+i).factorization p) ∣ x+i :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have left : (∑ i ∈ range j, (x+i).factorization p) ≤ j.factorial.factorization p := by
    rw [← left_sum]
    apply sum_le_sum
    intro i hi
    have hij := mem_range.mp hi
    apply (hp.pow_dvd_iff_le_factorization (by omega : j-i ≠ 0)).mp
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub (hd i (by omega)) (hs i)
  let r := k-(j+1)
  have hlen : j+1+r=k := by dsimp [r]; omega
  have right : (∑ u ∈ range r, (x+(j+1+u)).factorization p) ≤ r.factorial.factorization p := by
    rw [← right_sum]
    apply sum_le_sum
    intro u hu
    have hur := mem_range.mp hu
    apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero u)).mp
    have hh := Nat.dvd_sub (hs (j+1+u)) (hd (j+1+u) (by omega))
    simpa only [show (x+(j+1+u))-(x+j)=u+1 by omega] using hh
  have hf := val_le (p := p) (Nat.mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero r))
    (Nat.factorial_ne_zero (k-1)) (show j.factorial*r.factorial ∣ (k-1).factorial by
      simpa only [show k-1-j=r by omega] using Nat.factorial_mul_factorial_dvd_factorial (by omega : j≤k-1))
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply] at hf
  rw [Nat.factorization_prod_apply (by intro i _; omega)]
  conv_lhs => arg 1; rw [← hlen]
  rw [sum_range_add, sum_range_succ]
  omega

private def win (n d : ℕ) := (n+d).descFactorial d
private def odds (n d : ℕ) := ∏ i ∈ range d, (2*(n+i)+1)
private def numerator (n d : ℕ) := 2^d * odds n d

private theorem win_succ (n d : ℕ) : win n (d+1) = (n+d+1)*win n d :=
  Nat.succ_descFactorial_succ (n+d) d

private theorem win_pos (n d : ℕ) : 0 < win n d := Nat.descFactorial_pos.mpr (by omega)
private theorem odds_pos (n d : ℕ) : 0 < odds n d := prod_pos (by intro i _; omega)
private theorem numerator_pos (n d : ℕ) : 0 < numerator n d :=
  Nat.mul_pos (pow_pos (by decide) _) (odds_pos _ _)

private theorem full_product (n d : ℕ) :
    (∏ i ∈ range (2*d), (2*n+1+i)) = win n d * numerator n d := by
  induction d with
  | zero => simp [win,numerator,odds]
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega, prod_range_succ, prod_range_succ, ih, win_succ]
    simp only [numerator,odds,pow_succ,prod_range_succ]
    ring

private theorem advance (n d : ℕ) :
    win n d * (n+d).centralBinom = numerator n d * n.centralBinom := by
  induction d with
  | zero => simp [win,numerator,odds]
  | succ d ih =>
    rw [win_succ, show n+(d+1)=n+d+1 by omega,
        show ((n+d+1)*win n d)*(n+d+1).centralBinom =
          win n d*((n+d+1)*(n+d+1).centralBinom) by ring, Nat.succ_mul_centralBinom_succ,
        show win n d * (2*(2*(n+d)+1)*(n+d).centralBinom) =
          2*(2*(n+d)+1)*(win n d*(n+d).centralBinom) by ring, ih]
    simp only [numerator,odds,pow_succ,prod_range_succ]
    ring

private theorem win_prod (n d : ℕ) : win n d = ∏ i ∈ range d, (n+i+1) := by
  induction d with
  | zero => simp [win]
  | succ d ih => rw [win_succ, prod_range_succ, ih, Nat.mul_comm]

private theorem separated_orders {p : ℕ} (hp : p.Prime) (n d : ℕ) :
    (win n d).factorization p ≤ (2*d).factorial.factorization p ∨
    (numerator n d).factorization p ≤ (2*d).factorial.factorization p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · left; simp [win]
  by_cases htwo : p=2
  · subst p
    right
    have hodd : ¬2 ∣ odds n d := by
      intro h
      obtain ⟨i,_,hi⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
      change 2 ∣ 2*(n+i)+1 at hi
      omega
    rw [numerator,Nat.factorization_mul (by positivity) (odds_pos _ _).ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hodd,Nat.factorization_factorial_mul Nat.prime_two]
    simp [Nat.factorization_pow, Nat.Prime.factorization_self Nat.prime_two]
  obtain ⟨j,hj,hm⟩ := remove_max (x:=2*n+1) (k:=2*d) hp (by omega) (by omega)
  rw [full_product,Nat.factorization_mul (win_pos _ _).ne' (numerator_pos _ _).ne',
      Finsupp.add_apply] at hm
  have hf := val_le (p:=p) (Nat.factorial_ne_zero (2*d-1)) (Nat.factorial_ne_zero (2*d))
    (Nat.factorial_dvd_factorial (by omega))
  let i := j/2
  have hid : i<d := by dsimp [i]; omega
  by_cases hz : j%2=0
  · left
    have he : 2*n+1+j = 2*(n+i)+1 := by dsimp [i]; omega
    have hmemb : 2*(n+i)+1 ∣ odds n d :=
      dvd_prod_of_mem (fun t => 2*(n+t)+1) (mem_range.mpr hid)
    have hv := val_le (p:=p) (by omega : 2*(n+i)+1≠0) (numerator_pos n d).ne'
      (hmemb.trans (dvd_mul_left (odds n d) (2^d)))
    rw [he] at hm
    omega
  · right
    have he : 2*n+1+j = 2*(n+i+1) := by dsimp [i]; omega
    have hmemb : n+i+1 ∣ win n d := by
      rw [win_prod]
      exact dvd_prod_of_mem (fun t => n+t+1) (mem_range.mpr hid)
    have hv := val_le (p:=p) (Nat.succ_ne_zero _) (win_pos _ _).ne' hmemb
    have h2 : ¬p ∣ 2 := fun h => htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    rw [he,Nat.factorization_mul (by decide) (Nat.succ_ne_zero _), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h2,zero_add] at hm
    omega

/-- If two width-4d descending endpoints are d apart, the lower endpoint
gives the entire width-d factorial square. -/
theorem square_from_pair {m d : ℕ}
    (lower : m.descFactorial (4*d) ∣ m.centralBinom)
    (upper : (m+d).descFactorial (4*d) ∣ (m+d).centralBinom) :
    (m+d).factorial^2 ∣ (2*m).factorial := by
  apply (Erdos727.Aligned.factorial_iff_square_window m d).mpr
  change (win m d)^2 ∣ m.centralBinom
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ (win_pos _ _).ne')
    (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  rcases separated_orders hp m d with hwin | hnum
  · have hmid : (2*d).factorial*(2*d).factorial ∣ (4*d).factorial := by
      simpa only [show 4*d-2*d=2*d by omega] using
        Nat.factorial_mul_factorial_dvd_factorial (by omega : 2*d≤4*d)
    have hv := val_le (p:=p) (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.centralBinom_ne_zero _) (hmid.trans ((Nat.factorial_dvd_descFactorial m (4*d)).trans lower))
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply] at hv
    omega
  · have hsplit : m.descFactorial (3*d) * win m d = (m+d).descFactorial (4*d) := by
      simpa only [Nat.add_sub_cancel,show 4*d-d=3*d by omega,win] using
        (Nat.descFactorial_mul_descFactorial (n:=m+d) (by omega : d≤4*d))
    have hreserve : (2*d).factorial*win m d ∣ (m+d).centralBinom := by
      apply dvd_trans _ upper
      rw [← hsplit]
      exact Nat.mul_dvd_mul ((Nat.factorial_dvd_factorial (by omega : 2*d≤3*d)).trans
        (Nat.factorial_dvd_descFactorial m (3*d))) (dvd_refl _)
    have hr := val_le (p:=p) (mul_ne_zero (Nat.factorial_ne_zero _) (win_pos _ _).ne')
      (Nat.centralBinom_ne_zero _) hreserve
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (win_pos _ _).ne', Finsupp.add_apply] at hr
    have he := congrArg (fun k : ℕ => k.factorization p) (advance m d)
    simp only [Nat.factorization_mul (win_pos _ _).ne' (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (numerator_pos _ _).ne' (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply] at he
    omega

private theorem descending_of_square {a k : ℕ} (h : (a+k).factorial^2 ∣ (2*a).factorial) :
    (a+k).descFactorial k ∣ (a+k).centralBinom := by
  have hs := (Erdos727.Aligned.factorial_iff_square_window a k).mp h
  change (win a k)^2 ∣ a.centralBinom at hs
  apply Nat.dvd_of_mul_dvd_mul_left (win_pos a k)
  change win a k * win a k ∣ win a k * (a+k).centralBinom
  rw [advance,←sq]
  exact hs.trans (dvd_mul_left _ _)

def PairSupply : Prop := ∀ d : ℕ, ∃ m : ℕ,
  m.descFactorial (4*d) ∣ m.centralBinom ∧
  (m+d).descFactorial (4*d) ∣ (m+d).centralBinom

/-- The two-endpoint supply is equivalent to the original infinitude in #727. -/
theorem pair_iff_original : PairSupply ↔ (type_of% @Erdos727.erdos_727) := by
  constructor
  · intro h
    apply Erdos727.Aligned.erdos727_iff_one_each_width.mpr
    intro d
    obtain ⟨m,hl,hu⟩ := h d
    exact ⟨m,square_from_pair hl hu⟩
  · intro h d
    obtain ⟨a,_,ha⟩ := Erdos727.Aligned.arbitrarily_long_square_blocks h (4*d) d 0
    refine ⟨a+4*d,?_,?_⟩
    · simpa using descending_of_square (ha 0 (Nat.zero_le _))
    · simpa only [Nat.add_right_comm a d (4*d)] using descending_of_square (ha d (le_refl _))

theorem pair_implies_both (h : PairSupply) :
    (type_of% @Erdos396.erdos_396) ∧ (type_of% @Erdos727.erdos_727) :=
  ⟨Erdos727.Aligned.erdos727_implies_396 (pair_iff_original.mp h), pair_iff_original.mp h⟩

end Erdos396.PairedEndpoints

#print axioms Erdos396.PairedEndpoints.square_from_pair
#print axioms Erdos396.PairedEndpoints.pair_iff_original
#print axioms Erdos396.PairedEndpoints.pair_implies_both

namespace Erdos396.PairedEndpoints
open Finset

/-- A failed square at the lower end of a descending witness requires an odd
prime in the short denominator and excess valuation in the short odd product. -/
theorem deficit_forces_collision {m d k : ℕ}
    (upper : (m+d).descFactorial (k+d) ∣ (m+d).centralBinom)
    (hbin : d ≤ k.factorial.factorization 2)
    (bad : ¬ (m+d).factorial^2 ∣ (2*m).factorial) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ (∃ i<d, p ∣ m+i+1) ∧
      k.factorial.factorization p < (∏ i ∈ range d, (2*(m+i)+1)).factorization p := by
  have hbad : ¬ (win m d)^2 ∣ m.centralBinom :=
    fun h => bad ((Erdos727.Aligned.factorial_iff_square_window m d).mpr h)
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ (win_pos _ _).ne')
    (Nat.centralBinom_ne_zero _)] at hbad
  push Not at hbad
  obtain ⟨p,hp,hl⟩ := hbad
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hl
  have hsplit : m.descFactorial k * win m d = (m+d).descFactorial (k+d) := by
    simpa only [Nat.add_sub_cancel, Nat.add_sub_cancel_right, win] using
      (Nat.descFactorial_mul_descFactorial (n:=m+d) (by omega : d≤k+d))
  have hreserve : k.factorial*win m d ∣ (m+d).centralBinom := by
    apply dvd_trans _ upper
    rw [← hsplit]
    exact Nat.mul_dvd_mul (Nat.factorial_dvd_descFactorial m k) (dvd_refl _)
  have hr := val_le (p:=p) (mul_ne_zero (Nat.factorial_ne_zero _) (win_pos _ _).ne')
    (Nat.centralBinom_ne_zero _) hreserve
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (win_pos _ _).ne', Finsupp.add_apply] at hr
  have he := congrArg (fun b : ℕ => b.factorization p) (advance m d)
  simp only [Nat.factorization_mul (win_pos _ _).ne' (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (numerator_pos _ _).ne' (Nat.centralBinom_ne_zero _),
    Finsupp.add_apply] at he
  have hnum : k.factorial.factorization p < (numerator m d).factorization p := by omega
  rw [numerator,Nat.factorization_mul (by positivity) (odds_pos _ _).ne', Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hnum
  have hpt : p≠2 := by
    rintro rfl
    have hodd : ¬2 ∣ odds m d := by
      intro hh
      obtain ⟨i,_,hi⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hh
      change 2 ∣ 2*(m+i)+1 at hi
      omega
    simp [Nat.factorization_eq_zero_of_not_dvd hodd,Nat.Prime.factorization_self Nat.prime_two] at hnum
    omega
  have hp2 : ¬p ∣ 2 := fun hh => hpt ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  simp only [Nat.factorization_eq_zero_of_not_dvd hp2, mul_zero, zero_add] at hnum
  have hw : p ∣ win m d := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hl
    omega
  rw [win_prod] at hw
  obtain ⟨i,hi,hiw⟩ := (hp.prime.dvd_finsetProd_iff _).mp hw
  exact ⟨p,hp,hpt,⟨i,mem_range.mp hi,hiw⟩,hnum⟩

private theorem top_odd {p x k : ℕ} (hp : p.Prime) (hpt : p≠2) (hx : 0<x) (hk : 0<k) :
    ∃ j<k, (∏ i ∈ range k, (x+2*i)).factorization p ≤
      (x+2*j).factorization p + (k-1).factorial.factorization p := by
  classical
  obtain ⟨j,hj,hm⟩ := (range k).exists_max_image (fun i => (x+2*i).factorization p)
    ⟨0,mem_range.mpr hk⟩
  have hjk := mem_range.mp hj
  refine ⟨j,hjk,?_⟩
  have cop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun h => hpt ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hd (i) (hi : i<k) : p^((x+2*i).factorization p) ∣ x+2*j :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (hm i (mem_range.mpr hi))
  have hs (i) : p^((x+2*i).factorization p) ∣ x+2*i :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have left : (∑ i ∈ range j, (x+2*i).factorization p) ≤ j.factorial.factorization p := by
    rw [← left_sum]
    apply sum_le_sum
    intro i hi
    have hij := mem_range.mp hi
    apply (hp.pow_dvd_iff_le_factorization (by omega : j-i ≠ 0)).mp
    apply (cop.pow_left _).dvd_of_dvd_mul_left
    simpa only [show x+2*j-(x+2*i)=2*(j-i) by omega] using Nat.dvd_sub (hd i (by omega)) (hs i)
  let r := k-(j+1)
  have hlen : j+1+r=k := by dsimp [r]; omega
  have right : (∑ u ∈ range r, (x+2*(j+1+u)).factorization p) ≤ r.factorial.factorization p := by
    rw [← right_sum]
    apply sum_le_sum
    intro u hu
    have hur := mem_range.mp hu
    apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero u)).mp
    apply (cop.pow_left _).dvd_of_dvd_mul_left
    simpa only [show x+2*(j+1+u)-(x+2*j)=2*(u+1) by omega] using
      Nat.dvd_sub (hs (j+1+u)) (hd (j+1+u) (by omega))
  have hf := val_le (p:=p) (mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero r))
    (Nat.factorial_ne_zero (k-1)) (show j.factorial*r.factorial ∣ (k-1).factorial by
      simpa only [show k-1-j=r by omega] using Nat.factorial_mul_factorial_dvd_factorial (by omega : j≤k-1))
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply] at hf
  rw [Nat.factorization_prod_apply (by intro i _; omega)]
  conv_lhs => arg 1; rw [← hlen]
  rw [sum_range_add, sum_range_succ]
  omega

/-- An unsuccessful square at the end of a real descending witness forces
an odd prime and one of finitely many explicit high prime-power congruences. -/
theorem deficit_forces_residue {m d k : ℕ} (hd : 0<d) (hk : d-1≤k)
    (upper : (m+d).descFactorial (k+d) ∣ (m+d).centralBinom)
    (hbin : d ≤ k.factorial.factorization 2)
    (bad : ¬ (m+d).factorial^2 ∣ (2*m).factorial) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≤2*d-1 ∧ ∃ i<d, ∃ j<d,
      Nat.ModEq p (m+d) i ∧ Nat.ModEq (p^(1+(k.factorial.factorization p -
        (d-1).factorial.factorization p))) (2*(m+d)) (2*j+1) := by
  obtain ⟨p,hp,hpt,⟨v,hv,hvdiv⟩,hnum⟩ := deficit_forces_collision upper hbin bad
  obtain ⟨u,hu,hmax⟩ := top_odd (x:=2*m+1) hp hpt (by omega) hd
  simp only [show ∀ t : ℕ, 2*(m+t)+1=2*m+1+2*t by intro t; omega] at hnum
  have hf := val_le (p:=p) (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _) (Nat.factorial_dvd_factorial hk)
  let e := 1+(k.factorial.factorization p - (d-1).factorial.factorization p)
  have huq : p^e ∣ 2*m+1+2*u := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by dsimp [e]; omega)
  let i := d-(v+1)
  let j := d-(u+1)
  have hi : i<d := by dsimp [i]; omega
  have hj : j<d := by dsimp [j]; omega
  have hm : Nat.ModEq p (m+d) i := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega : i ≤ m+d)]
    simpa only [show m+d-i=m+v+1 by dsimp [i]; omega] using hvdiv
  have hq : Nat.ModEq (p^e) (2*(m+d)) (2*j+1) := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega : 2*j+1≤2*(m+d))]
    simpa only [show 2*(m+d)-(2*j+1)=2*m+1+2*u by dsimp [j]; omega] using huq
  have hpq : p ∣ p^e := dvd_pow_self _ (by dsimp [e]; omega)
  have hmod : Nat.ModEq p (2*i) (2*j+1) := (hm.mul_left 2).symm.trans (hq.of_dvd hpq)
  refine ⟨p,hp,hpt,?_,i,hi,j,hj,hm,hq⟩
  by_cases h : 2*i≤2*j+1
  · exact (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h).mp hmod)).trans (by omega)
  · exact (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega : 2*j+1≤2*i)).mp hmod.symm)).trans (by omega)

end Erdos396.PairedEndpoints

#print axioms Erdos396.PairedEndpoints.deficit_forces_collision
#print axioms Erdos396.PairedEndpoints.deficit_forces_residue
