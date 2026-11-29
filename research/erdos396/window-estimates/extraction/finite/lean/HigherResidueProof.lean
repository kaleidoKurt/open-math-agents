import OMAReductions.R_Erdos727_erdos_727_R1_H4_R1

/-! Proof of the registered endpoint obstruction. The factorial comparison follows
kaleidoKurt's Aligned727, building on GlobalARB and mattdorman. Removing a
maximal odd-product factor bounds the other valuations by a factorial. -/
namespace Erdos727.ResidueProof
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

private def win (n d : ℕ) := (n+d).descFactorial d
private def odds (n d : ℕ) := ∏ i ∈ range d, (2*(n+i)+1)
private def numerator (n d : ℕ) := 2^d * odds n d

private theorem win_succ (n d : ℕ) : win n (d+1) = (n+d+1)*win n d :=
  Nat.succ_descFactorial_succ (n+d) d

private theorem win_pos (n d : ℕ) : 0 < win n d := Nat.descFactorial_pos.mpr (by omega)
private theorem odds_pos (n d : ℕ) : 0 < odds n d := prod_pos (by intro i _; omega)
private theorem numerator_pos (n d : ℕ) : 0 < numerator n d :=
  Nat.mul_pos (pow_pos (by decide) _) (odds_pos _ _)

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

private theorem factorial_iff_square_window (a k : ℕ) :
    (a+k).factorial ^ 2 ∣ (2*a).factorial ↔ ((a+k).descFactorial k)^2 ∣ a.centralBinom := by
  have hw : a.factorial * (a+k).descFactorial k = (a+k).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : k ≤ a+k))
  have hc : a.factorial^2 * a.centralBinom = (2*a).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa only [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial a a)
  rw [← hw, ← hc, mul_pow, Nat.mul_dvd_mul_iff_left (by positivity)]

/-- A failed square at the lower end of a descending witness requires an odd
prime in the short denominator and excess valuation in the short odd product. -/
theorem deficit_forces_collision {m d k : ℕ}
    (upper : (m+d).descFactorial (k+d) ∣ (m+d).centralBinom)
    (hbin : d ≤ k.factorial.factorization 2)
    (bad : ¬ (m+d).factorial^2 ∣ (2*m).factorial) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ (∃ i<d, p ∣ m+i+1) ∧
      k.factorial.factorization p < (∏ i ∈ range d, (2*(m+i)+1)).factorization p := by
  have hbad : ¬ (win m d)^2 ∣ m.centralBinom :=
    fun h => bad ((factorial_iff_square_window m d).mpr h)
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

end Erdos727.ResidueProof

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R1.H1 := by
  intro d n hd hn hw bad
  have he : n-d+d=n := by omega
  have hbin : d ≤ (2*d).factorial.factorization 2 := by
    rw [Nat.factorization_factorial_mul Nat.prime_two]
    omega
  simpa only [he] using Erdos727.ResidueProof.deficit_forces_residue
    (m:=n-d) (d:=d) (k:=2*d) (by omega) (by omega)
    (by simpa only [he,show 2*d+d=3*d by omega] using hw) hbin (by simpa only [he] using bad)
