import PivotSplits

namespace Erdos396.IntervalDeficiency
open Finset

def window (a L : ℕ) := ∏ i ∈ Icc 1 L, (a+i)

def slack (L : ℕ) := 4*L*L+2*L+2

def localFailure (p a L : ℕ) : Prop :=
  carries p a < 2*(window a L).factorization p ∨
  carries p (a+L) < (window a L).factorization p ∨
  ∃ i ∈ Icc 1 L, carries p (a+i) < (a+i).factorization p

/-- The large base-power block at the reflected point loses at most 2i carries. -/
theorem reflected_carries {p e i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    e-2*i ≤ carries p (p^e-i) := by
  let x := p^e-i
  let b := max (e+1) (Nat.log p (x+x)+1)
  have hlog : Nat.log p (x+x)<b := by dsimp [b]; omega
  change e-2*i ≤ carries p x
  rw [carries,Nat.centralBinom_eq_two_mul_choose,two_mul x,Nat.factorization_choose' hp hlog]
  have incl : Ico (2*i+1) (e+1) ⊆ ((Ico 1 b).filter (fun k => p^k ≤ x%p^k+x%p^k)) := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,?_⟩
    let q := p^k
    have hkq : k < q := Nat.lt_pow_self hp.one_lt
    have hpe : e < p^e := Nat.lt_pow_self hp.one_lt
    have hd : q ∣ x+i := by
      change p^k ∣ p^e-i+i
      rw [Nat.sub_add_cancel (by omega : i ≤ p^e)]
      exact pow_dvd_pow _ (by omega)
    have hmod : x+i ≡ (q-i)+i [MOD q] := by
      rw [Nat.sub_add_cancel (by omega : i≤q)]
      exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
    have hrem : x%q=(q-i)%q := hmod.add_right_cancel' i
    rw [Nat.mod_eq_of_lt (by omega : q-i < q)] at hrem
    change q ≤ x%q+x%q
    omega
  simpa using card_le_card incl

private theorem window_order (p a L : ℕ) :
    (window a L).factorization p = ∑ i ∈ Icc 1 L, (a+i).factorization p := by
  rw [window,Nat.factorization_prod (by intro i hi; have := (mem_Icc.mp hi).1; omega),
    Finsupp.finsetSum_apply]

/-- The valuation of the full product exceeds that of its highest-order factor
by at most L², uniformly in both p and the translation. -/
theorem window_pivot {p a L : ℕ} (hp : p.Prime) (hL : 0 < L) :
    ∃ i ∈ Icc 1 L, let e := (a+i).factorization p
        (window a L).factorization p ≤ e+L*L ∧
        (∀ j∈Icc 1 L, (a+j).factorization p ≤ e) := by
  let s := Icc 1 L
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => (a+i).factorization p)
    (show s.Nonempty from ⟨L,mem_Icc.mpr ⟨hL,le_rfl⟩⟩)
  refine ⟨i,hi,?_,hmax⟩
  have hrest (j : ℕ) (hj : j∈s.erase i) : (a+j).factorization p ≤ L := by
    obtain ⟨hn,hs⟩ := mem_erase.mp hj
    by_contra! h
    let q := p^(L+1)
    have hq : L+1 < q := Nat.lt_pow_self hp.one_lt
    have hdj : q ∣ a+j := (pow_dvd_pow _ h).trans (Nat.ordProj_dvd _ _)
    have hdi : q ∣ a+i := (pow_dvd_pow _ (h.trans_le (hmax j hs))).trans (Nat.ordProj_dvd _ _)
    have eq := ((Nat.modEq_zero_iff_dvd.mpr hdj).trans (Nat.modEq_zero_iff_dvd.mpr hdi).symm).add_left_cancel' a
    have hj' := (mem_Icc.mp hs).2
    have hi' := (mem_Icc.mp hi).2
    exact hn (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (show j < q by omega), Nat.mod_eq_of_lt (show i < q by omega)] using eq)
  have cardle : (s.erase i).card ≤ L := (card_erase_le).trans (by simp [s])
  have sumle := ((s.erase i).sum_le_card_nsmul _ L hrest).trans (Nat.mul_le_mul_right L cardle)
  have eq := s.sum_erase_add (fun j => (a+j).factorization p) hi
  rw [window_order]
  change ∑ j ∈ s, (a+j).factorization p ≤ _
  omega

/-- Any failure of any one of the three local tests yields one near-deficient
shifted site. Its permitted slack depends on L alone. -/
theorem failure_has_site {p a L : ℕ} (hp : p.Prime) (hL : 0 < L) (hbad : localFailure p a L) :
    ∃ j ≤ L, carries p (a+j) < (a+j).factorization p + slack L := by
  obtain ⟨i,hi,hw,hm⟩ := window_pivot (a:=a) hp hL
  obtain ⟨hi1,hiL⟩ := mem_Icc.mp hi
  rcases hbad with hb | hb | ⟨j,hj,hb⟩
  · let e := (a+i).factorization p
    by_cases he : 2*L < e
    · let u := (a+i)/p^e
      have hunit : ¬p∣u := Nat.not_dvd_ordCompl hp (by omega)
      have hfac : p^e*u = a+i := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
      have hlarge : e < p^e := Nat.lt_pow_self hp.one_lt
      have hl := left_pivot_split hp e u i hunit (by omega)
      rw [hfac, Nat.add_sub_cancel] at hl
      have hlow := reflected_carries (e:=e) hp hi1
      have htwo : (2:ℕ).factorization p ≤ 1 := Nat.factorization_le_of_le_pow (by simpa using hp.two_le)
      refine ⟨i,hiL,?_⟩
      have hs := carries_scale hp e u
      rw [hfac] at hs
      change (window a L).factorization p ≤ e + L*L at hw
      change carries p (a+i) < e + slack L
      dsimp [slack]
      nlinarith [Nat.sub_add_cancel (show 2*i≤e by omega)]
    · refine ⟨0,by omega,?_⟩
      rw [Nat.add_zero]
      change (window a L).factorization p ≤ e+L*L at hw
      dsimp [slack]; nlinarith
  · let e := (a+i).factorization p
    by_cases he : 2*L < e
    · let u := (a+i)/p^e
      have heq : p^e*u = a+i := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
      have hlarge : e < p^e := Nat.lt_pow_self hp.one_lt
      have hright := right_pivot_split hp e u (L-i) (by omega)
      have hscale := carries_scale hp e u
      rw [heq, show a+i+(L-i)=a+L by omega] at hright
      rw [heq] at hscale
      refine ⟨i,hiL,?_⟩
      change (window a L).factorization p ≤ e+L*L at hw
      change carries p (a+i) < e+slack L
      dsimp [slack]; nlinarith
    · refine ⟨L,le_rfl,?_⟩
      change (window a L).factorization p ≤ e+L*L at hw
      dsimp [slack]; nlinarith
  · exact ⟨j,(mem_Icc.mp hj).2,by dsimp [slack]; omega⟩

open Classical in
/-- The number of exceptions for the three local tests in an interval at any
height is bounded by L+1 copies of a single origin count, plus the sentinels. -/
theorem window_exception_count {p : ℕ} (hp : p.Prime) (A H L w : ℕ) (hL : 0 < L) (hH : H≤p^w) :
    ((range H).filter (fun i => localFailure p (A+i) L)).card ≤
      (L+1)*(((range (p^(w+slack L))).filter (fun r => carries p r < r.factorization p)).card+1) := by
  let f (j : ℕ) := (range H).filter (fun i => carries p (A+j+i) < (A+j+i).factorization p+slack L)
  have incl : ((range H).filter (fun i => localFailure p (A+i) L)) ⊆ (range (L+1)).biUnion f := by
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hs⟩ := failure_has_site hp hL hb
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hi, by simpa [Nat.add_right_comm] using hs⟩⟩
  refine (card_le_card incl).trans (card_biUnion_le.trans ?_)
  have hh := (range (L+1)).sum_le_card_nsmul (fun j => (f j).card) _
      (fun j _ => interval_to_origin hp (A+j) H w (slack L) hH)
  simpa using hh

end Erdos396.IntervalDeficiency
#print axioms Erdos396.IntervalDeficiency.reflected_carries
#print axioms Erdos396.IntervalDeficiency.window_pivot
#print axioms Erdos396.IntervalDeficiency.failure_has_site
#print axioms Erdos396.IntervalDeficiency.window_exception_count
