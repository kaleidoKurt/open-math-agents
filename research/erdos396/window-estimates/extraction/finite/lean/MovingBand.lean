import MidpointEndpoint
import MixedDensity

/-! Moving prime bands for genuine descending windows. The midpoint alignment
comes from MidpointEndpoint; MixedDensity bounds omitted small primes uniformly
in the height of the interval. The large-prime contribution uses only spacing. -/
namespace Erdos396.MovingBand
open Finset Filter Erdos396.AnchorCrossing Erdos396.Progression

def middle (H A B : ℕ) := (TopWindow.oddBand H).filter fun p => A<p ∧ p≤B

def modulus (H A B : ℕ) := ∏ p ∈ middle H A B,p^Midpoint.exponent H p

def bad (H n : ℕ) := (range H).filter fun i =>
  ¬(n-H+1+i) ∣ (n-H+1+i).centralBinom

def small (H n A : ℕ) := MixedAffine.familyFailures (Nat.primesLE A) id
  (fun _=>1) (fun _=>n-H+1) (fun _=>1) (fun _=>n-H+1) (fun _=>1) H

def upper (H B : ℕ) := (TopWindow.oddBand H).filter fun p => B<p

/-- Every failed position either fails a valuation at an omitted small prime
or is divisible by an omitted large prime. -/
theorem failure_cover {H n A B : ℕ} (hH : 6≤H) (hd : Descending H n)
    (hm : modulus H A B ∣ 2*n+1) :
    bad H n ⊆ small H n A ∪ (upper H B).biUnion (fun p=>ShortWindow.highSites p H (n-H+1) 1) := by
  intro i hi
  obtain ⟨hir,hf⟩ := mem_filter.mp hi
  have hih := mem_range.mp hir
  let x := n-H+1+i
  have hn := hd.1
  have hx : n-H<x := by dsimp [x]; omega
  have hxn : x≤n := by dsimp [x]; omega
  obtain ⟨p,_,hp,ho,hdef,hpx,_,_,_,_,hbound⟩ := failed_site_anchor hH hn hx hxn hd.2 hf
  have hpBand : p∈TopWindow.oddBand H :=
    mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  by_cases hA : p≤A
  · apply mem_union_left
    exact mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨hA,hp⟩,mem_filter.mpr
      ⟨hir,by simpa [id,x] using hdef⟩⟩
  by_cases hB : B<p
  · apply mem_union_right
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hpBand,hB⟩,mem_filter.mpr
      ⟨hir,by simpa [x] using hpx⟩⟩
  have hmid : p∈middle H A B := mem_filter.mpr ⟨hpBand,by omega⟩
  have ham := (dvd_prod_of_mem (fun p=>p^Midpoint.exponent H p) hmid).trans hm
  have hxd : x∣n.descFactorial H := by
    rw [Nat.descFactorial_eq_prod_range]
    have h := dvd_prod_of_mem (fun j=>n-j) (mem_range.mpr (show n-x<H by omega))
    simpa [Nat.sub_sub_self hxn] using h
  have hval := (Nat.factorization_le_iff_dvd (by omega : x≠0) (Nat.centralBinom_ne_zero _)).mpr
    (hxd.trans hd.2) p
  have hc := Midpoint.first_possible_loss hp ho ham hpx hxn (hdef.trans_le hval)
  have hw := Midpoint.reaches_width H hp
  omega

/-- A finite certificate in terms of the actual exceptional small-prime sites
and the individual spacings of the unaligned large primes. -/
theorem finite_bound {H n A B : ℕ} (hH : 6≤H) (hd : Descending H n)
    (hm : modulus H A B ∣ 2*n+1) :
    (bad H n).card ≤ (small H n A).card + ∑ p ∈ upper H B, (H/p+1) := by
  apply (card_le_card (failure_cover hH hd hm)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans (sum_le_sum _)
  intro p hp
  have hprime := Nat.prime_of_mem_primesLE (mem_of_mem_erase (mem_filter.mp hp).1)
  simpa [ShortWindow.highPeriod] using ShortWindow.high_site_count hprime.pos H (n-H+1) 1

theorem run_of_few {H n t : ℕ} (hn : H≤n) (ht : 0<t) (hf : (bad H n).card<H/t) :
    ∃ v, n-H≤v ∧ v+t≤n ∧ ∀ i<t,v+i+1∣(v+i+1).centralBinom := by
  classical
  by_contra hnone
  have hsub : range (H/t) ⊆ (bad H n).image (fun z=>z/t) := by
    intro b hb
    have hb' := mem_range.mp hb
    have hend := (Nat.le_div_iff_mul_le ht).mp (show b+1≤H/t by omega)
    rw [Nat.add_mul,one_mul] at hend
    have hbad : ¬ ∀ i<t, n-H+b*t+i+1∣(n-H+b*t+i+1).centralBinom := by
      intro h; exact hnone ⟨_,by omega,by omega,h⟩
    push Not at hbad
    obtain ⟨i,hi,hfail⟩ := hbad
    apply mem_image.mpr
    refine ⟨b*t+i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · simpa only [show n-H+1+(b*t+i)=n-H+b*t+i+1 by omega] using hfail
    · rw [Nat.mul_comm b t,Nat.mul_add_div ht,Nat.div_eq_of_lt hi,Nat.add_zero]
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_range] at hc
  omega

private theorem prime_budget (C : ℕ) : ∃ N : ℕ, ∀ H≥N, C*(2*H).primeCounting≤H := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  obtain ⟨y,hy⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
    (2*(C:ℝ)*(Real.log 4+1)+1))
  obtain ⟨N,hN⟩ := exists_nat_ge (max x y)
  refine ⟨N+1,?_⟩
  intro H hH
  have hNH : N≤2*H := by omega
  have hh : max x y ≤ ((2*H:ℕ):ℝ) := hN.trans (by exact_mod_cast hNH)
  have hc := hx (↑(2*H:ℕ)) ((le_max_left _ _).trans hh)
  have hl := hy (↑(2*H:ℕ)) ((le_max_right _ _).trans hh)
  rw [Nat.floor_natCast] at hc
  have hlog : 0<Real.log (↑(2*H:ℕ)) := by
    have : 0≤2*(C:ℝ)*(Real.log 4+1) := by positivity
    linarith
  have hc' := (le_div_iff₀ hlog).mp hc
  have hp : 0≤(C:ℝ) := by positivity
  have hi := mul_le_mul_of_nonneg_left hc' hp
  have hh' := mul_le_mul_of_nonneg_left (show 2*(C:ℝ)*(Real.log 4+1)≤Real.log (↑(2*H:ℕ)) by linarith) (show 0≤(H:ℝ) by positivity)
  have hh'' : ((C:ℝ)*((2*H).primeCounting:ℝ))*Real.log (↑(2*H:ℕ))≤ (H:ℝ)*Real.log (↑(2*H:ℕ)) := by
    calc
      _ = (C:ℝ)*(((2*H).primeCounting:ℝ)*Real.log (↑(2*H:ℕ))) := mul_assoc .. 
      _ ≤ _ := hi
      _ = (H:ℝ)*(2*(C:ℝ)*(Real.log 4+1)) := by push_cast; ring
      _ ≤ _ := hh'
  exact_mod_cast (le_of_mul_le_mul_right hh'' hlog)

theorem upper_budget {H t : ℕ} (ht : 0<t) :
    (∑ p ∈ upper H (H/t), (H/p+1)) ≤ t*(2*H).primeCounting := by
  calc
    _ ≤ ∑ _ ∈ upper H (H/t),t := sum_le_sum fun p hp => by
      have h := mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primesLE (mem_of_mem_erase h.1)
      have hh := (Nat.div_lt_iff_lt_mul ht).mp h.2
      have hd := (Nat.div_lt_iff_lt_mul hprime.pos).mpr (by simpa [Nat.mul_comm] using hh : H<t*p)
      omega
    _ = t*(upper H (H/t)).card := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [←Nat.primesLE_card_eq_primeCounting]
      apply card_le_card
      intro p hp
      obtain ⟨h,pr⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase (mem_filter.mp hp).1)
      exact Nat.mem_primesLE.mpr ⟨by omega,pr⟩

/-- All three inequalities are computable from the width and the proposed
length. The cubic floor leaves room between the two ends of the band. -/
def affordable (H t : ℕ) : Prop :=
  6+4*t+t^3≤H ∧
  (∑ p ∈ Nat.primesLE t, MixedAffine.threshold p 1 1 (4*t*(Nat.primesLE t).card))≤H ∧
  4*t*t*(2*H).primeCounting≤H

instance (H t : ℕ) : Decidable (affordable H t) := by unfold affordable; infer_instance

theorem eventually_affordable (t : ℕ) : ∃ N : ℕ, ∀ H≥N, affordable H t := by
  obtain ⟨P,hP⟩ := prime_budget (4*t*t)
  let W := ∑ p ∈ Nat.primesLE t, MixedAffine.threshold p 1 1 (4*t*(Nat.primesLE t).card)
  refine ⟨max (max P W) (6+4*t+t^3),?_⟩
  intro H hH
  exact ⟨(le_max_right ..).trans hH,(le_max_right P W).trans ((le_max_left ..).trans hH),
    hP H ((le_max_left P W).trans ((le_max_left ..).trans hH))⟩

theorem extract_of_affordable {t H n : ℕ} (ht : 0<t) (hH : affordable H t)
    (hd : Descending H n) (hm : modulus H t (H/t)∣2*n+1) :
    ∃ v, n-H≤v ∧ v+t≤n ∧ ∀ i<t,v+i+1∣(v+i+1).centralBinom := by
  obtain ⟨hbig,hWH,hsecond⟩ := hH
  let S := Nat.primesLE t
  have hfirst : 4*t*(small H n t).card≤H :=
    MixedAffine.family_uniform S id (fun _=>1) (fun _=>1) (fun _ h=>Nat.prime_of_mem_primesLE h)
      (by simp) (4*t) H hWH (fun _=>n-H+1) (fun _=>n-H+1) (fun _=>1) (by simp)
  have hcover := (finite_bound (by omega) hd hm).trans (Nat.add_le_add_left (upper_budget (H:=H) ht) _)
  have hmul := Nat.mul_le_mul_left (4*t) hcover
  have hbound : 4*(t*(bad H n).card) ≤ 2*H := by
    rw [Nat.mul_add,Nat.mul_assoc 4 t _,←Nat.mul_assoc (4*t) t _] at hmul
    omega
  apply run_of_few hd.1 ht
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le ht).mpr
  rw [Nat.succ_mul,Nat.mul_comm (bad H n).card]
  omega

/-- For all sufficiently large widths this restricted alignment supplies an
actual run, uniformly in the height of the true descending endpoint. -/
theorem eventually_extract (t : ℕ) (ht : 0<t) : ∃ N : ℕ, ∀ H≥N, ∀ n,
    Descending H n → modulus H t (H/t)∣2*n+1 →
    ∃ v, n-H≤v ∧ v+t≤n ∧ ∀ i<t,v+i+1∣(v+i+1).centralBinom := by
  obtain ⟨N,hN⟩ := eventually_affordable t
  exact ⟨N,fun H hH _ => extract_of_affordable ht (hN H hH)⟩

/-- A width schedule, fixed independently of any supplied witnesses. Its lower
cutoff t goes to infinity and its upper cutoff H/t has relative size at most 1/t.
One witness at any sufficiently large width for each t suffices. -/
theorem erdos727_iff_moving_band :
    ∃ N : ℕ→ℕ, (∀ t,t^2≤N t) ∧
    ((type_of% @Erdos727.erdos_727) ↔ ∀ t : ℕ, 0<t → ∃ H≥N t, ∃ n,
      Descending H n ∧ modulus H t (H/t)∣2*n+1) := by
  classical
  let F (t : ℕ) := if ht : 0<t then (eventually_extract t ht).choose else 0
  let N (t : ℕ) := max (max 6 (t^2)) (F t)
  refine ⟨N,fun t=>(le_max_right 6 _).trans (le_max_left ..),?_⟩
  constructor
  · intro h t _
    have h6 : 6≤N t := (le_max_left 6 _).trans (le_max_left ..)
    obtain ⟨n,hn,hm⟩ := Midpoint.erdos727_iff_midpoint.mp h (N t) h6
    refine ⟨N t,le_rfl,n,hn,(prod_dvd_prod_of_subset _ _ (fun p=>p^Midpoint.exponent (N t) p) ?_).trans hm⟩
    exact filter_subset ..
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro t
    by_cases ht : 0<t
    · obtain ⟨H,hH,n,hd,hm⟩ := h t ht
      have hf : (eventually_extract t ht).choose≤H := by
        have := (le_max_right (max 6 (t^2)) (F t)).trans hH
        simpa [F,ht] using this
      obtain ⟨v,_,_,hv⟩ := (eventually_extract t ht).choose_spec H hf n hd hm
      exact ⟨v,hv⟩
    · exact ⟨0,by omega⟩

/-- A deterministic moving cutoff, evaluated using only elementary integer
operations and the finite prime counts at the given width. -/
def lowerCutoff (H : ℕ) := Nat.findGreatest (affordable H) H

def upperCutoff (H : ℕ) := H/lowerCutoff H

theorem lowerCutoff_tendsto : Tendsto lowerCutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  obtain ⟨N,hN⟩ := eventually_affordable t
  filter_upwards [eventually_ge_atTop N] with H hH
  have h := hN H hH
  have hs := h.1
  exact Nat.le_findGreatest (show t≤H by omega) h

theorem upperCutoff_sublinear :
    Tendsto (fun H : ℕ => (upperCutoff H:ℝ)/H) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lowerCutoff_tendsto.eventually_ge_atTop (k+1))
  refine ⟨max N 1,?_⟩
  intro H hH
  have hl := hN H ((le_max_left ..).trans hH)
  have hpos : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hb : (k+1)*upperCutoff H≤H :=
    (Nat.mul_le_mul_right _ hl).trans (Nat.mul_div_le H (lowerCutoff H))
  have hbr : ((k:ℝ)+1)*(upperCutoff H:ℝ)≤H := by exact_mod_cast hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hk
  apply (div_le_div_iff₀ hpos (show (0:ℝ)<k+1 by positivity)).mpr
  simpa [mul_comm] using hbr

/-- Cofinal genuine endpoints at the predetermined moving band are equivalent
to the exact catalogue conjecture. Every fixed prime is eventually omitted
at the lower end, and the upper cutoff is sublinear in the width. -/
theorem erdos727_iff_fixed_cutoffs :
    (type_of% @Erdos727.erdos_727) ↔ ∀ K : ℕ, ∃ H≥K, ∃ n,
      Descending H n ∧ modulus H (lowerCutoff H) (upperCutoff H)∣2*n+1 := by
  constructor
  · intro h K
    let H := max 6 K
    obtain ⟨n,hd,hm⟩ := Midpoint.erdos727_iff_midpoint.mp h H (le_max_left ..)
    refine ⟨H,le_max_right ..,n,hd,(prod_dvd_prod_of_subset _ _ (fun p=>p^Midpoint.exponent H p)
      (filter_subset ..)).trans hm⟩
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro t
    obtain ⟨K,hK⟩ := eventually_atTop.mp (lowerCutoff_tendsto.eventually_ge_atTop (t+1))
    obtain ⟨H,hH,n,hd,hm⟩ := h K
    have hl := hK H hH
    have hpos : 0<lowerCutoff H := by omega
    have hbudget : affordable H (lowerCutoff H) := Nat.findGreatest_of_ne_zero rfl hpos.ne'
    obtain ⟨v,_,_,hv⟩ := extract_of_affordable hpos hbudget hd hm
    exact ⟨v,fun i hi => hv i (by omega)⟩

end Erdos396.MovingBand

#print axioms Erdos396.MovingBand.finite_bound
#print axioms Erdos396.MovingBand.eventually_extract
#print axioms Erdos396.MovingBand.erdos727_iff_moving_band

#print axioms Erdos396.MovingBand.lowerCutoff_tendsto
#print axioms Erdos396.MovingBand.upperCutoff_sublinear
#print axioms Erdos396.MovingBand.erdos727_iff_fixed_cutoffs
