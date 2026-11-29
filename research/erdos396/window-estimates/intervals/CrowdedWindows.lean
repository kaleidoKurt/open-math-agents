import UnconditionalWindows
import FormalConjectures.ErdosProblems.«727»

/-! Extracting the exact Erdős #727 conclusion from counts of ordinary descending witnesses. -/
namespace Erdos396.CrowdedWindows
open Erdos396.IntervalDeficiency Finset Filter
open scoped Classical
noncomputable section

/-- Ordinary descending endpoints A+i+L with 0≤i<H. -/
def descendingIn (L A H : ℕ) := (range H).filter fun i =>
  (A+i+L).descFactorial L ∣ (A+i+L).centralBinom

def squaresIn (L A H : ℕ) := (range H).filter fun i =>
  (A+i+L).factorial^2 ∣ (2*(A+i)).factorial

/-- The finite discrepancy theorem gives this lower bound for the actual square count. -/
theorem descending_count_le (L A H : ℕ) (hL : 0<L) (hH : 0<H) :
    ((descendingIn L A H).card:ℝ) ≤
      ((squaresIn L A H).card:ℝ)+windowConstant L*(H:ℝ)^windowExponent L := by
  let B := (range H).filter (fun i => actualDisagreement (A+i) L)
  have incl : descendingIn L A H ⊆ squaresIn L A H ∪ B := by
    intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    by_cases hs : (A+i+L).factorial^2 ∣ (2*(A+i)).factorial
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,fun h => hs (h.1.mp hd)⟩)
  have hcount : ((descendingIn L A H).card:ℝ) ≤ (squaresIn L A H).card+(B.card:ℝ) := by
    exact_mod_cast (card_le_card incl).trans (card_union_le _ _)
  exact hcount.trans (add_le_add le_rfl (actual_windows_unconditional A H L hL hH))

/-- At a single fixed width, unbounded excess over the explicit exceptional count
implies infinitely many factorial-square starts. -/
theorem infinite_of_excess {L : ℕ} (hL : 0<L)
    (h : ∀ M : ℕ, ∃ A H : ℕ, 0<H ∧
      (M:ℝ)+windowConstant L*(H:ℝ)^windowExponent L < (descendingIn L A H).card) :
    Set.Infinite {a : ℕ | (a+L).factorial^2 ∣ (2*a).factorial} := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨A,H,hH,hd⟩ := h (M+1)
  have ht := descending_count_le L A H hL hH
  by_contra! hn
  have incl : squaresIn L A H ⊆ range (M+1) := by
    intro i hi
    obtain ⟨_,hs⟩ := mem_filter.mp hi
    have le := hn (A+i) (by exact hs)
    exact mem_range.mpr (by omega)
  have hc : (squaresIn L A H).card ≤ M+1 := by simpa using card_le_card incl
  have hc' : ((squaresIn L A H).card:ℝ) ≤ ((M+1:ℕ):ℝ) := by exact_mod_cast hc
  linarith

/-- Each width in a cofinal set needs only one interval with positive excess. -/
def cofinalPositiveExcess : Prop := ∀ K : ℕ, ∃ L A H : ℕ, K≤L ∧ 0<H ∧
  windowConstant L*(H:ℝ)^windowExponent L < (descendingIn L A H).card

private theorem residue_in_block (b Q r : ℕ) (hQ : 0<Q) : ∃ t < Q, b+t ≡ r [MOD Q] := by
  let d := r+Q-b%Q
  refine ⟨d%Q,Nat.mod_lt _ hQ,?_⟩
  calc
    b+d%Q ≡ b+d [MOD Q] := (Nat.mod_modEq _ _).add_left _
    _ ≡ b%Q+d [MOD Q] := (Nat.mod_modEq _ _).symm.add_right _
    _ = r+Q := by dsimp [d]; have := Nat.mod_lt b hQ; omega
    _ ≡ r [MOD Q] := by simp [Nat.ModEq]

/-- A single positive excess on each of cofinally many widths yields arbitrarily
large square starts in every fixed residue class, including widths zero and one. -/
theorem squares_in_each_residue (h : cofinalPositiveExcess) (k Q r : ℕ) (hQ : 0<Q) :
    Set.Infinite {n : ℕ | n ≡ r [MOD Q] ∧ (n+k).factorial^2 ∣ (2*n).factorial} := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨L,A,H,hk,hH,hd⟩ := h (M+1+k+Q)
  have ht := descending_count_le L A H (by omega) hH
  have hp : 0<(squaresIn L A H).card := by
    by_contra! hc
    have hz := Nat.eq_zero_of_le_zero hc
    rw [hz,Nat.cast_zero,zero_add] at ht
    linarith
  obtain ⟨i,hi⟩ := card_pos.mp hp
  have hs := (mem_filter.mp hi).2
  let a := A+i
  change (a+L).factorial^2 ∣ (2*a).factorial at hs
  obtain ⟨t,ht,hr⟩ := residue_in_block (a+M+1) Q r hQ
  refine ⟨a+M+1+t,⟨hr,?_⟩,by omega⟩
  exact (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (show a+M+1+t+k≤a+L by omega)) 2).trans
    (hs.trans (Nat.factorial_dvd_factorial (by omega)))

/-- The conclusion is the exact type recorded in the pinned catalogue. -/
theorem erdos727_of_cofinal_excess (h : cofinalPositiveExcess) : type_of% @Erdos727.erdos_727 := by
  intro k _
  exact (squares_in_each_residue h k 1 0 (by decide)).mono fun n hn => hn.2

/-- Infinitely many long intervals contain at least H^γ ordinary descending witnesses. -/
def frequentPower (L : ℕ) (γ : ℝ) : Prop := ∀ N : ℕ, ∃ A H : ℕ, N≤H ∧
  (H:ℝ)^γ ≤ (descendingIn L A H).card

theorem excess_of_frequentPower {L : ℕ} {γ : ℝ} (hγ : windowExponent L < γ) (h : frequentPower L γ)
    (M : ℕ) : ∃ A H : ℕ, 0<H ∧ (M:ℝ)+windowConstant L*(H:ℝ)^windowExponent L < (descendingIn L A H).card := by
  let β := windowExponent L
  have hb : 0≤β := le_max' _ 0 (mem_insert_self ..)
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^(γ-β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (windowConstant L+(M:ℝ)+1))
  obtain ⟨A,H,hH,hd⟩ := h (max N 1)
  have h1 : 1≤H := (le_max_right _ _).trans hH
  have hp : 0<(H:ℝ) := by exact_mod_cast h1
  have hz := Real.one_le_rpow (by exact_mod_cast h1 : 1≤(H:ℝ)) hb
  have hh := mul_le_mul_of_nonneg_left (hN H ((le_max_left _ _).trans hH)) (by positivity : 0≤(H:ℝ)^β)
  have hpow : (H:ℝ)^γ = (H:ℝ)^β*(H:ℝ)^(γ-β) := by rw [←Real.rpow_add hp]; congr 1; ring
  rw [hpow] at hd
  refine ⟨A,H,h1,?_⟩
  change (M:ℝ)+windowConstant L*(H:ℝ)^β < _
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0≤(M:ℝ) by positivity)]

theorem cofinal_excess_of_midpoint (h : ∀ L ≥ 2, frequentPower L ((1+windowExponent L)/2)) :
    cofinalPositiveExcess := by
  intro K
  let L := max K 2
  have hl : 2≤L := le_max_right ..
  obtain ⟨A,H,hH,hd⟩ := excess_of_frequentPower
    (show windowExponent L < (1+windowExponent L)/2 by linarith [windowExponent_lt_one L]) (h L hl) 0
  exact ⟨L,A,H,le_max_left ..,hH,by simpa using hd⟩

theorem erdos727_of_crowded_descending
    (h : ∀ L ≥ 2, frequentPower L ((1+windowExponent L)/2)) : type_of% @Erdos727.erdos_727 :=
  erdos727_of_cofinal_excess (cofinal_excess_of_midpoint h)

/-- Infinitude in the catalogue gives arbitrarily long *complete* blocks of
ordinary descending hits at each shorter width. -/
theorem complete_descending_blocks (h : type_of% @Erdos727.erdos_727) (L H : ℕ) :
    ∃ A : ℕ, descendingIn L A H = range H := by
  obtain ⟨A,hA⟩ := (h (L+H+2) (by omega)).nonempty
  refine ⟨A,Finset.filter_eq_self.mpr ?_⟩
  intro i hi
  have hiH := mem_range.mp hi
  let b := A+i
  have hf : (b+L).factorial^2 ∣ (2*b).factorial :=
    (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (show b+L≤A+(L+H+2) by dsimp [b]; omega)) 2).trans
      (hA.trans (Nat.factorial_dvd_factorial (by dsimp [b]; omega)))
  have hW : b.factorial*(b+L).descFactorial L = (b+L).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : L≤b+L))
  have hC : b.factorial^2*b.centralBinom=(2*b).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    simpa only [pow_two,mul_comm,mul_left_comm,mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial b b
  rw [←hW,←hC,mul_pow,Nat.mul_dvd_mul_iff_left (by positivity)] at hf
  exact Erdos396.Seeded.square_implies_descending (L:=L) (a:=b) hf

theorem crowded_descending_of_erdos727 (h : type_of% @Erdos727.erdos_727) (L : ℕ) :
    frequentPower L ((1+windowExponent L)/2) := by
  intro N
  let H := max 1 N
  obtain ⟨A,he⟩ := complete_descending_blocks h L H
  refine ⟨A,H,le_max_right ..,?_⟩
  rw [he,card_range]
  have h1 : (1:ℝ)≤H := by exact_mod_cast (le_max_left 1 N)
  simpa using Real.rpow_le_rpow_of_exponent_le h1
    (show (1+windowExponent L)/2 ≤ 1 by linarith [windowExponent_lt_one L])

/-- One strict excess per cofinal width characterizes the catalogue proposition. -/
theorem erdos727_iff_cofinal_excess : (type_of% @Erdos727.erdos_727) ↔ cofinalPositiveExcess :=
  ⟨fun h => cofinal_excess_of_midpoint (fun L _ => crowded_descending_of_erdos727 h L),erdos727_of_cofinal_excess⟩

theorem erdos727_iff_crowded_descending : (type_of% @Erdos727.erdos_727) ↔
    ∀ L ≥ 2, frequentPower L ((1+windowExponent L)/2) :=
  ⟨fun h L _ => crowded_descending_of_erdos727 h L, erdos727_of_crowded_descending⟩

/-- If #727 fails, every sufficiently wide descending problem has a uniform
sublinear power bound on the number of witnesses in every translated interval. -/
theorem eventual_uniform_bound_of_not_727 (h : ¬ (type_of% @Erdos727.erdos_727)) :
    ∃ K : ℕ, ∀ L ≥ K, ∀ A H : ℕ, 0<H →
      ((descendingIn L A H).card:ℝ) ≤ windowConstant L*(H:ℝ)^windowExponent L := by
  by_contra! hc
  apply h
  apply erdos727_of_cofinal_excess
  intro K
  obtain ⟨L,hL,A,H,hH,hits⟩ := hc K
  exact ⟨L,A,H,hL,hH,hits⟩

end
end Erdos396.CrowdedWindows
#print axioms Erdos396.CrowdedWindows.infinite_of_excess
#print axioms Erdos396.CrowdedWindows.squares_in_each_residue
#print axioms Erdos396.CrowdedWindows.erdos727_of_cofinal_excess
#print axioms Erdos396.CrowdedWindows.erdos727_of_crowded_descending
#print axioms Erdos396.CrowdedWindows.erdos727_iff_cofinal_excess
#print axioms Erdos396.CrowdedWindows.erdos727_iff_crowded_descending
#print axioms Erdos396.CrowdedWindows.eventual_uniform_bound_of_not_727
