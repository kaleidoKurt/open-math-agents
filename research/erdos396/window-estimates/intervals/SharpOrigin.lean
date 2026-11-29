import DeficientWords

/-! Sharp positive-root upper exponents for deficient sites at every prime. -/
namespace Erdos396.DeficientWords
open Erdos396.IntervalDeficiency Finset
noncomputable section

/-- The positive root of x²−a x−b. -/
def quad (a b : ℝ) := (a+Real.sqrt (a^2+4*b))/2

def growth (p : ℕ) : ℝ := if p=2 then quad 1 1 else quad (p/2:ℕ) p

def exponent (p : ℕ) := Real.log (growth p)/Real.log p

private def weight (p b : ℕ) : ℝ := if p=2 then 1 else if b=0 then growth p+1 else growth p

private theorem quad_sq (a b : ℝ) (hb : 0≤b) : (quad a b)^2=a*quad a b+b := by
  have h := Real.sq_sqrt (show 0≤a^2+4*b by positivity)
  dsimp [quad]; nlinarith

private theorem quad_bounds (a b P : ℝ) (ha : 1≤a) (hb : 1≤b) (hp : a≤P)
    (hP : a*P+b < P^2) : 1 < quad a b ∧ quad a b < P := by
  have h1 : 1 < Real.sqrt (a^2+4*b) := Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg a])
  have h2 : Real.sqrt (a^2+4*b) < 2*P-a := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  dsimp [quad]; constructor <;> linarith

private theorem prime_twice_half {p : ℕ} (hp : p.Prime) (h : p≠2) : p=2*(p/2)+1 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two h
  omega

theorem growth_bounds {p : ℕ} (hp : p.Prime) : 1<growth p ∧ growth p < p := by
  by_cases h : p=2
  · subst p; simpa [growth] using quad_bounds 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have he := prime_twice_half hp h
    have hn : 1≤p/2 := by have:=hp.two_le; omega
    have hr : (p:ℝ)=2*((p/2:ℕ):ℝ)+1 := by exact_mod_cast he
    rw [growth,if_neg h]
    apply quad_bounds
    · exact_mod_cast hn
    · exact_mod_cast hp.one_lt.le
    · exact_mod_cast (show p/2≤p by omega)
    · have hn' : (1:ℝ)≤(p/2:ℕ) := by exact_mod_cast hn
      nlinarith [sq_nonneg ((p/2:ℕ):ℝ), mul_nonneg (show 0≤(p:ℝ) by positivity) (show 0≤(p:ℝ)-(p/2:ℕ)-1 by linarith),
        mul_pos (show 0<(p:ℝ) by exact_mod_cast hp.pos) (show 0<(p:ℝ)-(p/2:ℕ)-1 by linarith)]

private theorem one_le_weight {p : ℕ} (hp : p.Prime) (b : ℕ) : 1 ≤ weight p b := by
  have := (growth_bounds hp).1
  unfold weight
  split
  · exact le_rfl
  · split <;> linarith

/-- The weights are the positive eigenvector of the normalized two-state transfer. -/
private theorem weight_step {p b : ℕ} (hp : p.Prime) (hb : b≤1) :
    (low p b:ℝ)*weight p 0*growth p + ((p-low p b:ℕ):ℝ)*weight p 1 =
      weight p b*(growth p)^2 := by
  by_cases h : p=2
  · subst p; interval_cases b <;> norm_num [low,weight,growth,quad_sq]
  have he := prime_twice_half hp h
  let v := growth p
  let k := p/2
  have hR : (p:ℝ) = 2*(k:ℝ)+1 := by exact_mod_cast he
  have hpoly : v^2=(k:ℝ)*v+(p:ℝ) := by simpa [v,k,growth,h] using quad_sq (p/2:ℕ) p (by positivity)
  rw [hR] at hpoly
  have hpoly' := congrArg (fun x : ℝ => x*v) hpoly
  have h0 : low p 0=k+1 := by dsimp [low,k]; omega
  have h1 : low p 1=k := by simp [low,k]
  interval_cases b
  · simp only [h0,weight,if_neg h,if_neg Nat.one_ne_zero, show p-(k+1)=k by dsimp [k]; omega, Nat.cast_add,Nat.cast_one]
    change ((k:ℝ)+1)*(v+1)*v+(k:ℝ)*v=(v+1)*v^2
    nlinarith
  · simp only [h1,weight,if_neg h,if_neg Nat.one_ne_zero, show p-k=k+1 by dsimp [k]; omega, Nat.cast_add,Nat.cast_one]
    change (k:ℝ)*(v+1)*v+((k:ℝ)+1)*v=v*v^2
    nlinarith

private theorem words_spectral {p : ℕ} (hp : p.Prime) (D : ℕ) (b : ℕ) (hb : b≤1) :
    ((words p b D).card:ℝ)+1 ≤ ((p:ℝ)+2)*weight p b*(growth p)^D := by
  let K : ℝ := p+2
  have hG := (growth_bounds hp).1
  have hW (c:ℕ) := one_le_weight hp c
  change _ ≤ K*weight p b*(growth p)^D
  induction D using Nat.twoStepInduction generalizing b with
  | zero =>
    simp only [words,card_singleton,Nat.cast_one,pow_zero,mul_one]
    have hw := hW b; dsimp [K]; nlinarith [mul_nonneg (show 0≤(p:ℝ) by positivity) (sub_nonneg.mpr hw)]
  | one =>
    have hc : (words p b 1).card ≤ p+1 := by
      refine (card_insert_le _ _).trans ?_
      have h := card_image_le (s:=range (low p b)) (f:=fun d : ℕ => [d])
      rw [card_range] at h
      have : low p b ≤ p := by dsimp [low]; omega
      omega
    have hc' : ((words p b 1).card:ℝ)+1 ≤ K := by dsimp [K]; exact_mod_cast (show (words p b 1).card+1≤p+2 by omega)
    apply hc'.trans
    rw [pow_one]; calc
      K ≤ K*weight p b := le_mul_of_one_le_right (by dsimp [K]; positivity) (hW b)
      _ ≤ _ := le_mul_of_one_le_right (by have := hW b; dsimp [K]; positivity) hG.le
  | more k ih0 ih1 =>
    let a := low p b
    let c := p-a
    have hsum : a+c=p := by dsimp [a,c,low]; omega
    have hsumR : (a:ℝ)+(c:ℝ)=(p:ℝ) := by exact_mod_cast hsum
    have hn : ((words p b (k+2)).card:ℝ) ≤ 1+(a:ℝ)*(words p 0 (k+1)).card+(c:ℝ)*(words p 1 k).card := by
      exact_mod_cast words_count_step p b k
    have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hrec : ((words p b (k+2)).card:ℝ)+1 ≤
        (a:ℝ)*((words p 0 (k+1)).card+1) + (c:ℝ)*((words p 1 k).card+1) := by linarith
    apply hrec.trans
    calc
      _ ≤ (a:ℝ)*(K*weight p 0*(growth p)^(k+1))+(c:ℝ)*(K*weight p 1*(growth p)^k) := by
        gcongr
        · exact ih1 0 (by decide)
        · exact ih0 1 (by decide)
      _ = K*(growth p)^k*((a:ℝ)*weight p 0*growth p+(c:ℝ)*weight p 1) := by ring
      _ = _ := by rw [weight_step hp hb]; ring

theorem exponent_bounds {p : ℕ} (hp : p.Prime) : 0<exponent p ∧ exponent p<1 := by
  have hg := growth_bounds hp
  have hpR : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hlog := Real.log_pos hpR
  exact ⟨div_pos (Real.log_pos hg.1) hlog, (div_lt_one hlog).mpr (Real.log_lt_log (by linarith [hg.1]) hg.2)⟩

private theorem root_as_power {p : ℕ} (hp : p.Prime) : (p:ℝ)^exponent p=growth p := by
  have hpR : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hlog := (Real.log_pos hpR).ne'
  rw [Real.rpow_def_of_pos (by linarith : 0<(p:ℝ)),exponent,
      show Real.log p*(Real.log (growth p)/Real.log p)=Real.log (growth p) by field_simp,
      Real.exp_log (by linarith [(growth_bounds hp).1])]

/-- The exact dominant-root upper exponent, uniformly for all positive X.
The explicit prime-dependent constant is deliberately coarse. -/
theorem deficient_power_bound {p : ℕ} (hp : p.Prime) (X : ℕ) (hX : 0<X) :
    ((deficient p X).card:ℝ) ≤ ((p:ℝ)+2)^3*(X:ℝ)^exponent p := by
  let j := Nat.log p X
  have hincl : deficient p X ⊆ deficient p (p^(j+1)) := by
    intro n hn
    obtain ⟨hm,hc⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans (Nat.lt_pow_succ_log_self hp.one_lt X)),hc⟩
  have hd : ((deficient p X).card:ℝ) ≤ (words p 0 (j+1)).card := by
    exact_mod_cast (card_le_card hincl).trans (deficient_le_word_count hp _)
  have hw := words_spectral hp (j+1) 0 (by decide)
  have hG := growth_bounds hp
  have hw0 : weight p 0 ≤ (p:ℝ)+2 := by
    simp only [weight]; split
    · linarith [show 0≤(p:ℝ) by positivity]
    · simp; linarith [hG.2]
  have hp0 : 0 ≤ (p:ℝ) := by positivity
  have hjR : (p:ℝ)^j ≤ X := by exact_mod_cast Nat.pow_log_le_self p hX.ne'
  have hj : (growth p)^j ≤ (X:ℝ)^exponent p := by
    calc
      (growth p)^j = ((p:ℝ)^j)^exponent p := by
        nth_rw 1 [←root_as_power hp]; rw [←Real.rpow_mul_natCast hp0,←Real.rpow_natCast_mul hp0, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hjR (exponent_bounds hp).1.le
  rw [pow_succ] at hw
  have hC : ((p:ℝ)+2)*weight p 0*((growth p)^j*growth p) ≤
      ((p:ℝ)+2)*((p:ℝ)+2)*((X:ℝ)^exponent p*((p:ℝ)+2)) := by
    have hg0 : 0≤growth p := by linarith [hG.1]
    gcongr
    first | exact hw0 | exact hj | positivity | linarith [hG.2]
  linarith [hd,hw,hC]

end
end Erdos396.DeficientWords
#print axioms Erdos396.DeficientWords.growth_bounds
#print axioms Erdos396.DeficientWords.exponent_bounds
#print axioms Erdos396.DeficientWords.deficient_power_bound
