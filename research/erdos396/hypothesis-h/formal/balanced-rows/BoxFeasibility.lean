import RatioBoxes

/-! # Product-compatible open prime-size intervals -/
namespace Erdos396.BalancedRows
open Filter
open scoped Topology

private def UpperHalf (v : ℝ) : Prop := ∃ a : ℕ, (a:ℝ)+1/2<v ∧ v<(a:ℝ)+1

private theorem two_upper {T : ℝ} (hT : 1<T) :
    ∃ u v : ℝ, UpperHalf u ∧ UpperHalf v ∧ u*v=T := by
  let k := ⌊T-3/4⌋₊+1
  let v : ℝ := k+3/4
  have hnon : 0 ≤ T-3/4 := by linarith
  have hfloor := Nat.floor_le hnon
  have hfloor' := Nat.lt_floor_add_one (T-3/4)
  have h1 : T<v := by dsimp [v,k]; push_cast; linarith
  have h2 : v<2*T := by dsimp [v,k]; push_cast; linarith
  have hv : 0<v := by linarith
  refine ⟨T/v,v,⟨0,?_,?_⟩,⟨k,?_,?_⟩,div_mul_cancel₀ _ hv.ne'⟩
  · push_cast; apply (lt_div_iff₀ hv).2; linarith
  · push_cast; apply (div_lt_iff₀ hv).2; linarith
  · dsimp [v]; linarith
  · dsimp [v]; linarith

private theorem many_upper (k : ℕ) {T : ℝ} (hT : 1<T) :
    ∃ vs : List ℝ, vs.length=k+2 ∧ vs.prod=T ∧ ∀ v∈vs, UpperHalf v := by
  induction k generalizing T with
  | zero =>
    obtain ⟨u,v,hu,hv,hp⟩ := two_upper hT
    refine ⟨[u,v],rfl,by simpa using hp,?_⟩
    simpa using And.intro hu hv
  | succ k ih =>
    obtain ⟨vs,hlen,hprod,hm⟩ := ih (T:=T/(3/4)) (by apply (lt_div_iff₀ (by norm_num)).2; linarith)
    refine ⟨(3/4)::vs,by simp [hlen],by simp [hprod]; ring,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact ⟨0,by norm_num,by norm_num⟩
    · exact hm v h

private theorem box_at {D a : ℕ} {α s : ℝ} (hs : 0<s)
    (hlo : ((a:ℝ)+1/2)*s^D<α) (hhi : α<((a:ℝ)+1)*s^D) :
    ∃ J : Box D α, J.lo<s ∧ s<J.hi := by
  have below : ∀ᶠ y in 𝓝 s, ((a:ℝ)+1/2)*y^D < α :=
    (show ContinuousAt (fun y : ℝ => ((a:ℝ)+1/2)*y^D) s by fun_prop).tendsto.eventually
      (eventually_lt_nhds hlo)
  have above : ∀ᶠ y in 𝓝 s, α < ((a:ℝ)+1)*y^D :=
    (show ContinuousAt (fun y : ℝ => ((a:ℝ)+1)*y^D) s by fun_prop).tendsto.eventually
      (eventually_gt_nhds hhi)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (below.and (above.and (eventually_gt_nhds hs)))
  have hhi' : s+ε/2 ∈ Metric.ball s ε := by rw [Metric.mem_ball,Real.dist_eq]; simp [abs_of_pos (show 0<ε/2 by linarith)]; linarith
  have hlo' : s-ε/2 ∈ Metric.ball s ε := by rw [Metric.mem_ball,Real.dist_eq]; simp [abs_of_pos (show 0<ε/2 by linarith)]; linarith
  refine ⟨⟨s-ε/2,s+ε/2,a,(hball hlo').2.2,by linarith,(hball hhi').1,(hball hlo').2.1⟩,by linarith,by linarith⟩

private theorem lift_list {D : ℕ} (hD : 0<D) {α : ℝ} (hα : 0<α) (vs : List ℝ)
    (hv : ∀ v∈vs, UpperHalf v) :
    ∃ ss : List ℝ, ss.length=vs.length ∧ ss.prod^D=α^vs.length/vs.prod ∧
      0 < ss.prod ∧ ∀ s∈ss, ∃ J : Box D α, J.lo<s ∧ s<J.hi := by
  induction vs with
  | nil => exact ⟨[],rfl,by simp,by simp,by simp⟩
  | cons v vs ih =>
    obtain ⟨a,hl,hu⟩ := hv v (List.mem_cons_self ..)
    have hvp : 0<v := by
      have : 0≤(a:ℝ) := by positivity
      linarith
    obtain ⟨ss,len,prod,pos,box⟩ := ih (fun w h => hv w (List.mem_cons_of_mem _ h))
    let s : ℝ := (α/v)^((D:ℝ)⁻¹)
    have hs : 0<s := Real.rpow_pos_of_pos (div_pos hα hvp) _
    have hsD : s^D=α/v := Real.rpow_inv_natCast_pow (div_nonneg hα.le hvp.le) hD.ne'
    refine ⟨s::ss,by simp [len],?_,by simpa using mul_pos hs pos,?_⟩
    · simp only [List.prod_cons,List.length_cons,mul_pow,hsD,prod,pow_succ]; ring
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hm
      · apply box_at (a:=a) hs
        · rw [hsD,mul_div_assoc',div_lt_iff₀ hvp]; nlinarith only [mul_pos hα (sub_pos.mpr hl)]
        · rw [hsD,mul_div_assoc',lt_div_iff₀ hvp]; nlinarith only [mul_pos hα (sub_pos.mpr hu)]
      · exact box z hm

/-- When the leading coefficients satisfy α^e>β^D, the permitted size intervals
contain e positive factor centres whose product is exactly the row coefficient β. -/
theorem product_compatible_boxes {D e : ℕ} {α β : ℝ} (hD : 0<D) (he : 2≤e)
    (hα : 0<α) (hβ : 0<β) (hcompat : β^D<α^e) :
    ∃ ss : List ℝ, ss.length=e ∧ ss.prod=β ∧
      ∀ s∈ss, ∃ J : Box D α, J.lo<s ∧ s<J.hi := by
  have pos := pow_pos hβ D
  obtain ⟨vs,hlen,hprod,hv⟩ := many_upper (e-2) ((one_lt_div pos).mpr hcompat)
  have len : vs.length=e := by omega
  obtain ⟨ss,length,prd,hs,hbox⟩ := lift_list hD hα vs hv
  refine ⟨ss,length.trans len,(pow_left_inj₀ hs.le hβ.le hD.ne').mp ?_,hbox⟩
  rw [prd,len,hprod]; field_simp

#print axioms product_compatible_boxes
end Erdos396.BalancedRows
