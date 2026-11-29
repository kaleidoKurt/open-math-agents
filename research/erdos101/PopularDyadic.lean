import PopularShiftEnergy
import FormalConjectures.ErdosProblems.«101»

/-! Large translations of a finite set with no five collinear points.
The cap is used only to bound the total overlap along one oriented ray. -/
namespace PopularDyadic
open Finset PopularShiftEnergy EuclideanGeometry
open scoped Classical
noncomputable section
variable {V : Type*} [AddCommGroup V]

def overlap (A : Finset V) (v : V) := (A.filter fun x => x+v ∈ A).card

theorem overlap_neg (A : Finset V) (v : V) : overlap A (-v) = overlap A v := by
  apply card_equiv (Equiv.addRight (-v))
  intro x
  simp [add_assoc,and_comm]

theorem overlap_differences (A : Finset V) (v : V) : overlap A v = (differences A v).card := by
  apply card_bij (fun x _ => (x+v,x))
  · intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,by change x+v-x=v; simp⟩
  · intro x _ y _ h
    exact congrArg Prod.snd h
  · rintro ⟨x,y⟩ hp
    obtain ⟨hxy,hv⟩ := mem_filter.mp hp
    have he : y+v=x := by rw [←hv]; abel
    exact ⟨y,mem_filter.mpr ⟨(mem_product.mp hxy).2,he ▸ (mem_product.mp hxy).1⟩,Prod.ext he rfl⟩

theorem total_overlap (A D : Finset V) : ∑ v ∈ D, overlap A v ≤ A.card^2 := by
  simp_rw [overlap_differences,differences]
  rw [sum_card_fiberwise_eq_card_filter (A ×ˢ A) D (fun p : V × V => p.1-p.2)]
  exact (card_filter_le ..).trans_eq (by simp [sq])

/-- Inclusion-exclusion and translation of the common starting point. -/
theorem difference_overlap (A : Finset V) (v w : V) :
    overlap A v + overlap A w ≤ A.card + overlap A (v-w) := by
  let P := A.filter fun x => x+v ∈ A
  let Q := A.filter fun x => x+w ∈ A
  have hu : P∪Q ⊆ A := union_subset (filter_subset ..) (filter_subset ..)
  have hi : (P∩Q).card ≤ overlap A (v-w) := by
    apply card_le_card_of_injOn (fun x : V => x+w)
    · intro x hx
      obtain ⟨hP,hQ⟩ := mem_inter.mp hx
      apply mem_filter.mpr
      exact ⟨(mem_filter.mp hQ).2,by rw [show x+w+(v-w) = x+v by abel]; exact (mem_filter.mp hP).2⟩
    · intro x _ y _ h
      exact add_right_cancel h
  have hun := card_le_card hu
  have hh := card_inter_add_card_union P Q
  change P.card + Q.card ≤ _
  omega

variable [Module ℝ V]

/-- Opposite signs together account for all directed pairs on a common line. -/
theorem ray_overlap (A : Finset V)
    (cap : ∀ x y : V, (A.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4)
    (d : V) (hd : d ≠ 0) (K : Finset ℝ) (hK : ∀ t ∈ K, 0<t) :
    2*(∑ t ∈ K, overlap A (t • d)) ≤ 3*A.card := by
  let N := K.image Neg.neg
  let D := K ∪ N
  have hdis : Disjoint K N := by
    apply disjoint_left.mpr
    intro t ht hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    linarith [hK _ ht,hK _ hu]
  have h0 (t : ℝ) (ht : t∈D) : t≠0 := by
    rcases mem_union.mp ht with ht|ht
    · exact (hK _ ht).ne'
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact neg_ne_zero.mpr (hK _ hu).ne'
  have per (x : V) (hx : x∈A) : (D.filter fun t => x+t • d ∈ A).card ≤ 3 := by
    let L := A.filter fun z => z ∈ line[ℝ,x,x+d]
    have hxL : x ∈ L := mem_filter.mpr ⟨hx,left_mem_affineSpan_pair ..⟩
    have hi : (D.filter fun t => x+t • d ∈ A).card ≤ (L.erase x).card := by
      apply card_le_card_of_injOn (fun t : ℝ => x+t • d)
      · intro t ht
        obtain ⟨ht,hy⟩ := mem_filter.mp ht
        refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hy,?_⟩⟩
        · simp [smul_ne_zero (h0 t ht) hd]
        · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
          exact ⟨t,by rw [AffineMap.lineMap_apply_module']; abel_nf⟩
      · intro t _ u _ he
        exact smul_left_injective ℝ hd (add_left_cancel he)
    have hL : L.card ≤ 4 := cap _ _
    rw [card_erase_of_mem hxL] at hi
    omega
  have count : (∑ t ∈ D, overlap A (t • d)) ≤ 3*A.card := calc
    _ = ∑ x ∈ A, (D.filter fun t => x+t • d ∈ A).card := by
      simp only [overlap,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ A, 3 := sum_le_sum per
    _ = _ := by simp [mul_comm]
  rw [show D=K∪N from rfl,sum_union hdis] at count
  have negsum : (∑ t ∈ N, overlap A (t • d)) = ∑ t ∈ K, overlap A (t • d) := by
    rw [show N=K.image Neg.neg from rfl,sum_image (neg_injective.injOn : Set.InjOn (Neg.neg : ℝ → ℝ) (K : Set ℝ))]
    simp only [neg_smul,overlap_neg]
  omega

/-- The power-of-two progression is forbidden already above density 13/20. -/
theorem no_dyadic (A H : Finset V) (hn : 0<A.card)
    (cap : ∀ x y : V, (A.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4)
    (δ : ℝ) (hδ : 13/20 < δ) (hpop : ∀ v ∈ H, δ*A.card ≤ overlap A v)
    (d : V) (hd : d ≠ 0) :
    ¬ ∀ i : Fin 5, ∃ v ∈ H, ∃ w ∈ H, v-w = (2:ℝ)^i.val • d := by
  intro hall
  let K := (univ : Finset (Fin 5)).image (fun i => (2:ℝ)^i.val)
  have hc : K.card=5 := by
    rw [show K = _ from rfl, card_image_of_injective _ (by
      intro i j he
      exact Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective he))]
    simp
  have hp (t : ℝ) (ht : t∈K) : 0<t := by obtain ⟨i,_,rfl⟩ := mem_image.mp ht; positivity
  have hlow (t : ℝ) (ht : t∈K) : (2*δ-1)*(A.card:ℝ) ≤ overlap A (t • d) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨v,hv,w,hw,he⟩ := hall i
    have h : (overlap A v:ℝ)+overlap A w ≤ A.card+(overlap A (v-w):ℝ) := by
      exact_mod_cast difference_overlap A v w
    rw [he] at h
    linarith [hpop v hv,hpop w hw]
  have lower := sum_le_sum hlow
  simp [hc] at lower
  have upper : (2:ℝ)*(∑ t ∈ K, (overlap A (t • d):ℝ)) ≤ 3*A.card := by
    exact_mod_cast ray_overlap A cap d hd K hp
  have hpos : (0:ℝ)<A.card := by exact_mod_cast hn
  nlinarith [mul_pos (show 0<20*δ-13 by linarith) hpos]

def doubledDifferences (H : Finset V) := (H ×ˢ H).image fun p => p.1-(2:ℝ) • p.2

/-- Equal consecutive discrepancies force all five coordinate differences to form a
dyadic chain. No assumption on translation multiplicities is needed for this implication. -/
theorem fifth_power (H : Finset V)
    (hforbid : ∀ d : V, d ≠ 0 → ¬ ∀ i : Fin 5, ∃ v ∈ H, ∃ w ∈ H, v-w = (2:ℝ)^i.val • d) :
    H.card^5 ≤ (doubledDifferences H).card^4 := by
  let D := doubledDifferences H
  let f (u : Fin 5 → H) (i : Fin 4) : D :=
    ⟨(u i.succ : V)-(2:ℝ) • (u i.castSucc : V),mem_image.mpr
      ⟨((u i.succ : V),(u i.castSucc : V)),mem_product.mpr ⟨(u i.succ).2,(u i.castSucc).2⟩,rfl⟩⟩
  have hinj : Function.Injective f := by
    intro u v he
    let d : V := (u 0:V)-(v 0:V)
    have step (i : Fin 4) : (u i.succ:V)-(v i.succ:V) =
        (2:ℝ) • ((u i.castSucc:V)-(v i.castSucc:V)) := by
      have hh : (u i.succ:V)-(2:ℝ) • (u i.castSucc:V) =
          (v i.succ:V)-(2:ℝ) • (v i.castSucc:V) := congrArg Subtype.val (congrFun he i)
      linear_combination (norm := module) hh
    have diff (i : Fin 5) : (u i:V)-(v i:V) = (2:ℝ)^i.val • d := by
      induction i using Fin.induction with
      | zero => simp [d]
      | succ i ih => rw [step i,ih,smul_smul]; simp [pow_succ,mul_comm]
    have hd : d=0 := by
      by_contra hne
      apply hforbid d hne
      intro i
      exact ⟨u i,(u i).2,v i,(v i).2,diff i⟩
    funext i
    exact Subtype.ext (sub_eq_zero.mp (by simpa [hd] using diff i))
  simpa [D] using Fintype.card_le_of_injective f hinj

/-- All discrepancies v−2w remain popular. Symmetry of H and exclusion of zero are unnecessary. -/
theorem discrepancies_popular (A H : Finset V) (δ : ℝ)
    (hpop : ∀ v ∈ H, δ*A.card ≤ overlap A v) (u : V) (hu : u∈doubledDifferences H) :
    (3*δ-2)*(A.card:ℝ) ≤ overlap A u := by
  obtain ⟨⟨v,w⟩,hvw,rfl⟩ := mem_image.mp hu
  have one (a b : V) : (overlap A a:ℝ)+overlap A b ≤ A.card + (overlap A (a-b):ℝ) := by
    exact_mod_cast difference_overlap A a b
  have he : v-(2:ℝ) • w = (v-w)-w := by module
  change _ ≤ (overlap A (v-(2:ℝ) • w):ℝ)
  rw [he]
  linarith [one v w,one (v-w) w,hpop v (mem_product.mp hvw).1,hpop w (mem_product.mp hvw).2]

/-- The fixed-translation obstruction, uniform in the ambient real vector space. -/
theorem popular_bound (A H : Finset V) (hn : 0<A.card)
    (cap : ∀ x y : V, (A.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4)
    (δ : ℝ) (hδ : 2/3 < δ) (hpop : ∀ v ∈ H, δ*A.card ≤ overlap A v) :
    (H.card:ℝ)^5*(3*δ-2)^4 ≤ (A.card:ℝ)^4 := by
  let D := doubledDifferences H
  have lower : (D.card:ℝ)*((3*δ-2)*A.card) ≤ ∑ u ∈ D, (overlap A u:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (discrepancies_popular A H δ hpop)
  have upper : (∑ u ∈ D, (overlap A u:ℝ)) ≤ (A.card:ℝ)^2 := by exact_mod_cast total_overlap A D
  have hD : (D.card:ℝ)*(3*δ-2) ≤ A.card := by
    apply le_of_mul_le_mul_right (a := (A.card:ℝ)) _ (by exact_mod_cast hn)
    simpa only [mul_assoc,sq] using lower.trans upper
  have henc : (H.card:ℝ)^5 ≤ (D.card:ℝ)^4 := by
    exact_mod_cast fifth_power H (no_dyadic A H hn cap δ (by linarith) hpop)
  calc
    _ ≤ (D.card:ℝ)^4*(3*δ-2)^4 := mul_le_mul_of_nonneg_right henc (by positivity)
    _ = ((D.card:ℝ)*(3*δ-2))^4 := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hD 4

/-- The actual cap used by Erdős 101, on its registered real plane.
The line-trace argument follows @barislabs's note #189753. -/
theorem erdos101_popular_bound (A H : Finset ℝ²) (hne : A.Nonempty)
    (cap : NonCollinearFor 5 (A : Set ℝ²)) (δ : ℝ) (hδ : 2/3<δ)
    (hpop : ∀ v ∈ H, δ*A.card ≤ overlap A v) :
    (H.card:ℝ)^5*(3*δ-2)^4 ≤ (A.card:ℝ)^4 := by
  apply popular_bound A H (card_pos.mpr hne) _ δ hδ hpop
  intro a b
  by_contra! h
  obtain ⟨U,sub,five⟩ := exists_subset_card_eq (show 5 ≤ (A.filter fun p => p∈line[ℝ,a,b]).card by omega)
  apply cap (U : Set ℝ²) (coe_subset.mpr (sub.trans (filter_subset ..))) U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (sub hp)).2
  exact ⟨t,ht.symm⟩

/-- info: 'PopularDyadic.fifth_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fifth_power

/-- info: 'PopularDyadic.erdos101_popular_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos101_popular_bound

end
end PopularDyadic
