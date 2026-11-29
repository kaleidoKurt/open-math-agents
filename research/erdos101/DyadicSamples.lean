import IndependentLists
import PopularDyadic

/-! An independent list of roots per coordinate controls collisions of the dyadic map.
The source and target of a popular translation may be different finite sets. -/
namespace DyadicSamples
open Finset PopularDyadic IndependentLists
open scoped Classical
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def labels (S : Finset V) (r : ℕ) (p : Fin (r+1) → S) (i : Fin r) : V :=
  (p i.succ:V)-(2:ℝ) • (p i.castSucc:V)

theorem difference_chain (S : Finset V) (r : ℕ) (p q : Fin (r+1) → S)
    (h : labels S r p = labels S r q) (i : Fin (r+1)) :
    (p i:V)-(q i:V) = (2:ℝ)^i.val • ((p 0:V)-(q 0:V)) := by
  have step (j : Fin r) : (p j.succ:V)-(q j.succ:V) =
      (2:ℝ) • ((p j.castSucc:V)-(q j.castSucc:V)) := by
    have he : (p j.succ:V)-(2:ℝ) • (p j.castSucc:V) =
        (q j.succ:V)-(2:ℝ) • (q j.castSucc:V) := congrFun h j
    linear_combination (norm := module) he
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [step i,ih,smul_smul]; simp [pow_succ,mul_comm]

theorem collision_count (S : Finset V) (r : ℕ) :
    (collisions univ (labels S r)).card ≤ S.card^(r+2) := by
  let C := collisions univ (labels S r)
  let f (e : C) : (Fin (r+1) → S) × S := (e.1.1,e.1.2 0)
  have hi : Function.Injective f := by
    rintro ⟨⟨p,q⟩,he⟩ ⟨⟨p',q'⟩,he'⟩ h
    obtain rfl : p=p' := congrArg Prod.fst h
    have hq : q 0=q' 0 := congrArg Prod.snd h
    have hcode : labels S r q = labels S r q' :=
      (collision_spec he).2.symm.trans (collision_spec he').2
    have heq : q=q' := by
      funext i
      apply Subtype.ext
      apply sub_eq_zero.mp
      simpa [hq] using difference_chain S r q q' hcode i
    cases heq
    rfl
  simpa [C,pow_succ] using Fintype.card_le_of_injective f hi

theorem image_count (S : Finset V) (r : ℕ) :
    (univ.image (labels S r)).card ≤ (doubledDifferences S).card^r := by
  let U := Fintype.piFinset fun _ : Fin r => doubledDifferences S
  have hs : univ.image (labels S r) ⊆ U := by
    rintro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr
      ⟨((p i.succ:V),(p i.castSucc:V)),mem_product.mpr ⟨(p i.succ).2,(p i.castSucc).2⟩,rfl⟩
  simpa [U] using card_le_card hs

def row (A B : Finset V) (v : V) := A.filter fun a => a+v∈B

omit [Module ℝ V] in
private theorem common_le (A B : Finset V) (v w : V) :
    (row A B v ∩ row A B w).card ≤ overlap B (v-w) := by
  apply card_le_card_of_injOn (fun a : V => a+w)
  · intro a ha
    obtain ⟨hv,hw⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2,by
      rw [show a+w+(v-w) = a+v by abel]; exact (mem_filter.mp hv).2⟩
  · intro a _ b _ he
    exact add_right_cancel he

private theorem collision_mass (A B S : Finset V) (r : ℕ)
    (cap : ∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4)
    {e : (Fin (r+1) → S) × (Fin (r+1) → S)} (he : e ∈ collisions univ (labels S r)) :
    2*(∑ i, (row A B (e.1 i) ∩ row A B (e.2 i)).card) ≤ 3*B.card := by
  let d : V := (e.1 0:V)-(e.2 0:V)
  obtain ⟨hne,hcode⟩ := collision_spec he
  have hd : d ≠ 0 := by
    intro h
    apply hne
    funext i
    apply Subtype.ext
    have hh : (e.1 i:V)-(e.2 i:V) = (2:ℝ)^i.val • d := difference_chain S r e.1 e.2 hcode i
    exact sub_eq_zero.mp (by simpa only [h,smul_zero] using hh)
  let k (i : Fin (r+1)) := (2:ℝ)^i.val
  have hki : Function.Injective k := fun _ _ h =>
    Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective h)
  have hk (t : ℝ) (ht : t∈univ.image k) : 0<t := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact pow_pos (by norm_num) _
  have hray := ray_overlap B cap d hd (univ.image k) hk
  rw [sum_image hki.injOn] at hray
  apply (Nat.mul_le_mul_left 2 (sum_le_sum (fun i _ => ?_))).trans hray
  simpa only [difference_chain S r e.1 e.2 hcode i] using common_le A B (e.1 i) (e.2 i)

/-- The full finite hereditary inequality at every integer choice of list length and number
of coordinates. A and B have at most n points. Only B is required to satisfy the cap. -/
theorem hereditary_finite (A B S : Finset V) (n r k : ℕ) (hn : 0<n)
    (hA : A.card ≤ n) (hB : B.card ≤ n)
    (cap : ∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4)
    (δ : ℝ) (hδ : 0≤δ) (hpop : ∀ v ∈ S, δ*n ≤ (row A B v).card) :
    (S.card:ℝ)^(r+1)*δ^(k*(r+1)) ≤ ((doubledDifferences S).card:ℝ)^r +
      (S.card:ℝ)^(r+2)*(3/(2*(r+1:ℕ):ℝ))^(k*(r+1)) := by
  let m := r+1
  let j := k*m
  let P := (univ : Finset (Fin m → S))
  let f := labels S r
  let R (p : Fin m → S) (i : Fin m) := row A B (p i)
  let ρ : ℝ := 3/(2*(m:ℝ))
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hscale : (m:ℝ)*(ρ*n)=3*(n:ℝ)/2 := by
    dsimp [ρ]
    field_simp
  have hhi (e) (he : e∈collisions P f) : (∑ i, ((R e.1 i ∩ R e.2 i).card:ℝ)) ≤ (m:ℝ)*(ρ*n) := by
    have hex : (2:ℝ)*(∑ i, ((R e.1 i ∩ R e.2 i).card:ℝ)) ≤ 3*B.card := by
      exact_mod_cast collision_mass A B S r cap he
    have hb' : (B.card:ℝ) ≤ n := by exact_mod_cast hB
    rw [hscale]
    linarith
  have hi := quantitative P A f m k hm R (fun _ _ _ => filter_subset ..)
    (δ*n) (ρ*n) (mul_nonneg hδ (Nat.cast_nonneg _)) (fun p _ i => hpop (p i) (p i).2) hhi
  have hsame : @Finset.image _ _ (Classical.decEq (Fin r → V)) f P = P.image f :=
    congrArg (fun inst => @Finset.image _ _ inst f P) (Subsingleton.elim _ _)
  rw [hsame] at hi
  have hp : (P.card:ℝ)=(S.card:ℝ)^m := by simp [P]
  have him : ((P.image f).card:ℝ) ≤ ((doubledDifferences S).card:ℝ)^r := by exact_mod_cast image_count S r
  have hc : ((collisions P f).card:ℝ) ≤ (S.card:ℝ)^(r+2) := by exact_mod_cast collision_count S r
  have ha' : (A.card:ℝ) ≤ n := by exact_mod_cast hA
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  change (S.card:ℝ)^m*δ^j ≤ ((doubledDifferences S).card:ℝ)^r + (S.card:ℝ)^(r+2)*ρ^j
  apply le_of_mul_le_mul_right (a := (n:ℝ)^j) _ (pow_pos hn' j)
  calc
    _ = (P.card:ℝ)*(δ*n)^j := by rw [hp,mul_pow]; ring
    _ ≤ _ := hi
    _ ≤ ((doubledDifferences S).card:ℝ)^r*(n:ℝ)^j + (S.card:ℝ)^(r+2)*(ρ*n)^j := by
      exact add_le_add (mul_le_mul him (pow_le_pow_left₀ (Nat.cast_nonneg _) ha' j) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hc (pow_nonneg (mul_nonneg hρ (Nat.cast_nonneg _)) j))
    _ = _ := by rw [mul_pow]; ring

/-- info: 'DyadicSamples.hereditary_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hereditary_finite

end
end DyadicSamples
