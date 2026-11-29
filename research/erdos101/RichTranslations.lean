import HereditaryExpansion
import MergedBoundedRatios

/-! A power saving for the number of popular translations into a set with no five collinear
points. The dependent random choice lemmas in merged PR 38197 are adapted from Adam McKenna;
the popular-difference estimate is by @yves-pires. The use of them together here follows
@ubuwaits's restricted-sums proof in that PR with the two vertex classes of different sizes. -/
namespace RichTranslations
open Finset PopularDyadic DyadicSamples HereditaryExpansion EuclideanGeometry
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V]

/-- The incidence graph directly joins shifts to their eligible starting points. -/
theorem dense_difference_subset (A B H : Finset V) (n : ℕ) (hn : 0<n)
    (hA : A.card ≤ n) (hB : B.card ≤ n) (hH : H.Nonempty)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hpop : ∀ p ∈ H, c*n ≤ (row A B p).card) :
    ∃ S ⊆ H, c*H.card/4 ≤ S.card ∧
      ((S-S).card:ℝ)*S.card ≤ (512/c^6)*(n:ℝ)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨p,hp⟩ := hH
  have haroot : c*n ≤ A.card := (hpop p hp).trans (by exact_mod_cast card_filter_le A _)
  have hapos : (0:ℝ) < A.card := (mul_pos hc hn').trans_le haroot
  have hHpos : (0:ℝ)<H.card := by exact_mod_cast card_pos.mpr ⟨p,hp⟩
  let F := (H ×ˢ A).filter fun e => e.1+e.2∈B
  have hcount : F.card = ∑ p ∈ H, (row A B p).card := by
    simp only [F,row,card_filter,sum_product]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro a _
    rw [add_comm p a]
  have hF : c*H.card*A.card ≤ F.card := calc
    _ = ∑ _p ∈ H, c*A.card := by simp; ring
    _ ≤ ∑ p ∈ H, ((row A B p).card:ℝ) := sum_le_sum fun p hp =>
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hA) hc.le).trans (hpop p hp)
    _ = _ := by exact_mod_cast hcount.symm
  obtain ⟨U,hUH,hsize,hbad⟩ := graph_pair_dependentRandomChoice H A ⟨p,hp⟩
    (card_pos.mp (by exact_mod_cast hapos)) F (filter_subset ..) c hc hc1 hF
    (1/8) (by norm_num) (by norm_num)
  have hu : (0:ℝ)<U.card := lt_of_lt_of_le (by positivity) hsize
  let τ := ((1/8 : ℝ)*c^2/2)*A.card
  have ht : 0<τ := by dsimp [τ]; positivity
  obtain ⟨S,hSU,hhalf,hgood⟩ := graph_dependentRandomChoice_markov_refinement A U F τ (1/8)
    (by norm_num) hu (by simpa only [Finset.filter_and] using hbad)
  refine ⟨S,hSU.trans hUH,by linarith,?_⟩
  have hd := Erdos101.Popular.difference_bound A B U S τ ht (by
    intro x hx
    have heq (z : V) (hz : z∈U) :
        A.filter (fun a => (x,a)∈F ∧ (z,a)∈F) =
          A.filter fun a => x+a∈B ∧ z+a∈B := by
      ext a
      simp [F,hUH (hSU hx),hUH hz,and_assoc,and_left_comm]
    have hf := filter_congr (s:=U) (fun z hz =>
      show (((A.filter (fun a => (x,a)∈F ∧ (z,a)∈F)).card:ℝ)<τ) ↔
        (((A.filter (fun a => x+a∈B ∧ z+a∈B)).card:ℝ)<τ) by rw [heq z hz])
    have hh := hgood x hx
    rw [hf] at hh
    linarith)
  have hl : c^3*n/16 ≤ τ := calc
    _ = ((1/8:ℝ)*c^2/2)*(c*n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left haroot (by positivity)
  have hb' : (B.card:ℝ) ≤ n := by exact_mod_cast hB
  have hq : (B.card:ℝ)^2/τ ≤ (16/c^3)*n := by
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ (n:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hb' 2
      _ = ((16/c^3)*n)*(c^3*n/16) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hsu : (S.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card hSU
  calc
    _ ≤ ((S-S).card:ℝ)*U.card := mul_le_mul_of_nonneg_left hsu (Nat.cast_nonneg _)
    _ ≤ 2*((B.card:ℝ)^2/τ)^2 := by linarith
    _ ≤ 2*((16/c^3)*n)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hq 2) (by norm_num)
    _ = _ := by ring

variable [Module ℝ V]

/-- Clearing the denominators in the three-term Plünnecke estimate. -/
theorem discrepancy_doubling (S : Finset V) (hS : S.Nonempty) :
    (doubledDifferences S).card*S.card^2 ≤ (S-S).card^3 := by
  have hsub : doubledDifferences S ⊆ (1:ℕ) • S - (2:ℕ) • S := by
    intro z hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
    rw [one_nsmul,two_nsmul]
    have he : (2:ℝ) • b = b+b := by module
    change a-(2:ℝ) • b ∈ S-(S+S)
    rw [he]
    exact sub_mem_sub (mem_product.mp hab).1 (add_mem_add (mem_product.mp hab).2 (mem_product.mp hab).2)
  have hpl := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hS S 1 2
  have hs' : (0:ℚ≥0)<S.card := by exact_mod_cast hS.card_pos
  have hqq : ((doubledDifferences S).card:ℚ≥0)*(S.card:ℚ≥0)^2 ≤ ((S-S).card:ℚ≥0)^3 := calc
    _ ≤ (((1:ℕ) • S-(2:ℕ) • S).card:ℚ≥0)*(S.card:ℚ≥0)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
    _ ≤ ((((S-S).card:ℚ≥0)/S.card)^3*S.card)*S.card^2 :=
      mul_le_mul_of_nonneg_right hpl (by positivity)
    _ = _ := by field_simp
  exact_mod_cast hqq

/-- Isolate the integer arithmetic converting a hereditary discrepancy lower bound and
a large subset with many repeated differences into a global cardinality estimate. -/
theorem combine (h s D L e C M K n : ℕ) (hs : h ≤ M*s)
    (hsmall : L*s ≤ K*n^2) (hexp : s^(e+1) ≤ C*D^e) (hpl : D*s^2 ≤ L^3) :
    h^(6*e+1) ≤ (M^(6*e+1)*C*K^(3*e))*n^(6*e) := by
  have hh : D*s^5 ≤ (K*n^2)^3 := calc
    _ = (D*s^2)*s^3 := by ring
    _ ≤ L^3*s^3 := Nat.mul_le_mul_right _ hpl
    _ = (L*s)^3 := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left hsmall 3
  have hpow : s^(6*e+1) ≤ C*(K*n^2)^(3*e) := calc
    _ = s^(e+1)*(s^5)^e := by rw [←pow_mul,←pow_add]; congr 1; ring
    _ ≤ (C*D^e)*(s^5)^e := Nat.mul_le_mul_right _ hexp
    _ = C*(D*s^5)^e := by rw [mul_pow]; ring
    _ ≤ C*((K*n^2)^3)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh e)
    _ = _ := by rw [←pow_mul]
  calc
    _ ≤ (M*s)^(6*e+1) := Nat.pow_le_pow_left hs _
    _ = M^(6*e+1)*s^(6*e+1) := mul_pow .. 
    _ ≤ M^(6*e+1)*(C*(K*n^2)^(3*e)) := Nat.mul_le_mul_left _ hpow
    _ = _ := by rw [mul_pow,←pow_mul]; ring_nf

/-- A hereditary exponent 1/e gives a shift-count exponent 6e/(6e+1). -/
theorem lift_hereditary (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (e C : ℕ)
    (hher : ∀ (A B S : Finset V) (n : ℕ), 0<n → A.card ≤ n → B.card ≤ n →
      (∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4) →
      (∀ v ∈ S, c*n ≤ (row A B v).card) →
      S.card^(e+1) ≤ C*(doubledDifferences S).card^e) :
    ∃ K : ℕ, 0 < K ∧ ∀ (A B H : Finset V) (n : ℕ), 0<n → A.card ≤ n → B.card ≤ n →
      (∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4) →
      (∀ v ∈ H, c*n ≤ (row A B v).card) → H.card^(6*e+1) ≤ K*n^(6*e) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (4/c)
  obtain ⟨K,hK⟩ := exists_nat_gt (512/c^6)
  let Z := M^(6*e+1)*C*K^(3*e)
  refine ⟨Z+1,by omega,?_⟩
  intro A B H n hn hA hB hcap hpop
  by_cases hz : H.card=0
  · simp [hz]
  obtain ⟨S,hSH,hfrac,hsmall⟩ := dense_difference_subset A B H n hn hA hB
    (card_pos.mp (Nat.pos_of_ne_zero hz)) c hc hc1 hpop
  have hh : (0:ℝ)<H.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hs' : (0:ℝ)<S.card := (by positivity : 0<c*H.card/4).trans_le hfrac
  have hratio : (H.card:ℝ) ≤ M*S.card := calc
    _ ≤ (4/c)*S.card := by
      apply le_of_mul_le_mul_right (a:=c) _ hc
      calc
        _ ≤ (4:ℝ)*S.card := by linarith
        _ = (4/c*S.card)*c := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg _)
  have hKbd : ((S-S).card:ℝ)*S.card ≤ K*(n:ℝ)^2 :=
    hsmall.trans (mul_le_mul_of_nonneg_right hK.le (sq_nonneg _))
  have hbound := combine H.card S.card (doubledDifferences S).card (S-S).card e C M K n
    (by exact_mod_cast hratio) (by exact_mod_cast hKbd)
    (hher A B S n hn hA hB hcap (fun v hv => hpop v (hSH hv)))
    (discrepancy_doubling S (card_pos.mp (by exact_mod_cast hs')))
  exact hbound.trans (Nat.mul_le_mul_right _ (Nat.le_succ Z))

/-- At every fixed positive density, the number of shifts with at least δ n inputs
has a fixed power saving. Only the output set B has to satisfy the cap. -/
theorem rich_translation_power (δ : ℝ) (hδ : 0 < δ) :
    ∃ d K : ℕ, 0 < d ∧ 0 < K ∧ ∀ (A B H : Finset V) (n : ℕ), 0<n → A.card ≤ n → B.card ≤ n →
      (∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4) →
      (∀ v ∈ H, δ*n ≤ (row A B v).card) → H.card^(d+1) ≤ K*n^d := by
  let c := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  obtain ⟨e,C,he,hher⟩ := all_densities (V:=V) c hc
  obtain ⟨K,hK,hall⟩ := lift_hereditary (V:=V) c hc (min_le_right ..) e C hher
  refine ⟨6*e,K,by positivity,hK,?_⟩
  intro A B H n hn hA hB hcap hpop
  exact hall A B H n hn hA hB hcap (fun v hv =>
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans (hpop v hv))

/-- Explicit density-dependent exponent. One may take r = 3·4ᵇ−1. -/
theorem dyadic_rich_translation_power (b r : ℕ) (hm : 3*(2^b)^2 ≤ r+1) :
    ∃ K : ℕ, 0 < K ∧ ∀ (A B H : Finset V) (n : ℕ), 0<n → A.card ≤ n → B.card ≤ n →
      (∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4) →
      (∀ v ∈ H, n ≤ 2^b*(row A B v).card) →
      H.card^(6*(r*(b+1))+1) ≤ K*n^(6*(r*(b+1))) := by
  let c : ℝ := 1/2^b
  let C := 2^(b+1)*(2*(2^(b+1))^(r+1))^b
  have hc : 0<c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^b)).mpr
    simpa using (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : 1≤(2:ℝ)^b)
  have equiv (n q : ℕ) : c*n ≤ (q:ℝ) ↔ n ≤ 2^b*q := by
    dsimp [c]
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    norm_cast
    rw [Nat.mul_comm q]
  obtain ⟨K,hK,hall⟩ := lift_hereditary (V:=V) c hc hc1 (r*(b+1)) C (by
    intro A B S n hn hA hB hcap hpop
    exact hereditary_power A B S n b r hn hA hB hcap hm (fun v hv => (equiv ..).mp (hpop v hv)))
  exact ⟨K,hK,fun A B H n hn hA hB hcap hpop =>
    hall A B H n hn hA hB hcap (fun v hv => (equiv ..).mpr (hpop v hv))⟩

/-- Specialization to the exact no-five predicate of Erdős problem 101.
The cap-to-line-trace conversion follows @barislabs's note #189753. -/
theorem erdos101_rich_translation_power (δ : ℝ) (hδ : 0 < δ) :
    ∃ d K : ℕ, 0 < d ∧ 0 < K ∧ ∀ (A B H : Finset ℝ²) (n : ℕ), 0<n → A.card ≤ n → B.card ≤ n →
      NonCollinearFor 5 (B : Set ℝ²) → (∀ v ∈ H, δ*n ≤ (row A B v).card) →
      H.card^(d+1) ≤ K*n^d := by
  obtain ⟨d,K,hd,hK,h⟩ := rich_translation_power (V:=ℝ²) δ hδ
  refine ⟨d,K,hd,hK,?_⟩
  intro A B H n hn hA hB hcap hpop
  apply h A B H n hn hA hB _ hpop
  intro x y
  by_contra! hlarge
  obtain ⟨U,hs,hfive⟩ := exists_subset_card_eq (show 5 ≤ (B.filter fun z => z∈line[ℝ,x,y]).card by omega)
  apply hcap (U : Set ℝ²) (coe_subset.mpr (hs.trans (filter_subset ..))) U.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨x,y -ᵥ x,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hs hp)).2
  exact ⟨t,ht.symm⟩

/-- The same bound for the entire set of real translations; every positive-threshold shift
has a representation as one output minus one input, so this set is finite. -/
theorem all_shifts_power (δ : ℝ) (hδ : 0 < δ) :
    ∃ d K : ℕ, 0 < d ∧ 0 < K ∧ ∀ (A B : Finset V) (n : ℕ), 0 < n → A.card ≤ n → B.card ≤ n →
      (∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4) →
      let H := {v : V | δ*n ≤ (row A B v).card}
      H.Finite ∧ H.ncard^(d+1) ≤ K*n^d := by
  obtain ⟨d,K,hd,hK,h⟩ := rich_translation_power (V:=V) δ hδ
  refine ⟨d,K,hd,hK,?_⟩
  intro A B n hn hA hB hcap
  let good (v : V) := δ*n ≤ (row A B v).card
  let F := (B-A).filter good
  have hFn : (F : Set V) = {v : V | good v} := by
    ext v
    change v ∈ (B-A).filter good ↔ good v
    refine ⟨fun hv => (mem_filter.mp hv).2,fun hv => mem_filter.mpr ⟨?_,hv⟩⟩
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hsize : (0:ℝ) < (row A B v).card := (mul_pos hδ hn').trans_le hv
    obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast hsize : 0 < (row A B v).card)
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_sub.mpr ⟨a+v,hb,a,ha,by simp⟩
  change {v : V | good v}.Finite ∧ {v : V | good v}.ncard^(d+1) ≤ K*n^d
  rw [←hFn]
  exact ⟨F.finite_toSet,by simpa using h A B F n hn hA hB hcap (fun _ hv => (mem_filter.mp hv).2)⟩

/-- info: 'RichTranslations.dense_difference_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dense_difference_subset

/-- info: 'RichTranslations.dyadic_rich_translation_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dyadic_rich_translation_power

/-- info: 'RichTranslations.erdos101_rich_translation_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos101_rich_translation_power

/-- info: 'RichTranslations.all_shifts_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_shifts_power

end
end RichTranslations
