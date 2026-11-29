import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3
import Mathlib

/-!
# Common four-line neighbors of a single opposite pair

The forward estimates use double counting of unordered root subsets. The reverse
estimate uses the normalized root extraction and simultaneous four-point-support
thinning from our growing-root proofs. All these helpers are included below.
For every fixed q, logarithmic sparsity bounds the count of pairs with at least
n/q common neighbors by every power strictly above n^(19/10). The sufficient
criterion requires the strict n^(19/10) bound itself.
-/
namespace CommonNeighbors
open EuclideanGeometry Finset
open scoped Classical BigOperators
noncomputable section

/-- Sampling without replacement costs at least a factor K per root,
including when the sample is larger than the neighborhood. -/
theorem choose_ratio {n d r K : ℕ} (hK : 1 ≤ K) (hd : K*d ≤ n) :
    K^r * d.choose r ≤ n.choose r := by
  have fall (j : ℕ) : K^j * d.descFactorial j ≤ n.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hsub : K*(d-j) ≤ n-j := by
        by_cases hj : j ≤ d
        · have he : K*(d-j) + K*j = K*d := by rw [← Nat.mul_add, Nat.sub_add_cancel hj]
          have hl : j ≤ K*j := Nat.le_mul_of_pos_left _ hK
          omega
        · simp [Nat.sub_eq_zero_of_le (by omega : d ≤ j)]
      rw [pow_succ, Nat.descFactorial_succ,Nat.descFactorial_succ]
      calc
        _ = (K*(d-j))*(K^j*d.descFactorial j) := by ring
        _ ≤ _ := Nat.mul_le_mul hsub ih
  apply Nat.le_of_mul_le_mul_left (c := r.factorial) _ (Nat.factorial_pos _)
  calc
    _ = K^r*(r.factorial*d.choose r) := by ring
    _ = K^r*d.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n.descFactorial r := fall r
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose ..

def pairs (T : Finset ℝ²) : Finset (Finset ℝ²) :=
  (T.powersetCard 2).filter fun (e : Finset ℝ²) => (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card=4

def common (T e : Finset ℝ²) : Finset ℝ² :=
  (T \ e).filter fun v => ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)

def heavy (T : Finset ℝ²) (K : ℕ) :=
  (pairs T).filter fun e => T.card ≤ K*(common T e).card

def light (T : Finset ℝ²) (K : ℕ) := pairs T \ heavy T K

def visible (T R : Finset ℝ²) (P : Finset (Finset ℝ²)) :=
  P.filter fun e => R ⊆ common T e

def sparse (T : Finset ℝ²) (r : ℕ) : Prop :=
  ∃ Bad ⊆ T.powersetCard r, T.card*Bad.card^10 ≤ (T.card.choose r)^10 ∧
    ∀ R ∈ T.powersetCard r, R ∉ Bad → ∀ X ⊆ T \ R,
      (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) →
      ∀ F ⊆ X.powersetCard 2,
        (∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card=4 ∧
          T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
          ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
        F.card^10 < T.card^19

private theorem split_bound (T R X : Finset ℝ²) {r K : ℕ} (hR : R ∈ T.powersetCard r)
    (hX : X ⊆ T \ R) (F : Finset (Finset ℝ²)) (hF : F ⊆ X.powersetCard 2)
    (hgeom : ∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card=4 ∧
      ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    F.card ≤ (heavy T K).card + (visible T R (light T K)).card := by
  have hsub : F ⊆ heavy T K ∪ visible T R (light T K) := by
    intro e he
    by_cases hh : e ∈ heavy T K
    · exact mem_union_left _ hh
    refine mem_union_right _ (mem_filter.mpr ⟨?_,?_⟩)
    · have h := mem_powersetCard.mp (hF he)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨h.1.trans (hX.trans sdiff_subset),h.2⟩,(hgeom e he).1⟩,hh⟩
    · intro v hv
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_powersetCard.mp hR).1 hv,?_⟩,(hgeom e he).2 v hv⟩
      intro hve
      exact (mem_sdiff.mp (hX ((mem_powersetCard.mp (hF he)).1 hve))).2 hv
  exact (card_le_card hsub).trans (card_union_le ..)

theorem light_moment (T : Finset ℝ²) (r K : ℕ) (hK : 1 ≤ K) :
    K^r * ∑ R ∈ T.powersetCard r, (visible T R (light T K)).card ≤
      T.card^2 * T.card.choose r := by
  let A := T.powersetCard r
  let L := light T K
  have hc : L.card ≤ T.card^2 := calc
    _ ≤ (pairs T).card := card_le_card sdiff_subset
    _ ≤ (T.powersetCard 2).card := card_le_card (filter_subset ..)
    _ = T.card.choose 2 := card_powersetCard ..
    _ ≤ _ := Nat.choose_le_pow ..
  have hb (e) (he : e ∈ L) :
      K^r*(A.filter (fun R => R ⊆ common T e)).card ≤ T.card.choose r := by
    have he' := mem_sdiff.mp he
    have hd : K*(common T e).card ≤ T.card := by
      by_contra! h
      exact he'.2 (mem_filter.mpr ⟨he'.1,h.le⟩)
    have hsub : A.filter (fun R => R ⊆ common T e) ⊆ (common T e).powersetCard r :=
      fun R h => mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(mem_powersetCard.mp (mem_filter.mp h).1).2⟩
    have h := card_le_card hsub
    rw [card_powersetCard] at h
    exact (Nat.mul_le_mul_left _ h).trans (choose_ratio hK hd)
  have hmass : (∑ R ∈ A, (visible T R L).card) =
    ∑ e ∈ L, (A.filter (fun R => R ⊆ common T e)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (R e : Finset ℝ²) => R ⊆ common T e)
  change K^r * (∑ R ∈ A, (visible T R L).card) ≤ _
  rw [hmass,mul_sum]
  calc
    _ ≤ ∑ _e ∈ L, T.card.choose r := sum_le_sum hb
    _ = L.card*T.card.choose r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private theorem exception_count {T : Finset ℝ²} {r K : ℕ} (hK : 1 ≤ K)
    (B : Finset (Finset ℝ²)) (hB : B ⊆ T.powersetCard r) (b : ℕ)
    (hb : ∀ R ∈ B, b ≤ (visible T R (light T K)).card) :
    (K^r*b)*B.card ≤ T.card^2*T.card.choose r := by
  have hle : b*B.card ≤ ∑ R ∈ T.powersetCard r, (visible T R (light T K)).card := calc
    _ = ∑ _ ∈ B, b := by simp [mul_comm]
    _ ≤ ∑ R ∈ B, (visible T R (light T K)).card := sum_le_sum hb
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => Nat.zero_le _)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ hle).trans (light_moment T r K hK)

/-- Throwing away all root sets that admit even one light opposite pair
allows the full strict 19/10-power bound on the number of heavy pairs. -/
theorem sparse_of_union (T : Finset ℝ²) (r K : ℕ) (hK : 1 ≤ K) (hn : 0 < T.card)
    (hb : T.card^21 ≤ (K^r)^10) (hh : (heavy T K).card^10 < T.card^19) :
    sparse T r := by
  let B := (T.powersetCard r).filter fun R => 1 ≤ (visible T R (light T K)).card
  have he : K^r*B.card ≤ T.card^2*T.card.choose r := by
    simpa using exception_count hK B (filter_subset ..) 1 (fun _ h => (mem_filter.mp h).2)
  refine ⟨B,filter_subset ..,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := T.card^20) _ (pow_pos hn _)
    calc
      _ = T.card^21*B.card^10 := by ring
      _ ≤ (K^r)^10*B.card^10 := Nat.mul_le_mul_right _ hb
      _ = (K^r*B.card)^10 := (mul_pow ..).symm
      _ ≤ (T.card^2*T.card.choose r)^10 := Nat.pow_le_pow_left he _
      _ = _ := by ring
  · intro R hR hRB X hX _ F hF hgeom
    have hzero : (visible T R (light T K)).card=0 := by
      by_contra! hz
      exact hRB (mem_filter.mpr ⟨hR,Nat.pos_of_ne_zero hz⟩)
    have hz := split_bound (K := K) T R X hR hX F hF (fun e he => ⟨(hgeom e he).1,(hgeom e he).2.2⟩)
    rw [hzero,Nat.add_zero] at hz
    exact (Nat.pow_le_pow_left hz _).trans_lt hh

/-- The half-threshold Markov estimate needs only K^(10r) ≥ 2^10 n². -/
theorem sparse_of_half (T : Finset ℝ²) (r K : ℕ) (hK : 1 ≤ K) (hn : 0 < T.card)
    (hb : 2^10*T.card^2 ≤ (K^r)^10)
    (hh : (2*(heavy T K).card)^10 < T.card^19) : sparse T r := by
  let g R := (visible T R (light T K)).card
  let B := (T.powersetCard r).filter (fun R => T.card^19 ≤ (2*g R)^10)
  refine ⟨B,filter_subset ..,?_,?_⟩
  · by_cases hne : B.Nonempty
    · obtain ⟨R,hR,hmin⟩ := B.exists_min_image g hne
      let b := g R
      have hlow : T.card^19 ≤ (2*b)^10 := (mem_filter.mp hR).2
      have he := exception_count hK B (filter_subset ..) b (fun _ h => hmin _ h)
      have hc : T.card^21 ≤ ((K^r)*b)^10 := by
        apply Nat.le_of_mul_le_mul_left (c := 2^10) _ (by decide)
        calc
          _ = (2^10*T.card^2)*T.card^19 := by ring
          _ ≤ ((K^r)^10)*(2*b)^10 := Nat.mul_le_mul hb hlow
          _ = _ := by ring
      apply Nat.le_of_mul_le_mul_left (c := T.card^20) _ (pow_pos hn _)
      calc
        _ = T.card^21*B.card^10 := by ring
        _ ≤ ((K^r)*b)^10*B.card^10 := Nat.mul_le_mul_right _ hc
        _ = (((K^r)*b)*B.card)^10 := (mul_pow ..).symm
        _ ≤ (T.card^2*T.card.choose r)^10 := Nat.pow_le_pow_left he _
        _ = _ := by ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  · intro R hR hRB X hX _ F hF hgeom
    have hlow : (2*g R)^10 < T.card^19 := lt_of_not_ge (fun h => hRB (mem_filter.mpr ⟨hR,h⟩))
    have h := split_bound (K := K) T R X hR hX F hF (fun e he => ⟨(hgeom e he).1,(hgeom e he).2.2⟩)
    change F.card ≤ (heavy T K).card+g R at h
    rcases le_total (g R) (heavy T K).card with hl|hl
    · exact (Nat.pow_le_pow_left (show F.card ≤ 2*(heavy T K).card by omega) _).trans_lt hh
    · exact (Nat.pow_le_pow_left (show F.card ≤ 2*g R by omega) _).trans_lt hlow

def eventual_counts : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → (heavy T q).card^10 < T.card^19

/-- At root scale M, the half-threshold holds with log₂ K = floor(M/5)+1
as soon as r ≥ M+5. The highest allowed light degree is then about n/2^(M/5). -/
theorem sparse_at_fifth (T : Finset ℝ²) (M r : ℕ) (hn : 0 < T.card) (hr : M+5 ≤ r)
    (hhi : T.card < 2^(M*(r+1)))
    (hh : (2*(heavy T (2^(M/5+1))).card)^10 < T.card^19) : sparse T r := by
  apply sparse_of_half T r (2^(M/5+1)) (pow_pos (by decide : 0 < 2) _) hn _ hh
  have hinc : 2*M+2 ≤ 10*(M/5+1) := by omega
  have hgap := Nat.mul_le_mul_right r hinc
  calc
    2^10*T.card^2 ≤ 2^10*(2^(M*(r+1)))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi.le _)
    _ = 2^(10+(M*(r+1))*2) := by rw [← pow_mul,← pow_add]
    _ ≤ 2^(((M/5+1)*r)*10) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hgap,hr])
    _ = _ := by rw [pow_mul,pow_mul]

theorem count_criterion (h : eventual_counts) :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.H2 := by
  intro L hL
  let q := 2^(5*L)
  have hq : 1 ≤ q := pow_pos (by decide : 0 < 2) _
  obtain ⟨N,hN⟩ := h q hq
  refine ⟨L,le_rfl,N,?_⟩
  intro T hn hcap r hr hlo hhi
  have hpos : 0 < T.card := (pow_pos (by decide : 0 < 2) (L*r)).trans_le hlo
  apply sparse_of_union T r q hq hpos _ (hN T hn hcap)
  have hle : r+1 ≤ 2*r := by omega
  calc
    T.card^21 ≤ (2^(L*(r+1)))^21 := Nat.pow_le_pow_left hhi.le _
    _ = 2^((L*(r+1))*21) := (pow_mul ..).symm
    _ ≤ 2^(((5*L)*r)*10) := Nat.pow_le_pow_right (by decide) (by
      have hmul := Nat.mul_le_mul_left L hle
      nlinarith only [hmul])
    _ = _ := by dsimp [q]; rw [pow_mul,pow_mul]

/-- Uniform small-o for each fixed positive reciprocal degree cutoff.
Writing the ratio to the tenth power keeps every comparison integral. -/
theorem little_o_implies_log
    (h : ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, 1 ≤ b → ∃ N : ℕ, ∀ T : Finset ℝ²,
      N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → b*(heavy T q).card^10 < T.card^19) :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.H2 := by
  apply count_criterion
  intro q hq
  simpa only [one_mul] using h q hq 1 le_rfl

/-- info: 'CommonNeighbors.count_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_criterion

/-- info: 'CommonNeighbors.sparse_of_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sparse_of_half
end
end CommonNeighbors


namespace CodegreeHelpers
open Finset
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3

/-- Relative to *all* ambient root sets, many support a common family
of marks. The lower bound for the mark count is relative to H itself. -/
theorem popular_roots {α β : Type*} [DecidableEq α] (Q : Finset α) (H : Finset β)
    (f : β → Finset α) {n m r : ℕ} (hm : 0 < m) (hH : 0 < H.card)
    (hQ : Q.card ≤ n) (hsize : m*(2*r) ≤ n)
    (hsub : ∀ e ∈ H, f e ⊆ Q) (hdeg : ∀ e ∈ H, n ≤ m*(f e).card) :
    ∃ A ⊆ Q.powersetCard r, n.choose r ≤ (2*(2*m)^r)*A.card ∧
      ∀ R ∈ A, H.card ≤ (2*(2*m)^r)*(H.filter (fun e => R ⊆ f e)).card := by
  classical
  let P := Q.powersetCard r
  let g R := (H.filter (fun e => R ⊆ f e)).card
  let C := (2*m)^r
  have hmoment : H.card*n.choose r ≤ C*∑ R ∈ P, g R := by
    have hc := n.descFactorial_le_pow r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hc
    apply Nat.le_of_mul_le_mul_left (c := r.factorial) _ (Nat.factorial_pos r)
    calc
      _ = H.card*(r.factorial*n.choose r) := by ring
      _ ≤ H.card*n^r := Nat.mul_le_mul_left _ hc
      _ ≤ _ := common_rows_moment f hm hsize hsub hdeg
      _ = _ := by dsimp [C,P,g]; ring
  let A := P.filter (fun R => H.card ≤ (2*C)*g R)
  let Z := P.filter (fun R => ¬ H.card ≤ (2*C)*g R)
  have hsplit : (∑ R ∈ A, (2*C)*g R) + (∑ R ∈ Z, (2*C)*g R) =
      ∑ R ∈ P, (2*C)*g R := sum_filter_add_sum_filter_not _ _ _
  have hhi : (∑ R ∈ A, (2*C)*g R) ≤ A.card*((2*C)*H.card) := calc
    _ ≤ ∑ _R ∈ A, (2*C)*H.card := sum_le_sum fun _ _ =>
      Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
    _ = _ := by simp
  have hz : Z.card ≤ n.choose r := calc
    _ ≤ P.card := card_le_card (filter_subset _ _)
    _ = Q.card.choose r := card_powersetCard ..
    _ ≤ _ := Nat.choose_le_choose r hQ
  have hlo : (∑ R ∈ Z, (2*C)*g R) ≤ n.choose r*H.card := calc
    _ ≤ ∑ _R ∈ Z, H.card := sum_le_sum (fun _ h => le_of_lt (lt_of_not_ge (mem_filter.mp h).2))
    _ = Z.card*H.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hz
  refine ⟨A,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have h := Nat.mul_le_mul_left 2 hmoment
  rw [← mul_assoc 2 C _, mul_sum, ← hsplit] at h
  have hadd := h.trans (Nat.add_le_add hhi hlo)
  change n.choose r ≤ (2*C)*A.card
  apply Nat.le_of_mul_le_mul_right (c := H.card) _ hH
  nlinarith only [hadd]

theorem count_gap {n a m K : ℕ} (hpos : 0 < m) (hK : K^10 < n)
    (hm : m ≤ K*a) : m^10 < n*a^10 := by
  have ha : 0 < a := by
    by_contra! hz
    simp [show a = 0 by omega] at hm
    omega
  calc
    m^10 ≤ (K*a)^10 := Nat.pow_le_pow_left hm _
    _ = K^10 * a^10 := mul_pow _ _ _
    _ < n*a^10 := Nat.mul_lt_mul_of_pos_right hK (pow_pos ha _)

namespace SharpThin
open Finset
open scoped Classical BigOperators

variable {α γ : Type*} [DecidableEq α]

/-- The average weighted contribution of one mark cannot decrease after one
vertex is accepted and its closed neighborhood is removed. -/
lemma mark_average (V S : Finset α) (N : α → Finset α) (k d : ℕ)
    (hS : S ⊆ V) (hk : S.card ≤ k) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hind : ∀ x ∈ S, Disjoint S (N x)) :
    V.card * (d+1)^(k-S.card) ≤ ∑ v ∈ V,
      if Disjoint S (N v) then (d+1)^(k-(S.erase v).card) else 0 := by
  classical
  let G := V.filter (fun x => Disjoint S (N x))
  have hSG : S ⊆ G := fun x hx => mem_filter.mpr ⟨hS hx,hind x hx⟩
  have hbad : V \ G ⊆ S.biUnion N := by
    intro v hv
    obtain ⟨hvV,hvG⟩ := mem_sdiff.mp hv
    have hno : ¬Disjoint S (N v) := fun hd => hvG (mem_filter.mpr ⟨hvV,hd⟩)
    obtain ⟨s,hs,hsN⟩ := not_disjoint_iff.mp hno
    exact mem_biUnion.mpr ⟨s,hs,hsym v hvV s (hS hs) hsN⟩
  have hmiss : (V \ G).card ≤ S.card*d := calc
    _ ≤ ∑ s ∈ S, (N s).card := (card_le_card hbad).trans card_biUnion_le
    _ ≤ ∑ _ ∈ S,d := sum_le_sum (fun s hs => hdeg s (hS hs))
    _ = _ := by simp
  let w := (d+1)^(k-S.card)
  have hmass : V.card ≤ (G \ S).card + S.card*(d+1) := by
    have h₁ := card_sdiff_add_card_eq_card (show G ⊆ V from filter_subset _ _)
    have h₂ := card_sdiff_add_card_eq_card hSG
    nlinarith only [h₁,h₂,hmiss]
  have hkeep (s) (hs : s ∈ S) : (d+1)^(k-(S.erase s).card) = (d+1)*w := by
    rw [card_erase_of_mem hs]
    have hspos := card_pos.mpr ⟨s,hs⟩
    rw [show k-(S.card-1) = (k-S.card)+1 by omega,pow_succ']
  rw [← sum_filter]
  change V.card*w ≤ ∑ v ∈ G, (d+1)^(k-(S.erase v).card)
  rw [← sum_sdiff hSG]
  have haway : ∀ v ∈ G \ S, (d+1)^(k-(S.erase v).card)=w := by
    intro v hv
    rw [erase_eq_of_notMem (mem_sdiff.mp hv).2]
  rw [sum_const_nat haway, sum_const_nat hkeep]
  simpa only [Nat.add_mul, mul_assoc] using Nat.mul_le_mul_right w hmass

/-- Choose an independent set whose retained marks dominate their original
weighted mass. Weights depend only on the number of unsupported vertices. -/
theorem select_weighted (N : α → Finset α) (k d : ℕ) (V : Finset α) (D : Finset γ)
    (P : γ → Finset α) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hloop : ∀ x ∈ V, x ∉ N x)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hP : ∀ e ∈ D, P e ⊆ V ∧ (P e).card ≤ k ∧ ∀ x ∈ P e, Disjoint (P e) (N x)) :
    ∃ X ⊆ V, (∀ x ∈ X, ∀ y ∈ X, y ∉ N x) ∧
      (∑ e ∈ D, (d+1)^(k-(P e).card)) ≤ (d+1)^k * (D.filter (fun e => P e ⊆ X)).card := by
  classical
  induction V using Finset.strongInductionOn generalizing D P with
  | _ V ih =>
    by_cases hvne : V.Nonempty
    · let mass := ∑ e ∈ D, (d+1)^(k-(P e).card)
      let step := fun (v : α) (e : γ) => if Disjoint (P e) (N v) then (d+1)^(k-((P e).erase v).card) else 0
      have havg : (∑ _ ∈ V,mass) ≤ ∑ v ∈ V, ∑ e ∈ D, step v e := calc
        _ = ∑ e ∈ D, V.card*(d+1)^(k-(P e).card) := by simp [mass,mul_sum]
        _ ≤ ∑ e ∈ D, ∑ v ∈ V, step v e := sum_le_sum (fun e he =>
          mark_average V (P e) N k d (hP e he).1 (hP e he).2.1 hdeg hsym (hP e he).2.2)
        _ = _ := sum_comm
      obtain ⟨v,hv,hretain⟩ := exists_le_of_sum_le hvne havg
      let V' := V.erase v \ N v
      let D' := D.filter (fun e => Disjoint (P e) (N v))
      let P' := fun e => (P e).erase v
      have hlt : V' ⊂ V := Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hv)
      have hsubV : V' ⊆ V := Finset.Subset.trans sdiff_subset (erase_subset _ _)
      have hP' : ∀ e ∈ D', P' e ⊆ V' ∧ (P' e).card ≤ k ∧ ∀ x ∈ P' e, Disjoint (P' e) (N x) := by
        intro e he
        obtain ⟨heD,hdis⟩ := mem_filter.mp he
        obtain ⟨hPV,hk,hind⟩ := hP e heD
        refine ⟨?_, (card_le_card (erase_subset _ _)).trans hk, ?_⟩
        · intro z hz
          obtain ⟨hne,hmem⟩ := mem_erase.mp hz
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hPV hmem⟩,disjoint_left.mp hdis hmem⟩
        · intro x hx
          exact (hind x (mem_of_mem_erase hx)).mono_left (erase_subset _ _)
      obtain ⟨X,hXV,hind,hcount⟩ := ih V' hlt D' P'
        (fun x hx => hdeg x (hsubV hx)) (fun x hx => hloop x (hsubV hx))
        (fun x hx y hy => hsym x (hsubV hx) y (hsubV hy)) hP'
      refine ⟨insert v X, insert_subset hv (hXV.trans hsubV), ?_, ?_⟩
      · intro x hx y hy
        rcases mem_insert.mp hx with hxv | hxX
        · subst x
          rcases mem_insert.mp hy with hyv | hyX
          · subst y
            exact hloop _ hv
          · exact (mem_sdiff.mp (hXV hyX)).2
        · rcases mem_insert.mp hy with hyv | hyX
          · subst y
            exact fun h => (mem_sdiff.mp (hXV hxX)).2 (hsym _ (hsubV (hXV hxX)) _ hv h)
          · exact hind _ hxX _ hyX
      · have hsums : (∑ e ∈ D, step v e) = ∑ e ∈ D', (d+1)^(k-(P' e).card) := (sum_filter ..).symm
        have hfinal : D'.filter (fun e => P' e ⊆ X) ⊆ D.filter (fun e => P e ⊆ insert v X) := by
          intro e he
          obtain ⟨heD', heX⟩ := mem_filter.mp he
          refine mem_filter.mpr ⟨(mem_filter.mp heD').1, ?_⟩
          intro z hz
          by_cases hvz : z=v
          · exact mem_insert.mpr (Or.inl hvz)
          · exact mem_insert_of_mem (heX (mem_erase.mpr ⟨hvz,hz⟩))
        exact ((hretain.trans_eq hsums).trans hcount).trans (Nat.mul_le_mul_left _ (card_le_card hfinal))
    · have heq := not_nonempty_iff_eq_empty.mp hvne
      have hzero e (he : e ∈ D) : P e = ∅ := by
        apply subset_empty.mp
        exact heq ▸ (hP e he).1
      refine ⟨∅,empty_subset _,by simp,?_⟩
      rw [filter_eq_self.mpr (fun e he => by simp [hzero e he])]
      rw [sum_const_nat (m := (d+1)^k) (fun e he => by simp [hzero e he]),mul_comm]

/-- For bounded-degree conflicts, at least one entire independent set
contains a (d+1)^(-k) share of the marked independent supports. -/
theorem select (N : α → Finset α) (k d : ℕ) (V : Finset α) (D : Finset γ)
    (P : γ → Finset α) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hloop : ∀ x ∈ V, x ∉ N x)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hP : ∀ e ∈ D, P e ⊆ V ∧ (P e).card ≤ k ∧ ∀ x ∈ P e, Disjoint (P e) (N x)) :
    ∃ X ⊆ V, (∀ x ∈ X, ∀ y ∈ X, y ∉ N x) ∧
      D.card ≤ (d+1)^k * (D.filter (fun e => P e ⊆ X)).card := by
  obtain ⟨X,hX,hind,hcount⟩ := select_weighted N k d V D P hdeg hloop hsym hP
  refine ⟨X,hX,hind,le_trans ?_ hcount⟩
  calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ _ := sum_le_sum (fun e _ => pow_pos (by omega : 0 < d+1) (k-(P e).card))

end SharpThin


namespace PencilGeometry
open EuclideanGeometry Finset
open scoped Classical
theorem pencil_line_bound (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²)) (v b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, v, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨S, hs, hfive⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  apply cap (S : Set ℝ²) (coe_subset.mpr (hs.trans (filter_subset ..)))
    S.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨v, b -ᵥ v, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hs hp)).2
  exact ⟨u, hu.symm⟩

/-- Every fiber of the pencil map on a set avoiding the root has size at most three. -/
theorem pencil_fiber_le_three (T S : Finset ℝ²) (v : ℝ²) (L : AffineSubspace ℝ ℝ²)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (hv : v ∈ T) (hS : S ⊆ T.erase v) :
    (S.filter (fun x => line[ℝ, v, x] = L)).card ≤ 3 := by
  by_cases hne : (S.filter (fun x => line[ℝ,v,x] = L)).Nonempty
  · obtain ⟨b, hb⟩ := hne
    have hbL := (mem_filter.mp hb).2
    let P := T.filter (fun p => p ∈ line[ℝ,v,b])
    have hvP : v ∈ P := mem_filter.mpr ⟨hv, left_mem_affineSpan_pair ..⟩
    have hsub : S.filter (fun x => line[ℝ,v,x] = L) ⊆ P.erase v := by
      intro x hx
      obtain ⟨hxS, hxL⟩ := mem_filter.mp hx
      obtain ⟨hne, hxT⟩ := mem_erase.mp (hS hxS)
      apply mem_erase.mpr
      refine ⟨hne, mem_filter.mpr ⟨hxT, ?_⟩⟩
      rw [hbL, ← hxL]
      exact right_mem_affineSpan_pair ..
    have hsize := card_le_card hsub
    rw [card_erase_of_mem hvP] at hsize
    have hfour : P.card ≤ 4 := pencil_line_bound T cap v b
    omega
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem radial_injOn_line {v x y : ℝ²} (hv : v ∉ line[ℝ, x, y]) :
    Set.InjOn (fun z : ℝ² => line[ℝ, v, z]) (line[ℝ, x, y] : Set ℝ²) := by
  intro p hp q hq hrad
  by_contra hpq
  have hop := affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  have hpr : p ∈ line[ℝ,v,p] := right_mem_affineSpan_pair ..
  change line[ℝ,v,p] = line[ℝ,v,q] at hrad
  have hqr : q ∈ line[ℝ,v,p] := by rw [hrad]; exact right_mem_affineSpan_pair ..
  have hsame := affineSpan_pair_eq_of_mem_of_mem_of_ne hpr hqr hpq
  exact hv ((hop.symm.trans hsame) ▸ left_mem_affineSpan_pair ℝ v p)


end PencilGeometry

namespace SimultaneousPencils
open EuclideanGeometry Finset
open scoped Classical BigOperators

noncomputable def neighbors (T R : Finset ℝ²) (x : ℝ²) : Finset ℝ² :=
  R.biUnion fun v => ((T \ R).filter (fun y => line[ℝ,v,y] = line[ℝ,v,x])).erase x

lemma mem_neighbors {T R : Finset ℝ²} {x y : ℝ²} :
    y ∈ neighbors T R x ↔ y ≠ x ∧ y ∈ T \ R ∧ ∃ v ∈ R, line[ℝ,v,y] = line[ℝ,v,x] := by
  simp only [neighbors, mem_biUnion, mem_erase, mem_filter]
  constructor
  · rintro ⟨v,hv,hyx,hy,he⟩
    exact ⟨hyx,hy,v,hv,he⟩
  · rintro ⟨hyx,hy,v,hv,he⟩
    exact ⟨v,hv,hyx,hy,he⟩

lemma symmetric_on {T R : Finset ℝ²} {x y : ℝ²} (hx : x ∈ T \ R) (hy : y ∈ T \ R) :
    y ∈ neighbors T R x ↔ x ∈ neighbors T R y := by
  simp only [mem_neighbors]
  constructor
  · rintro ⟨h,_,v,hv,he⟩
    exact ⟨h.symm,hx,v,hv,he.symm⟩
  · rintro ⟨h,_,v,hv,he⟩
    exact ⟨h.symm,hy,v,hv,he.symm⟩

lemma neighbors_card {T R : Finset ℝ²}
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (hRT : R ⊆ T) {x : ℝ²} (hx : x ∈ T \ R) :
    (neighbors T R x).card ≤ 2 * R.card := by
  let f (v : ℝ²) := (T \ R).filter (fun y => line[ℝ,v,y] = line[ℝ,v,x])
  calc
    (neighbors T R x).card ≤ ∑ v ∈ R, ((f v).erase x).card := card_biUnion_le
    _ ≤ ∑ _v ∈ R, 2 := by
      apply sum_le_sum
      intro v hv
      have hvsub : T \ R ⊆ T.erase v := by
        intro y hy
        exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hy).2 (he ▸ hv), (mem_sdiff.mp hy).1⟩
      have bound : (f v).card ≤ 3 :=
        PencilGeometry.pencil_fiber_le_three T _ _ _ cap (hRT hv) hvsub
      have hxF : x ∈ f v := mem_filter.mpr ⟨hx,rfl⟩
      rw [card_erase_of_mem hxF]
      omega
    _ = 2 * R.card := by simp [Nat.mul_comm]

lemma support_independent {T R e : Finset ℝ²} (htwo : e.card = 2)
    (hoff : ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²)) :
    ∀ x ∈ T.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²)),
      ∀ y ∈ T.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²)), y ∉ neighbors T R x := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp htwo
  intro x hx y hy h
  obtain ⟨hyx,_,v,hv,he⟩ := mem_neighbors.mp h
  have hvL := hoff v hv
  rw [coe_pair] at hvL
  apply hyx
  apply PencilGeometry.radial_injOn_line hvL _ _ he
  · change y ∈ line[ℝ,a,b]
    simpa only [coe_pair] using (mem_filter.mp hy).2
  · change x ∈ line[ℝ,a,b]
    simpa only [coe_pair] using (mem_filter.mp hx).2

lemma direction_injective {T R X : Finset ℝ²} (hX : X ⊆ T \ R)
    (hind : ∀ x ∈ X, ∀ y ∈ X, y ∉ neighbors T R x) :
    ∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²) := by
  intro v hv x hx y hy he
  by_contra h
  exact hind y hy x hx (mem_neighbors.mpr ⟨h,hX hx,v,hv,he⟩)

end SimultaneousPencils


namespace SimultaneousPencils
open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem four_point_thinning (T R : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (hRT : R ⊆ T) (D : Finset (Finset ℝ²))
    (hD : ∀ e ∈ D, e.card = 2 ∧ (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
      ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²)) :
    ∃ X ⊆ T \ R, (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) ∧
      D.card ≤ (2*R.card+1)^4 * (D.filter (fun (e : Finset ℝ²) =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card := by
  let P (e : Finset ℝ²) := T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))
  have hP : ∀ e ∈ D, P e ⊆ T \ R ∧ (P e).card ≤ 4 ∧
      ∀ x ∈ P e, Disjoint (P e) (neighbors T R x) := by
    intro e he
    obtain ⟨htwo,hfour,hoff⟩ := hD e he
    refine ⟨?_,hfour.le,?_⟩
    · intro x hx
      have hp := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hp.1,fun h => hoff x h hp.2⟩
    · intro x hx
      exact disjoint_left.mpr (fun _ hy => support_independent htwo hoff x hx _ hy)
  obtain ⟨X,hX,hi,hc⟩ := SharpThin.select (neighbors T R) 4 (2*R.card) (T \ R) D P
    (fun _ hx => neighbors_card cap hRT hx)
    (fun x _ h => (mem_neighbors.mp h).1 rfl)
    (fun _ hx _ hy => (symmetric_on hx hy).mp) hP
  exact ⟨X,hX,direction_injective hX hi,hc⟩

end SimultaneousPencils


end CodegreeHelpers

namespace CommonNeighbors
open EuclideanGeometry Finset
open scoped Classical BigOperators
noncomputable section

/-- The count above is necessary up to the stated sampling and thinning
factor. Sampling discards the at most four roots on the opposite carrier. -/
theorem heavy_upper_of_sparse (T : Finset ℝ²) (r q : ℕ) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) (hcut : 8*q ≤ T.card) (hsize : (2*q)*(2*r) ≤ T.card)
    (hbudget : (2*(4*q)^r)^10 < T.card) (hsp : sparse T r) :
    (heavy T q).card^10 < T.card^19*((2*(4*q)^r)*(2*r+1)^4)^10 := by
  let H := heavy T q
  let K := 2*(4*q)^r
  let P (e : Finset ℝ²) := T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))
  let f e := common T e \ P e
  have hn : 0 < T.card := by omega
  have hk : 0 < K := by dsimp [K]; positivity
  by_cases hzero : H.card=0
  · change H.card^10 < T.card^19*(K*(2*r+1)^4)^10
    rw [hzero,zero_pow (by decide : 10 ≠ 0)]
    positivity
  have hH : 0 < H.card := Nat.pos_of_ne_zero hzero
  have hP e (he : e ∈ H) : e ∈ T.powersetCard 2 ∧ (P e).card=4 :=
    mem_filter.mp (mem_filter.mp he).1
  have hsub e (_he : e ∈ H) : f e ⊆ T :=
    sdiff_subset.trans ((filter_subset ..).trans sdiff_subset)
  have hdeg e (he : e ∈ H) : T.card ≤ (2*q)*(f e).card := by
    have hc : (common T e).card ≤ (f e).card+(P e).card := by
      have h : common T e ⊆ f e ∪ P e := by
        intro v hv
        by_cases hvp : v ∈ P e
        · exact mem_union_right _ hvp
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hvp⟩)
      exact (card_le_card h).trans (card_union_le ..)
    rw [(hP e he).2] at hc
    have hd := ((mem_filter.mp he).2).trans (Nat.mul_le_mul_left q hc)
    nlinarith only [hd,hcut]
  obtain ⟨A,hA,hca,hcommon⟩ := CodegreeHelpers.popular_roots T H f (by positivity : 0 < 2*q)
    hH le_rfl hsize hsub hdeg
  have hfactor : 2*(2*(2*q))^r = K := by dsimp [K]; rw [show 2*(2*q)=4*q by ring]
  rw [hfactor] at hca
  simp only [hfactor] at hcommon
  have hrn : r ≤ T.card :=
    (show r ≤ 2*r by omega).trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*q)).trans hsize)
  have hcount := CodegreeHelpers.count_gap (Nat.choose_pos hrn) hbudget hca
  obtain ⟨B,_,hb,hgood⟩ := hsp
  have hba : B.card < A.card := by
    by_contra! h
    exact hcount.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 10)).trans hb)
  obtain ⟨R,hRA,hRB⟩ := exists_mem_notMem_of_card_lt_card hba
  obtain ⟨hRT,hRcard⟩ := mem_powersetCard.mp (hA hRA)
  let G := H.filter (fun e => R ⊆ f e)
  have hgeom e (he : e ∈ G) :
      e.card=2 ∧ (P e).card=4 ∧ ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²) := by
    obtain ⟨heH,hrs⟩ := mem_filter.mp he
    refine ⟨(mem_powersetCard.mp (hP e heH).1).2,(hP e heH).2,?_⟩
    intro v hv hline
    exact (mem_sdiff.mp (hrs hv)).2 (mem_filter.mpr ⟨hRT hv,hline⟩)
  obtain ⟨X,hX,hdir,hthin⟩ := CodegreeHelpers.SimultaneousPencils.four_point_thinning T R hcap hRT G hgeom
  let F := G.filter (fun e => P e ⊆ X)
  change G.card ≤ (2*R.card+1)^4*F.card at hthin
  rw [hRcard] at hthin
  have hF : F ⊆ X.powersetCard 2 := by
    intro e he
    obtain ⟨heG,hpx⟩ := mem_filter.mp he
    have hT := mem_powersetCard.mp (hP e (mem_filter.mp heG).1).1
    exact mem_powersetCard.mpr ⟨fun x hx => hpx (mem_filter.mpr ⟨hT.1 hx,subset_affineSpan ℝ _ hx⟩),hT.2⟩
  have hsmall : F.card^10 < T.card^19 := by
    apply hgood R (hA hRA) hRB X hX hdir F hF
    intro e he
    obtain ⟨heG,hpx⟩ := mem_filter.mp he
    obtain ⟨heH,hrs⟩ := mem_filter.mp heG
    exact ⟨(hP e heH).2,hpx,fun v hv => (mem_filter.mp (mem_sdiff.mp (hrs hv)).1).2⟩
  have hlim : H.card ≤ (K*(2*r+1)^4)*F.card := calc
    _ ≤ K*G.card := hcommon R hRA
    _ ≤ K*((2*r+1)^4*F.card) := Nat.mul_le_mul_left K hthin
    _ = _ := by ring
  calc
    H.card^10 ≤ ((K*(2*r+1)^4)*F.card)^10 := Nat.pow_le_pow_left hlim _
    _ = F.card^10*(K*(2*r+1)^4)^10 := by rw [mul_pow,mul_comm]
    _ < T.card^19*(K*(2*r+1)^4)^10 := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)

private theorem log_absorb {r q j M n : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) (hj : 1 ≤ j)
    (hM : 10*j*(4*q+13)+1 ≤ M) (hlo : 2^(M*r) ≤ n) :
    8*q ≤ n ∧ (2*q)*(2*r) ≤ n ∧ (2*(4*q)^r)^10 < n ∧
      ((2*(4*q)^r)*(2*r+1)^4)^(10*j) < n := by
  let K := 2*(4*q)^r
  let A := K*(2*r+1)^4
  have hbig : A ≤ 2^((4*q+13)*r) := calc
    _ ≤ (2*(2^(4*q))^r)*(2^(2*r+1))^4 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4)
    _ = 2^(1+(4*q)*r+(2*r+1)*4) := by
      rw [← pow_mul,← pow_mul,pow_add,pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hr])
  have hm : (10*j*(4*q+13))*r < M*r :=
    Nat.mul_lt_mul_of_pos_right (by omega) hr
  have hfull : A^(10*j) < n := calc
    _ ≤ (2^((4*q+13)*r))^(10*j) := Nat.pow_le_pow_left hbig _
    _ = 2^((10*j*(4*q+13))*r) := by rw [← pow_mul]; congr 1; ring
    _ < 2^(M*r) := Nat.pow_lt_pow_right (by decide) hm
    _ ≤ _ := hlo
  have hscalar : 10*(4*q+13)*r < M*r := by
    have h := Nat.mul_le_mul_right ((4*q+13)*r) (show 10 ≤ 10*j by omega)
    nlinarith only [h,hm]
  have hbase := (Nat.lt_two_pow_self (n := M*r)).le.trans hlo
  have hqmul := Nat.mul_le_mul_left q hr
  refine ⟨by nlinarith only [hbase,hscalar,hqmul],by nlinarith only [hbase,hscalar],?_,hfull⟩
  have hK : K ≤ A := Nat.le_mul_of_pos_right _ (by positivity)
  have hap : 0 < A := by dsimp [A,K]; positivity
  exact ((Nat.pow_le_pow_left hK 10).trans
    (Nat.pow_le_pow_right hap (by omega : 10 ≤ 10*j))).trans_lt hfull

/-- At every fixed codegree fraction, the geometric sparsity hypothesis
forces the heavy-pair count below every exponent strictly above 19/10. -/
theorem necessary_exponents
    (hs : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.H2)
    (q j : ℕ) (hq : 1 ≤ q) (hj : 1 ≤ j) :
    ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      (heavy T q).card^(10*j) < T.card^(19*j+1) := by
  obtain ⟨M,hM,N,hN⟩ := hs (10*j*(4*q+13)+1) (by omega)
  refine ⟨max N (2^M),?_⟩
  intro T hsize hcap
  obtain ⟨r,hr,hlo,hhi⟩ := OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.interval_for
    (by omega : 0 < M) ((le_max_right ..).trans hsize)
  obtain ⟨hcut,hsm,hb,hcost⟩ := log_absorb hq hr hj hM hlo
  have hheavy := heavy_upper_of_sparse T r q hq hr hcap hcut hsm hb
    (hN T ((le_max_left ..).trans hsize) hcap r hr hlo hhi)
  let A := (2*(4*q)^r)*(2*r+1)^4
  change (heavy T q).card^10 < T.card^19*A^10 at hheavy
  have hpow := Nat.pow_le_pow_left hheavy.le j
  have hn : 0 < T.card := (pow_pos (by decide : 0 < 2) (M*r)).trans_le hlo
  calc
    (heavy T q).card^(10*j) = ((heavy T q).card^10)^j := pow_mul ..
    _ ≤ (T.card^19*A^10)^j := hpow
    _ = T.card^(19*j)*A^(10*j) := by rw [mul_pow,pow_mul,pow_mul]
    _ < T.card^(19*j)*T.card := Nat.mul_lt_mul_of_pos_left hcost (pow_pos hn _)
    _ = _ := (pow_succ ..).symm

/-- info: 'CommonNeighbors.necessary_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms necessary_exponents
end
end CommonNeighbors
