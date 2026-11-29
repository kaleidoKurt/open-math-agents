import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1
import Mathlib

/-! The second hypothesis of the growing-center reduction is false. A four-layer
integer construction has too many root sets with more than the prescribed
number of complete opposite supports. The dense-pair extraction in the
first hypothesis remains valid. The original fixed-density question is open.

The core uses the two-sphere construction of Solymosi and Stojaković.
The thin core, wide root sphere, two dot-product values and the counting
at the registered center scale are the new ingredients in this proof. -/

/- Counting certificate for counterexamples to growing-root sparsity.
The cost of having fewer marked pairs is incurred once. Only the cost
of reducing the available root fraction is exponentiated in the root count. -/
namespace LayeredDRC
open Finset EuclideanGeometry
open scoped BigOperators Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
noncomputable section

theorem prune_marks {α β : Type*} (Q : Finset α) (E : Finset β) (f : β → Finset α)
    (L : ℕ) (hQ : 0 < Q.card) (hsub : ∀ e ∈ E, f e ⊆ Q)
    (hmass : E.card*Q.card ≤ L*∑ e ∈ E, (f e).card) :
    ∃ H ⊆ E, E.card ≤ (2*L)*H.card ∧ ∀ e ∈ H, Q.card ≤ (2*L)*(f e).card := by
  classical
  let H := E.filter (fun e => Q.card ≤ (2*L)*(f e).card)
  let Z := E.filter (fun e => ¬ Q.card ≤ (2*L)*(f e).card)
  have hsplit : (∑ e ∈ H, (2*L)*(f e).card) + (∑ e ∈ Z, (2*L)*(f e).card) =
      ∑ e ∈ E, (2*L)*(f e).card := sum_filter_add_sum_filter_not _ _ _
  have hhi : (∑ e ∈ H, (2*L)*(f e).card) ≤ H.card*((2*L)*Q.card) := calc
    _ ≤ ∑ _e ∈ H, (2*L)*Q.card := sum_le_sum (fun e he =>
      Nat.mul_le_mul_left _ (card_le_card (hsub e (mem_filter.mp he).1)))
    _ = _ := by simp
  have hlo : (∑ e ∈ Z, (2*L)*(f e).card) ≤ E.card*Q.card := calc
    _ ≤ ∑ _e ∈ Z, Q.card := sum_le_sum (fun _ h => le_of_lt (lt_of_not_ge (mem_filter.mp h).2))
    _ = Z.card*Q.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  refine ⟨H,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have h := Nat.mul_le_mul_left 2 hmass
  rw [← mul_assoc 2 L _, mul_sum, ← hsplit] at h
  have hadd := h.trans (Nat.add_le_add hhi hlo)
  apply Nat.le_of_mul_le_mul_right (c := Q.card) _ hQ
  nlinarith only [hadd]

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

def cost (w L r : ℕ) := 2*(2*(w*(2*L)))^r

/-- Sufficient data from a single finite layered construction. E has
already forgotten edge orientations. X contains every complete support. -/
structure Packet (T : Finset ℝ²) (r : ℕ) where
  Q : Finset ℝ²
  X : Finset ℝ²
  E : Finset (Finset ℝ²)
  f : Finset ℝ² → Finset ℝ²
  L : ℕ
  w : ℕ
  Lpos : 0 < L
  wpos : 0 < w
  qsub : Q ⊆ T
  xsub : X ⊆ T \ Q
  edges : E ⊆ X.powersetCard 2
  roots : ∀ e ∈ E, f e ⊆ Q
  radial : ∀ v ∈ Q, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)
  support : ∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
    T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X
  spokes : ∀ e ∈ E, ∀ v ∈ f e, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)
  root_mass : T.card ≤ w*Q.card
  incidence : E.card*Q.card ≤ L*∑ e ∈ E, (f e).card
  sample_size : (w*(2*L))*(2*r) ≤ T.card
  root_budget : (cost w L r)^10 < T.card
  mark_budget : T.card^19*((2*L)*cost w L r)^10 ≤ E.card^10

theorem defeats_exception {T : Finset ℝ²} {r : ℕ} (P : Packet T r) (hr : r ≤ T.card)
    (Bad : Finset (Finset ℝ²)) (hbad : T.card*Bad.card^10 ≤ (T.card.choose r)^10) :
    ∃ R ∈ T.powersetCard r, R ∉ Bad ∧ P.X ⊆ T \ R ∧
      (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (P.X : Set ℝ²)) ∧
      ∃ F ⊆ P.X.powersetCard 2, T.card^19 ≤ F.card^10 ∧
        ∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
          T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ P.X ∧
          ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  classical
  let K := cost P.w P.L r
  have hn : 0 < T.card := Nat.zero_lt_of_lt P.root_budget
  have hq : 0 < P.Q.card := by
    by_contra! hz
    have h := P.root_mass
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
    exact hn.not_ge h
  have hK : 0 < K := by
    have hw := P.wpos
    have hL := P.Lpos
    dsimp [K,cost]
    positivity
  have hcost : 0 < (2*P.L)*K := Nat.mul_pos (Nat.mul_pos (by decide) P.Lpos) hK
  have he : 0 < P.E.card := by
    by_contra! hz
    have h := P.mark_budget
    have hp := Nat.mul_pos (pow_pos hn 19) (pow_pos hcost 10)
    change T.card^19*((2*P.L)*K)^10 ≤ P.E.card^10 at h
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (by decide : 10 ≠ 0)] at h
    exact hp.not_ge h
  obtain ⟨H,hHE,hweight,hdeg⟩ := prune_marks P.Q P.E P.f P.L hq P.roots P.incidence
  have hH : 0 < H.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at hweight
    exact he.not_ge hweight
  have hdeg' e (he : e ∈ H) : T.card ≤ (P.w*(2*P.L))*(P.f e).card :=
    P.root_mass.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left P.w (hdeg e he))
  obtain ⟨A,hA,hcount,hmany⟩ := popular_roots P.Q H P.f
    (Nat.mul_pos P.wpos (Nat.mul_pos (by decide) P.Lpos)) hH (card_le_card P.qsub)
    P.sample_size (fun e he => P.roots e (hHE he)) hdeg'
  change T.card.choose r ≤ K*A.card at hcount
  have hApos : 0 < A.card := by
    by_contra! hz
    have h := Nat.choose_pos hr
    rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at hcount
    exact h.not_ge hcount
  have hbA : Bad.card < A.card := by
    by_contra! hz
    have h1 := hbad.trans (Nat.pow_le_pow_left hcount 10)
    rw [mul_pow] at h1
    have h2 := Nat.mul_lt_mul_of_pos_right P.root_budget (pow_pos hApos 10)
    have h3 := Nat.mul_le_mul_left T.card (Nat.pow_le_pow_left hz 10)
    exact (not_lt_of_ge (h3.trans h1)) h2
  obtain ⟨R,hRA,hRB⟩ := exists_mem_notMem_of_card_lt_card hbA
  have hRQ := (mem_powersetCard.mp (hA hRA)).1
  let F := H.filter (fun e => R ⊆ P.f e)
  have hEF : P.E.card ≤ ((2*P.L)*K)*F.card := calc
    _ ≤ (2*P.L)*H.card := hweight
    _ ≤ (2*P.L)*(K*F.card) := Nat.mul_le_mul_left _ (hmany R hRA)
    _ = _ := by ring
  refine ⟨R,powersetCard_mono P.qsub (hA hRA),hRB,?_,fun v hv => P.radial v (hRQ hv),
    F,(filter_subset _ _).trans (hHE.trans P.edges),?_,?_⟩
  · intro x hx
    obtain ⟨ht,hq'⟩ := mem_sdiff.mp (P.xsub hx)
    exact mem_sdiff.mpr ⟨ht,fun hr' => hq' (hRQ hr')⟩
  · have h := P.mark_budget.trans (Nat.pow_le_pow_left hEF 10)
    rw [mul_pow (((2*P.L)*K)) F.card] at h
    apply Nat.le_of_mul_le_mul_left (c := ((2*P.L)*K)^10) _ (pow_pos hcost _)
    exact (mul_comm _ _).trans_le h
  · intro e heF
    obtain ⟨heH,hR⟩ := mem_filter.mp heF
    exact ⟨(P.support e (hHE heH)).1,(P.support e (hHE heH)).2,fun v hv => P.spokes e (hHE heH) v (hR hv)⟩

theorem not_H2_of_unbounded_packets
    (families : ∀ N : ℕ, ∃ (T : Finset ℝ²) (k : ℕ), N ≤ T.card ∧
      NonCollinearFor 5 (T : Set ℝ²) ∧ 1 ≤ k ∧ 2^(k^3) ≤ T.card ∧
      T.card < 2^((k+1)^3) ∧ Nonempty (Packet T (k^2))) :
    ¬ OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1.H2 := by
  rintro ⟨N,h⟩
  obtain ⟨T,k,hn,hcap,hk,hlo,hhi,⟨P⟩⟩ := families N
  obtain ⟨Bad,_,hbad,hsparse⟩ := h T hn hcap k hk hlo hhi
  have hm : 0 < P.w*(2*P.L) := Nat.mul_pos P.wpos (Nat.mul_pos (by decide) P.Lpos)
  have hr : k^2 ≤ T.card := (show k^2 ≤ 2*k^2 by omega).trans
    ((Nat.le_mul_of_pos_left _ hm).trans P.sample_size)
  obtain ⟨R,hR,hRB,hX,hinj,F,hF,hbig,hgeom⟩ := defeats_exception P hr Bad hbad
  exact (not_lt_of_ge hbig) (hsparse R hR hRB P.X hX hinj F hF hgeom)

end
end LayeredDRC

/- Integer bounds for the layered root and mark construction. -/
namespace LayeredDRC

/-- A root and incidence loss at most 2^(k/64), with at least the
39/20 power of n original marks, suffices for the exact Packet thresholds. -/
theorem packet_budgets {n z w L k a : ℕ} (hw : 0 < w) (hL : 0 < L)
    (ha : 1 ≤ a) (hscale : 64*a ≤ k) (hlo : 2^(k^3) ≤ n)
    (hloss : 4*w*L ≤ 2^a) (hmarks : n^39 ≤ z^20) :
    (w*(2*L))*(2*k^2) ≤ n ∧ (cost w L (k^2))^10 < n ∧
    n^19*((2*L)*cost w L (k^2))^10 ≤ z^10 := by
  let b := 2*(w*(2*L))
  let C := cost w L (k^2)
  have hb : b ≤ 2^a := calc
    _ = 4*w*L := by dsimp [b]; ring
    _ ≤ _ := hloss
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hk : 2 ≤ k := by omega
  have hks : k ≤ k^2 := Nat.le_self_pow (by decide) k
  have hk2 : 1 ≤ k^2 := by omega
  have ha2 : a ≤ a*k^2 := Nat.le_mul_of_pos_right _ hk2
  have hexp : (1+a+a*k^2)*20 ≤ k^3 := calc
    _ ≤ (60*a)*k^2 := by nlinarith only [ha2,ha]
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ (by omega : 60*a ≤ k)
    _ = _ := by ring
  have hsmall : a+k^2 ≤ k^3 := calc
    _ ≤ 2*k^2 := by omega
    _ ≤ k*k^2 := Nat.mul_le_mul_right _ hk
    _ = _ := by ring
  have hsize : (w*(2*L))*(2*k^2) ≤ n := calc
    _ = b*k^2 := by dsimp [b]; ring
    _ ≤ 2^a*2^(k^2) := Nat.mul_le_mul hb (Nat.lt_two_pow_self.le)
    _ = 2^(a+k^2) := (pow_add ..).symm
    _ ≤ 2^(k^3) := Nat.pow_le_pow_right (by decide) hsmall
    _ ≤ _ := hlo
  have hcoef : 2*L ≤ b := by
    change 2*L ≤ 2*(w*(2*L))
    exact (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hden : (2*L)*C ≤ 2^(1+a+a*k^2) := calc
    _ = (2*L)*(2*b^(k^2)) := rfl
    _ ≤ 2^a*(2*(2^a)^(k^2)) := Nat.mul_le_mul (hcoef.trans hb)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
    _ = 2^(1+a+a*k^2) := by rw [pow_add,pow_add,pow_one,pow_mul]; ring
  have h20 : ((2*L)*C)^20 ≤ n := calc
    _ ≤ (2^(1+a+a*k^2))^20 := Nat.pow_le_pow_left hden _
    _ = 2^((1+a+a*k^2)*20) := (pow_mul ..).symm
    _ ≤ 2^(k^3) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ _ := hlo
  have hC : 1 < C := by
    change 1 < 2*b^(k^2)
    have := pow_pos hbpos (k^2)
    omega
  refine ⟨hsize,(Nat.pow_lt_pow_right hC (by decide : 10 < 20)).trans_le
    ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_left C (by omega : 0 < 2*L)) _).trans h20),?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
  change (n^19*((2*L)*C)^10)^2 ≤ (z^10)^2
  calc
    _ = n^38*((2*L)*C)^20 := by ring
    _ ≤ n^38*n := Nat.mul_le_mul_left _ h20
    _ = n^39 := by ring
    _ ≤ z^20 := hmarks
    _ = _ := by ring

end LayeredDRC

/- Finite scalar bounds for dimensions d = 2^t, root alphabet d^100
and core alphabet d^98. These estimates feed the exact Packet budgets. -/
namespace LayeredDRC

/-- Enlarging the side of a d-dimensional box by at most m/(2d)
multiplies its lattice volume by at most two. -/
theorem enlarged_box {m c d : ℕ} (hm : 0 < m) (h : 2*d*c ≤ m) :
    (m+c)^d ≤ 2*m^d := by
  have hcast : (2:ℝ)*d*c ≤ m := by exact_mod_cast h
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have aux (j : ℕ) : ((m:ℝ)-j*c)*(m+c)^j ≤ m^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hx : ((m:ℝ)-(j+1)*c)*(m+c) ≤ m*(m-j*c) := by
        nlinarith only [mul_nonneg (by positivity : (0:ℝ) ≤ j+1) (sq_nonneg (c:ℝ))]
      calc
        _ = (((m:ℝ)-(j+1)*c)*(m+c))*(m+c)^j := by push_cast; rw [pow_succ]; ring
        _ ≤ (m*(m-j*c))*(m+c)^j := mul_le_mul_of_nonneg_right hx (by positivity)
        _ = m*((m-j*c)*(m+c)^j) := by ring
        _ ≤ m*m^(j+1) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ (m:ℝ) (j+1)]; ring
  have hh := mul_le_mul_of_nonneg_right hcast (by positivity : (0:ℝ) ≤ (m+c)^d)
  have hh' := aux d
  rw [pow_succ] at hh'
  have hr : (m:ℝ)*(m+c)^d ≤ m*(2*m^d) := by nlinarith only [hh,hh']
  exact_mod_cast (le_of_mul_le_mul_left hr hmpos)

theorem box_dimension {t : ℕ} (ht : 64 ≤ t) : 2^42*t^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hstep : (t+1)^2 ≤ 2*t^2 := by nlinarith only [Nat.mul_le_mul_right t ht,ht]
    calc
      _ ≤ 2^42*(2*t^2) := Nat.mul_le_mul_left _ hstep
      _ = (2^42*t^2)*2 := by ring
      _ ≤ 2^t*2 := Nat.mul_le_mul_right 2 ih
      _ = _ := (pow_succ ..).symm

theorem power_box_budgets {t n z w L k : ℕ} (ht : 64 ≤ t) (hw : 0 < w) (hL : 0 < L)
    (hlo : 2^(k^3) ≤ n) (hhi : n < 2^((k+1)^3))
    (hboxlo : 2^(100*t*2^t) ≤ n*2^(202*t))
    (hboxhi : n ≤ 2^(100*t*2^t+4))
    (hedge : 2^(196*t*2^t) ≤ z*2^(600*t))
    (hloss : 4*w*L ≤ 2^(640*t)) :
    (w*(2*L))*(2*k^2) ≤ n ∧ (cost w L (k^2))^10 < n ∧
      n^19*((2*L)*cost w L (k^2))^10 ≤ z^10 := by
  let d := 2^t
  have hd : 2^42*t^2 ≤ d := box_dimension ht
  have het : t ≤ t^3 := Nat.le_self_pow (by decide) t
  have hwide : (40960*t)^3+202*t ≤ 100*t*d := by
    have hm := Nat.mul_le_mul_left (100*t) hd
    norm_num at hm
    nlinarith only [hm,het]
  have hk0 : 2^((40960*t)^3) ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := 2^(202*t)) _ (by positivity)
    calc
      _ = 2^((40960*t)^3+202*t) := (pow_add ..).symm
      _ ≤ 2^(100*t*d) := Nat.pow_le_pow_right (by decide) hwide
      _ ≤ _ := hboxlo
  have hscale : 64*(640*t) ≤ k := by
    by_contra! hh
    have hsmall : (k+1)^3 ≤ (40960*t)^3 := Nat.pow_le_pow_left (by omega) _
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hsmall)) (hk0.trans_lt hhi)
  have hdbig : 1024 ≤ d := by
    change 1024 ≤ 2^t
    calc
      _ = 2^10 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hwide' : (100*t*d+4)*39+(600*t)*20 ≤ (196*t*d)*20 := by
    have h := Nat.mul_le_mul_left t hdbig
    nlinarith only [h,ht]
  have hz : n^39 ≤ z^20 := by
    apply Nat.le_of_mul_le_mul_right (c := (2^(600*t))^20) _ (by positivity)
    calc
      _ ≤ (2^(100*t*d+4))^39*(2^(600*t))^20 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hboxhi _)
      _ = 2^((100*t*d+4)*39+(600*t)*20) := by rw [← pow_mul,← pow_mul,← pow_add]
      _ ≤ 2^((196*t*d)*20) := Nat.pow_le_pow_right (by decide) hwide'
      _ = (2^(196*t*d))^20 := pow_mul ..
      _ ≤ (z*2^(600*t))^20 := Nat.pow_le_pow_left hedge _
      _ = _ := mul_pow ..
  exact packet_budgets hw hL (by omega : 1 ≤ 640*t) hscale hlo hloss hz

end LayeredDRC

/- Geometry of a finite configuration on four parallel height slices.
The first coordinate records height. The second carries an arbitrary real vector.
The final lemmas specialize to finite-coordinate vectors on two squared-norm levels. -/
namespace FourHeights
open Finset
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The points of a finite set on the line determined by a given pair. -/
noncomputable def trace (T : Finset V) (a b : V) : Finset V :=
  T.filter fun z => z ∈ line[ℝ, a, b]

/-- Place a separate horizontal point set at every height in a finite height set. -/
noncomputable def stack (H : Finset ℝ) (Y : ℝ → Finset V) : Finset (ℝ × V) :=
  H.biUnion fun h => (Y h).image (fun p => (h,p))

omit [AddCommGroup V] [Module ℝ V] in
@[simp] theorem mem_stack {H : Finset ℝ} {Y : ℝ → Finset V} {x : ℝ × V} :
    x ∈ stack H Y ↔ x.1 ∈ H ∧ x.2 ∈ Y x.1 := by
  rcases x with ⟨h,p⟩
  constructor
  · intro hx
    obtain ⟨v,hv,hs⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,he⟩ := mem_image.mp hs
    cases he
    exact ⟨hv,hz⟩
  · rintro ⟨hh,hp⟩
    exact mem_biUnion.mpr ⟨h,hh,mem_image.mpr ⟨p,hp,rfl⟩⟩

@[simp] theorem lineMap_fst (a b : ℝ × V) (u : ℝ) :
    (AffineMap.lineMap a b u).1 = (1-u)*a.1 + u*b.1 := by
  simp [AffineMap.lineMap_apply_module]

@[simp] theorem lineMap_snd (a b : ℝ × V) (u : ℝ) :
    (AffineMap.lineMap a b u).2 = AffineMap.lineMap a.2 b.2 u := by
  simp [AffineMap.lineMap_apply_module]

/-- Height separates all points on any nonhorizontal line. -/
theorem transverse_height_injOn (a b : ℝ × V) (hab : a.1 ≠ b.1) :
    Set.InjOn Prod.fst (line[ℝ,a,b] : Set (ℝ × V)) := by
  intro x hx z hz he
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  change (AffineMap.lineMap a b s).1 = (AffineMap.lineMap a b t).1 at he
  simp only [lineMap_fst] at he
  have hp : (s-t)*(b.1-a.1) = 0 := by linarith
  have hst := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hab.symm))
  rw [hst]

/-- A horizontal pair sees exactly the corresponding line in its own slice. -/
theorem mem_horizontal {a b z : V} {h k : ℝ} :
    (k,z) ∈ line[ℝ,(h,a),(h,b)] ↔ k=h ∧ z ∈ line[ℝ,a,b] := by
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    have hu₁ := congrArg Prod.fst hu
    have hu₂ := congrArg Prod.snd hu
    simp only [lineMap_fst, lineMap_snd] at hu₁ hu₂
    exact ⟨by linarith,mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨u,hu₂⟩⟩
  · rintro ⟨rfl,hz⟩
    obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨u,Prod.ext ?_ ?_⟩
    · simp only [lineMap_fst]
      ring
    · simpa only [lineMap_snd] using hu

theorem horizontal_trace {H : Finset ℝ} {Y : ℝ → Finset V} {h : ℝ} (hh : h ∈ H)
    (a b : V) :
    trace (stack H Y) (h,a) (h,b) = (trace (Y h) a b).image (fun p => (h,p)) := by
  ext x
  rcases x with ⟨k,z⟩
  constructor
  · intro hz
    obtain ⟨hx,hline⟩ := mem_filter.mp hz
    obtain ⟨rfl,hzL⟩ := mem_horizontal.mp hline
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨(mem_stack.mp hx).2,hzL⟩,rfl⟩
  · intro hx
    obtain ⟨w,hw,he⟩ := mem_image.mp hx
    cases he
    obtain ⟨hy,hline⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_stack.mpr ⟨hh,hy⟩,mem_horizontal.mpr ⟨rfl,hline⟩⟩

/-- A finite set on at most four heights has the four-point cap if each slice does. -/
theorem stack_cap (H : Finset ℝ) (Y : ℝ → Finset V) (hH : H.card ≤ 4)
    (hY : ∀ h ∈ H, ∀ a b : V, (trace (Y h) a b).card ≤ 4) (a b : ℝ × V) :
    (trace (stack H Y) a b).card ≤ 4 := by
  rcases a with ⟨h,a⟩
  rcases b with ⟨k,b⟩
  by_cases hhk : h=k
  · subst k
    by_cases hh : h ∈ H
    · rw [horizontal_trace hh]
      exact card_image_le.trans (hY h hh a b)
    · have hempty : trace (stack H Y) (h,a) (h,b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨z,p⟩ hz
        obtain ⟨hs,hl⟩ := mem_filter.mp hz
        exact hh ((mem_horizontal.mp hl).1 ▸ (mem_stack.mp hs).1)
      simp [hempty]
  · apply le_trans _ hH
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (mem_stack.mp (mem_filter.mp hx).1).1
    · intro x hx z hz he
      exact transverse_height_injOn (h,a) (k,b) hhk (mem_filter.mp hx).2 (mem_filter.mp hz).2 he

/-- From any point off a height slice, the whole slice is a radial transversal. -/
theorem radial_injOn {h k : ℝ} (hhk : h ≠ k) (q : V) :
    Set.InjOn (fun x : ℝ × V => line[ℝ,(k,q),x]) {x | x.1 = h} := by
  intro x hx y hy he
  have hx' : x.1=h := hx
  have hy' : y.1=h := hy
  have he' : line[ℝ,(k,q),x] = line[ℝ,(k,q),y] := he
  have hyL : y ∈ line[ℝ,(k,q),x] := by rw [he']; exact right_mem_affineSpan_pair .. 
  have htx : (k,q).1 ≠ x.1 := by simpa [hx'] using hhk.symm
  exact transverse_height_injOn (k,q) x htx (right_mem_affineSpan_pair ..) hyL (hx'.trans hy'.symm)

/-- Distinct heights determine the parameters on a spoke from height zero to height one. -/
theorem spoke_trace (H : Finset ℝ) (Y : ℝ → Finset V) (p q : V) :
    trace (stack H Y) (0,p) (1,q) =
      (H.filter (fun h => AffineMap.lineMap p q h ∈ Y h)).image
        (fun h => (h,AffineMap.lineMap p q h)) := by
  ext x
  rcases x with ⟨h,z⟩
  constructor
  · intro hx
    obtain ⟨hs,hl⟩ := mem_filter.mp hx
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
    have ht₁ := congrArg Prod.fst ht
    have ht₂ := congrArg Prod.snd ht
    simp only [lineMap_fst, mul_zero, mul_one, zero_add] at ht₁
    simp only [lineMap_snd] at ht₂
    subst h
    subst z
    exact mem_image.mpr ⟨t,mem_filter.mpr (mem_stack.mp hs),rfl⟩
  · intro hx
    obtain ⟨t,ht,he⟩ := mem_image.mp hx
    cases he
    refine mem_filter.mpr ⟨mem_stack.mpr (mem_filter.mp ht),?_⟩
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨h,Prod.ext (by simp only [lineMap_fst,mul_zero,mul_one,zero_add])
      (by simp only [lineMap_snd])⟩

theorem spoke_card (H : Finset ℝ) (Y : ℝ → Finset V) (p q : V)
    (hpq : ∀ h ∈ H, AffineMap.lineMap p q h ∈ Y h) :
    (trace (stack H Y) (0,p) (1,q)).card = H.card := by
  rw [spoke_trace,filter_eq_self.mpr hpq,card_image_of_injective]
  intro x y he
  exact congrArg Prod.fst he

noncomputable def heights : Finset ℝ := {0,1,2,3}

@[simp] theorem card_heights : heights.card = 4 := by
  norm_num [heights]

/-- Four points at the specified heights certify a full four-point spoke. -/
theorem four_spoke_card (Y : ℝ → Finset V) (p q : V)
    (h₀ : p ∈ Y 0) (h₁ : q ∈ Y 1)
    (h₂ : (2:ℝ) • q - p ∈ Y 2) (h₃ : (3:ℝ) • q - (2:ℝ) • p ∈ Y 3) :
    (trace (stack heights Y) (0,p) (1,q)).card = 4 := by
  rw [← card_heights]
  apply spoke_card
  intro h hh
  simp only [heights,mem_insert,mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · simpa using h₀
  · simpa using h₁
  · convert h₂ using 1
    rw [AffineMap.lineMap_apply_module]
    module
  · convert h₃ using 1
    rw [AffineMap.lineMap_apply_module]
    module

noncomputable def thirds : Finset ℝ := {0,1/3,2/3,1}

@[simp] theorem card_thirds : thirds.card = 4 := by
  norm_num [thirds]

/-- A marked horizontal pair includes its two trisection points and lives entirely in
the zero-height transversal, including its full four-point trace. -/
theorem four_horizontal_trace (Y : ℝ → Finset V) {p q : V} (hpq : p ≠ q)
    (hp : p ∈ Y 0) (hq : q ∈ Y 0)
    (h₁ : AffineMap.lineMap p q (1/3 : ℝ) ∈ Y 0)
    (h₂ : AffineMap.lineMap p q (2/3 : ℝ) ∈ Y 0)
    (hcap : (trace (Y 0) p q).card ≤ 4) :
    (trace (stack heights Y) (0,p) (0,q)).card = 4 ∧
      trace (stack heights Y) (0,p) (0,q) ⊆ (Y 0).image (fun x => (0,x)) := by
  have h₀ : (0:ℝ) ∈ heights := by simp [heights]
  rw [horizontal_trace h₀]
  have hsub : thirds.image (AffineMap.lineMap p q) ⊆ trace (Y 0) p q := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨?_,mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,rfl⟩⟩
    simp only [thirds,mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · simpa using hp
    · exact h₁
    · exact h₂
    · simpa using hq
  have hlow := card_le_card hsub
  rw [card_image_of_injective _ (AffineMap.lineMap_injective ℝ hpq),card_thirds] at hlow
  exact ⟨(card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).trans
    (le_antisymm hcap hlow),image_mono _ (filter_subset ..)⟩

/-- The multiples of six used by the coordinate boxes realize both trisections. -/
theorem trisections_scaled (a b : V) :
    AffineMap.lineMap ((18:ℝ) • a) ((18:ℝ) • b) (1/3 : ℝ) =
        (12:ℝ) • a + (6:ℝ) • b ∧
      AffineMap.lineMap ((18:ℝ) • a) ((18:ℝ) • b) (2/3 : ℝ) =
        (6:ℝ) • a + (12:ℝ) • b := by
  constructor <;> rw [AffineMap.lineMap_apply_module] <;> module

section Spheres
variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean radius on ordinary coordinate functions. -/
def sqRadius (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

theorem sqRadius_interp (x y : ι → ℝ) (t : ℝ) :
    sqRadius (AffineMap.lineMap x y t) =
      (1-t)*sqRadius x + t*sqRadius y - t*(1-t)*sqRadius (x-y) := by
  unfold sqRadius
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [AffineMap.lineMap_apply_module]
  ring

theorem sqRadius_sub_pos {x y : ι → ℝ} (hxy : x ≠ y) : 0 < sqRadius (x-y) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  apply Finset.sum_pos' (fun j _ => sq_nonneg _)
  exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

/-- Two sphere points exhaust their entire line on that sphere. -/
theorem sphere_line {p q z : ι → ℝ} (hpq : p ≠ q) (heq : sqRadius q = sqRadius p)
    (hz : sqRadius z = sqRadius p) (hline : z ∈ line[ℝ,p,q]) : z=p ∨ z=q := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
  rw [sqRadius_interp,heq] at hz
  have hprod : t*(1-t)*sqRadius (p-q) = 0 := by linarith
  have hroots := (mul_eq_zero.mp hprod).resolve_right (sqRadius_sub_pos hpq).ne'
  rcases mul_eq_zero.mp hroots with ht | hut
  · exact Or.inl (by simp [ht])
  · have ht : t=1 := by linarith
    exact Or.inr (by simp [ht])

/-- Every line meets a finite subset of one squared-norm level in at most two points. -/
theorem sphere_cap (S : Finset (ι → ℝ)) (r : ℝ) (hS : ∀ p ∈ S, sqRadius p=r)
    (a b : ι → ℝ) : (trace S a b).card ≤ 2 := by
  by_cases h : 1 < (trace S a b).card
  · obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h
    obtain ⟨hpS,hpL⟩ := mem_filter.mp hp
    obtain ⟨hqS,hqL⟩ := mem_filter.mp hq
    have hline : line[ℝ,p,q] = line[ℝ,a,b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
    have hsub : trace S a b ⊆ {p,q} := by
      intro z hz
      obtain ⟨hzS,hzL⟩ := mem_filter.mp hz
      rw [← hline] at hzL
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        sphere_line hpq ((hS q hqS).trans (hS p hpS).symm) ((hS z hzS).trans (hS p hpS).symm) hzL
    exact (card_le_card hsub).trans (by simpa using card_insert_le p ({q} : Finset (ι → ℝ)))
  · omega

/-- A union of two squared-norm levels supplies the required horizontal cap. -/
theorem two_sphere_cap (S : Finset (ι → ℝ)) (r u : ℝ)
    (hS : ∀ p ∈ S, sqRadius p=r ∨ sqRadius p=u) (a b : ι → ℝ) :
    (trace S a b).card ≤ 4 := by
  let S₁ := S.filter (fun p => sqRadius p=r)
  let S₂ := S.filter (fun p => sqRadius p=u)
  have hsub : trace S a b ⊆ trace S₁ a b ∪ trace S₂ a b := by
    intro z hz
    obtain ⟨hzS,hzL⟩ := mem_filter.mp hz
    rcases hS z hzS with h₁ | h₂
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hzS,h₁⟩,hzL⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hzS,h₂⟩,hzL⟩)
  calc (trace S a b).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le ..
    _ ≤ 4 := Nat.add_le_add
      (sphere_cap S₁ r (fun _ hp => (mem_filter.mp hp).2) a b)
      (sphere_cap S₂ u (fun _ hp => (mem_filter.mp hp).2) a b)

/-- The exact cap for a four-height construction with two allowed radii at each height. -/
theorem four_height_cap (Y : ℝ → Finset (ι → ℝ))
    (hs : ∀ t ∈ heights, ∃ r u : ℝ, ∀ p ∈ Y t, sqRadius p=r ∨ sqRadius p=u)
    (a b : ℝ × (ι → ℝ)) : (trace (stack heights Y) a b).card ≤ 4 := by
  apply stack_cap heights Y card_heights.le
  intro t ht x y
  obtain ⟨r,u,hu⟩ := hs t ht
  exact two_sphere_cap (Y t) r u hu x y

def dot (p q : ι → ℝ) : ℝ := ∑ i, p i*q i

theorem sqRadius_smul (s : ℝ) (p : ι → ℝ) : sqRadius (s • p) = s^2 * sqRadius p := by
  unfold sqRadius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_pow]

theorem dot_smul_smul (s t : ℝ) (p q : ι → ℝ) :
    dot (s • p) (t • q) = s*t*dot p q := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

/-- The two-entry scalar-product menu gives two radii at every chosen spoke parameter. -/
theorem sqRadius_dot (p q : ι → ℝ) (t : ℝ) :
    sqRadius (AffineMap.lineMap p q t) =
      (1-t)^2*sqRadius p + t^2*sqRadius q + (2*(1-t)*t)*dot p q := by
  unfold sqRadius dot
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [AffineMap.lineMap_apply_module]
  ring

theorem spoke_menu (p q : ι → ℝ) (t r s u v : ℝ) (hp : sqRadius p=r)
    (hq : sqRadius q=s) (hm : dot p q=u ∨ dot p q=v) :
    sqRadius (AffineMap.lineMap p q t) = (1-t)^2*r+t^2*s+(2*(1-t)*t)*u ∨
    sqRadius (AffineMap.lineMap p q t) = (1-t)^2*r+t^2*s+(2*(1-t)*t)*v := by
  rw [sqRadius_dot,hp,hq]
  exact hm.imp (fun h => by rw [h]) (fun h => by rw [h])

theorem trisection_radii (p q : ι → ℝ) (r u : ℝ) (hp : sqRadius p=r)
    (hq : sqRadius q=r) (hd : dot p q=u) :
    sqRadius (AffineMap.lineMap p q (1/3 : ℝ)) = (5*r+4*u)/9 ∧
      sqRadius (AffineMap.lineMap p q (2/3 : ℝ)) = (5*r+4*u)/9 := by
  constructor <;> rw [sqRadius_dot,hp,hq,hd] <;> ring

end Spheres

end FourHeights

/- Discrete selection of the narrow core, wide root shell, and a joint dot-product color. -/
namespace LayerSelection
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev Word (d : ℕ) := Fin d → ℕ

def positiveWord {d b : ℕ} (x : Fin d → Fin b) : Word d := fun i => x i + 1

def box (d b : ℕ) : Finset (Word d) := univ.image (@positiveWord d b)

theorem card_box (d b : ℕ) : (box d b).card = b^d := by
  have hi : Function.Injective (@positiveWord d b) := by
    intro x y h
    funext i
    apply Fin.ext
    simpa [positiveWord] using congrFun h i
  simp [box, card_image_of_injective _ hi]

theorem coord_box {d b : ℕ} {x : Word d} (hx : x ∈ box d b) (i : Fin d) :
    1 ≤ x i ∧ x i ≤ b := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  have hi := (a i).isLt
  change 1 ≤ (a i).val+1 ∧ (a i).val+1 ≤ b
  omega

def dot {d : ℕ} (x y : Word d) : ℕ := ∑ i, x i * y i

theorem dot_box {d b m : ℕ} {x y : Word d} (hx : x ∈ box d b) (hy : y ∈ box d m) :
    dot x y ≤ d*b*m := by
  calc
    _ ≤ ∑ _ : Fin d, b*m := sum_le_sum fun i _ => Nat.mul_le_mul (coord_box hx i).2 (coord_box hy i).2
    _ = _ := by simp [Nat.mul_assoc]

def shell (d b R : ℕ) : Finset (Word d) := (box d b).filter fun x => dot x x = R

theorem large_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β)
    (ht : t.Nonempty) (hm : ∀ x ∈ s, f x ∈ t) :
    ∃ z ∈ t, s.card ≤ t.card * (s.filter fun x => f x = z).card := by
  classical
  obtain ⟨z,hz,hmax⟩ := t.exists_max_image (fun z => (s.filter fun x => f x = z).card) ht
  refine ⟨z,hz,?_⟩
  calc
    s.card = ∑ z ∈ t, (s.filter fun x => f x = z).card := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ t, (s.filter fun x => f x = z).card := sum_le_sum hmax
    _ = _ := by simp

theorem large_shell (d b : ℕ) :
    ∃ R, R ≤ d*b^2 ∧ b^d ≤ (d*b^2+1) * (shell d b R).card := by
  obtain ⟨R,hR,hs⟩ := large_fiber (box d b) (range (d*b^2+1)) (fun x => dot x x)
    ⟨0,mem_range.mpr (by omega)⟩ (fun x hx => mem_range.mpr (by have h := dot_box hx hx; nlinarith))
  exact ⟨R,by simpa using hR,by simpa [shell, card_box] using hs⟩

private theorem coord_le (x y : ℕ) : 2*(x*y) ≤ x*x+y*y := by
  have h : (2:ℤ)*(x*y) ≤ (x:ℤ)*x+(y:ℤ)*y := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  exact_mod_cast h

private theorem coord_lt {x y : ℕ} (hxy : x ≠ y) : 2*(x*y) < x*x+y*y := by
  have hne : (x:ℤ) ≠ y := by exact_mod_cast hxy
  have h : (2:ℤ)*(x*y) < (x:ℤ)*x+(y:ℤ)*y := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  exact_mod_cast h

theorem dot_lt_radius {d R : ℕ} {x y : Word d} (hx : dot x x = R) (hy : dot y y = R)
    (hxy : x ≠ y) : dot x y < R := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using hxy
  have h := sum_lt_sum (s := (univ : Finset (Fin d)))
    (f := fun i => 2*(x i*y i)) (g := fun i => x i*x i+y i*y i)
    (fun a _ => coord_le _ _) ⟨i,mem_univ i,coord_lt hi⟩
  simp only [← mul_sum, sum_add_distrib] at h
  change 2*dot x y < dot x x + dot y y at h
  rw [hx,hy] at h
  omega

noncomputable def ends {d : ℕ} (e : Finset (Word d)) : Word d × Word d :=
  if h : ∃ t : Word d × Word d, t.1 ≠ t.2 ∧ e = {t.1,t.2} then h.choose else (0,0)

theorem ends_spec {d : ℕ} {e : Finset (Word d)} (he : e.card = 2) :
    (ends e).1 ≠ (ends e).2 ∧ e = {(ends e).1,(ends e).2} := by
  obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp he
  have h' : ∃ t : Word d × Word d, t.1 ≠ t.2 ∧ e = {t.1,t.2} := ⟨(x,y),hxy,h⟩
  simpa only [ends,dif_pos h'] using h'.choose_spec

theorem ends_mem {d : ℕ} {S : Finset (Word d)} {e : Finset (Word d)} (he : e ∈ S.powersetCard 2) :
    (ends e).1 ∈ S ∧ (ends e).2 ∈ S := by
  obtain ⟨hsub,htwo⟩ := mem_powersetCard.mp he
  have h := (ends_spec htwo).2
  have hsub' : {(ends e).1,(ends e).2} ⊆ S := h.ge.trans hsub
  exact ⟨hsub' (by simp),hsub' (by simp)⟩

def markDot {d : ℕ} (e : Finset (Word d)) : ℕ := dot (ends e).1 (ends e).2

def marks (d b R J : ℕ) : Finset (Finset (Word d)) :=
  ((shell d b R).powersetCard 2).filter (fun e => markDot e = J)

private theorem four_choose_two {a : ℕ} (ha : 2 ≤ a) : a^2 ≤ 4*a.choose 2 := by
  cases a with
  | zero => omega
  | succ z =>
    have he := Nat.add_one_mul_choose_eq z 1
    simp only [Nat.choose_one_right] at he
    have hl := Nat.mul_le_mul_left (z+1) (show 1 ≤ z by omega)
    nlinarith only [he,hl]

theorem large_core (d b : ℕ) (hb : 2*(d*b^2+1) ≤ b^d) :
    ∃ R J, R ≤ d*b^2 ∧ J < R ∧ b^d ≤ (d*b^2+1)*(shell d b R).card ∧
      (b^d)^2 ≤ 4*(d*b^2+1)^3*(marks d b R J).card := by
  obtain ⟨R,hR,hs⟩ := large_shell d b
  have hS : 2 ≤ (shell d b R).card := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left (d*b^2+1) (show (shell d b R).card ≤ 1 by omega)
    nlinarith only [hb,hs,hle]
  let S := shell d b R
  have hmaps (e) (he : e ∈ S.powersetCard 2) : markDot e ∈ range (d*b^2+1) := by
    obtain ⟨hx,hy⟩ := ends_mem he
    have h := dot_box (mem_filter.mp hx).1 (mem_filter.mp hy).1
    apply mem_range.mpr
    change dot (ends e).1 (ends e).2 < _
    nlinarith
  obtain ⟨J,_,hm⟩ := large_fiber (S.powersetCard 2) (range (d*b^2+1)) markDot
    ⟨0,mem_range.mpr (by omega)⟩ hmaps
  have hm' : S.card.choose 2 ≤ (d*b^2+1)*(marks d b R J).card := by
    simpa [S, marks,card_powersetCard] using hm
  have hpos := Nat.choose_pos hS
  have hepos : 0 < (marks d b R J).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hm'
    exact (Nat.not_lt_of_ge hm') hpos
  obtain ⟨e,he⟩ := card_pos.mp hepos
  obtain ⟨hep,heJ⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := ends_mem hep
  have hj := dot_lt_radius (mem_filter.mp hx).2 (mem_filter.mp hy).2 (ends_spec (mem_powersetCard.mp hep).2).1
  refine ⟨R,J,hR,by simpa only [← heJ,markDot] using hj,hs,?_⟩
  calc
    _ ≤ ((d*b^2+1)*S.card)^2 := Nat.pow_le_pow_left hs _
    _ = (d*b^2+1)^2 * S.card^2 := mul_pow ..
    _ ≤ (d*b^2+1)^2 * (4*S.card.choose 2) := Nat.mul_le_mul_left _ (four_choose_two hS)
    _ ≤ (d*b^2+1)^2 * (4*((d*b^2+1)*(marks d b R J).card)) := by gcongr
    _ = _ := by ring

def menu {d : ℕ} (e : Finset (Word d)) (q : Word d) : ℕ × ℕ :=
  (18 * dot (ends e).1 q, 18 * dot (ends e).2 q)

def menuWidth (d b M : ℕ) : ℕ := 18*d*b*M+1

def rootPool {d : ℕ} (Q : Finset (Word d)) (e : Finset (Word d)) (c : ℕ × ℕ) : Finset (Word d) :=
  Q.filter fun q => menu e q = c

theorem menu_bound {d b M R J S : ℕ} {e : Finset (Word d)} {q : Word d}
    (he : e ∈ marks d b R J) (hq : q ∈ shell d M S) :
    (menu e q).1 < menuWidth d b M ∧ (menu e q).2 < menuWidth d b M := by
  obtain ⟨hx,hy⟩ := ends_mem (mem_filter.mp he).1
  have hq' := (mem_filter.mp hq).1
  have h₁ := dot_box (mem_filter.mp hx).1 hq'
  have h₂ := dot_box (mem_filter.mp hy).1 hq'
  dsimp [menu, menuWidth]
  constructor <;> nlinarith

private theorem packet_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (p : α → β → Prop) [DecidableRel p] :
    ((A ×ˢ B).filter (fun t => p t.1 t.2)).card = ∑ a ∈ A, (B.filter fun b => p a b).card := by
  simp only [Finset.card_filter, Finset.sum_product]

theorem large_menu (d b M R J S : ℕ) :
    ∃ c : ℕ × ℕ, c.1 < menuWidth d b M ∧ c.2 < menuWidth d b M ∧
      (marks d b R J).card * (shell d M S).card ≤ (menuWidth d b M)^2 *
        ∑ e ∈ marks d b R J, (rootPool (shell d M S) e c).card := by
  let A := marks d b R J
  let Q := shell d M S
  let Z := range (menuWidth d b M)
  have hz : (0:ℕ) ∈ Z := mem_range.mpr (by dsimp [menuWidth]; omega)
  have hmap (t) (ht : t ∈ A ×ˢ Q) : menu t.1 t.2 ∈ Z ×ˢ Z := by
    obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
    obtain ⟨hl,hr⟩ := menu_bound ht₁ ht₂
    exact mem_product.mpr ⟨mem_range.mpr hl,mem_range.mpr hr⟩
  obtain ⟨c,hc,h⟩ := large_fiber (A ×ˢ Q) (Z ×ˢ Z) (fun t => menu t.1 t.2)
    ⟨(0,0),mem_product.mpr ⟨hz,hz⟩⟩ hmap
  have hc' := mem_product.mp hc
  refine ⟨c,mem_range.mp hc'.1,mem_range.mp hc'.2,?_⟩
  rw [card_product, card_product, packet_card A Q (fun e q => menu e q = c)] at h
  simpa [Z,A,Q,rootPool, pow_two] using h

theorem popular_rows {α β : Type*} (A : Finset α) (Q : Finset β) (f : α → Finset β) {K : ℕ}
    (hQ : 0 < Q.card) (hsub : ∀ e ∈ A, f e ⊆ Q)
    (hm : A.card*Q.card ≤ K*∑ e ∈ A, (f e).card) :
    A.card ≤ 2*K*(A.filter fun e => Q.card ≤ 2*K*(f e).card).card := by
  classical
  let H := A.filter fun e => Q.card ≤ 2*K*(f e).card
  let L := A.filter fun e => ¬ Q.card ≤ 2*K*(f e).card
  have hsplit : (∑ e ∈ H, 2*K*(f e).card) + (∑ e ∈ L, 2*K*(f e).card) =
      ∑ e ∈ A, 2*K*(f e).card := sum_filter_add_sum_filter_not _ _ _
  have hhi : (∑ e ∈ H, 2*K*(f e).card) ≤ H.card*(2*K*Q.card) := by
    calc
      _ ≤ ∑ _ ∈ H, 2*K*Q.card := sum_le_sum fun e he =>
        Nat.mul_le_mul_left _ (card_le_card (hsub e (mem_filter.mp he).1))
      _ = _ := by simp
  have hlo : (∑ e ∈ L, 2*K*(f e).card) ≤ A.card*Q.card := by
    calc
      _ ≤ ∑ _ ∈ L, Q.card := sum_le_sum fun e he => le_of_lt (lt_of_not_ge (mem_filter.mp he).2)
      _ = L.card*Q.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (show L ⊆ A from filter_subset ..))
  have hsum : 2*(A.card*Q.card) ≤ ∑ e ∈ A, 2*K*(f e).card := by
    rw [← mul_sum, mul_assoc]
    exact Nat.mul_le_mul_left 2 hm
  rw [← hsplit] at hsum
  have hall := hsum.trans (Nat.add_le_add hhi hlo)
  apply Nat.le_of_mul_le_mul_right (c := Q.card) _ hQ
  change A.card*Q.card ≤ (2*K*H.card)*Q.card
  nlinarith only [hall]

def popularMarks (d b M R J S : ℕ) (c : ℕ × ℕ) : Finset (Finset (Word d)) :=
  (marks d b R J).filter fun e =>
    (shell d M S).card ≤ 2*(menuWidth d b M)^2 * (rootPool (shell d M S) e c).card

/-- Concrete output of all three selections. The raw color records actual
    physical scaled endpoints `18*x`, even though each mark stores unscaled words. -/
structure Packet (d b M : ℕ) where
  coreRadius : ℕ
  innerDot : ℕ
  rootRadius : ℕ
  color : ℕ × ℕ
  coreRadius_le : coreRadius ≤ d*b^2
  innerDot_lt : innerDot < coreRadius
  rootRadius_le : rootRadius ≤ d*M^2
  color_fst_lt : color.1 < menuWidth d b M
  color_snd_lt : color.2 < menuWidth d b M
  coreShell_bound : b^d ≤ (d*b^2+1)*(shell d b coreRadius).card
  rootShell_bound : M^d ≤ (d*M^2+1)*(shell d M rootRadius).card
  marks_bound : (b^d)^2 ≤ 4*(d*b^2+1)^3*(marks d b coreRadius innerDot).card
  incidence_bound : (marks d b coreRadius innerDot).card * (shell d M rootRadius).card ≤
    (menuWidth d b M)^2 * ∑ e ∈ marks d b coreRadius innerDot,
      (rootPool (shell d M rootRadius) e color).card
  popular_bound : (marks d b coreRadius innerDot).card ≤ 2*(menuWidth d b M)^2 *
    (popularMarks d b M coreRadius innerDot rootRadius color).card

theorem packet_exists (d b M : ℕ) (hb : 2*(d*b^2+1) ≤ b^d) (hM : 0 < M) :
    Nonempty (Packet d b M) := by
  obtain ⟨R,J,hR,hJ,hcore,he⟩ := large_core d b hb
  obtain ⟨S,hS,hq⟩ := large_shell d M
  obtain ⟨c,hc₁,hc₂,hm⟩ := large_menu d b M R J S
  have hQ : 0 < (shell d M S).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hq
    exact (Nat.not_lt_of_ge hq) (pow_pos hM d)
  have hp := popular_rows (marks d b R J) (shell d M S) (fun e => rootPool (shell d M S) e c)
    hQ (fun _ _ => filter_subset ..) hm
  exact ⟨⟨R,J,S,c,hR,hJ,hS,hc₁,hc₂,hcore,hq,he,hm,hp⟩⟩

theorem popular_spec {d b M R J S : ℕ} {c : ℕ × ℕ} {e : Finset (Word d)}
    (he : e ∈ popularMarks d b M R J S c) :
    e ∈ marks d b R J ∧ (shell d M S).card ≤
      2*(menuWidth d b M)^2*(rootPool (shell d M S) e c).card := mem_filter.mp he

theorem mark_spec {d b R J : ℕ} {e : Finset (Word d)} (he : e ∈ marks d b R J) :
    e.card = 2 ∧ (ends e).1 ≠ (ends e).2 ∧ e = {(ends e).1,(ends e).2} ∧
      (ends e).1 ∈ shell d b R ∧ (ends e).2 ∈ shell d b R ∧ dot (ends e).1 (ends e).2 = J := by
  obtain ⟨hs,hd⟩ := mem_filter.mp he
  have hcard := (mem_powersetCard.mp hs).2
  obtain ⟨hne,heq⟩ := ends_spec hcard
  obtain ⟨hx,hy⟩ := ends_mem hs
  exact ⟨hcard,hne,heq,hx,hy,hd⟩

theorem root_spec {d : ℕ} {Q : Finset (Word d)} {e : Finset (Word d)} {q : Word d} {c : ℕ × ℕ}
    (hq : q ∈ rootPool Q e c) : q ∈ Q ∧ 18*dot (ends e).1 q = c.1 ∧ 18*dot (ends e).2 q = c.2 := by
  obtain ⟨h,hc⟩ := mem_filter.mp hq
  exact ⟨h,congrArg Prod.fst hc,congrArg Prod.snd hc⟩


end
end LayerSelection

/- A finite real configuration has a linear image in the real plane with
the same pair coincidences, collinear triples and affine division parameters. -/
namespace FaithfulProjection
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma avoid_zero (S : Finset V) (hS : ∀ x ∈ S, x ≠ 0) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ x ∈ S, f x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f,hf⟩ := ih (fun x hx => hS x (mem_insert_of_mem hx))
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℝ (hS a (mem_insert_self ..))
    obtain ⟨t,ht⟩ := ((insert a S).image (fun x => -(f x) / g x)).exists_notMem
    refine ⟨f+t • g,?_⟩
    intro x hx h
    change f x + t * g x = 0 at h
    by_cases hgx : g x = 0
    · obtain rfl | hxS := mem_insert.mp hx
      · exact hg hgx
      · exact hf x hxS (by simpa [hgx] using h)
    · apply ht
      apply mem_image.mpr
      refine ⟨x,hx,?_⟩
      apply (div_eq_iff hgx).mpr
      linarith

theorem exists_projection (T : Finset V) :
    ∃ q : V →ₗ[ℝ] ℝ², Set.InjOn q (T : Set V) ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ t : ℝ,
        (q z = t • (q y - q x) + q x) ↔ z = t • (y-x) + x := by
  classical
  let D := (T ×ˢ T).image (fun p => p.1-p.2)
  have hd {x y : V} (hx : x ∈ T) (hy : y ∈ T) : x-y ∈ D :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  obtain ⟨f,hf'⟩ := avoid_zero (D.filter (· ≠ 0)) (fun _ h => (mem_filter.mp h).2)
  have hf {v : V} (hv : v ∈ D) (hn : v ≠ 0) : f v ≠ 0 := hf' v (mem_filter.mpr ⟨hv,hn⟩)
  let w : V × V → V := fun uv => f uv.1 • uv.2 - f uv.2 • uv.1
  let W := (D ×ˢ D).image w
  obtain ⟨g,hg⟩ := avoid_zero (W.filter (· ≠ 0)) (fun _ h => (mem_filter.mp h).2)
  let q : V →ₗ[ℝ] ℝ² :=
    { toFun := fun v => !₂[f v,g v]
      map_add' := by intro a b; ext i; fin_cases i <;> simp
      map_smul' := by intro t a; ext i; fin_cases i <;> simp }
  have h0 (v) : (q v) 0 = f v := rfl
  have h1 (v) : (q v) 1 = g v := rfl
  have inj : Set.InjOn q (T : Set V) := by
    intro x hx y hy hxy
    by_contra hn
    have he := congrArg (fun v : ℝ² => v 0) hxy
    exact hf (hd hx hy) (sub_ne_zero.mpr hn) (by simpa [h0] using sub_eq_zero.mpr he)
  refine ⟨q,inj,?_⟩
  intro x hx y hy z hz t
  constructor
  · intro he
    have eqf : f (z-x) = t * f (y-x) := by
      have h := congrArg (fun v : ℝ² => v 0) he
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,h0,smul_eq_mul,map_sub] at h ⊢
      linarith
    have eqg : g (z-x) = t * g (y-x) := by
      have h := congrArg (fun v : ℝ² => v 1) he
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,h1,smul_eq_mul,map_sub] at h ⊢
      linarith
    by_cases hyx : y = x
    · subst y
      have hzx : q z = q x := by simpa using he
      simpa using inj hz hx hzx
    have hW : w (y-x,z-x) ∈ W := mem_image.mpr
      ⟨(y-x,z-x),mem_product.mpr ⟨hd hy hx, hd hz hx⟩,rfl⟩
    have hw : w (y-x,z-x) = 0 := by
      by_contra hn
      apply hg _ (mem_filter.mpr ⟨hW,hn⟩)
      simp only [w,map_sub,map_smul,smul_eq_mul,eqf,eqg]
      ring
    have hcanon : f (y-x) • (z-x) = f (y-x) • (t • (y-x)) := by
      have hl := sub_eq_zero.mp hw
      simpa only [eqf,smul_smul,mul_comm t] using hl
    exact sub_eq_iff_eq_add.mp (smul_right_injective V (hf (hd hy hx) (sub_ne_zero.mpr hyx)) hcanon)
  · rintro rfl
    simp

theorem exists_incidence_projection (T : Finset V) :
    ∃ q : V →ₗ[ℝ] ℝ², Set.InjOn q (T : Set V) ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        (q z ∈ line[ℝ,q x,q y]) ↔ z ∈ line[ℝ,x,y] := by
  obtain ⟨q,hinj,h⟩ := exists_projection T
  refine ⟨q,hinj,?_⟩
  intro x hx y hy z hz
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq,AffineMap.lineMap_apply_module']
  exact exists_congr fun t => by simpa only [eq_comm] using h x hx y hy z hz t


end
end FaithfulProjection

/- Transport finite geometric counterexamples to the registered real plane. -/
namespace PacketProjection
open Finset EuclideanGeometry
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Incidence and counting data before a generic linear projection. -/
structure Input (T : Finset V) (r : ℕ) where
  Q : Finset V
  X : Finset V
  E : Finset (Finset V)
  f : Finset V → Finset V
  L : ℕ
  w : ℕ
  Lpos : 0 < L
  wpos : 0 < w
  qsub : Q ⊆ T
  xsub : X ⊆ T \ Q
  edges : E ⊆ X.powersetCard 2
  roots : ∀ e ∈ E, f e ⊆ Q
  cap : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (T.filter (fun z => z ∈ line[ℝ,x,y])).card ≤ 4
  radial : ∀ v ∈ Q, ∀ x ∈ X, ∀ y ∈ X, x ∈ line[ℝ,v,y] → x = y
  support : ∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set V))).card = 4 ∧
    T.filter (fun z => z ∈ affineSpan ℝ (e : Set V)) ⊆ X
  spokes : ∀ e ∈ E, ∀ v ∈ f e, ∀ x ∈ e, (T.filter (fun z => z ∈ line[ℝ,v,x])).card = 4
  root_mass : T.card ≤ w*Q.card
  incidence : E.card*Q.card ≤ L*∑ e ∈ E, (f e).card
  sample_size : (w*(2*L))*(2*r) ≤ T.card
  root_budget : (LayeredDRC.cost w L r)^10 < T.card
  mark_budget : T.card^19*((2*L)*LayeredDRC.cost w L r)^10 ≤ E.card^10

private lemma trace_of_le_four (T : Finset ℝ²)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (T.filter (fun z => z ∈ line[ℝ,x,y])).card ≤ 4) :
    NonCollinearFor 5 (T : Set ℝ²) := by
  intro A hA hfin h5 col
  let F := hfin.toFinset
  have hF : F.card = 5 := (Set.ncard_eq_toFinset_card A hfin).symm.trans h5
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < F.card by omega)
  have xt := hfin.mem_toFinset.mp hx
  have yt := hfin.mem_toFinset.mp hy
  have hsub : F ⊆ T.filter (fun z => z ∈ line[ℝ,x,y]) := by
    intro z hz
    have zA := hfin.mem_toFinset.mp hz
    exact mem_filter.mpr ⟨hA zA,col.mem_affineSpan_of_mem_of_ne xt yt zA hxy⟩
  have hsize := (card_le_card hsub).trans (hc x (hA xt) y (hA yt) hxy)
  omega

private lemma rich_of_trace {T : Finset ℝ²} {x y : ℝ²} (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (hcard : (T.filter (fun z => z ∈ line[ℝ,x,y])).card = 4) :
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  refine ⟨⟨x,hx,y,hy,hne,rfl⟩,?_⟩
  have hs : ((↑(line[ℝ,x,y]) : Set ℝ²) ∩ T) =
      (↑(T.filter (fun z => z ∈ line[ℝ,x,y])) : Set ℝ²) := by ext z; simp [and_comm]
  simpa only [hs,Set.ncard_coe_finset] using hcard

theorem realize {T : Finset V} {r : ℕ} (P : Input T r) :
    ∃ S : Finset ℝ², S.card = T.card ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
      Nonempty (LayeredDRC.Packet S r) := by
  classical
  obtain ⟨q,hinj,hline⟩ := FaithfulProjection.exists_incidence_projection T
  let S := T.image q
  let emap : Finset V → Finset ℝ² := fun e => e.image q
  have hXT : P.X ⊆ T := P.xsub.trans sdiff_subset
  have hET {e : Finset V} (he : e ∈ P.E) : e ⊆ T :=
    (mem_powersetCard.mp (P.edges he)).1.trans hXT
  have hinjE : Set.InjOn emap (P.E : Set (Finset V)) :=
    (image_injOn_powerset_of_injOn hinj).mono (fun _ he => mem_powerset.mpr (hET he))
  let back := Function.invFunOn emap (P.E : Set (Finset V))
  have cancel {e : Finset V} (he : e ∈ P.E) : back (emap e) = e :=
    hinjE.leftInvOn_invFunOn he
  let f' : Finset ℝ² → Finset ℝ² := fun a => (P.f (back a)).image q
  have hroot {e : Finset V} (he : e ∈ P.E) : f' (emap e) = (P.f e).image q := by
    dsimp only [f']
    rw [cancel he]
  have hcard (A : Finset V) (hAT : A ⊆ T) : (A.image q).card = A.card :=
    card_image_of_injOn (hinj.mono hAT)
  have hS : S.card = T.card := hcard T (subset_refl _)
  have htrace {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
      S.filter (fun z => z ∈ line[ℝ,q x,q y]) = (T.filter (fun z => z ∈ line[ℝ,x,y])).image q := by
    ext w
    constructor
    · intro hw
      obtain ⟨hzS,hl⟩ := mem_filter.mp hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hzS
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,(hline x hx y hy z hz).mp hl⟩,rfl⟩
    · intro hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      obtain ⟨hzT,hL⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem _ hzT,(hline x hx y hy z hzT).mpr hL⟩
  have hcap : NonCollinearFor 5 (S : Set ℝ²) := by
    apply trace_of_le_four
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [htrace hx hy,hcard _ (filter_subset _ _)]
    exact P.cap x hx y hy (fun h => hab (congrArg q h))
  have hedgeCard : (P.E.image emap).card = P.E.card := card_image_of_injOn hinjE
  refine ⟨S,hS,hcap,⟨{
    Q := P.Q.image q, X := P.X.image q, E := P.E.image emap, f := f', L := P.L, w := P.w
    Lpos := P.Lpos, wpos := P.wpos
    qsub := image_mono q P.qsub
    xsub := ?_, edges := ?_, roots := ?_, radial := ?_, support := ?_, spokes := ?_
    root_mass := ?_, incidence := ?_, sample_size := ?_, root_budget := ?_, mark_budget := ?_ }⟩⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ (hXT hx),?_⟩
    intro he
    obtain ⟨v,hv,eq⟩ := mem_image.mp he
    exact (mem_sdiff.mp (P.xsub hx)).2 (hinj (P.qsub hv) (hXT hx) eq ▸ hv)
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨hex,hn⟩ := mem_powersetCard.mp (P.edges he)
    exact mem_powersetCard.mpr ⟨image_mono q hex,(hcard e (hET he)).trans hn⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    rw [hroot he]
    exact image_mono q (P.roots e he)
  · intro v hv x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    change line[ℝ,q a,q b] = line[ℝ,q a,q c] at he
    have hl : q b ∈ line[ℝ,q a,q c] := by
      rw [← he]
      exact right_mem_affineSpan_pair ℝ (q a) (q b)
    exact congrArg q (P.radial a ha b hb c hc ((hline a (P.qsub ha) c (hXT hc) b (hXT hb)).mp hl))
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨x,y,_,hxy⟩ := card_eq_two.mp (mem_powersetCard.mp (P.edges he)).2
    subst e
    have hx := hET he (mem_insert_self ..)
    have hy := hET he (mem_insert_of_mem (mem_singleton_self ..))
    have source := P.support _ he
    simp only [coe_insert,coe_singleton] at source
    simp only [emap,image_insert,image_singleton,coe_insert,coe_singleton,htrace hx hy]
    exact ⟨(hcard _ (filter_subset _ _)).trans source.1,image_mono q source.2⟩
  · intro a ha u hu w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    rw [hroot he] at hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    have hvQ := P.roots e he hv
    have hxX := (mem_powersetCard.mp (P.edges he)).1 hx
    have hvT := P.qsub hvQ
    have hxT := hXT hxX
    apply rich_of_trace (mem_image_of_mem _ hvT) (mem_image_of_mem _ hxT)
    · intro eq
      exact (mem_sdiff.mp (P.xsub hxX)).2 (hinj hvT hxT eq ▸ hvQ)
    · rw [htrace hvT hxT,hcard _ (filter_subset _ _)]
      exact P.spokes e he v hv x hx
  · simpa only [hS,hcard P.Q P.qsub] using P.root_mass
  · rw [hedgeCard,hcard P.Q P.qsub,sum_image (fun _ ha _ hb h => hinjE ha hb h)]
    convert P.incidence using 3
    rename_i e he
    rw [hroot he,hcard _ ((P.roots e he).trans P.qsub)]
  · simpa only [hS] using P.sample_size
  · simpa only [hS] using P.root_budget
  · simpa only [hS,hedgeCard] using P.mark_budget


end
end PacketProjection

/- Coordinate boxes containing the four geometric layers. -/
namespace SliceBoxes
open Finset
open scoped Classical
noncomputable section

abbrev Word (d : ℕ) := Fin d → ℕ
abbrev Vec (d : ℕ) := Fin d → ℝ
def castWord {d} (x : Word d) : Vec d := fun i => (x i : ℝ)

theorem cast_injective {d} : Function.Injective (@castWord d) := by
  intro x y h
  funext i
  have hh : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact_mod_cast hh

def endpoint {d} (x : Word d) : Vec d := (18:ℝ) • castWord x

theorem endpoint_injective {d} : Function.Injective (@endpoint d) := by
  intro x y h
  apply cast_injective
  funext i
  have hh := congrFun h i
  change 18*(x i:ℝ) = 18*(y i:ℝ) at hh
  change (x i:ℝ) = (y i:ℝ)
  linarith

def box (d W : ℕ) (a s : ℝ) : Finset (Vec d) :=
  univ.image fun v : Fin d → Fin W => fun i => a*((v i:ℕ)-s)

theorem card_box_le (d W : ℕ) (a s : ℝ) : (box d W a s).card ≤ W^d := by
  exact card_image_le.trans (by simp)

theorem mem_box_of_word {d W : ℕ} {a s : ℝ} (v : Word d) (hv : ∀ i, v i < W) :
    (fun i => a*((v i:ℝ)-s)) ∈ box d W a s := by
  exact mem_image.mpr ⟨fun i => ⟨v i,hv i⟩,mem_univ _,rfl⟩

def width (M B : ℕ) := M+18*B+1

theorem endpoint_box {d B M : ℕ} (x : Word d) (hx : ∀ i, x i ≤ B) :
    endpoint x ∈ box d (width M B) 1 0 := by
  have H := mem_box_of_word (a := 1) (s := 0) (fun i => 18*x i)
    (fun i => show 18*x i < width M B by dsimp [width]; have := hx i; omega)
  change (fun i => 18*(x i:ℝ)) ∈ _
  simpa using H

theorem trisect_box {d B M : ℕ} (x y : Word d) (hx : ∀ i, x i ≤ B) (hy : ∀ i, y i ≤ B) :
    AffineMap.lineMap (endpoint x) (endpoint y) (1/3:ℝ) ∈ box d (width M B) 1 0 ∧
    AffineMap.lineMap (endpoint x) (endpoint y) (2/3:ℝ) ∈ box d (width M B) 1 0 := by
  have h (a b : ℕ) (hs : a+b=18) :
      (fun i => (a:ℝ)*x i + (b:ℝ)*y i) ∈ box d (width M B) 1 0 := by
    have hb i : a*x i + b*y i ≤ 18*B := calc
      _ ≤ a*B+b*B := Nat.add_le_add (Nat.mul_le_mul_left a (hx i)) (Nat.mul_le_mul_left b (hy i))
      _ = _ := by rw [← Nat.add_mul,hs]
    have hh := mem_box_of_word (a := 1) (s := 0) (fun i => a*x i+b*y i)
      (fun i => show a*x i+b*y i < width M B by dsimp [width]; have := hb i; omega)
    simpa using hh
  constructor
  · convert h 12 6 (by decide) using 1
    funext i
    rw [AffineMap.lineMap_apply_module]
    change (1-1/3:ℝ)*(18*x i)+(1/3:ℝ)*(18*y i) = _
    push_cast
    ring
  · convert h 6 12 (by decide) using 1
    funext i
    rw [AffineMap.lineMap_apply_module]
    change (1-2/3:ℝ)*(18*x i)+(2/3:ℝ)*(18*y i) = _
    push_cast
    ring

theorem shifted_box {d B M c : ℕ} (a : ℝ) (hc : c ≤ 18) (x q : Word d)
    (hx : ∀ i, x i ≤ B) (hq : ∀ i, q i ≤ M) :
    (fun i => a*((q i:ℝ)-(c:ℝ)*x i)) ∈ box d (width M B) a (c*B) := by
  let v i := q i + c*(B-x i)
  have hv i : v i < width M B := by
    have h := Nat.mul_le_mul hc (Nat.sub_le B (x i))
    dsimp [v,width]
    have := hq i
    omega
  convert mem_box_of_word (a := a) (s := (c:ℝ)*B) v hv using 1
  funext i
  simp only [v,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hx i)]
  ring

theorem spoke_box {d B M : ℕ} (x q : Word d) (hx : ∀ i, x i ≤ B) (hq : ∀ i, q i ≤ M) :
    (2:ℝ) • castWord q - endpoint x ∈ box d (width M B) 2 (9*B) ∧
    (3:ℝ) • castWord q - (2:ℝ) • endpoint x ∈ box d (width M B) 3 (12*B) := by
  constructor
  · have h := shifted_box (c := 9) 2 (by decide) x q hx hq
    norm_num at h
    convert h using 1
    funext i
    change (2:ℝ)*q i-18*x i = _
    ring
  · have h := shifted_box (c := 12) 3 (by decide) x q hx hq
    norm_num at h
    convert h using 1
    funext i
    change (3:ℝ)*q i-2*(18*x i) = _
    ring

end
end SliceBoxes

/- Four explicit finite slices, with their cardinal bounds and designated witnesses. -/
namespace LatticeSlices
open Finset SliceBoxes FourHeights
open scoped BigOperators Classical
noncomputable section

def ndot {d} (x y : Word d) : ℕ := ∑ i, x i*y i
def outer (R : ℕ) : ℝ := 324*R
def inner (R J : ℕ) : ℝ := (5*outer R+4*outer J)/9
def completion (s : ℝ) (R U a : ℕ) : ℝ := (1-s)^2*outer R+s^2*U+(2*(1-s)*s)*a

theorem cast_radius {d} (x : Word d) : sqRadius (castWord x) = (ndot x x : ℝ) := by
  unfold sqRadius ndot castWord
  push_cast
  simp only [sq]

theorem end_radius {d} (x : Word d) : sqRadius (endpoint x) = outer (ndot x x) := by
  rw [endpoint,sqRadius_smul,cast_radius]
  norm_num [outer]

theorem cast_dot {d} (x y : Word d) : dot (castWord x) (castWord y) = (ndot x y : ℝ) := by
  unfold dot ndot castWord
  push_cast
  rfl

theorem end_dot {d} (x y : Word d) : dot (endpoint x) (endpoint y) = outer (ndot x y) := by
  rw [endpoint,endpoint,dot_smul_smul,cast_dot]
  norm_num [outer]

theorem mixed_dot {d} (x q : Word d) : dot (endpoint x) (castWord q) = ((18*ndot x q:ℕ):ℝ) := by
  calc
    _ = dot ((18:ℝ) • castWord x) ((1:ℝ) • castWord q) := by rw [one_smul]; rfl
    _ = _ := by rw [dot_smul_smul,cast_dot]; push_cast; ring

def twoLevels {d} (S : Finset (Vec d)) (u v : ℝ) :=
  S.filter fun p => sqRadius p=u ∨ sqRadius p=v

def atHeight {V : Type*} (h : ℝ) (S : Finset V) :=
  S.image (fun x => (h,x))

theorem card_stack_le {V : Type*} [AddCommGroup V] [Module ℝ V] (Y : ℝ → Finset V)
    (w : ℕ) (hw : ∀ h, (Y h).card ≤ w) : (stack heights Y).card ≤ 4*w := by
  unfold stack
  simpa using card_biUnion_le_card_mul heights (fun h => (Y h).image (fun p => (h,p))) w
    (fun h _ => card_image_le.trans (hw h))

structure Data (d : ℕ) where
  M : ℕ
  B : ℕ
  R : ℕ
  J : ℕ
  U : ℕ
  a : ℕ
  b : ℕ
  Q : Finset (Word d)
  rq : ∀ q ∈ Q, ndot q q = U
  cq : ∀ q ∈ Q, ∀ i, q i ≤ M

namespace Data
variable {d : ℕ} (D : Data d)

def slice (s : ℝ) : Finset (Vec d) :=
  if s=0 then twoLevels (box d (width D.M D.B) 1 0) (outer D.R) (inner D.R D.J)
  else if s=1 then D.Q.image castWord
  else if s=2 then twoLevels (box d (width D.M D.B) 2 (9*D.B))
      (completion 2 D.R D.U D.a) (completion 2 D.R D.U D.b)
  else twoLevels (box d (width D.M D.B) 3 (12*D.B))
      (completion 3 D.R D.U D.a) (completion 3 D.R D.U D.b)

def total := stack heights D.slice
def transversal : Finset (ℝ × Vec d) := atHeight 0 (D.slice 0)

theorem slice_radii (s : ℝ) : ∃ u v : ℝ, ∀ p ∈ D.slice s, sqRadius p=u ∨ sqRadius p=v := by
  unfold slice
  split_ifs
  · exact ⟨_,_,fun p hp => (mem_filter.mp hp).2⟩
  · refine ⟨D.U,D.U,?_⟩
    rintro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact Or.inl (by rw [cast_radius,D.rq q hq])
  · exact ⟨_,_,fun p hp => (mem_filter.mp hp).2⟩
  · exact ⟨_,_,fun p hp => (mem_filter.mp hp).2⟩

theorem cap (a b : ℝ × Vec d) : (trace D.total a b).card ≤ 4 :=
  four_height_cap _ (fun s _ => D.slice_radii s) a b

theorem slice_card (s : ℝ) : (D.slice s).card ≤ (width D.M D.B)^d := by
  unfold slice
  split_ifs
  · exact (card_le_card (filter_subset ..)).trans (card_box_le ..)
  · have sub : D.Q.image castWord ⊆ box d (width D.M D.B) 1 0 := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      have hh := mem_box_of_word (a := 1) (s := 0) q
        (fun i => show q i < width D.M D.B by dsimp [width]; have := D.cq q hq i; omega)
      change (fun i => (q i:ℝ)) ∈ _
      simpa using hh
    exact (card_le_card sub).trans (card_box_le ..)
  · exact (card_le_card (filter_subset ..)).trans (card_box_le ..)
  · exact (card_le_card (filter_subset ..)).trans (card_box_le ..)

theorem total_card : D.total.card ≤ 4 * (width D.M D.B)^d :=
  card_stack_le _ _ D.slice_card

theorem mem_end {x : Word d} (hx : ∀ i, x i ≤ D.B) (hr : ndot x x=D.R) :
    endpoint x ∈ D.slice 0 := by
  simp only [slice,if_pos rfl]
  exact mem_filter.mpr ⟨endpoint_box _ hx,Or.inl (by rw [end_radius,hr])⟩

theorem mem_root {q : Word d} (hq : q ∈ D.Q) : castWord q ∈ D.slice 1 := by
  simpa [slice] using mem_image_of_mem castWord hq

theorem horizontal {x y : Word d} (hx : ∀ i, x i ≤ D.B) (hy : ∀ i, y i ≤ D.B)
    (hrx : ndot x x=D.R) (hry : ndot y y=D.R) (hxy : x ≠ y) (hj : ndot x y=D.J) :
    (trace D.total (0,endpoint x) (0,endpoint y)).card = 4 ∧
      trace D.total (0,endpoint x) (0,endpoint y) ⊆ D.transversal := by
  have hs := trisect_box (M := D.M) x y hx hy
  have hr := trisection_radii (endpoint x) (endpoint y) (outer D.R) (outer D.J)
    (by rw [end_radius,hrx]) (by rw [end_radius,hry]) (by rw [end_dot,hj])
  unfold total transversal atHeight
  apply four_horizontal_trace D.slice (endpoint_injective.ne hxy) (D.mem_end hx hrx) (D.mem_end hy hry)
  · simp only [slice,if_pos rfl]
    exact mem_filter.mpr ⟨hs.1,Or.inr hr.1⟩
  · simp only [slice,if_pos rfl]
    exact mem_filter.mpr ⟨hs.2,Or.inr hr.2⟩
  · obtain ⟨u,v,h⟩ := D.slice_radii 0
    exact two_sphere_cap _ _ _ h _ _

theorem spoke {x q : Word d} (hx : ∀ i, x i ≤ D.B) (hr : ndot x x=D.R) (hq : q ∈ D.Q)
    (hm : 18*ndot x q = D.a ∨ 18*ndot x q = D.b) :
    (trace D.total (0,endpoint x) (1,castWord q)).card = 4 := by
  have hm' : dot (endpoint x) (castWord q) = D.a ∨ dot (endpoint x) (castWord q) = D.b := by
    rw [mixed_dot]
    exact hm.imp (fun h => by rw [h]) (fun h => by rw [h])
  have h (s : ℝ) := spoke_menu (endpoint x) (castWord q) s (outer D.R) (D.U:ℝ)
    (D.a:ℝ) (D.b:ℝ) (by rw [end_radius,hr]) (by rw [cast_radius,D.rq q hq]) hm'
  have hs := spoke_box (M := D.M) x q hx (D.cq q hq)
  apply four_spoke_card _ _ _ (D.mem_end hx hr) (D.mem_root hq)
  · have he : AffineMap.lineMap (endpoint x) (castWord q) (2:ℝ) = (2:ℝ) • castWord q - endpoint x := by
      rw [AffineMap.lineMap_apply_module]; module
    have hh := h 2
    rw [he] at hh
    norm_num only [slice,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,↓reduceIte]
    exact mem_filter.mpr ⟨hs.1,hh⟩
  · have he : AffineMap.lineMap (endpoint x) (castWord q) (3:ℝ) = (3:ℝ) • castWord q - (2:ℝ) • endpoint x := by
      rw [AffineMap.lineMap_apply_module]; module
    have hh := h 3
    rw [he] at hh
    norm_num [slice]
    exact mem_filter.mpr ⟨hs.2,hh⟩

end Data
end
end LatticeSlices

/- Conversion of the selected lattice shells and dot-product menu into
the high-dimensional incidence packet for the registered growing-root estimate. -/
namespace RealizedLayers
open Finset SliceBoxes LatticeSlices FourHeights
open scoped Classical BigOperators
noncomputable section

variable {d B M : ℕ}
abbrev Point (d : ℕ) := ℝ × Vec d

private theorem atHeight_spec {V : Type*} {h : ℝ} {S : Finset V} {x : ℝ × V} :
    x ∈ atHeight h S ↔ ∃ a ∈ S, (h,a)=x := Finset.mem_image

private theorem sub_without {V : Type*} (X T Q : Finset V) (hx : ∀ v ∈ X, v ∈ T ∧ v ∉ Q) :
    X ⊆ T \ Q := fun v hv => Finset.mem_sdiff.mpr (hx v hv)

def rootEmb (d) : Word d ↪ Point d :=
  ⟨fun q => (1,castWord q),fun _ _ h => cast_injective (congrArg Prod.snd h)⟩
def endEmb (d) : Word d ↪ Point d :=
  ⟨fun x => (0,endpoint x),fun _ _ h => endpoint_injective (congrArg Prod.snd h)⟩
def markEmb (d) : Finset (Word d) ↪ Finset (Point d) :=
  ⟨Finset.map (endEmb d),Finset.map_injective _⟩

variable (P : LayerSelection.Packet d B M)

def data : Data d where
  M := M
  B := B
  R := P.coreRadius
  J := P.innerDot
  U := P.rootRadius
  a := P.color.1
  b := P.color.2
  Q := LayerSelection.shell d M P.rootRadius
  rq := fun _ h => (mem_filter.mp h).2
  cq := fun _ h i => (LayerSelection.coord_box (mem_filter.mp h).1 i).2

def raw := LayerSelection.marks d B P.coreRadius P.innerDot
def roots := (data P).Q.map (rootEmb d)
def edges := (raw P).map (markEmb d)
def pool (u : Finset (Point d)) :=
  (LayerSelection.rootPool (data P).Q (Function.invFun (markEmb d) u) P.color).map (rootEmb d)

@[simp] theorem pool_of_mark (e : Finset (Word d)) :
    pool P (markEmb d e) = (LayerSelection.rootPool (data P).Q e P.color).map (rootEmb d) := by
  rw [pool,Function.leftInverse_invFun (markEmb d).injective]

theorem roots_sub : roots P ⊆ (data P).total := by
  intro u hu
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hu
  exact mem_stack.mpr ⟨by change (1:ℝ) ∈ heights; simp [heights],(data P).mem_root hq⟩

theorem root_size : (data P).Q.card ≤ (data P).total.card := by
  simpa [roots] using card_le_card (roots_sub P)

theorem transversal_sub : ∀ u ∈ (data P).transversal, u ∈ (data P).total ∧ u ∉ roots P := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := atHeight_spec.mp hu
  refine ⟨mem_stack.mpr ⟨by norm_num [heights],hp⟩,?_⟩
  intro hh
  obtain ⟨q,_,he⟩ := mem_map.mp hh
  have he' := congrArg Prod.fst he
  change (1:ℝ) = 0 at he'
  norm_num at he'

theorem edge_sub : edges P ⊆ (data P).transversal.powersetCard 2 := by
  intro u hu
  obtain ⟨e,he,rfl⟩ := mem_map.mp hu
  obtain ⟨hE,_⟩ := mem_filter.mp he
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hE
  refine mem_powersetCard.mpr ⟨?_,?c⟩
  case c => change (e.map _).card = _; simpa using hcard
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  obtain ⟨hbox,hR⟩ := mem_filter.mp (hsub hx)
  exact atHeight_spec.mpr ⟨endpoint x,(data P).mem_end (fun i => (LayerSelection.coord_box hbox i).2) hR,rfl⟩

theorem pool_sub (e : Finset (Point d)) : pool P e ⊆ roots P :=
  map_subset_map.mpr (filter_subset ..)

theorem radial (v) (hv : v ∈ roots P) (x) (hx : x ∈ (data P).transversal)
    (y) (hy : y ∈ (data P).transversal) (hl : x ∈ line[ℝ,v,y]) : x=y := by
  obtain ⟨q,_,rfl⟩ := mem_map.mp hv
  obtain ⟨a,_,rfl⟩ := atHeight_spec.mp hx
  obtain ⟨b,_,rfl⟩ := atHeight_spec.mp hy
  exact transverse_height_injOn (rootEmb d q) (0,b) (by change (1:ℝ) ≠ 0; norm_num)
    hl (right_mem_affineSpan_pair ..) rfl

theorem support (u) (hu : u ∈ edges P) :
    ((data P).total.filter (fun z => z ∈ affineSpan ℝ (u : Set (Point d)))).card = 4 ∧
    (data P).total.filter (fun z => z ∈ affineSpan ℝ (u : Set (Point d))) ⊆ (data P).transversal := by
  obtain ⟨e,he,rfl⟩ := mem_map.mp hu
  obtain ⟨_,hne,heq,hx,hy,hd⟩ := LayerSelection.mark_spec he
  let x := (LayerSelection.ends e).1
  let y := (LayerSelection.ends e).2
  have he' : (markEmb d e : Set (Point d)) = {endEmb d x,endEmb d y} := by
    have heq' : e={x,y} := heq
    change (↑(e.map (endEmb d)) : Set (Point d)) = _
    rw [heq']
    simp
  rw [he']
  exact (data P).horizontal
    (fun i => (LayerSelection.coord_box (mem_filter.mp hx).1 i).2)
    (fun i => (LayerSelection.coord_box (mem_filter.mp hy).1 i).2)
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne hd

theorem spokes (u) (hu : u ∈ edges P) (v) (hv : v ∈ pool P u) (p) (hp : p ∈ u) :
    ((data P).total.filter (fun z => z ∈ line[ℝ,v,p])).card = 4 := by
  obtain ⟨e,he,rfl⟩ := mem_map.mp hu
  rw [pool_of_mark] at hv
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  obtain ⟨_,_,heq,h₁,h₂,_⟩ := LayerSelection.mark_spec he
  obtain ⟨hq',hd₁,hd₂⟩ := LayerSelection.root_spec hq
  have hxS := (mem_powersetCard.mp (mem_filter.mp he).1).1 hx
  have hd : 18*ndot x q=P.color.1 ∨ 18*ndot x q=P.color.2 := by
    rw [heq] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Or.inl hd₁
    · exact Or.inr hd₂
  rw [Set.pair_comm]
  exact (data P).spoke (fun i => (LayerSelection.coord_box (mem_filter.mp hxS).1 i).2)
    (mem_filter.mp hxS).2 hq' hd

theorem incidence :
    (edges P).card * (roots P).card ≤ (LayerSelection.menuWidth d B M)^2 *
      ∑ e ∈ edges P, (pool P e).card := by
  simpa only [edges,roots,card_map,sum_map,pool_of_mark] using! P.incidence_bound

def assemble {r : ℕ} (hupper : (data P).total.card ≤ 8*M^d)
    (hs : ((8*(d*M^2+1))*(2*(LayerSelection.menuWidth d B M)^2))*(2*r) ≤ (data P).total.card)
    (hc : (LayeredDRC.cost (8*(d*M^2+1)) ((LayerSelection.menuWidth d B M)^2) r)^10 < (data P).total.card)
    (hz : (data P).total.card^19*
      ((2*(LayerSelection.menuWidth d B M)^2)*LayeredDRC.cost (8*(d*M^2+1)) ((LayerSelection.menuWidth d B M)^2) r)^10
      ≤ (raw P).card^10) : PacketProjection.Input (data P).total r where
  Q := roots P
  X := (data P).transversal
  E := edges P
  f := pool P
  L := (LayerSelection.menuWidth d B M)^2
  w := 8*(d*M^2+1)
  Lpos := by unfold LayerSelection.menuWidth; positivity
  wpos := by positivity
  qsub := roots_sub P
  xsub := sub_without _ _ _ (transversal_sub P)
  edges := edge_sub P
  roots := fun e _ => pool_sub P e
  cap := fun x _ y _ _ => (data P).cap x y
  radial := radial P
  support := support P
  spokes := spokes P
  root_mass := by
    calc
      _ ≤ 8*M^d := hupper
      _ ≤ 8*((d*M^2+1)*(data P).Q.card) := Nat.mul_le_mul_left _ P.rootShell_bound
      _ = _ := by simp [roots,mul_assoc]
  incidence := incidence P
  sample_size := hs
  root_budget := hc
  mark_budget := by simpa [edges] using hz

theorem volume_bound (hM : 0 < M) (hwidth : 2*d*(18*B+1) ≤ M) :
    (data P).total.card ≤ 8*M^d := by
  apply (data P).total_card.trans
  change 4*(M+18*B+1)^d ≤ 8*M^d
  have h := LayeredDRC.enlarged_box hM hwidth
  rw [Nat.add_assoc]
  nlinarith only [h]

end
end RealizedLayers

/- Apply the scalar budgets to exact shell and mark counts. -/
namespace LatticePowers

private lemma dim_ge {t : ℕ} (ht : 64 ≤ t) : 64 ≤ 2^t := by
  calc
    64 = 2^6 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma unit_plus {d : ℕ} (hd : 2 ≤ d) (a : ℕ) : d^a+1 ≤ d^(a+1) := by
  rw [pow_succ]
  have hv : 0 < d^a := by positivity
  have h := Nat.mul_le_mul_left (d^a) hd
  omega

private lemma denom {d : ℕ} (hd : 2 ≤ d) (a : ℕ) :
    d*(d^a)^2+1 ≤ d^(a*2+2) := by
  have h : d*(d^a)^2 = d^(a*2+1) := by rw [← pow_mul,pow_succ]; ac_rfl
  rw [h]
  exact unit_plus hd _

theorem ready {t : ℕ} (ht : 64 ≤ t) :
    let d := 2^t
    2*(d*(d^98)^2+1) ≤ (d^98)^d ∧ 0 < d^100 := by
  let d := 2^t
  change 2*(d*(d^98)^2+1) ≤ (d^98)^d ∧ 0 < d^100
  have hd : 64 ≤ d := dim_ge ht
  constructor
  · calc
      _ ≤ d*d^198 := Nat.mul_le_mul (by omega) (denom (by omega : 2 ≤ d) 98)
      _ = d^199 := by rw [pow_succ d 198]; ac_rfl
      _ ≤ d^(98*d) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = _ := pow_mul .. 
  · positivity

theorem box_width {t : ℕ} (ht : 64 ≤ t) :
    let d := 2^t
    2*d*(18*d^98+1) ≤ d^100 := by
  let d := 2^t
  change 2*d*(18*d^98+1) ≤ d^100
  have hd : 64 ≤ d := dim_ge ht
  have hpos : 0 < d^98 := by positivity
  calc
    _ ≤ 2*d*(19*d^98) := Nat.mul_le_mul_left _ (by omega)
    _ = 38*(d*d^98) := by ring
    _ ≤ d*(d*d^98) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem estimates {t n z : ℕ} (ht : 64 ≤ t) :
    let d := 2^t
    let M := d^100
    let b := d^98
    let w := 8*(d*M^2+1)
    let L := (18*d*b*M+1)^2
    M^d ≤ (d*M^2+1)*n → n ≤ 8*M^d → (b^d)^2 ≤ 4*(d*b^2+1)^3*z →
    t ≤ n ∧ 2 ≤ n ∧ ∀ k : ℕ, 2^(k^3) ≤ n → n < 2^((k+1)^3) →
      (w*(2*L))*(2*k^2) ≤ n ∧ (LayeredDRC.cost w L (k^2))^10 < n ∧
      n^19*((2*L)*LayeredDRC.cost w L (k^2))^10 ≤ z^10 := by
  intro d M b w L hroot hmax hmark
  have hd : 64 ≤ d := dim_ge ht
  have hp : 0 < d := by omega
  have hq : d*M^2+1 ≤ d^202 := denom (by omega : 2 ≤ d) 100
  have hc : d*b^2+1 ≤ d^198 := denom (by omega : 2 ≤ d) 98
  have hmenu : 18*d*b*M+1 ≤ d^200 := by
    have hprod : d*b*M = d^199 := by dsimp [b,M]; ring
    have hd199 : 0 < d^199 := by positivity
    have h := Nat.mul_le_mul_right (d^199) (show 19 ≤ d by omega)
    rw [show 18*d*b*M = 18*(d*b*M) by ring,hprod,pow_succ' d 199]
    omega
  have hloc : M^d ≤ n*d^202 := hroot.trans (by simpa [mul_comm n] using Nat.mul_le_mul_right n hq)
  have hn : d ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := d^202) _ (pow_pos hp _)
    calc
      d*d^202 = d^203 := by rw [pow_succ d 202]; ac_rfl
      _ ≤ d^(100*d) := Nat.pow_le_pow_right hp (by omega)
      _ = M^d := pow_mul ..
      _ ≤ _ := hloc
  have hM : M^d = 2^(100*t*2^t) := by
    dsimp [M,d]
    rw [←pow_mul,←pow_mul]
    congr 1; ring
  have hB : (b^d)^2 = 2^(196*t*2^t) := by
    dsimp [b,d]
    rw [←pow_mul,←pow_mul,←pow_mul]
    congr 1; ring
  have hcub : 4*(d*b^2+1)^3 ≤ d^600 := calc
    _ ≤ d*(d^198)^3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hc _)
    _ = d^595 := by rw [←pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide : 595 ≤ 600)
  have hcost : 4*w*L ≤ d^640 := calc
    _ = 32*(d*M^2+1)*(18*d*b*M+1)^2 := by dsimp [w,L]; ring
    _ ≤ d*d^202*(d^200)^2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq) (Nat.pow_le_pow_left hmenu 2)
    _ = d^603 := by rw [←pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide : 603 ≤ 640)
  have hpow (p : ℕ) : d^p = 2^(p*t) := by dsimp [d]; rw [←pow_mul,mul_comm t p]
  refine ⟨(Nat.lt_two_pow_self.le).trans hn,by omega,?_⟩
  intro k hlo hhi
  apply LayeredDRC.power_box_budgets ht (by dsimp [w]; positivity)
    (by dsimp [L]; positivity) hlo hhi
  · simpa only [hM,hpow] using hloc
  · calc
      _ ≤ 8*M^d := hmax
      _ ≤ 2^4*2^(100*t*2^t) := by rw [hM]; exact Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [mul_comm,←pow_add]
  · rw [← hB]
    exact hmark.trans (by simpa [hpow 600,mul_comm z] using Nat.mul_le_mul_right z hcub)
  · simpa only [hpow 640] using hcost

end LatticePowers

/- The growing exceptional-root statement is false for arbitrarily large
planar configurations. The original Erdős four-point-line question stays open. -/
namespace GrowingCounterexample
open RealizedLayers
open OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1

theorem refutes_growing_sparsity :
    ¬ OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1.H2 := by
  apply LayeredDRC.not_H2_of_unbounded_packets
  intro N
  let t := max 64 N
  have ht : 64 ≤ t := le_max_left .. 
  let d := 2^t
  let B := d^98
  let M := d^100
  obtain ⟨hb,hM⟩ := LatticePowers.ready ht
  obtain ⟨P⟩ := LayerSelection.packet_exists d B M hb hM
  let T := (data P).total
  have hu : T.card ≤ 8*M^d := volume_bound P hM (LatticePowers.box_width ht)
  have hq : M^d ≤ (d*M^2+1)*T.card := P.rootShell_bound.trans
    (Nat.mul_le_mul_left _ (root_size P))
  obtain ⟨htn,hn,hbud⟩ := LatticePowers.estimates (z := (raw P).card) ht hq hu P.marks_bound
  obtain ⟨k,hk,hlo,hhi⟩ := interval_for T.card hn
  obtain ⟨hs,hc,hz⟩ := hbud k hlo hhi
  have I := assemble P hu hs hc hz
  obtain ⟨S,hcard,hcap,hpacket⟩ := PacketProjection.realize I
  refine ⟨S,k,?_,hcap,hk,?_,?_,hpacket⟩
  · rw [hcard]
    exact (le_max_right 64 N).trans htn
  · rw [hcard]
    exact hlo
  · rw [hcard]
    exact hhi

end GrowingCounterexample

theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R1.H2 :=
  GrowingCounterexample.refutes_growing_sparsity
