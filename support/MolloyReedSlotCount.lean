import Mathlib

/-!
# Counting independent transversals of bounded slot degree

The deletion argument and constant four were proposed by @MechaNuggan in Molloy–Reed
board note 171180. @ilpoli's notes 455982, 456015, and 456062 gave a local-lemma Lean
proof of existence at constant eight. This proof counts extensions of each prescribed slot.
For the counting method and the criterion in terms of average block degree, see Ian M. Wanless
and David R. Wood, *A General Framework for Hypergraph Coloring*, Theorem 9,
https://arxiv.org/abs/2008.00775.
-/

namespace MolloyReedSlotCount

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The graph of an assignment meets each part of `S` once and contains no forbidden pair. -/
noncomputable def choices (C : V × Fin q → Finset (V × Fin q)) (S : Finset V) :
    Finset (Finset (V × Fin q)) := by
  classical
  exact univ.filter fun A => A.image Prod.fst = S ∧ Set.InjOn Prod.fst (A : Set (V × Fin q)) ∧
    ∀ s ∈ A, ∀ t ∈ A, t ∉ C s

private theorem mem_choices {C : V × Fin q → Finset (V × Fin q)} {S : Finset V}
    {A : Finset (V × Fin q)} : A ∈ choices C S ↔ A.image Prod.fst = S ∧
    Set.InjOn Prod.fst (A : Set (V × Fin q)) ∧ ∀ s ∈ A, ∀ t ∈ A, t ∉ C s := by
  classical simp [choices]

/-- Assignments on `S` using no neighbor of the fixed slot `s`. -/
noncomputable def extensions (C : V × Fin q → Finset (V × Fin q)) (S : Finset V)
    (s : V × Fin q) : Finset (Finset (V × Fin q)) :=
  (choices C S).filter fun A => Disjoint (C s) A

private theorem first_mem {C : V × Fin q → Finset (V × Fin q)} {S : Finset V}
    {A : Finset (V × Fin q)} (hA : A ∈ choices C S) {t} (ht : t ∈ A) : t.1 ∈ S := by
  rw [← (mem_choices.mp hA).1]
  exact mem_image_of_mem _ ht

private theorem erase_valid {C : V × Fin q → Finset (V × Fin q)} {S : Finset V}
    {A : Finset (V × Fin q)} (hA : A ∈ choices C S) {t} (ht : t ∈ A) :
    A.erase t ∈ choices C (S.erase t.1) := by
  obtain ⟨eq, hfun, avoid⟩ := mem_choices.mp hA
  apply mem_choices.mpr
  refine ⟨?_, hfun.mono (erase_subset _ _), fun i hi j hj => avoid i (mem_of_mem_erase hi) j
    (mem_of_mem_erase hj)⟩
  ext u
  constructor
  · rintro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    obtain ⟨hne, hmem⟩ := mem_erase.mp hw
    exact mem_erase.mpr ⟨fun e => hne (hfun hmem ht e), first_mem hA hmem⟩
  · intro hu
    obtain ⟨hne, hmem⟩ := mem_erase.mp hu
    rw [← eq] at hmem
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hmem
    exact mem_image.mpr ⟨w, mem_erase.mpr ⟨fun e => hne (congrArg Prod.fst e), hw⟩, rfl⟩

private theorem pinned_le {C : V × Fin q → Finset (V × Fin q)} {S : Finset V} (t : V × Fin q)
    (ratio : ∀ v ∈ S, q * (choices C (S.erase v)).card ≤ 2 * (choices C S).card) :
    q * ((choices C S).filter fun A => t ∈ A).card ≤ 2 * (choices C S).card := by
  classical
  by_cases owner : t.1 ∈ S
  · have bound := Finset.card_le_card_of_injOn (fun A : Finset (V × Fin q) => A.erase t)
      (s := (choices C S).filter fun A => t ∈ A) (t := choices C (S.erase t.1))
      (by intro A h; exact erase_valid (mem_filter.mp h).1 (mem_filter.mp h).2)
      (by
        intro A hA B hB eq
        simpa [insert_erase (mem_filter.mp hA).2, insert_erase (mem_filter.mp hB).2]
          using congrArg (insert t) eq)
    exact (Nat.mul_le_mul_left q bound).trans (ratio t.1 owner)
  · have empty : ((choices C S).filter fun A => t ∈ A) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A ha
      exact owner (first_mem (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    simp [empty]

private theorem half_by_slot {C : V × Fin q → Finset (V × Fin q)} (S : Finset V) (s : V × Fin q)
    {d : ℕ} (hq : 0 < q) (hqd : 4*d ≤ q) (degree : (C s).card ≤ d)
    (ratio : ∀ v ∈ S, q * (choices C (S.erase v)).card ≤ 2 * (choices C S).card) :
    (choices C S).card ≤ 2 * (extensions C S s).card := by
  classical
  let pins (t : V × Fin q) := (choices C S).filter fun A => t ∈ A
  let bad := (choices C S).filter fun A => ¬ Disjoint (C s) A
  have cover : bad ⊆ (C s).biUnion pins := by
    intro A hA
    obtain ⟨hA, hbad⟩ := mem_filter.mp hA
    obtain ⟨t, ht, ha⟩ := Finset.not_disjoint_iff.mp hbad
    exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hA, ha⟩⟩
  have cost : q*bad.card ≤ (C s).card * (2*(choices C S).card) := calc
    _ ≤ q * ∑ t ∈ C s, (pins t).card := Nat.mul_le_mul_left _
      ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
    _ = ∑ t ∈ C s, q * (pins t).card := Finset.mul_sum ..
    _ ≤ ∑ _t ∈ C s, 2*(choices C S).card := Finset.sum_le_sum fun t _ => pinned_le t ratio
    _ = _ := by simp
  have doubled : 2 * bad.card ≤ (choices C S).card := by
    apply Nat.le_of_mul_le_mul_left (a := 2*bad.card) (b := (choices C S).card) (c := q) _ hq
    have cardbound := Nat.mul_le_mul_right (2*(choices C S).card) degree
    have qbound := Nat.mul_le_mul_right (choices C S).card hqd
    nlinarith only [cost, cardbound, qbound]
  have part := Finset.card_filter_add_card_filter_not (s := choices C S)
    (p := fun A => Disjoint (C s) A)
  change (extensions C S s).card + bad.card = _ at part
  omega

private theorem insert_valid {C : V × Fin q → Finset (V × Fin q)} {S : Finset V} {u : V}
    (symm : ∀ s t, t ∈ C s ↔ s ∈ C t) (noSelf : ∀ s, s ∉ C s) (hu : u ∉ S)
    {a : Fin q} {A : Finset (V × Fin q)} (hA : A ∈ extensions C S (u,a)) :
    insert (u,a) A ∈ choices C (insert u S) := by
  obtain ⟨valid, dis⟩ := mem_filter.mp hA
  obtain ⟨cover, uniq, proper⟩ := mem_choices.mp valid
  have ne {v : V × Fin q} (hv : v ∈ A) : v.1 ≠ u := fun eq => hu (eq ▸ first_mem valid hv)
  refine mem_choices.mpr ⟨by rw [image_insert, cover], ?_, ?_⟩
  · intro s hs t ht eq
    rcases mem_insert.mp hs with rfl | hs <;> rcases mem_insert.mp ht with rfl | ht
    · rfl
    · exact ((ne ht) eq.symm).elim
    · exact ((ne hs) eq).elim
    · exact uniq hs ht eq
  · intro s hs t ht
    rcases mem_insert.mp hs with rfl | hs <;> rcases mem_insert.mp ht with rfl | ht
    · exact noSelf _
    · exact fun h => Finset.disjoint_left.mp dis h ht
    · exact fun h => Finset.disjoint_left.mp dis ((symm _ _).mpr h) hs
    · exact proper _ hs _ ht

private theorem sum_extensions_le {C : V × Fin q → Finset (V × Fin q)}
    (symm : ∀ s t, t ∈ C s ↔ s ∈ C t) (noSelf : ∀ s, s ∉ C s)
    (S : Finset V) {u : V} (hu : u ∉ S) :
    (∑ a : Fin q, (extensions C S (u,a)).card) ≤ (choices C (insert u S)).card := by
  classical
  let E := (univ : Finset (Fin q)).sigma fun a => extensions C S (u,a)
  let add : (Σ _ : Fin q, Finset (V × Fin q)) → Finset (V × Fin q) := fun z => insert (u,z.1) z.2
  have maps : Set.MapsTo add E (choices C (insert u S)) := fun _ h =>
    insert_valid symm noSelf hu ((mem_sigma.mp h).2)
  have unique : (E : Set (Σ _ : Fin q, Finset (V × Fin q))).InjOn add := by
    rintro ⟨a,A⟩ hA ⟨b,B⟩ hB he
    have vA := (mem_filter.mp (mem_sigma.mp hA).2).1
    have vB := (mem_filter.mp (mem_sigma.mp hB).2).1
    change insert (u,a) A = insert (u,b) B at he
    have nb (c : Fin q) : (u,c) ∉ B := fun h => hu (first_mem vB h)
    have na (c : Fin q) : (u,c) ∉ A := fun h => hu (first_mem vA h)
    have inc : (u,a) ∈ insert (u,b) B := he ▸ mem_insert_self _ _
    have ab : a = b := congrArg Prod.snd ((mem_insert.mp inc).resolve_right (nb a))
    subst b
    have eqAB := congrArg (fun t : Finset (V × Fin q) => t.erase (u,a)) he
    simpa [erase_insert (na a), erase_insert (nb a)] using eqAB
  simpa [E, card_sigma] using Finset.card_le_card_of_injOn add maps unique

/-- Adding one part multiplies the number of valid assignments by at least `q/2`. -/
theorem count_ratio (C : V × Fin q → Finset (V × Fin q))
    (symm : ∀ s t, t ∈ C s ↔ s ∈ C t) (noSelf : ∀ s, s ∉ C s)
    {d : ℕ} (hq : 0 < q) (hqd : 4*d ≤ q) (degree : ∀ s, (C s).card ≤ d) (S : Finset V) :
    ∀ u ∈ S, q * (choices C (S.erase u)).card ≤ 2 * (choices C S).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro u hu
    let T := S.erase u
    have sub : T ⊂ S := erase_ssubset hu
    have uout : u ∉ T := notMem_erase _ _
    have counts := sum_extensions_le symm noSelf T uout
    rw [show insert u T = S from insert_erase hu] at counts
    calc
      q * (choices C T).card = ∑ _a : Fin q, (choices C T).card := by simp
      _ ≤ ∑ a : Fin q, 2 * (extensions C T (u,a)).card := Finset.sum_le_sum fun a _ =>
        half_by_slot T (u,a) hq hqd (degree _) (ih T sub)
      _ = 2 * ∑ a : Fin q, (extensions C T (u,a)).card := (Finset.mul_sum ..).symm
      _ ≤ 2 * (choices C S).card := Nat.mul_le_mul_left _ counts

/-- At least one half of the valid previous assignments are compatible with each
individual prescribed slot of the new part. -/
theorem each_slot (C : V × Fin q → Finset (V × Fin q))
    (symm : ∀ s t, t ∈ C s ↔ s ∈ C t) (noSelf : ∀ s, s ∉ C s)
    {d : ℕ} (hq : 0 < q) (hqd : 4*d ≤ q) (degree : ∀ s, (C s).card ≤ d)
    (S : Finset V) (s : V × Fin q) :
    (choices C S).card ≤ 2 * (extensions C S s).card :=
  half_by_slot S s hq hqd (degree s) (count_ratio C symm noSelf hq hqd degree S)

theorem transversal (C : V × Fin q → Finset (V × Fin q))
    (symm : ∀ s t, t ∈ C s ↔ s ∈ C t) (noSelf : ∀ s, s ∉ C s)
    {d : ℕ} (hq : 0 < q) (hqd : 4*d ≤ q) (degree : ∀ s, (C s).card ≤ d) :
    ∃ f : V → Fin q, ∀ u v, (v,f v) ∉ C (u,f u) := by
  classical
  have many (S : Finset V) : 0 < (choices C S).card := by
    induction S using Finset.induction_on with
    | empty =>
      apply Finset.card_pos.mpr
      exact ⟨∅, mem_choices.mpr (by simp)⟩
    | insert u S hu ih =>
      have ratio := count_ratio C symm noSelf hq hqd degree (insert u S) u (mem_insert_self ..)
      rw [erase_insert hu] at ratio
      have := Nat.mul_pos hq ih
      omega
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (many univ)
  obtain ⟨eq,_,avoid⟩ := mem_choices.mp hA
  have pick (u : V) : ∃ a : Fin q, (u,a) ∈ A := by
    have h : u ∈ A.image Prod.fst := eq ▸ mem_univ _
    obtain ⟨⟨v,a⟩, hv, rfl⟩ := mem_image.mp h
    exact ⟨a,hv⟩
  choose f hf using pick
  exact ⟨f, fun u v => avoid _ (hf u) _ (hf v)⟩

/-- The forbidden-pair input used on the Molloy–Reed board, with the factor four.
Repeated pair indices are allowed and are counted in the per-slot hypothesis. -/
theorem avoid_slot_conflicts {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (hq : 0 < q) (hqd : 4*d ≤ q)
    (u v : I → V) (huv : ∀ i, u i ≠ v i) (a b : I → Fin q)
    (hslot : ∀ x k, (univ.filter fun i =>
      (u i = x ∧ a i = k) ∨ (v i = x ∧ b i = k)).card ≤ d) :
    ∃ f : V → Fin q, ∀ i, ¬ (f (u i) = a i ∧ f (v i) = b i) := by
  classical
  let left (i : I) := (u i, a i)
  let right (i : I) := (v i, b i)
  let inc (s : V × Fin q) := univ.filter fun i => left i = s ∨ right i = s
  let C (s : V × Fin q) := (inc s).image fun i => if left i = s then right i else left i
  have ne (i : I) : left i ≠ right i := fun h => huv i (congrArg Prod.fst h)
  have spec (s t : V × Fin q) : t ∈ C s ↔
      ∃ i, (left i = s ∧ right i = t) ∨ (right i = s ∧ left i = t) := by
    constructor
    · intro ht
      obtain ⟨i, hinc, he⟩ := mem_image.mp ht
      obtain h | h := (mem_filter.mp hinc).2
      · exact ⟨i, Or.inl ⟨h, by simpa [h] using he⟩⟩
      · have n : left i ≠ s := fun g => ne i (g.trans h.symm)
        exact ⟨i, Or.inr ⟨h, by simpa [n] using he⟩⟩
    · rintro ⟨i, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
      · exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, Or.inl hs⟩, by simp [hs, ht]⟩
      · have n : left i ≠ s := fun g => ne i (g.trans hs.symm)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, Or.inr hs⟩, (if_neg n).trans ht⟩
  have symm (s t) : t ∈ C s ↔ s ∈ C t := by rw [spec, spec]; grind
  have noSelf (s) : s ∉ C s := by
    intro h
    rcases (spec _ _).mp h with ⟨i, ⟨hl, hr⟩ | ⟨hr, hl⟩⟩ <;> exact ne i (hl.trans hr.symm)
  have degree (s : V × Fin q) : (C s).card ≤ d := calc
    _ ≤ (inc s).card := card_image_le
    _ ≤ d := by
      rcases s with ⟨x,k⟩
      simpa [inc, left, right] using hslot x k
  obtain ⟨f, avoid⟩ := transversal C symm noSelf hq hqd degree
  refine ⟨f, fun i hi => avoid (u i) (v i) ?_⟩
  exact (spec _ _).mpr ⟨i, Or.inl ⟨Prod.ext rfl hi.1.symm, Prod.ext rfl hi.2.symm⟩⟩

end MolloyReedSlotCount
