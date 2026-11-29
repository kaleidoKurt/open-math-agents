import OMAStatements.S_oeis_a055171

namespace A055171Windows
open OMA.S_oeis_a055171

private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)

private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]

private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

private theorem counts_mono {n t : ℕ} (h : n ≤ t) (v : ℕ) :
    (stage n).count v ≤ (stage t).count v := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [stage_count]; omega

private theorem persists {s t v : ℕ} (hst : s ≤ t) (h : v ∈ stage s) : v ∈ stage t :=
  List.count_pos_iff.mp ((List.count_pos_iff.mpr h).trans_le (counts_mono hst v))

private theorem grows {n x : ℕ} (h : x ∈ stage n) :
    (stage n).count x < (stage (n+1)).count x := by rw [stage_count,if_pos h]; omega

private theorem emitted {n x : ℕ} (h : x ∈ stage n) : (stage n).count x ∈ stage (n+1) := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨x,List.mem_eraseDups.mpr h,by simp⟩

private theorem mapped_count {f : ℕ → ℕ} (ls : List ℕ) (x v : ℕ)
    (h : ∀ z ∈ ls, f z = v ↔ z = x) : (ls.map f).count v = ls.count x := by
  induction ls with
  | nil => rfl
  | cons z ls ih =>
    have hz : f z = v ↔ z=x := h z (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.count_cons,ht,beq_iff_eq]
    split <;> split <;> simp_all

/-- At every positive stage, every written label lies below a current count. -/
theorem record_property (n : ℕ) : ∀ y ∈ stage (n+1),
    ∃ z ∈ stage (n+1), y < (stage (n+1)).count z := by
  induction n with
  | zero =>
    intro y hy
    have eq : stage 1 = [1,1,1] := by decide
    rw [eq] at hy ⊢
    simp_all
  | succ n ih =>
    intro y hy
    have old (ho : y ∈ stage (n+1)) : ∃ z ∈ stage (n+1+1), y < (stage (n+1+1)).count z := by
      obtain ⟨z,hz,lt⟩ := ih y ho
      exact ⟨z,persists (by omega) hz,lt.trans (grows hz)⟩
    rw [stage,List.mem_append] at hy
    rcases hy with hy | hy
    · exact old hy
    obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp hy
    have seen : z ∈ stage (n+1) := List.mem_eraseDups.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact old seen
    · exact ⟨z,persists (by omega) seen,grows seen⟩

/-- The largest current count will always be a new label. -/
theorem max_is_fresh {n x : ℕ} (hn : 0<n) (hmax : ∀ z ∈ stage n,
    (stage n).count z ≤ (stage n).count x) : (stage n).count x ∉ stage n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  intro bad
  obtain ⟨z,hz,lt⟩ := record_property s _ bad
  exact lt.not_ge (hmax z hz)


/-- Active labels that emit v at stage n. -/
private def writers (n v : ℕ) : Finset ℕ :=
  (stage n).toFinset.filter (fun x => (stage n).count x = v)

private def pastWriters (n v : ℕ) : Finset ℕ :=
  (Finset.range n).biUnion (fun t => writers t v)

private lemma writer_count (n v : ℕ) :
    ((stage n).eraseDups.map (stage n).count).count v = (writers n v).card := by
  have hsup : (stage n).eraseDups.toFinset = (stage n).toFinset := by
    ext x; simp
  rw [writers, ← hsup, (unique_labels (stage n)).card_eq_countP]
  simp [List.count_eq_countP, Function.comp_def, beq_eq_decide]

private lemma writers_disjoint (n v : ℕ) : Disjoint (writers n v) (pastWriters n v) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨t,ht,ha'⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨hmem,he⟩ := Finset.mem_filter.mp ha'
  have hlt := grows (List.mem_toFinset.mp hmem)
  have hle := counts_mono (Nat.succ_le_of_lt (Finset.mem_range.mp ht)) a
  have e := (Finset.mem_filter.mp ha).2
  change (stage t).count a = v at he
  change (stage n).count a = v at e
  change (stage (t+1)).count a ≤ (stage n).count a at hle
  omega

/-- Integrated counting bound. A given writer emits v at most once along its
entire count trajectory, irrespective of ties between different writers. -/
theorem count_le_distinct_writers (n v : ℕ) :
    (stage n).count v ≤ 1+n+(pastWriters n v).card := by
  induction n with
  | zero =>
    simp [stage, pastWriters, List.count_cons]
    split <;> omega
  | succ n ih =>
    have e : pastWriters (n+1) v = writers n v ∪ pastWriters n v := by
      simp [pastWriters, Finset.range_add_one]
    rw [stage_count,writer_count,e,Finset.card_union_of_disjoint (writers_disjoint n v)]
    split <;> omega

private lemma all_labels_pos (n : ℕ) : ∀ y ∈ stage n, 0 < y := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    intro y hy
    obtain h | h := List.mem_append.mp hy
    · exact ih y h
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    have hx' := List.mem_eraseDups.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ih _ hx'
    · exact List.count_pos_iff.mpr hx'

private lemma count_le_support (n v : ℕ) :
    (stage n).count v ≤ 1+n+(stage n).toFinset.card := by
  refine (count_le_distinct_writers n v).trans (Nat.add_le_add_left (Finset.card_le_card ?_) _)
  intro a ha
  obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp ha
  exact List.mem_toFinset.mpr (persists (Finset.mem_range.mp ht).le
    (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))

private lemma support_card_ge_stage (n : ℕ) : n ≤ (stage n).toFinset.card := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; decide
    have pos : 0 < n := Nat.pos_of_ne_zero h
    have h1 : 1 ∈ stage n := persists (Nat.zero_le n) (by decide : 1 ∈ stage 0)
    obtain ⟨x,hx,hmax⟩ := (stage n).toFinset.exists_max_image (stage n).count
      ⟨1,List.mem_toFinset.mpr h1⟩
    have hf := max_is_fresh pos (fun z hz => hmax z (List.mem_toFinset.mpr hz))
    have sub : insert ((stage n).count x) (stage n).toFinset ⊆ (stage (n+1)).toFinset := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact List.mem_toFinset.mpr (emitted (List.mem_toFinset.mp hx))
      · exact List.mem_toFinset.mpr (persists (Nat.le_succ n) (List.mem_toFinset.mp ha))
    have hc := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simpa using hf)] at hc
    omega

private def coveredPrefix (n X : ℕ) : Finset ℕ := (stage n).toFinset ∩ Finset.Icc 1 X

private lemma support_in_prefix {n X : ℕ} (h : ∀ y ∈ stage n, y ≤ X) :
    (stage n).toFinset = coveredPrefix n X := by
  apply Eq.symm
  apply Finset.inter_eq_left.mpr
  intro y hy
  have hs := List.mem_toFinset.mp hy
  exact Finset.mem_Icc.mpr ⟨all_labels_pos n y hs,h y hs⟩

private lemma prefix_mono (n X : ℕ) : coveredPrefix n X ⊆ coveredPrefix (n+1) X := by
  intro a ha
  obtain ⟨hs,hx⟩ := Finset.mem_inter.mp ha
  exact Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr (persists (Nat.le_succ n) (List.mem_toFinset.mp hs)),hx⟩

private lemma half_of_crossing (n X : ℕ) (_hX : 0 < X) (h : ∃ y ∈ stage n, X < y) :
    X ≤ 2*(coveredPrefix n X).card := by
  induction n with
  | zero =>
    obtain ⟨y,hy,hlt⟩ := h
    simp [stage] at hy
    omega
  | succ n ih =>
    have mono := Finset.card_le_card (prefix_mono n X)
    by_cases old : ∃ y ∈ stage n, X < y
    · have := ih old; omega
    push Not at old
    obtain ⟨y,hy,lt⟩ := h
    have hseg : y ∈ nextSegment (stage n) := (List.mem_append.mp hy).resolve_left
      (fun yo => lt.not_ge (old y yo))
    obtain ⟨x,hx,hyx⟩ := List.mem_flatMap.mp hseg
    have hs := List.mem_eraseDups.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hyx
    rcases hyx with rfl | rfl
    · exact (lt.not_ge (old _ hs)).elim
    · have upper := count_le_support n x
      have lower := support_card_ge_stage n
      rw [support_in_prefix old] at upper lower
      omega

/-- By stage X, at least half the positive integers through X have appeared.
The bound holds separately for every prefix, without any separation hypothesis. -/
theorem half_covered_by_stage (X : ℕ) :
    X ≤ 2*((stage X).toFinset ∩ Finset.Icc 1 X).card := by
  by_cases hz : X = 0
  · subst X; omega
  change X ≤ 2*(coveredPrefix X X).card
  by_cases crossed : ∃ y ∈ stage X, X < y
  · exact half_of_crossing X X (Nat.pos_of_ne_zero hz) crossed
  · push Not at crossed
    have h := support_card_ge_stage X
    rw [support_in_prefix crossed] at h
    omega

end A055171Windows
