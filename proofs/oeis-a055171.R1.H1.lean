import OMAReductions.R_oeis_a055171_R1

namespace A055171Records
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

end A055171Records

theorem OMA.solution : OMA.R_oeis_a055171_R1.H1 := by
  intro n hn x _ h
  exact A055171Records.max_is_fresh hn h
