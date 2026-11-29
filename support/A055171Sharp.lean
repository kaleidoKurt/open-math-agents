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

private theorem mapped_count {f : ℕ → ℕ} (ls : List ℕ) (x v : ℕ)
    (h : ∀ z ∈ ls, f z = v ↔ z = x) : (ls.map f).count v = ls.count x := by
  induction ls with
  | nil => rfl
  | cons z ls ih =>
    have hz : f z = v ↔ z=x := h z (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.count_cons,ht,beq_iff_eq]
    split <;> split <;> simp_all


/-- Kimberling's very same segment operation, here started at a different finite history. -/
def evenSeedStage : ℕ → List ℕ
  | 0 => [1,1,1,1,2]
  | n+1 => evenSeedStage n ++ nextSegment (evenSeedStage n)

private def EvenShape (n : ℕ) (xs : List ℕ) : Prop :=
  (∀ v, v ∈ xs ↔ v = 1 ∨ ∃ i ≤ n, v = 2*(i+1)) ∧
  xs.count 1 = 2*(n+2) ∧
  ∀ i ≤ n, xs.count (2*(i+1)) = if i = n then 1 else 2*(n-i)

set_option maxHeartbeats 700000 in
private theorem even_shape_step {xs : List ℕ} {n : ℕ} (sh : EvenShape n xs) :
    EvenShape (n+1) (xs ++ nextSegment xs) := by
  obtain ⟨seen,one,counts⟩ := sh
  have inj (a : ℕ) (ha : a ∈ xs) (b : ℕ) (hb : b ∈ xs)
      (eq : xs.count a = xs.count b) : a = b := by
    rcases (seen a).mp ha with rfl | ⟨i,hi,rfl⟩ <;>
      rcases (seen b).mp hb with rfl | ⟨j,hj,rfl⟩
    · rfl
    · rw [one,counts j hj] at eq; split at eq <;> omega
    · rw [one,counts i hi] at eq; split at eq <;> omega
    · rw [counts i hi,counts j hj] at eq
      split at eq <;> split at eq <;> omega
  let out := xs.eraseDups.map xs.count
  have emitted_iff (v : ℕ) : v ∈ out ↔
      v = 1 ∨ v = 2*(n+2) ∨ ∃ i < n, v = 2*(i+1) := by
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      rcases (seen a).mp (List.mem_eraseDups.mp ha) with rfl | ⟨i,hi,rfl⟩
      · exact Or.inr (Or.inl one)
      · rw [counts i hi]
        split
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨n-i-1,by omega,by omega⟩)
    · intro h
      apply List.mem_map.mpr
      rcases h with rfl | rfl | ⟨i,hi,rfl⟩
      · exact ⟨_,List.mem_eraseDups.mpr ((seen _).mpr (Or.inr ⟨n,le_rfl,rfl⟩)),
          by rw [counts n le_rfl,if_pos rfl]⟩
      · exact ⟨1,List.mem_eraseDups.mpr ((seen 1).mpr (Or.inl rfl)),one⟩
      · refine ⟨2*((n-i-1)+1),List.mem_eraseDups.mpr ((seen _).mpr
          (Or.inr ⟨n-i-1,by omega,rfl⟩)),?_⟩
        rw [counts (n-i-1) (by omega),if_neg (by omega)]
        omega
  have out_count (v : ℕ) : out.count v = if v ∈ out then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      apply (mapped_count _ a _ (fun z hz => ⟨fun e => inj z (List.mem_eraseDups.mp hz)
        a (List.mem_eraseDups.mp ha) e, fun e => e ▸ rfl⟩)).trans
      rw [(unique_labels xs).count,if_pos ha]
    · rename_i h; exact List.count_eq_zero.mpr h
  have update (v : ℕ) : (xs ++ nextSegment xs).count v =
      xs.count v + (if v ∈ xs then 1 else 0) + (if v ∈ out then 1 else 0) := by
    rw [List.count_append,segment_count,← out_count, Nat.add_assoc]
  have union_mem (v : ℕ) : v ∈ xs ++ nextSegment xs ↔ v ∈ xs ∨ v ∈ out := by
    rw [← List.count_pos_iff,update]
    by_cases hx : v ∈ xs
    · simp [hx]
    · by_cases ho : v ∈ out <;> simp [hx,ho,List.count_eq_zero.mpr hx]
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [union_mem,seen,emitted_iff]
    constructor
    · rintro ((rfl | ⟨i,hi,rfl⟩) | (rfl | rfl | ⟨i,hi,rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨i,by omega,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n+1,le_rfl,rfl⟩
      · exact Or.inr ⟨i,by omega,rfl⟩
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases h : i ≤ n
        · exact Or.inl (Or.inr ⟨i,h,rfl⟩)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
  · rw [update,one,if_pos ((seen _).mpr (Or.inl rfl)),
      if_pos ((emitted_iff _).mpr (Or.inl rfl))]
    omega
  · intro i hi
    rw [update]
    by_cases h : i ≤ n
    · rw [counts i h,if_pos ((seen _).mpr (Or.inr ⟨i,h,rfl⟩)),if_neg (by omega : i ≠ n+1)]
      by_cases e : i = n
      · have absent : 2*(i+1) ∉ out := by
          intro hc
          rcases (emitted_iff _).mp hc with hh | hh | ⟨j,hj,hh⟩ <;> omega
        rw [if_pos e,if_neg absent]; omega
      · rw [if_neg e,if_pos ((emitted_iff _).mpr (Or.inr (Or.inr ⟨i,by omega,rfl⟩)))]
        omega
    · have e : i = n+1 := by omega
      have absent : 2*(i+1) ∉ xs := by
        intro hc
        rcases (seen _).mp hc with hh | ⟨j,hj,hh⟩ <;> omega
      rw [List.count_eq_zero.mpr absent,if_neg absent,if_pos e,
        if_pos ((emitted_iff _).mpr (Or.inr (Or.inl (by omega))))]

private theorem even_shape (n : ℕ) : EvenShape n (evenSeedStage n) := by
  induction n with
  | zero =>
    constructor
    · intro v; simp [evenSeedStage]
    · constructor
      · decide
      · intro i hi; have e : i = 0 := by omega
        subst i; decide
  | succ n ih => exact even_shape_step ih

/-- At every stage the support consists of 1 and precisely the first n+1
positive even numbers. Its greatest frequency is uniquely produced by 1. -/
theorem even_seed_exact (n : ℕ) :
    (∀ v, v ∈ evenSeedStage n ↔ v = 1 ∨ ∃ i ≤ n, v = 2*(i+1)) ∧
    (evenSeedStage n).count 1 = 2*(n+2) ∧
    ∀ i ≤ n, (evenSeedStage n).count (2*(i+1)) =
      if i = n then 1 else 2*(n-i) :=
  even_shape n

/-- Over all time this seed covers exactly 1 and the positive even integers.
In particular the one-half density bound is sharp for the segment operation. -/
theorem even_seed_ever (v : ℕ) :
    (∃ n, v ∈ evenSeedStage n) ↔ v = 1 ∨ ∃ k, v = 2*(k+1) := by
  constructor
  · rintro ⟨n,h⟩
    rcases ((even_shape n).1 v).mp h with e | ⟨i,_,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨i,e⟩
  · rintro (rfl | ⟨k,rfl⟩)
    · exact ⟨0,by decide⟩
    · exact ⟨k,((even_shape k).1 _).mpr (Or.inr ⟨k,le_rfl,rfl⟩)⟩

end A055171Windows
