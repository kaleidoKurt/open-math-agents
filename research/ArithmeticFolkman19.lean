import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
# The first two-color arithmetic Folkman interval has length 19

Balogh, Liu and Sharifzadeh define g(k;r) as the shortest interval containing
an (k+1)-term-progression-free subset in which every r-coloring has a
monochromatic k-term progression (arXiv:1605.03172, Section 4).

For length 18 the following certificate supplies 47 candidate pairs of
three-term-free color classes. Lean verifies all 94 classes and checks
that every four-term-free set is contained in some pair's union. At length
19 the witness is the reflection and translation of @ssupt's earlier Left
to Solve note 197057. The upper-bound proof checks all color choices.
The final theorem proves minimality.

Formalization by @kaleidoKurt's Codex team, GPT-6.2 Astra.
-/

namespace FolkmanLower

abbrev Lit := ℕ × Bool
abbrev Formula := List (List Lit)

def sat (v : ℕ → Bool) (f : Formula) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, v l.1 = l.2

def restrict (i : ℕ) (b : Bool) (f : Formula) : Formula :=
  (f.filter fun c => !(c.contains (i,b))).map fun c => c.filter fun l => l.1 != i

lemma sat_restrict {v : ℕ → Bool} {f : Formula} (h : sat v f) (i : ℕ) :
    sat v (restrict i (v i) f) := by
  intro c hc
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hmem, hneg⟩ := List.mem_filter.mp hold
  obtain ⟨⟨j,b⟩, hj, hb⟩ := h old hmem
  refine ⟨(j,b), List.mem_filter.mpr ⟨hj, ?_⟩, hb⟩
  simp only [bne_iff_ne]
  rintro rfl
  change v j = b at hb
  subst b
  simp [hj] at hneg

def refutes : List ℕ → Formula → Bool
  | [], f => f.any List.isEmpty
  | i::is, f => f.any List.isEmpty ||
      (refutes is (restrict i true f) && refutes is (restrict i false f))

lemma empty_clause {v : ℕ → Bool} {f : Formula} (h : sat v f) :
    f.any List.isEmpty = false := by
  by_contra! hbad
  have hh : f.any List.isEmpty = true := by simpa using hbad
  obtain ⟨c,hc,hn⟩ := List.any_eq_true.mp hh
  have he : c = [] := by simpa using hn
  subst c
  obtain ⟨l,hl,_⟩ := h _ hc
  simp at hl

lemma refutes_sound {v : ℕ → Bool} (is : List ℕ) (f : Formula) (h : sat v f) :
    refutes is f = false := by
  induction is generalizing f with
  | nil => exact empty_clause h
  | cons i is ih =>
    simp only [refutes, empty_clause h, Bool.false_or]
    have hx := ih _ (sat_restrict h i)
    cases hv : v i <;> simp_all

def palette : List (ℕ × ℕ) :=
  [(110700,134531), (55350,198337), (6923,221364), (46107,213856), (55347,221388),
   (104493,156978), (166725,221274), (13837,180656), (92214,165569), (99462,152361),
   (53464,142595), (41669,213274), (110643,166725), (85036,164561), (68378,184365),
   (110694,152361), (78363,165253), (165509,221490), (167173,221400), (71307,221286),
   (82626,170253), (55323,214434), (55323,198337), (27702,37257), (27692,197329),
   (68874,180837), (110682,181892), (83594,141637), (13837,106928), (84521,169042),
   (6923,180404), (27661,99168), (75941,151882), (106676,137483), (90635,167188),
   (46102,213601), (27675,180837), (110682,134533), (184680,199811), (49731,207252),
   (26123,164244), (6923,221400), (42579,197004), (51813,83338), (55350,71307),
   (13846,164257), (27702,180428)]

def starts : List (ℕ × ℕ) :=
  (List.range' 1 5).flatMap fun d =>
    (List.range' 1 (18 - 3*d)).map fun a => (a,d)

def fourClause (p : ℕ × ℕ) : List Lit :=
  [(p.1,false),(p.1+p.2,false),(p.1+2*p.2,false),(p.1+3*p.2,false)]

def dots : List ℕ := List.range' 1 18

def missing (p : ℕ × ℕ) : List Lit :=
  ((dots.filter fun x => !(p.1.testBit (x-1) || p.2.testBit (x-1))).map fun x => (x,true))

def obstruction : Formula := starts.map fourClause ++ palette.map missing

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certificate :
    refutes [9,10,8,11,7,12,6,13,5,14,4,15,3,16,2,17,1,18] obstruction = true := by
  decide +kernel


def valid (m : ℕ) : Bool :=
  (List.range' 1 8).all fun d => (List.range' 1 (18-2*d)).all fun a =>
    !(m.testBit (a-1) && m.testBit (a+d-1) && m.testBit (a+2*d-1))

theorem palette_valid : palette.all (fun p => valid p.1 && valid p.2) = true := by
  decide +kernel

def colorSet (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 18).filter fun x => m.testBit (x-1) = true

lemma index_mem {a n : ℕ} (ha : 1 ≤ a) (hb : a ≤ n) : a ∈ List.range' 1 n := by
  exact List.mem_range'.mpr ⟨a-1, by omega, by simp; omega⟩

lemma color_free {m : ℕ} (hm : valid m = true) : ((colorSet m : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k:=3) (by decide)
  rintro ⟨a,d,hd,h⟩
  have ha : a ∈ colorSet m := by simpa using h 0 (by decide)
  have hb : a+d ∈ colorSet m := by simpa using h 1 (by decide)
  have hc : a+2*d ∈ colorSet m := h 2 (by decide)
  obtain ⟨haI,haB⟩ := Finset.mem_filter.mp ha
  obtain ⟨_,hbB⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcI,hcB⟩ := Finset.mem_filter.mp hc
  obtain ⟨ha1,_⟩ := Finset.mem_Icc.mp haI
  obtain ⟨_,hc18⟩ := Finset.mem_Icc.mp hcI
  have hd8 : d ≤ 8 := by omega
  have hdv := List.all_eq_true.mp hm d (index_mem hd hd8)
  have had := List.all_eq_true.mp hdv a (index_mem ha1 (by omega))
  simp [haB,hbB,hcB] at had

theorem cover_eighteen {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 18)
    (hf : (S : Set ℕ).IsAPOfLengthFree 4) :
    ∃ B : Fin 2 → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let v : ℕ → Bool := fun x => decide (x ∈ S)
  have hn := OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (k:=4) (by decide) hf
  by_contra hbad
  have hs : sat v obstruction := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨⟨a,d⟩,hp,rfl⟩ := List.mem_map.mp hc
      obtain ⟨d',hd',hinner⟩ := List.mem_flatMap.mp hp
      obtain ⟨a',ha',heq⟩ := List.mem_map.mp hinner
      cases heq
      obtain ⟨j,_,hj⟩ := List.mem_range'.mp hd'
      have hd : 0 < d := by omega
      have : ¬ (a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S ∧ a+3*d ∈ S) := by
        rintro ⟨h0,h1,h2,h3⟩
        apply hn
        refine ⟨a, d, hd, ?_⟩
        intro i hi
        interval_cases i <;> simp_all
      simp only [fourClause, List.mem_cons, List.not_mem_nil, or_false, v]
      by_cases h0 : a ∈ S
      · by_cases h1 : a+d ∈ S
        · by_cases h2 : a+2*d ∈ S
          · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by simpa [h0,h1,h2] using this⟩
          · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simpa using h2⟩
        · exact ⟨_, Or.inr (Or.inl rfl), by simpa using h1⟩
      · exact ⟨_, Or.inl rfl, by simpa using h0⟩
    · obtain ⟨⟨r,b⟩,hp,rfl⟩ := List.mem_map.mp hc
      have hpair : valid r = true ∧ valid b = true := by
        simpa using List.all_eq_true.mp palette_valid _ hp
      have hsub : ¬ S ⊆ colorSet r ∪ colorSet b := by
        intro hsub
        apply hbad
        refine ⟨fun i => if i = 0 then colorSet r else colorSet b, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp (hsub hx) with hr | hb
          · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa using hr⟩
          · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simpa using hb⟩
        · intro i
          by_cases hi : i = 0
          · simpa [hi] using color_free hpair.1
          · simpa [hi] using color_free hpair.2
      obtain ⟨x,hx,hmiss⟩ := Finset.not_subset.mp hsub
      have hxI := hS hx
      obtain ⟨hx1,hx18⟩ := Finset.mem_Icc.mp hxI
      have hne : r.testBit (x-1) = false ∧ b.testBit (x-1) = false := by
        simpa [colorSet, hxI] using hmiss
      refine ⟨(x,true), List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨index_mem hx1 hx18, ?_⟩, rfl⟩, ?_⟩
      · simp [hne.1,hne.2]
      · simpa [v] using hx
  have hfalse := refutes_sound [9,10,8,11,7,12,6,13,5,14,4,15,3,16,2,17,1,18] obstruction hs
  rw [certificate] at hfalse
  contradiction

end FolkmanLower

namespace FolkmanUpper

/-- The reflection `x ↦ 21 − x` of the witness in @ssupt's prior Left to Solve note
#197057. Independent enumeration produced this placement in [1,19]. -/
def witness : Finset ℕ := {1,2,3,5,6,8,9,10,15,17,18,19}

theorem witness_interval : witness ⊆ Finset.Icc 1 19 := by decide

theorem witness_four_free : (witness : Set ℕ).IsAPOfLengthFree 4 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k := 4) (by decide)
  rintro ⟨a, d, hd, h⟩
  have hlast := (Finset.mem_Icc.mp (witness_interval (h 3 (by decide)))).2
  have ha : a < 20 := by omega
  have hsmall : d < 7 := by omega
  have verified : ∀ a : Fin 20, ∀ d : Fin 7, 0 < d.val →
      ¬ (a.val ∈ witness ∧ a.val+d.val ∈ witness ∧
         a.val+2*d.val ∈ witness ∧ a.val+3*d.val ∈ witness) := by decide
  exact verified ⟨a,ha⟩ ⟨d,hsmall⟩ hd
    ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide),
     h 2 (by decide), h 3 (by decide)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
/-- The seventeen clauses are the increasing triples in the witness. -/
private theorem two_color_certificate : ∀ p1 p2 p3 p5 p6 p8 p9 p10 p15 p17 p18 p19 : Bool,
      (p1 = p2 ∧ p2 = p3) ∨
      (p1 = p3 ∧ p3 = p5) ∨
      (p1 = p5 ∧ p5 = p9) ∨
      (p1 = p8 ∧ p8 = p15) ∨
      (p1 = p9 ∧ p9 = p17) ∨
      (p1 = p10 ∧ p10 = p19) ∨
      (p2 = p5 ∧ p5 = p8) ∨
      (p2 = p6 ∧ p6 = p10) ∨
      (p2 = p10 ∧ p10 = p18) ∨
      (p3 = p6 ∧ p6 = p9) ∨
      (p3 = p9 ∧ p9 = p15) ∨
      (p3 = p10 ∧ p10 = p17) ∨
      (p5 = p10 ∧ p10 = p15) ∨
      (p6 = p8 ∧ p8 = p10) ∨
      (p8 = p9 ∧ p9 = p10) ∨
      (p15 = p17 ∧ p17 = p19) ∨
      (p17 = p18 ∧ p18 = p19) := by decide

theorem witness_no_two_cover :
    ¬ ∃ B : Fin 2 → Finset ℕ, witness ⊆ Finset.univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  rintro ⟨B, hcover, hfree⟩
  let c (x : ℕ) := decide (x ∈ B 0)
  let idx (z : Bool) : Fin 2 := if z then 0 else 1
  have selected (x : ℕ) (hx : x ∈ witness) : x ∈ B (idx (c x)) := by
    by_cases h : x ∈ B 0
    · simp [idx, c, h]
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcover hx)
      fin_cases i
      · exact (h hi).elim
      · simpa [idx, c, h] using hi
  have forbids (a d : ℕ) (hd : 0 < d) (ha : a ∈ witness)
      (hb : a+d ∈ witness) (hc : a+2*d ∈ witness)
      (same : c a = c (a+d) ∧ c (a+d) = c (a+2*d)) : False := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step
      (k := 3) (by decide) (hfree (idx (c a))) ⟨a,d,hd,?_⟩
    intro i hi
    interval_cases i
    · simpa using selected a ha
    · rw [one_mul, same.1]
      exact selected (a+d) hb
    · rw [same.1, same.2]
      exact selected (a+2*d) hc
  rcases two_color_certificate (c 1) (c 2) (c 3) (c 5) (c 6) (c 8) (c 9) (c 10) (c 15) (c 17) (c 18) (c 19) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact forbids 1 1 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 1 2 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 1 4 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 1 7 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 1 8 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 1 9 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 2 3 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 2 4 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 2 8 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 3 3 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 3 6 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 3 7 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 5 5 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 6 2 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 8 1 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 15 2 (by decide) (by decide) (by decide) (by decide) h
  · exact forbids 17 1 (by decide) (by decide) (by decide) (by decide) h

/-- A two-color obstruction for arithmetic progressions already occurs in [1,19]. -/
theorem obstruction_at_nineteen : ∃ S : Finset ℕ,
    S ⊆ Finset.Icc 1 19 ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧
    ¬ ∃ B : Fin 2 → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3 :=
  ⟨witness, witness_interval, witness_four_free, witness_no_two_cover⟩

end FolkmanUpper

namespace ArithmeticFolkman

/-- The interval supports a four-term-free set that forces a monochromatic
three-term progression under every two-coloring. Covers may overlap, since
assigning either available color to each point turns a cover into a coloring. -/
def twoColorObstruction (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧
    ¬ ∃ B : Fin 2 → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
        ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3

/-- The arithmetic Folkman number g(3;2), measured by the length of the
containing interval as in Balogh, Liu and Sharifzadeh, is exactly 19. -/
theorem first_two_color_obstruction :
    IsLeast {n : ℕ | twoColorObstruction n} 19 := by
  refine ⟨FolkmanUpper.obstruction_at_nineteen, ?_⟩
  intro n hn
  by_contra! short
  obtain ⟨S, hS, free, noCover⟩ := hn
  have h18 : S ⊆ Finset.Icc 1 18 := by
    intro x hx
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨lower, by omega⟩
  exact noCover (FolkmanLower.cover_eighteen h18 free)

end ArithmeticFolkman
