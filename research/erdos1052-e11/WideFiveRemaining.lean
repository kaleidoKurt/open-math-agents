import CensusFiveRemaining

/-! A wider search for possible suppliers bounds the five remaining distributions
of the exponent-eleven balance. The underlying bound was developed for the
case with 37 present and first remaining primes 23,47 (PR #54596).
This file proves the implications; the five arithmetic propositions are inputs. -/
namespace OMA.ElevenWideSuffix
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap

def prune (s : Node) (x scan : ℕ) (xs : List ℕ) : Bool :=
  let v := cap (x::xs) s x scan
  decide (2^s.twos*v.numerator*(threshold+1)  <  s.denominator*v.denominator*(2*threshold))

def keep (s : Node) (hi scan : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if hi < x || prune s x scan xs then [] else x :: keep s hi scan xs

private theorem no_prune {present a s S x xs scan} (r : Realizes present a s S)
    (ha : 262 ≤ a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p ≤ scan) : prune s x scan xs=false := by
  let v := cap (x::xs) s x scan
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have h := cap_sound r.state cat r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  change W  ≤  (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W  ≤  v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold  ≤  N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)  ≤  N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _  ≤  (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _  ≤  (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  rw [prune,decide_eq_false_iff_not]
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

private theorem mem_keep {present a s S hi scan p} (r : Realizes present a s S)
    (ha : 262 ≤ a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hiP : p ≤ hi) (wide : hi ≤ scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x ≤ p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

def run (present : Bool) (scale : ℕ) : ℕ → Node → Bool
  | 0, _ => false
  | k+1,s =>
    let N := 2^s.twos
    let D := s.denominator
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*D ≤ N then true else
    if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then false else
    (keep s hi scan (choices present s (floor s) scan)).all (fun p => run present scale k (after s p))

/-- A successful replay excludes the underlying exact balance at any scale. -/
theorem run_sound {present a s S} (ha : 262 ≤ a) (scale fuel : ℕ)
    (r : Realizes present a s S) : run present scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi ≤ scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos) || decide (2^128 ≤ scan+1)
      then false else (keep s hi scan (choices present s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos ∨ 2^128 ≤ scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p ≤ scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=present) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

#print axioms run_sound
end OMA.ElevenWideSuffix

namespace OMA.ElevenWideRemaining
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenVerifiedCensus

/-- The numerical work still needed on this side. A different positive scale or
fuel can be used for each of the named distributions. -/
def WideChecks (side : Bool) := ∀ ps ∈ final_five side, ∃ (scale fuel : ℕ),
  ElevenWideSuffix.run side scale fuel (start side ps) = true

private theorem known {side : Bool} {ps : List ℕ} (all : ps ∈ jobs side)
    (old : ps ∉ final_five side) : ∃ fuel, run side fuel (start side ps) = true := by
  cases side
  · rw [job_names.2] at all
    simp only [List.mem_cons, List.not_mem_nil, or_false] at all
    rcases all with rfl | rfl | rfl | rfl | rfl
    · exact ⟨5,absent_four⟩
    · exact ⟨56,ElevenPiecesAbsent31.certified⟩
    · exact ⟨56,ElevenPiecesAbsent22.certified⟩
    · exact (old (by decide)).elim
    · exact (old (by decide)).elim
  · rw [job_names.1] at all
    simp only [List.mem_cons, List.not_mem_nil, or_false] at all
    rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨5,present_five⟩
    · exact ⟨56,ElevenPiecesPresent41.certified⟩
    · exact ⟨56,ElevenPiecesPresent32.certified⟩
    · exact (old (by decide)).elim
    · exact ⟨56,ElevenPiecesPresent221.certified⟩
    · exact (old (by decide)).elim
    · exact (old (by decide)).elim

private theorem closes {side : Bool} {a : ℕ} {ps : List ℕ} {R : Finset ℕ}
    (checks : WideChecks side) (ha : 262 ≤ a) (mem : ps ∈ jobs side)
    (r : Realizes side a (start side ps) R) : False := by
  by_cases h : ps ∈ final_five side
  · obtain ⟨scale,fuel,yes⟩ := checks ps h
    exact ElevenWideSuffix.run_sound ha scale fuel r yes
  · obtain ⟨fuel,yes⟩ := known mem h
    exact ElevenReplayCap.closed_of_replay ha _ _ _ yes r

/-- Three wider searches settle the exact 37-present branch. -/
theorem present (checks : WideChecks true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H2 := by
  refine ⟨261,?_⟩
  intro a T _ ha _ pr bal used _ budget h37
  obtain ⟨mem,r⟩ := present_start pr bal (fun p hp => (used p hp).2) budget h37
  exact (closes checks ha mem r).elim

/-- Two wider searches settle the exact 37-absent branch. -/
theorem absent (checks : WideChecks false) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H3 := by
  refine ⟨261,?_⟩
  intro a T _ ha _ pr bal used _ budget h37 h23 h31
  obtain ⟨mem,r⟩ := absent_start pr bal (fun p hp => (used p hp).2) budget h37 h23 h31
  exact (closes checks ha mem r).elim

/-- These five numerical inputs and the credited structural theorem prove the
original registered exponent-eleven bound. -/
theorem assigned (checks : ∀ side : Bool, WideChecks side) :
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.main
    OMA.solution (present (checks true)) (absent (checks false))

#print axioms present
#print axioms absent
#print axioms assigned
end OMA.ElevenWideRemaining
