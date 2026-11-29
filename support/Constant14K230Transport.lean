import FormalConjecturesForMathlib.Computability.TuringMachine.BusyBeavers

/-!
# K230 finite-tape execution in the pinned Busy Beaver model

Glazer's `coq/tm/TM230.v` numbers the working states from 0 to n−1 and
the terminal state n. Each row writes a Boolean, moves, and enters a state.
His `coq/tm/Zip.v` writes tapes as finite lists completed by false. In
`zc q l r`, the head reads the first symbol of the right list. A move left
uses `zl`, whose head reads the first symbol of the left list instead.

The following direct translations of those rules preserve the step count
and halting under the pinned Lean Busy Beaver semantics. The table is a
parameter, so the proof covers the 230-state and smaller tables equally.

Sources: https://github.com/elliotglazer/k230-rocq/blob/main/coq/tm/TM230.v
and https://github.com/elliotglazer/k230-rocq/blob/main/coq/tm/Zip.v.
The numbered finite-step and halting predicates follow lines 99–107, 134–141,
and 195–209 of the pinned BusyCoq TM.v, SHA-256
71dbd2271eaf728fddf590665845ea0798d6ae0a8143a35ee12ce8346505b4e6.
-/

namespace Constant14K230Transport

open Turing Turing.BusyBeaver

/-- Two rows per working state. Each result consists of the bit to write, the
direction, and a bounded inclusive state number. -/
abbrev Table (n : ℕ) := Fin n → Bool → Bool × Dir × Fin (n+1)

structure Zipper (n : ℕ) where
  state : Fin (n+1)
  left : List Bool
  right : List Bool

def symbol : Bool → Fin 2
  | false => 0
  | true => 1

def stateCode {n : ℕ} (q : Fin (n+1)) : Option (Fin n) :=
  if h : q.val < n then some ⟨q.val,h⟩ else none

def encode {n : ℕ} (c : Zipper n) : Cfg (Fin 2) (Fin n) :=
  ⟨stateCode c.state, Tape.mk₂ (c.left.map symbol) (c.right.map symbol)⟩

def machine {n : ℕ} [NeZero n] (tab : Table n) : Machine (Fin 2) (Fin n) :=
  fun q s =>
    let (w,d,q') := tab q (decide (s = 1))
    some (stateCode q', ⟨symbol w, d⟩)

def step {n : ℕ} (tab : Table n) (c : Zipper n) : Option (Zipper n) :=
  if h : c.state.val < n then
    let (w,d,q') := tab ⟨c.state.val,h⟩ (c.right.headD false)
    match d with
    | .right => some ⟨q', w :: c.left, c.right.tail⟩
    | .left => some ⟨q', c.left.tail, c.left.headD false :: w :: c.right.tail⟩
  else none

private theorem read_head (l r : List Bool) :
    (Tape.mk₂ (l.map symbol) (r.map symbol)).head = symbol (r.headD false) := by
  cases r <;> rfl

private theorem bit_roundtrip (b : Bool) : decide (symbol b = 1) = b := by
  cases b <;> rfl

private theorem move_right (l r : List Bool) (w : Bool) :
    ((Tape.mk₂ (l.map symbol) (r.map symbol)).write (symbol w)).move .right =
      Tape.mk₂ ((w :: l).map symbol) (r.tail.map symbol) := by
  cases r <;> rfl

private theorem move_left (l r : List Bool) (w : Bool) :
    ((Tape.mk₂ (l.map symbol) (r.map symbol)).write (symbol w)).move .left =
      Tape.mk₂ (l.tail.map symbol) ((l.headD false :: w :: r.tail).map symbol) := by
  cases l <;> cases r <;> rfl

/-- The last instruction into state n also writes and moves. The subsequent
step is the first undefined one. -/
theorem step_encode {n : ℕ} [NeZero n] (tab : Table n) (c : Zipper n) :
    (machine tab).step (encode c) = (step tab c).map encode := by
  obtain ⟨q,l,r⟩ := c
  by_cases hq : q.val < n
  · obtain ⟨w,d,q',ht⟩ : ∃ w d q', tab ⟨q.val,hq⟩ (r.headD false) = (w,d,q') := by
      obtain ⟨w,d,q'⟩ := tab ⟨q.val,hq⟩ (r.headD false)
      exact ⟨_,_,_,rfl⟩
    cases d <;> simp only [machine, step, encode, Machine.step, stateCode, dif_pos hq,
      read_head, bit_roundtrip, ht, Option.map_some, move_left, move_right]
  · simp [step, encode, Machine.step, stateCode, hq]

def run {n : ℕ} (tab : Table n) (c : Zipper n) : ℕ → Option (Zipper n)
  | 0 => some c
  | k+1 => (run tab c k).bind (step tab)

/-- Every finite run gives the same absolute time, option-valued halt status,
state, head symbol, and two blank-completed tape halves on both sides. -/
theorem multiStep_encode {n : ℕ} [NeZero n] (tab : Table n) (c : Zipper n) (k : ℕ) :
    (machine tab).multiStep (encode c) k = (run tab c k).map encode := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih, run]
    cases e : run tab c k with
    | none => rfl
    | some a => exact step_encode tab a

private theorem step_none_iff {n : ℕ} (tab : Table n) (c : Zipper n) :
    step tab c = none ↔ c.state.val = n := by
  unfold step
  split
  · rename_i h
    obtain ⟨w,d,q⟩ := tab ⟨c.state.val,h⟩ (c.right.headD false)
    cases d <;> simp <;> omega
  · have hc := c.state.isLt
    simp
    omega

def blank (n : ℕ) : Zipper n := ⟨0,[],[]⟩

private theorem encode_blank (n : ℕ) [NeZero n] :
    encode (blank n) = (Machine.init [] : Cfg (Fin 2) (Fin n)) := by
  have hp := NeZero.pos n
  simp [blank, encode, stateCode, hp, Machine.init, Tape.mk₁, Fin.default_eq_zero]

/-- A table's compiled machine halts from the blank tape if and only if a
finite zipper run reaches its extra (terminal) state. -/
theorem isHalting_iff_reaches_terminal {n : ℕ} [NeZero n] (tab : Table n) :
    (machine tab).IsHalting ↔
      ∃ t c, run tab (blank n) t = some c ∧ c.state.val = n := by
  rw [Machine.isHalting_iff_exists_haltsAt]
  have elapsed (t : ℕ) : (machine tab).HaltsAfter (Machine.init []) t ↔
      run tab (blank n) (t+1) = none := by
    unfold Machine.HaltsAfter
    rw [← encode_blank, multiStep_encode]
    simp
  constructor
  · rintro ⟨t, ht⟩
    have first (k : ℕ) (hk : run tab (blank n) k = none) :
        ∃ t c, run tab (blank n) t = some c ∧ c.state.val = n := by
      induction k with
      | zero => simp [run] at hk
      | succ k ih =>
        rw [run] at hk
        cases e : run tab (blank n) k with
        | none => exact ih e
        | some c =>
          rw [e] at hk
          exact ⟨k,c,e,(step_none_iff tab c).mp hk⟩
    exact first _ ((elapsed _).mp ht)
  · rintro ⟨t,c,ht,hc⟩
    exact ⟨t,(elapsed _).mpr (by rw [run,ht]; exact (step_none_iff tab c).mpr hc)⟩

/-- BusyCoq stores two streams and a separate head symbol. -/
structure StreamCfg (n : ℕ) where
  state : Fin (n+1)
  left : ℕ → Bool
  head : Bool
  right : ℕ → Bool

private def prepend (b : Bool) (t : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | i+1 => t i

private def padded : List Bool → ℕ → Bool
  | [] => fun _ => false
  | b :: l => prepend b (padded l)

def toStreams {n : ℕ} (c : Zipper n) : StreamCfg n :=
  ⟨c.state,padded c.left,c.right.headD false,padded c.right.tail⟩

/-- Functional rendering of BusyCoq's two one-step constructors.
An absent row has no successor. -/
def streamStep {n : ℕ} (tab : Table n) (c : StreamCfg n) : Option (StreamCfg n) :=
  if h : c.state.val < n then
    let (w,d,q') := tab ⟨c.state.val,h⟩ c.head
    match d with
    | .left => some ⟨q',fun i => c.left (i+1),c.left 0,prepend w c.right⟩
    | .right => some ⟨q',prepend w c.left,c.right 0,fun i => c.right (i+1)⟩
  else none

theorem step_toStreams {n : ℕ} (tab : Table n) (c : Zipper n) :
    streamStep tab (toStreams c) = (step tab c).map toStreams := by
  obtain ⟨q,l,r⟩ := c
  by_cases h : q.val < n
  · obtain ⟨w,d,q',e⟩ : ∃ w d q', tab ⟨q.val,h⟩ (r.headD false) = (w,d,q') := by
      obtain ⟨w,d,q'⟩ := tab ⟨q.val,h⟩ (r.headD false)
      exact ⟨_,_,_,rfl⟩
    simp only [streamStep, toStreams, step, dif_pos h, e]
    cases d
    · cases l <;> rfl
    · cases r with
      | nil => rfl
      | cons b r => cases r <;> rfl
  · simp [streamStep, toStreams, step, h]

/-- BusyCoq's time-indexed multistep relation consumes the first step in
the successor constructor. -/
inductive StreamSteps {n : ℕ} (tab : Table n) :
    ℕ → StreamCfg n → StreamCfg n → Prop
  | zero (c) : StreamSteps tab 0 c c
  | succ {k x y z} : streamStep tab x = some y →
      StreamSteps tab k y z → StreamSteps tab (k+1) x z

private theorem streamSteps_succ_iff {n : ℕ} (tab : Table n) (k) (x z) :
    StreamSteps tab (k+1) x z ↔
      ∃ y, streamStep tab x = some y ∧ StreamSteps tab k y z := by
  constructor
  · intro h
    cases h with
    | succ h t => exact ⟨_,h,t⟩
  · rintro ⟨_,h,t⟩; exact .succ h t

private theorem run_first {n : ℕ} (tab : Table n) (c : Zipper n) (k) :
    run tab c (k+1) = (step tab c).bind (fun d => run tab d k) := by
  induction k with
  | zero => cases e : step tab c <;> simp [run,e]
  | succ k ih =>
    rw [run,ih]
    cases step tab c <;> rfl

/-- Every stream execution from a finite zipper, including its final
configuration, comes from a finite zipper execution at the same time. -/
theorem streamSteps_iff {n : ℕ} (tab : Table n) (t) (c : Zipper n) (z : StreamCfg n) :
    StreamSteps tab t (toStreams c) z ↔
      ∃ d, run tab c t = some d ∧ toStreams d = z := by
  induction t generalizing c z with
  | zero =>
    constructor
    · intro h; cases h; exact ⟨_,rfl,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      have e : c = d := Option.some.inj hd
      cases e; exact .zero _
  | succ t ih =>
    rw [streamSteps_succ_iff,run_first,step_toStreams]
    cases e : step tab c with
    | none => simp
    | some d => simp [ih]

/-- The literal BusyCoq halting predicate existentially quantifies a time
and a stream configuration reached at that time with no successor. -/
theorem isHalting_iff_stream_halts {n : ℕ} [NeZero n] (tab : Table n) :
    (machine tab).IsHalting ↔ ∃ t c, StreamSteps tab t (toStreams (blank n)) c ∧
      streamStep tab c = none := by
  rw [isHalting_iff_reaches_terminal]
  constructor
  · rintro ⟨t,c,h,hc⟩
    refine ⟨t,toStreams c,(streamSteps_iff ..).mpr ⟨c,h,rfl⟩,?_⟩
    rw [step_toStreams,(step_none_iff tab c).mpr hc]; rfl
  · rintro ⟨t,s,h,hs⟩
    obtain ⟨c,hc,rfl⟩ := (streamSteps_iff ..).mp h
    refine ⟨t,c,hc,(step_none_iff tab c).mp ?_⟩
    simpa [step_toStreams] using hs

end Constant14K230Transport
