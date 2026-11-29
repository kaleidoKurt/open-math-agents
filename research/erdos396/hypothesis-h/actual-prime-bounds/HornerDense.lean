import Mathlib

/-! Small checkable certificates for products of integer polynomials and positivity on [8,∞). -/
namespace Erdos396.Horner
def ev {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a::s => (a:R) + x*ev x s

def add : List ℤ → List ℤ → List ℤ
  | [],t => t
  | a::s,[] => a::s
  | a::s,b::t => (a+b)::add s t

def scale (a : ℤ) (s : List ℤ) := s.map (fun b => a*b)

def mul : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::s,t => add (scale a t) (0::mul s t)

def power (s : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k+1 => mul (power s k) s

def product : List (List ℤ) → List ℤ
  | [] => [1]
  | s::ss => mul s (product ss)

def mon (d : ℕ) := List.replicate d (0:ℤ) ++ [1]

theorem ev_add {R : Type*} [CommRing R] (x : R) (s t) : ev x (add s t) = ev x s + ev x t := by
  induction s generalizing t with
  | nil => simp [add,ev]
  | cons a s ih => cases t <;> simp [add,ev,ih] <;> ring

theorem ev_scale {R : Type*} [CommRing R] (x : R) (a : ℤ) (s) : ev x (scale a s) = (a:R)*ev x s := by
  induction s with
  | nil => simp [scale,ev]
  | cons b s ih => change (↑(a*b):R) + x*ev x (scale a s) = (a:R)*(_+_)
                   rw [Int.cast_mul,ih];ring

theorem ev_mul {R : Type*} [CommRing R] (x : R) (s t) : ev x (mul s t) = ev x s * ev x t := by
  induction s with
  | nil => simp [ev,mul]
  | cons a s ih => rw [mul,ev_add,ev_scale];simp [ev,ih];ring

theorem ev_power {R : Type*} [CommRing R] (x : R) (s k) : ev x (power s k) = ev x s ^ k := by
  induction k with
  | zero => simp [power,ev]
  | succ k ih => rw [power,ev_mul,ih,pow_succ]

theorem ev_product {R : Type*} [CommRing R] (x : R) (ss) :
    ev x (product ss) = (ss.map (ev x)).prod := by
  induction ss with
  | nil => simp [product,ev]
  | cons s ss ih => simp [product,ev_mul,ih]

theorem ev_mon {R : Type*} [CommRing R] (x : R) (k) : ev x (mon k) = x^k := by
  induction k with
  | zero => simp [mon,ev]
  | succ k ih => change (0:ℤ) + x * ev x (mon k) = _
                 simp [ih,pow_succ']

def zero (s : List ℤ) : Bool := s.all (· == 0)

theorem ev_zero {R : Type*} [CommRing R] (x : R) (s) (h : zero s = true) : ev x s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [zero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [ev,h.1,ih h.2]

theorem check_eq {R : Type*} [CommRing R] (x : R) (s t)
    (h : zero (add s (scale (-1) t)) = true) : ev x s = ev x t := by
  have := ev_zero x _ h
  rw [ev_add,ev_scale] at this
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using this)

def safe : List ℤ → Bool
  | [] => true
  | a::s => decide (0≤ev (8:ℤ) (a::s)) && safe s

theorem ev_lower (s) (h : safe s = true) {z : ℤ} (hz : 8 ≤ z) :
    0 ≤ ev (8:ℤ) s ∧ ev (8:ℤ) s ≤ ev z s := by
  induction s with
  | nil => simp [ev]
  | cons a s ih =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h0,ha⟩ := ih h.2
    refine ⟨h.1, ?_⟩
    simp only [ev, Int.cast_id]
    exact add_le_add_right (mul_le_mul hz ha h0 (by omega)) _

theorem cert_pos (s) (h : safe s = true) (h0 : 0<ev (8:ℤ) s) {z : ℤ} (hz : 8 ≤ z) :
    0<ev z s := h0.trans_le (ev_lower s h hz).2

end Erdos396.Horner
