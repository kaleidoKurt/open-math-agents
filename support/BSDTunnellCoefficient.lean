import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib

/-! Positive binary representations in the fixed plane of Tunnell's
congruent-number count (J. B. Tunnell, Invent. Math. 72 (1983), 323–334).
The proof uses the supplementary law for −2, a square-box pigeonhole
argument, and uniqueness from a determinant bound. -/

namespace BSDTunnellBinary

private theorem short_norm_multiple (p : ℕ) (hp : p.Prime)
    {r : ZMod p} (hr : r^2 = -2) :
    ∃ a b : ℤ, 0 < a^2+2*b^2 ∧ a^2+2*b^2 < 3*(p:ℤ) ∧ (p:ℤ) ∣ a^2+2*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  let N := p.sqrt
  let f (s : Fin (N+1) × Fin (N+1)) : ZMod p := (s.1.val : ZMod p) + r*s.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (N+1) × Fin (N+1)) := by
    simpa [N] using Nat.lt_succ_sqrt p
  obtain ⟨s,t,hne,hst⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let a : ℤ := s.1.val-t.1.val
  let b : ℤ := s.2.val-t.2.val
  have hn : N^2 < p := lt_of_le_of_ne (by simpa [N,pow_two] using Nat.sqrt_le p) (by
    intro he
    exact hp.prime.not_isSquare ⟨N, by simpa [pow_two] using he.symm⟩)
  have bound (x y : Fin (N+1)) : ((x.val:ℤ)-y.val)^2 ≤ (N:ℤ)^2 :=
    sq_le_sq' (by have := x.isLt; have := y.isLt; omega) (by have := x.isLt; omega)
  have ha := bound s.1 t.1
  have hb := bound s.2 t.2
  have h0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hh
    apply hne
    exact Prod.ext (Fin.ext (by dsimp [a] at hh; omega)) (Fin.ext (by dsimp [b] at hh; omega))
  have hmod : (a : ZMod p) = -r*(b : ZMod p) := by
    dsimp [f] at hst
    dsimp [a,b]
    push_cast
    linear_combination hst
  refine ⟨a,b,?_,?_,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  · rcases h0 with h | h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg a]
  · have hnp : (N:ℤ)^2 < (p:ℤ) := by exact_mod_cast hn
    change a^2 ≤ (N:ℤ)^2 at ha
    change b^2 ≤ (N:ℤ)^2 at hb
    linarith
  · push_cast
    rw [hmod,mul_pow,neg_sq,hr]
    ring

theorem exists_representation (p : ℕ) (hp : p.Prime) (h8 : p%8=3) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ 2*x^2+y^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr (Or.inr h8)
  obtain ⟨a,b,hpos,hlt,k,hk⟩ := short_norm_multiple p hp (show r^2 = -2 by simpa [pow_two] using hr.symm)
  have hp0 : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hk₁ : 0 < k := pos_of_mul_pos_right (hk ▸ hpos) hp0.le
  have hk₃ : k < 3 := lt_of_mul_lt_mul_left (a:=(p:ℤ)) (by linarith) hp0.le
  obtain ⟨x,y,he⟩ : ∃ x y : ℤ, 2*x^2+y^2 = p := by
    interval_cases k
    · exact ⟨b,a,by linarith⟩
    · have hev : Even a := by
        have hh : Even (a^2) := ⟨(p:ℤ)-b^2,by linarith⟩
        simpa [pow_two, Int.even_mul] using hh
      obtain ⟨c,hc⟩ := hev
      exact ⟨c,b,by rw [hc] at hk; nlinarith⟩
  have hn : 2*x.natAbs^2+y.natAbs^2 = p := by
    exact_mod_cast (show (2:ℤ)*(x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2=p by simpa [Int.natAbs_sq] using he)
  refine ⟨x.natAbs,y.natAbs,?_,?_,hn⟩
  · by_contra! hx
    have hx0 : x.natAbs=0 := by omega
    have hy : p=y.natAbs*y.natAbs := by simpa [hx0,pow_two] using hn.symm
    exact hp.prime.not_isSquare ⟨_,hy⟩
  · by_contra! hy
    have hy0 : y.natAbs=0 := by omega
    simp [hy0] at hn
    omega

theorem representation_unique {p a b c d : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (h₁ : 2*a^2+b^2=p) (h₂ : 2*c^2+d^2=p) :
    a=c ∧ b=d := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum : a*d+b*c < p := by
    zify at *
    nlinarith [sq_nonneg ((a:ℤ)-d),sq_nonneg ((b:ℤ)-c),sq_pos_of_pos ha,sq_pos_of_pos hc]
  have he₁ : 2*(a:ZMod p)^2+(b:ZMod p)^2=0 := by
    simpa using congrArg (fun x : ℕ ↦ (x:ZMod p)) h₁
  have he₂ : 2*(c:ZMod p)^2+(d:ZMod p)^2=0 := by
    simpa using congrArg (fun x : ℕ ↦ (x:ZMod p)) h₂
  have he : ((a*d:ℕ):ZMod p)^2 = ((b*c:ℕ):ZMod p)^2 := by
    push_cast
    linear_combination (a:ZMod p)^2*he₂ - (c:ZMod p)^2*he₁
  have hnon : 0<a*d+b*c := by positivity
  have heq : a*d = b*c := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
    · simpa only [ZMod.val_natCast_of_lt (show a*d<p by omega),
        ZMod.val_natCast_of_lt (show b*c<p by omega)] using congrArg ZMod.val h
    · have hz : ((a*d+b*c:ℕ):ZMod p)=0 := by push_cast at h ⊢; rw [h]; ring
      have h := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hsum,ZMod.val_zero] at h
      omega
  have hs : a^2*p = c^2*p := by
    calc
      a^2*p = 2*a^2*c^2 + (a*d)^2 := by rw [← h₂]; ring
      _ = 2*a^2*c^2 + (b*c)^2 := by rw [heq]
      _ = c^2*p := by rw [← h₁]; ring
  have hac : a=c := by nlinarith [Nat.eq_of_mul_eq_mul_right hp.pos hs]
  exact ⟨hac,by subst c; nlinarith⟩

/-- Every prime congruent to 3 modulo 8 has exactly one ordered, strictly
positive representation by the binary form 2x²+y². -/
theorem existsUnique_positive_pair (p : ℕ) (hp : p.Prime) (h8 : p%8=3) :
    ∃! q : ℕ×ℕ, 0<q.1 ∧ 0<q.2 ∧ 2*q.1^2+q.2^2=p := by
  obtain ⟨x,y,hx,hy,he⟩ := exists_representation p hp h8
  exact ⟨(x,y),⟨hx,hy,he⟩,fun ⟨a,b⟩ ⟨ha,hb,h⟩ ↦
    Prod.ext (representation_unique hp ha hb hx hy h he).1 (representation_unique hp ha hb hx hy h he).2⟩

end BSDTunnellBinary


namespace BSDTunnellCounts

private def Rep (n c : ℕ) := {m : ℤ × ℤ × ℤ //
  (n : ℤ) = 2*m.1^2 + m.2.1^2 + (c : ℤ)*m.2.2^2}

private def Pos (n c : ℕ) := {m : ℕ × ℕ × ℕ //
  0 < m.1 ∧ 0 < m.2.1 ∧ 0 < m.2.2 ∧ n = 2*m.1^2 + m.2.1^2 + c*m.2.2^2}

private def signed (b : Bool) (x : ℕ) : ℤ := if b then x else -(x : ℤ)
private def sign (x : ℤ) : Bool := decide (0 ≤ x)

private lemma signed_sq (b : Bool) (x : ℕ) : (signed b x)^2 = (x:ℤ)^2 := by
  cases b <;> simp [signed]

private lemma signed_abs (b : Bool) (x : ℕ) : (signed b x).natAbs = x := by
  cases b <;> simp [signed]

private lemma signed_sign (b : Bool) {x : ℕ} (hx : 0 < x) : sign (signed b x) = b := by
  cases b <;> simp [signed, sign, hx.ne']

private lemma recover (x : ℤ) : signed (sign x) x.natAbs = x := by
  by_cases h : 0 ≤ x
  · simp [signed, sign, h, abs_of_nonneg h]
  · simp [signed, sign, h, abs_of_neg (lt_of_not_ge h)]

private lemma signed_ne_zero (b : Bool) {x : ℕ} (hx : 0 < x) : signed b x ≠ 0 := by
  cases b <;> simp [signed,hx.ne']

private lemma finite_pos {n c : ℕ} (hc : 0 < c) : Finite (Pos n c) := by
  let B : Set (ℕ × ℕ × ℕ) := Set.Iic n ×ˢ (Set.Iic n ×ˢ Set.Iic n)
  have hB : B.Finite := (Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))
  apply Set.Finite.to_subtype (s := {m : ℕ×ℕ×ℕ | 0 < m.1 ∧ 0 < m.2.1 ∧ 0 < m.2.2 ∧
    n = 2*m.1^2 + m.2.1^2 + c*m.2.2^2})
  apply hB.subset
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz,e⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n
  change n = 2*x^2+y^2+c*z^2 at e
  have hcx : z^2 ≤ c*z^2 := Nat.le_mul_of_pos_left _ hc
  have hx' := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy' := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz' := Nat.le_self_pow (by decide : 2 ≠ 0) z
  omega

private lemma xy_nonzero {n c : ℕ} (hn : n%8=3) (hc : 4 ∣ c) {x y z : ℤ}
    (h : (n : ℤ) = 2*x^2+y^2+c*z^2) : x ≠ 0 ∧ y ≠ 0 := by
  have h3 : (n : ZMod 4) = 3 := by
    have h4 : n%4=3 := by omega
    rw [← ZMod.natCast_mod n 4, h4]; rfl
  have h0 : (c : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hc
  have hr : (n : ZMod 4) = 2*(x : ZMod 4)^2 + (y : ZMod 4)^2 + (c : ZMod 4)*(z : ZMod 4)^2 := by
    exact_mod_cast congrArg (fun a : ℤ ↦ (a : ZMod 4)) h
  rw [h0, h3] at hr
  have test : ∀ a b : ZMod 4, 3 = 2*a^2+b^2 → a ≠ 0 ∧ b ≠ 0 := by decide
  have hp := test (x : ZMod 4) (y : ZMod 4) (by simpa using hr)
  exact ⟨fun hz ↦ hp.1 (by simp [hz]), fun hz ↦ hp.2 (by simp [hz])⟩

private lemma magnitude_eq {n c : ℕ} {x y z : ℤ} (h : (n : ℤ) = 2*x^2+y^2+c*z^2) :
    n = 2*x.natAbs^2+y.natAbs^2+c*z.natAbs^2 := by
  have h' : (n : ℤ) = 2*(x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+c*(z.natAbs:ℤ)^2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  exact_mod_cast h'

private abbrev Codes (n c : ℕ) := (Bool × Bool) ⊕ ((Bool × Bool × Bool) × Pos n c)

private def encode {n c X Y : ℕ} (hXY : 2*X^2+Y^2=n) : Codes n c → Rep n c
  | .inl (a,b) => ⟨(signed a X, signed b Y, 0), by
      change (n : ℤ) = 2*(signed a X)^2 + (signed b Y)^2 + c*0^2
      simp only [signed_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact_mod_cast hXY.symm⟩
  | .inr ((a,b,d),⟨(x,y,z),h⟩) => ⟨(signed a x,signed b y,signed d z), by
      change (n : ℤ) = 2*(signed a x)^2+(signed b y)^2+c*(signed d z)^2
      simp only [signed_sq]
      exact_mod_cast h.2.2.2⟩

private def decode {n c : ℕ} (hn : n%8=3) (hc : 4 ∣ c) (r : Rep n c) : Codes n c :=
  let x := r.val.1
  let y := r.val.2.1
  let z := r.val.2.2
  if hz : z=0 then .inl (sign x,sign y)
  else .inr ((sign x,sign y,sign z),⟨(x.natAbs,y.natAbs,z.natAbs),
    Int.natAbs_pos.mpr (xy_nonzero hn hc r.property).1,
    Int.natAbs_pos.mpr (xy_nonzero hn hc r.property).2,
    Int.natAbs_pos.mpr hz,magnitude_eq r.property⟩)

private lemma left_inverse {n c X Y : ℕ} (hn : n%8=3) (hc : 4 ∣ c) (hX : 0<X) (hY : 0<Y)
    (hXY : 2*X^2+Y^2=n) : Function.LeftInverse (decode hn hc) (encode hXY) := by
  rintro (⟨a,b⟩ | ⟨⟨a,b,d⟩,⟨⟨x,y,z⟩,hx,hy,hz,he⟩⟩)
  · simp [decode,encode,signed_sign a hX,signed_sign b hY]
  · simp [decode,encode,signed_ne_zero d hz,signed_sign a hx,signed_sign b hy,signed_sign d hz,
      signed_abs]

private lemma right_inverse {n c X Y : ℕ} (hn : n%8=3) (hc : 4 ∣ c) (hXY : 2*X^2+Y^2=n)
    (h_unique : ∀ m : ℕ × ℕ, 0 < m.1 ∧ 0 < m.2 ∧ 2 * m.1^2 + m.2^2 = n → m = (X,Y)) :
    Function.RightInverse (decode hn hc) (encode hXY) := by
  rintro ⟨⟨x,y,z⟩,he⟩
  change (n : ℤ) = 2*x^2+y^2+c*z^2 at he
  by_cases hz : z=0
  · subst z
    have hn' := magnitude_eq he
    have hne := xy_nonzero hn hc he
    have h := h_unique (x.natAbs,y.natAbs)
      ⟨Int.natAbs_pos.mpr hne.1,Int.natAbs_pos.mpr hne.2, by simpa using hn'.symm⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    apply Subtype.ext
    simp [decode,encode,recover]
  · apply Subtype.ext
    simp [decode,encode,hz,recover]

private theorem card_form {p c : ℕ} (hp : p.Prime) (h8 : p%8=3) (hc : 4 ∣ c) (hc0 : 0<c) :
    ∃ k : ℕ, Nat.card (Rep p c) = 4+8*k := by
  obtain ⟨⟨X,Y⟩,⟨hX,hY,hXY⟩,hu⟩ := BSDTunnellBinary.existsUnique_positive_pair p hp h8
  let e : Codes p c ≃ Rep p c := ⟨encode hXY,decode h8 hc,left_inverse h8 hc hX hY hXY,
    right_inverse h8 hc hXY hu⟩
  have := finite_pos (n := p) hc0
  refine ⟨Nat.card (Pos p c), ?_⟩
  rw [← Nat.card_congr e]
  simp [Codes, Nat.card_prod]

/-- The difference of Tunnell's two registered odd-index representation counts
is 4 modulo 8 for every prime equal to 3 modulo 8. -/
theorem tunnell_coefficient {p : ℕ} (hp : p.Prime) (h8 : p%8=3) :
    (2*((CongruentNumber.A p).ncard : ℤ) - (CongruentNumber.B p).ncard) % 8 = 4 := by
  obtain ⟨k,hk⟩ := card_form (c := 32) hp h8 (by decide) (by decide)
  obtain ⟨j,hj⟩ := card_form (c := 8) hp h8 (by decide) (by decide)
  change Nat.card (CongruentNumber.A p) = _ at hk
  change Nat.card (CongruentNumber.B p) = _ at hj
  rw [Nat.card_coe_set_eq] at hk hj
  omega

end BSDTunnellCounts
