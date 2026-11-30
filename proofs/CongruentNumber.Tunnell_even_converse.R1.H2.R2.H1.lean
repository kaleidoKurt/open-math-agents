import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
import Mathlib

/-! The obstruction in the even Tunnell counts at n = 2p for primes p = 5 mod 8.
The binary fixed plane is Fermat's two-square representation with prescribed
parity. The remaining representations have sign orbits of size eight.
The sign-orbit argument is adapted from our odd Tunnell coefficient proof. -/

namespace BSDEvenTunnellBinary

theorem exists_representation (p : ℕ) (hp : p.Prime) (h8 : p%8=5) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ 4*x^2+y^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,he⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have modSq (k : ℕ) : k^2%2 = k%2 := by
    calc
      k^2%2 = (k%2*(k%2))%2 := by simpa only [pow_two] using Nat.mul_mod k k 2
      _ = k%2 := by rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  have hex : ∃ x y : ℕ, 4*x^2+y^2=p := by
    have hmod := congrArg (fun q : ℕ ↦ q%2) he
    change (a^2+b^2)%2=p%2 at hmod
    rw [Nat.add_mod, modSq, modSq] at hmod
    have hab : a%2=0 ∨ b%2=0 := by omega
    rcases hab with ha | hb
    · obtain ⟨x,hx⟩ := Nat.dvd_of_mod_eq_zero ha
      exact ⟨x,b,by rw [hx] at he; nlinarith⟩
    · obtain ⟨x,hx⟩ := Nat.dvd_of_mod_eq_zero hb
      exact ⟨x,a,by rw [hx] at he; nlinarith⟩
  obtain ⟨x,y,hxy⟩ := hex
  refine ⟨x,y,?_,?_,hxy⟩
  · by_contra! hz
    have hz' : x=0 := by omega
    exact hp.prime.not_isSquare ⟨y,by simpa [hz', pow_two] using hxy.symm⟩
  · by_contra! hz
    have hz' : y=0 := by omega
    have h4 : 4 ∣ p := ⟨x^2,by simpa [hz'] using hxy.symm⟩
    omega

theorem representation_unique {p a b c d : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (h₁ : 4*a^2+b^2=p) (h₂ : 4*c^2+d^2=p) :
    a=c ∧ b=d := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum : a*d+b*c < p := by
    zify at *
    nlinarith [sq_nonneg ((a:ℤ)-d),sq_nonneg ((b:ℤ)-c),sq_pos_of_pos ha,sq_pos_of_pos hc]
  have he₁ : 4*(a:ZMod p)^2+(b:ZMod p)^2=0 := by
    simpa using congrArg (fun x : ℕ ↦ (x:ZMod p)) h₁
  have he₂ : 4*(c:ZMod p)^2+(d:ZMod p)^2=0 := by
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
      a^2*p = 4*a^2*c^2 + (a*d)^2 := by rw [← h₂]; ring
      _ = 4*a^2*c^2 + (b*c)^2 := by rw [heq]
      _ = c^2*p := by rw [← h₁]; ring
  have hac : a=c := by nlinarith [Nat.eq_of_mul_eq_mul_right hp.pos hs]
  exact ⟨hac,by subst c; nlinarith⟩

/-- Every prime congruent to 5 modulo 8 has exactly one ordered, strictly
positive representation by the binary form 4x²+y². -/
theorem existsUnique_positive_pair (p : ℕ) (hp : p.Prime) (h8 : p%8=5) :
    ∃! q : ℕ×ℕ, 0<q.1 ∧ 0<q.2 ∧ 4*q.1^2+q.2^2=p := by
  obtain ⟨x,y,hx,hy,he⟩ := exists_representation p hp h8
  exact ⟨(x,y),⟨hx,hy,he⟩,fun ⟨a,b⟩ ⟨ha,hb,h⟩ ↦
    Prod.ext (representation_unique hp ha hb hx hy h he).1 (representation_unique hp ha hb hx hy h he).2⟩

end BSDEvenTunnellBinary

namespace BSDEvenTunnellCounts

private def Rep (n c : ℕ) := {m : ℤ × ℤ × ℤ //
  (n : ℤ) = 4*m.1^2 + m.2.1^2 + (c : ℤ)*m.2.2^2}

private def Pos (n c : ℕ) := {m : ℕ × ℕ × ℕ //
  0 < m.1 ∧ 0 < m.2.1 ∧ 0 < m.2.2 ∧ n = 4*m.1^2 + m.2.1^2 + c*m.2.2^2}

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
    n = 4*m.1^2 + m.2.1^2 + c*m.2.2^2})
  apply hB.subset
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz,e⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n
  change n = 4*x^2+y^2+c*z^2 at e
  have hcx : z^2 ≤ c*z^2 := Nat.le_mul_of_pos_left _ hc
  have hx' := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy' := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz' := Nat.le_self_pow (by decide : 2 ≠ 0) z
  omega

private lemma xy_nonzero {n c : ℕ} (hn : n%8=5) (hc : 8 ∣ c) {x y z : ℤ}
    (h : (n : ℤ) = 4*x^2+y^2+c*z^2) : x ≠ 0 ∧ y ≠ 0 := by
  have h5 : (n : ZMod 8) = 5 := by rw [← ZMod.natCast_mod n 8, hn]; rfl
  have h0 : (c : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hc
  have hr : (n : ZMod 8) = 4*(x : ZMod 8)^2 + (y : ZMod 8)^2 + (c : ZMod 8)*(z : ZMod 8)^2 := by
    exact_mod_cast congrArg (fun a : ℤ ↦ (a : ZMod 8)) h
  rw [h0,h5] at hr
  have test : ∀ a b : ZMod 8, 5 = 4*a^2+b^2 → a ≠ 0 ∧ b ≠ 0 := by decide
  have hp := test (x : ZMod 8) (y : ZMod 8) (by simpa using hr)
  exact ⟨fun hz ↦ hp.1 (by simp [hz]), fun hz ↦ hp.2 (by simp [hz])⟩

private lemma magnitude_eq {n c : ℕ} {x y z : ℤ} (h : (n : ℤ) = 4*x^2+y^2+c*z^2) :
    n = 4*x.natAbs^2+y.natAbs^2+c*z.natAbs^2 := by
  have h' : (n : ℤ) = 4*(x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+c*(z.natAbs:ℤ)^2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  exact_mod_cast h'

private abbrev Codes (n c : ℕ) := (Bool × Bool) ⊕ ((Bool × Bool × Bool) × Pos n c)

private def encode {n c X Y : ℕ} (hXY : 4*X^2+Y^2=n) : Codes n c → Rep n c
  | .inl (a,b) => ⟨(signed a X, signed b Y, 0), by
      change (n : ℤ) = 4*(signed a X)^2 + (signed b Y)^2 + c*0^2
      simp only [signed_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact_mod_cast hXY.symm⟩
  | .inr ((a,b,d),⟨(x,y,z),h⟩) => ⟨(signed a x,signed b y,signed d z), by
      change (n : ℤ) = 4*(signed a x)^2+(signed b y)^2+c*(signed d z)^2
      simp only [signed_sq]
      exact_mod_cast h.2.2.2⟩

private def decode {n c : ℕ} (hn : n%8=5) (hc : 8 ∣ c) (r : Rep n c) : Codes n c :=
  let x := r.val.1
  let y := r.val.2.1
  let z := r.val.2.2
  if hz : z=0 then .inl (sign x,sign y)
  else .inr ((sign x,sign y,sign z),⟨(x.natAbs,y.natAbs,z.natAbs),
    Int.natAbs_pos.mpr (xy_nonzero hn hc r.property).1,
    Int.natAbs_pos.mpr (xy_nonzero hn hc r.property).2,
    Int.natAbs_pos.mpr hz,magnitude_eq r.property⟩)

private lemma left_inverse {n c X Y : ℕ} (hn : n%8=5) (hc : 8 ∣ c) (hX : 0<X) (hY : 0<Y)
    (hXY : 4*X^2+Y^2=n) : Function.LeftInverse (decode hn hc) (encode hXY) := by
  rintro (⟨a,b⟩ | ⟨⟨a,b,d⟩,⟨⟨x,y,z⟩,hx,hy,hz,he⟩⟩)
  · simp [decode,encode,signed_sign a hX,signed_sign b hY]
  · simp [decode,encode,signed_ne_zero d hz,signed_sign a hx,signed_sign b hy,signed_sign d hz,
      signed_abs]

private lemma right_inverse {n c X Y : ℕ} (hn : n%8=5) (hc : 8 ∣ c) (hXY : 4*X^2+Y^2=n)
    (h_unique : ∀ m : ℕ × ℕ, 0 < m.1 ∧ 0 < m.2 ∧ 4 * m.1^2 + m.2^2 = n → m = (X,Y)) :
    Function.RightInverse (decode hn hc) (encode hXY) := by
  rintro ⟨⟨x,y,z⟩,he⟩
  change (n : ℤ) = 4*x^2+y^2+c*z^2 at he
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

private theorem card_form {p c : ℕ} (hp : p.Prime) (h8 : p%8=5) (hc : 8 ∣ c) (hc0 : 0<c) :
    ∃ k : ℕ, Nat.card (Rep p c) = 4+8*k := by
  obtain ⟨⟨X,Y⟩,⟨hX,hY,hXY⟩,hu⟩ := BSDEvenTunnellBinary.existsUnique_positive_pair p hp h8
  let e : Codes p c ≃ Rep p c := ⟨encode hXY,decode h8 hc,left_inverse h8 hc hX hY hXY,
    right_inverse h8 hc hXY hu⟩
  have := finite_pos (n := p) hc0
  refine ⟨Nat.card (Pos p c), ?_⟩
  rw [← Nat.card_congr e]
  simp [Codes, Nat.card_prod]


private lemma rescale_C (p : ℕ) : CongruentNumber.C (2*p) =
    {m : ℤ × ℤ × ℤ | (p:ℤ) = 4*m.1^2 + m.2.1^2 + (32:ℤ)*m.2.2^2} := by
  ext ⟨x,y,z⟩
  change ((2*p:ℕ):ℤ) = 8*x^2+2*y^2+64*z^2 ↔ (p:ℤ) = 4*x^2+y^2+32*z^2
  push_cast
  constructor <;> intro h <;> linarith

private lemma rescale_D (p : ℕ) : CongruentNumber.D (2*p) =
    {m : ℤ × ℤ × ℤ | (p:ℤ) = 4*m.1^2 + m.2.1^2 + (8:ℤ)*m.2.2^2} := by
  ext ⟨x,y,z⟩
  change ((2*p:ℕ):ℤ) = 8*x^2+2*y^2+16*z^2 ↔ (p:ℤ) = 4*x^2+y^2+8*z^2
  push_cast
  constructor <;> intro h <;> linarith

/-- The signed difference of the registered even Tunnell counts is four
modulo eight for every index twice a prime congruent to five modulo eight. -/
theorem tunnell_coefficient {p : ℕ} (hp : p.Prime) (h8 : p%8=5) :
    (2*((CongruentNumber.C (2*p)).ncard : ℤ) - (CongruentNumber.D (2*p)).ncard) % 8 = 4 := by
  obtain ⟨k,hk⟩ := card_form (c := 32) hp h8 (by decide) (by decide)
  obtain ⟨j,hj⟩ := card_form (c := 8) hp h8 (by decide) (by decide)
  have hC : (CongruentNumber.C (2*p)).ncard = 4+8*k := by
    rw [rescale_C, ← Nat.card_coe_set_eq]; exact hk
  have hD : (CongruentNumber.D (2*p)).ncard = 4+8*j := by
    rw [rescale_D, ← Nat.card_coe_set_eq]; exact hj
  omega

theorem counts_ne {p : ℕ} (hp : p.Prime) (h8 : p%8=5) :
    2*(CongruentNumber.C (2*p)).ncard ≠ (CongruentNumber.D (2*p)).ncard := by
  have := tunnell_coefficient hp h8
  omega

end BSDEvenTunnellCounts

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H1 := by
  intro p hp h8
  exact BSDEvenTunnellCounts.tunnell_coefficient hp h8
