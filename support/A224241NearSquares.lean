import Mathlib

/-!
# An infinite near-square family for OEIS A224241

Alex Ratushnyak asked in 2013 if infinitely many natural numbers `k` make
both `k² XOR (k+1)²` and `k² XOR (k+2)²` squares. For `X = 2^t ≥ 16`,
the first is an exact square for `k = 2X²−2X`. The second exceeds a square
by exactly three. The calculation below uses the digits in radix `X`.
-/

namespace A224241NearSquares

private theorem xor_block (t a b c d : ℕ) (hb : b < 2^t) (hd : d < 2^t) :
    (a*2^t+b) ^^^ (c*2^t+d) = (a ^^^ c)*2^t + (b ^^^ d) := by
  let L := (a*2^t+b) ^^^ (c*2^t+d)
  have pos : 0 < 2^t := by positivity
  have hm : L % 2^t = b ^^^ d := by
    simp [L, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd]
  have hh : L / 2^t = a ^^^ c := by
    rw [show L = _ by rfl, Nat.xor_div_two_pow,
      Nat.add_comm (a*2^t) b, Nat.add_comm (c*2^t) d, Nat.add_mul_div_right _ _ pos,
      Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd]
    simp
  have e := Nat.mod_add_div L (2^t)
  rw [hm, hh] at e
  change L = _
  simpa [Nat.mul_comm, Nat.add_comm] using e.symm

/-- The first XOR is a square and the second lies exactly three above a square. -/
theorem identities (t : ℕ) (ht : 4 ≤ t) :
    let X := 2^t
    let k := 2*X^2 - 2*X
    (k^2 ^^^ (k+1)^2) = (2*X-1)^2 ∧
      (k^2 ^^^ (k+2)^2) = (4*X-1)^2 + 3 := by
  let X := 2^t
  let k := 2*X^2 - 2*X
  let H := 4*X-8
  have Xbig : 16 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have ke : k+2*X=2*X^2 := by dsimp [k]; apply Nat.sub_add_cancel; nlinarith
  have He : H+8=4*X := by dsimp [H]; omega
  have sq0 : k^2 = ((H*X+4)*X+0)*X+0 := by
    zify at ke He ⊢
    linear_combination (k + (2*X^2-2*X)) * ke - X^3 * He
  have sq1 : (k+1)^2 = ((H*X+7)*X+(X-4))*X+1 := by
    zify [show 4 ≤ X by omega] at ke He ⊢
    linear_combination (k + (2*X^2-2*X)+2) * ke - X^3 * He
  have sq2 : (k+2)^2 = ((H*X+11)*X+(X-8))*X+4 := by
    zify [show 8 ≤ X by omega] at ke He ⊢
    linear_combination (k + (2*X^2-2*X)+4) * ke - X^3 * He
  change (k^2 ^^^ (k+1)^2) = (2*X-1)^2 ∧ (k^2 ^^^ (k+2)^2) = (4*X-1)^2+3
  rw [sq0, sq1, sq2]
  constructor
  · rw [xor_block t _ _ _ _ (by omega : 0 < X) (by omega : 1 < X),
      xor_block t _ _ _ _ (by omega : 0 < X) (by omega : X-4 < X),
      xor_block t _ _ _ _ (by omega : 4 < X) (by omega : 7 < X)]
    change (((H ^^^ H) * X + (4 ^^^ 7)) * X + (0 ^^^ (X-4))) * X + (0 ^^^ 1) = _
    simp only [Nat.xor_self, Nat.zero_mul, Nat.zero_add, Nat.zero_xor]
    change (3*X+(X-4))*X+1 = (2*X-1)^2
    zify [show 4 ≤ X by omega, show 1 ≤ 2*X by omega]
    ring
  · rw [xor_block t _ _ _ _ (by omega : 0 < X) (by omega : 4 < X),
      xor_block t _ _ _ _ (by omega : 0 < X) (by omega : X-8 < X),
      xor_block t _ _ _ _ (by omega : 4 < X) (by omega : 11 < X)]
    change (((H ^^^ H) * X + (4 ^^^ 11)) * X + (0 ^^^ (X-8))) * X + (0 ^^^ 4) = _
    simp only [Nat.xor_self, Nat.zero_mul, Nat.zero_add, Nat.zero_xor]
    change (15*X+(X-8))*X+4 = (4*X-1)^2+3
    zify [show 8 ≤ X by omega, show 1 ≤ 4*X by omega]
    ring

private theorem square_one_add_eight (b n : ℕ) : ∃ a : ℕ, a^2 ≡ 1+8*b [MOD 2^n] := by
  let M := 2^n
  have mp : 0 < M := by dsimp [M]; positivity
  let f (u : Fin M) : Fin M := ⟨(u.val+2*u.val^2)%M, Nat.mod_lt _ mp⟩
  have inj : Function.Injective f := by
    intro u v he
    have eq : u.val+2*u.val^2 ≡ v.val+2*v.val^2 [MOD M] := congrArg Fin.val he
    let c := 1+2*(u.val+v.val)
    have hc : Nat.Coprime M c := (show Nat.Coprime 2 c from Nat.coprime_two_left.mpr
      ⟨u.val+v.val, by dsimp [c]; omega⟩).pow_left n
    have hm : u.val*c ≡ v.val*c [MOD M] := by
      have e := eq.add_right (2*u.val*v.val)
      convert e using 1 <;> dsimp [c] <;> ring
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hc hm).eq_of_lt_of_lt u.isLt v.isLt)
  obtain ⟨u, eu⟩ := Finite.surjective_of_injective inj ⟨b%M, Nat.mod_lt _ mp⟩
  have eq : u.val+2*u.val^2 ≡ b [MOD M] := congrArg Fin.val eu
  refine ⟨1+4*u.val, ?_⟩
  have e := (eq.mul_left 8).add_left 1
  convert e using 1; ring

/-- Infinitely often, the first XOR is an exact square and the second exceeds a square
by three, is not an integer square, and is a square modulo every power of two. -/
theorem infinite_near_squares : Set.Infinite {k : ℕ |
    IsSquare (k^2 ^^^ (k+1)^2) ∧
    (∃ v : ℕ, (k^2 ^^^ (k+2)^2) = v^2+3) ∧ ¬IsSquare (k^2 ^^^ (k+2)^2) ∧
    ∀ n : ℕ, ∃ v : ℕ, v^2 ≡ (k^2 ^^^ (k+2)^2) [MOD 2^n]} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let X := 2^(B+4)
  let k := 2*X^2 - 2*X
  have Xbig : 16 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ B+4 by omega)
  have XB : B + 4 < X := Nat.lt_pow_self (by decide : 1 < 2)
  have e := identities (B+4) (by omega)
  change (k^2 ^^^ (k+1)^2) = (2*X-1)^2 ∧ (k^2 ^^^ (k+2)^2) = (4*X-1)^2+3 at e
  refine ⟨k, ?_, ?_⟩
  swap
  · dsimp [k]
    have h : 2*X+B < 2*X^2 := by nlinarith
    omega
  change IsSquare _ ∧ _
  rw [e.1, e.2]
  refine ⟨isSquare_iff_exists_sq _ |>.mpr ⟨_,rfl⟩, ⟨_,rfl⟩, ?_, ?_⟩
  · rintro ⟨v, he⟩
    have w : 4*X-1+1=4*X := by omega
    by_cases small : v ≤ 4*X-1
    · have := Nat.pow_le_pow_left small 2
      nlinarith only [this, he]
    · have := Nat.pow_le_pow_left (show 4*X-1+1 ≤ v by omega) 2
      nlinarith only [this, he, Nat.zero_le (4*X-1), show 2 ≤ 4*X-1 by omega]
  · intro n
    let z := 2^(B+2)
    have ez : X = 4*z := by
      dsimp [X,z]
      rw [show B+4=B+2+2 by omega, pow_add]
      ring
    obtain ⟨a,ha⟩ := square_one_add_eight (z*(2*X-1)) n
    refine ⟨2*a, ?_⟩
    have eh : (4*X-1)^2+3 = 4*(1+8*(z*(2*X-1))) := by
      rw [ez]
      have zp : 0 < z := by dsimp [z]; positivity
      zify [show 1 ≤ 4*(4*z) by omega, show 1 ≤ 2*(4*z) by omega]
      ring
    rw [eh, mul_pow]
    exact ha.mul_left 4

end A224241NearSquares
