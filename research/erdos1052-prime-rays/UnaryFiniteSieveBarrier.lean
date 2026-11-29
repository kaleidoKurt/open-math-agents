import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Two infinite integer paths that pass any finite collection of odd-prime residue tests.
The parameter `negative` selects the fixed residue −2 or 1, respectively. -/
namespace UnaryFiniteSieveBarrier

private def orbit (a : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => 2^(u n)*orbit a u n-1

/-- For either phase and any odd modulus, all vertices stay in the prescribed unit
residue. The exponents grow from an arbitrary threshold and the first vertex is composite. -/
theorem integer_paths (M T : ℕ) (oddM : Odd M) (negative : Bool) :
    ∃ p u : ℕ → ℕ, StrictMono p ∧ StrictMono u ∧ ¬ (p 0).Prime ∧
      ∀ i, 2 < p i ∧ Odd (p i) ∧ (p i).Coprime M ∧ T ≤ u i ∧
        u i % 32760 = (if negative then 32759 else 1) ∧
        (p i : ZMod M) = (if negative then -2 else 1) ∧
        p (i+1)+1 = 2^(u i)*p i := by
  have mpos : 0 < M := oddM.pos
  let L := 32760 * M.totient
  have big : 32760 ≤ L := by
    have h := Nat.totient_pos.mpr mpos
    dsimp [L]
    omega
  let base (i : ℕ) := L*(T+i+2)
  have lower (i : ℕ) : T+i+2 ≤ base i :=
    Nat.le_mul_of_pos_left _ (by omega)
  have grow (i : ℕ) : base i+L = base (i+1) := by
    dsimp [base]
    ring
  let u (i : ℕ) := if negative then base i-1 else base i+1
  have lowerU (i : ℕ) : T ≤ u i ∧ 0 < u i := by
    dsimp [u]
    split <;> have := lower i <;> omega
  have monoU : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := grow i
    have hp := lower i
    dsimp only [u]
    split <;> omega
  have resU (i : ℕ) : u i % 32760 = (if negative then 32759 else 1) := by
    have hb : base i % 32760 = 0 := by simp [base,L,Nat.mul_assoc]
    have hp := lower i
    dsimp only [u]
    split <;> omega
  let v : ZMod M := if negative then -2 else 1
  have euler : (2:ZMod M)^M.totient = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient oddM.coprime_two_left)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h
  have period (i : ℕ) : (2:ZMod M)^(base i) = 1 := by
    dsimp [base,L]
    rw [Nat.mul_comm 32760 M.totient,Nat.mul_assoc,pow_mul,euler,one_pow]
  have fixed (i : ℕ) : (2:ZMod M)^(u i)*v=v+1 := by
    cases negative with
    | false => simp [u,v,pow_succ,period]; ring
    | true =>
      have hp : (2:ZMod M)^(base i-1)*2=1 := by
        rw [← pow_succ,show base i-1+1=base i by have := lower i;omega,period]
      change (2:ZMod M)^(base i-1)*(-2)=(-2)+1
      linear_combination -hp
  let a := 2*M+1
  let b := if negative then 5*M-2 else a
  have aBig : 2 < a := by dsimp [a];omega
  have bBig : 2 < b := by dsimp [b];split <;> omega
  have aOdd : Odd a := ⟨M,rfl⟩
  have bOdd : Odd b := by
    cases negative with
    | false => exact aOdd
    | true =>
      obtain ⟨j,hj⟩ := oddM
      exact ⟨5*j+1,by dsimp [b];omega⟩
  have aCast : (a:ZMod M)=1 := by simp [a]
  have bCast : (b:ZMod M)=v := by
    cases negative with
    | false => exact aCast
    | true =>
      change ((5*M-2:ℕ):ZMod M) = -2
      rw [Nat.cast_sub (by omega : 2 ≤ 5*M)]
      simp
  let p := orbit (a*b) u
  have size (i : ℕ) : 2 < p i := by
    induction i with
    | zero => change 2 < a*b; nlinarith
    | succ i ih =>
      change 2 < 2^(u i)*p i-1
      have h := Nat.pow_lt_pow_right (by decide : 1<2) (lowerU i).2
      simp only [pow_zero] at h
      have h' := Nat.mul_le_mul_right (p i) (show 2 ≤ 2^(u i) by omega)
      omega
  have step (i : ℕ) : p (i+1)+1=2^(u i)*p i := by
    change 2^(u i)*p i-1+1=_
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (by have := size i;omega))
  have monoP : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := Nat.pow_lt_pow_right (by decide : 1<2) (lowerU i).2
    simp only [pow_zero] at h
    have h' := Nat.mul_le_mul_right (p i) (show 2 ≤ 2^(u i) by omega)
    have := step i
    have := size i
    omega
  have oddP (i : ℕ) : Odd (p i) := by
    cases i with
    | zero => exact aOdd.mul bOdd
    | succ i =>
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (lowerU i).2.ne'
      have hs := step i
      rw [hj,pow_succ] at hs
      rw [Nat.odd_iff]
      have evenStep : p (i+1)+1=2*(2^j*p i) := by rw [hs]; ring
      omega
  have residue (i : ℕ) : (p i:ZMod M)=v := by
    induction i with
    | zero => change ((a*b:ℕ):ZMod M)=v; rw [Nat.cast_mul,aCast,bCast,one_mul]
    | succ i ih =>
      have eq := congrArg (fun k : ℕ => (k : ZMod M)) (step i)
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at eq
      rw [ih,fixed] at eq
      exact add_right_cancel eq
  have unit : IsUnit v := by
    cases negative with
    | false => exact isUnit_one
    | true => exact ((ZMod.isUnit_iff_coprime 2 M).mpr oddM.coprime_two_left).neg
  exact ⟨p,u,monoP,monoU,Nat.not_prime_mul (by omega : a≠1) (by omega : b≠1),
    fun i => ⟨size i,oddP i,(ZMod.isUnit_iff_coprime _ _).mp (residue i ▸ unit),
      (lowerU i).1,resU i,residue i,step i⟩⟩

#print axioms integer_paths
end UnaryFiniteSieveBarrier
