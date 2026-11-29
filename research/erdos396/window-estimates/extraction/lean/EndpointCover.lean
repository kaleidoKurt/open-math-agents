import AnchorCrossing
import PrimeWidth

/-! A finite carry obstruction in any descending window missing a shorter run. -/
namespace Erdos396.Progression
open Finset Erdos396.AnchorCrossing

private theorem equal_nearby_multiples {q x y : ℕ} (hx : q ∣ x) (hy : q ∣ y)
    (hxy : x < y+q) (hyx : y < x+q) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have hq := Nat.le_of_dvd (by omega : 0 < y-x) (Nat.dvd_sub hy hx)
    omega
  · exact h
  · have hq := Nat.le_of_dvd (by omega : 0 < x-y) (Nat.dvd_sub hx hy)
    omega

/-- With more disjoint short blocks than possible exceptional primes, some
failed site has fewer than M carries at a prime at most 2M. -/
theorem low_carry_of_no_run {L M n : ℕ} (hM : 6 ≤ M)
    (hπ : (2*M).primeCounting < M/L) (hmn : M ≤ n)
    (hd : n.descFactorial M ∣ n.centralBinom)
    (hmissing : ¬ ∃ a, n-M ≤ a ∧ a+L ≤ n ∧ ∀ i < L, a+i+1 ∣ (a+i+1).centralBinom) :
    ∃ j < M, ∃ p ≤ 2*M, p.Prime ∧ (n-j).centralBinom.factorization p < M := by
  classical
  let A := n-M
  have partition (t : Fin (M/L)) :
      ∃ x p : ℕ, A+t.val*L < x ∧ x ≤ A+(t.val+1)*L ∧ x ≤ n ∧
        p.Prime ∧ p ≤ 2*M ∧ x.centralBinom.factorization p < x.factorization p := by
    have hmul := (Nat.mul_le_mul_right L (Nat.succ_le_of_lt t.isLt)).trans
      (Nat.div_mul_le_self M L)
    change (t.val+1)*L ≤ M at hmul
    have hend : A+(t.val+1)*L ≤ n := by dsimp [A]; omega
    have hstart : ¬ ∀ i < L, A+t.val*L+i+1 ∣ (A+t.val*L+i+1).centralBinom := by
      intro h
      apply hmissing
      refine ⟨A+t.val*L, by dsimp [A]; omega, ?_, h⟩
      simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using hend
    push Not at hstart
    obtain ⟨i, hi, hbad⟩ := hstart
    let x := A+t.val*L+i+1
    have hleft : A+t.val*L < x := by dsimp [x]; omega
    have hright : x ≤ A+(t.val+1)*L := by dsimp [x]; rw [Nat.add_mul,one_mul]; omega
    have hdomain : n-M < x := by change A < x; omega
    obtain ⟨p, _, hp, _, hval, _, _, _, _, _, hpmax⟩ :=
      failed_site_anchor hM hmn hdomain (hright.trans hend) hd hbad
    exact ⟨x,p,hleft,hright,hright.trans hend,hp,by omega,hval⟩
  choose x p left right top prime small bad using partition
  by_contra! hnone
  have divisor (t : Fin (M/L)) : p t ^ M ∣ x t := by
    have jlt : n-x t < M := by have h := left t; dsimp [A] at h; omega
    have heq : n-(n-x t) = x t := by have h := top t; omega
    have hval := hnone (n-x t) jlt (p t) (small t) (prime t)
    rw [heq] at hval
    exact ((prime t).pow_dvd_iff_le_factorization (by have h := left t; omega)).mpr
      (hval.trans (bad t).le)
  let f (t : Fin (M/L)) : ↥(Nat.primesLE (2*M)) :=
    ⟨p t, Nat.mem_primesLE.mpr ⟨small t, prime t⟩⟩
  have injective : Function.Injective f := by
    intro s t he
    have hp : p s = p t := congrArg Subtype.val he
    have hd₁ := divisor s
    have hd₂ := divisor t
    rw [←hp] at hd₂
    have hq : M < p s ^ M := Nat.lt_pow_self (prime s).one_lt
    have hs := left s
    have ht := left t
    have hsn := top s
    have htn := top t
    have hx : x s = x t := equal_nearby_multiples hd₁ hd₂ (by dsimp [A] at *; omega)
      (by dsimp [A] at *; omega)
    apply Fin.ext
    rcases lt_trichotomy s.val t.val with h|h|h
    · have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
      change (s.val+1)*L ≤ t.val*L at hl
      have hr := right s
      omega
    · exact h
    · have hl := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
      change (t.val+1)*L ≤ s.val*L at hl
      have hr := right t
      omega
  have hcard := Fintype.card_le_of_injective f injective
  rw [Fintype.card_fin, Fintype.card_coe, Nat.primesLE_card_eq_primeCounting] at hcard
  omega

/-- A missing shorter run among long descending witnesses has a finite cover
by bounded carry counts at shifted positions. The width and the prime bound
depend only on the required run length. -/
theorem finite_carry_cover (L : ℕ) (hL : 0 < L) :
    ∃ M T : ℕ, L ≤ M ∧ ∀ n ≥ M, n.descFactorial M ∣ n.centralBinom →
      (¬ ∃ a, n-M ≤ a ∧ a+L ≤ n ∧ ∀ i < L, a+i+1 ∣ (a+i+1).centralBinom) →
        ∃ j < M, ∃ p ≤ T, p.Prime ∧ (n-j).centralBinom.factorization p < M := by
  obtain ⟨M,hLM,hM,hπ⟩ := exists_width L hL
  exact ⟨M,2*M,hLM,fun _ hn hd hb => low_carry_of_no_run hM hπ hn hd hb⟩

end Erdos396.Progression

#print axioms Erdos396.Progression.low_carry_of_no_run
#print axioms Erdos396.Progression.finite_carry_cover
