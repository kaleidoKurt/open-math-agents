import IntervalDeficiency

/-! The base-p carry automaton, including incoming carries and padded words. -/
namespace Erdos396.DeficientWords
open Erdos396.IntervalDeficiency Finset

def out (p b d : ℕ) := if p ≤ 2*d+b then 1 else 0

def incoming (p b n : ℕ) := carries p n + if b=0 then 0 else (2*n+1).factorization p

private theorem factorial_balance (p b n : ℕ) (hb : b≤1) :
    incoming p b n + 2*n.factorial.factorization p = (2*n+b).factorial.factorization p := by
  have he : n.factorial*n.factorial*n.centralBinom=(2*n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial n n
  have hh := congrArg (fun k : ℕ => k.factorization p) he
  rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply] at hh
  interval_cases b
  · simp [incoming,carries]; omega
  · simp only [incoming,if_false,Nat.one_ne_zero,Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply,carries,Nat.succ_eq_add_one]
    omega

private theorem factorial_digit {p : ℕ} (hp : p.Prime) (m d : ℕ) (hd : d<p) :
    (p*m+d).factorial.factorization p = m.factorial.factorization p+m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,padicValNat_factorial_mul_add _ hd,
    padicValNat_factorial_mul]

theorem out_le_one (p b d : ℕ) : out p b d ≤ 1 := by simp [out]; split <;> omega

/-- Doubling the units digit and the incoming carry leaves exactly the indicated
outgoing carry at the next position. -/
theorem incoming_step {p : ℕ} (hp : p.Prime) (b m d : ℕ) (hb : b≤1) (hd : d<p) :
    incoming p b (p*m+d) = out p b d + incoming p (out p b d) m := by
  let s := (2*d+b)%p
  let t := out p b d
  have ht : t≤1 := out_le_one ..
  have hsmall : s<p := Nat.mod_lt _ hp.pos
  have hsplit : 2*d+b=p*t+s := by
    by_cases h : p≤2*d+b
    · simp only [t,out,if_pos h,mul_one,s]
      rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]; omega
    · simp [t,out,h,s,Nat.mod_eq_of_lt (by omega : 2*d+b<p)]
  have heq : 2*(p*m+d)+b=p*(2*m+t)+s := by nlinarith
  have h0 := factorial_balance p b (p*m+d) hb
  have h1 := factorial_balance p t m ht
  rw [heq, factorial_digit hp _ _ hsmall, factorial_digit hp _ _ hd] at h0
  change incoming p b (p*m+d) = t+incoming p t m
  omega

/-- A fixed-width word, least significant digit first, including leading zeros. -/
def word (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, n => (n%p)::word p j (n/p)

@[simp] theorem word_length (p j n : ℕ) : (word p j n).length=j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp [word,ih]

/-- Digit count plus carry count. -/
def cost (p b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::s => 1+out p b d + cost p (out p b d) s

theorem word_digit_lt {p j n d : ℕ} (hp : 0<p) (hd : d∈word p j n) : d<p := by
  induction j generalizing n with
  | zero => simp [word] at hd
  | succ j ih => rcases List.mem_cons.mp hd with rfl|h; exact Nat.mod_lt _ hp; exact ih h

theorem word_value {p j n : ℕ} (hp : 0<p) (hn : n<p^j) : Nat.ofDigits p (word p j n)=n := by
  induction j generalizing n with
  | zero => simp [word] at *; omega
  | succ j ih =>
    have hdiv : n/p<p^j := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using hn)
    simp [word,Nat.ofDigits,ih hdiv,Nat.mod_add_div]

theorem word_cost {p j n b : ℕ} (hp : p.Prime) (hb : b≤1) (hn : n<p^j) :
    cost p b (word p j n) = j + incoming p b n := by
  induction j generalizing n b with
  | zero =>
    have hz : n=0 := by simpa using hn
    subst n; simp [word,cost,incoming,carries]
  | succ j ih =>
    have hdiv : n/p<p^j := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hn)
    have h := incoming_step hp b (n/p) (n%p) hb (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at h
    simp only [word,cost,ih (out_le_one ..) hdiv]; omega

end Erdos396.DeficientWords
#print axioms Erdos396.DeficientWords.incoming_step
#print axioms Erdos396.DeficientWords.word_cost
