import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! A short version of Mathlib's Lucas primality test with modular powers
evaluated by repeated squaring inside the ordinary kernel. -/
namespace FourBinaryPratt

def power {m : ℕ} (b : ZMod m) : ℕ → ℕ → ZMod m
  | 0, _ => 1
  | fuel+1, k => (if k%2=0 then 1 else b) * power (b*b) fuel (k/2)

theorem power_eq {m : ℕ} (b : ZMod m) (fuel k : ℕ) (small : k<2^fuel) :
    power b fuel k = b^k := by
  induction fuel generalizing b k with
  | zero =>
    have : k=0 := by simpa using small
    simp [this,power]
  | succ f ih =>
    have half : k/2<2^f := by rw [pow_succ] at small; omega
    rw [power,ih _ _ half,←pow_two,←pow_mul]
    split_ifs with even
    · rw [one_mul,show 2*(k/2)=k by omega]
    · rw [←pow_succ',show 2*(k/2)+1=k by omega]

theorem prime {n g depth : ℕ} (F : List {p : ℕ // p.Prime})
    (small : n<2^depth) (fac : (F.map Subtype.val).prod=n-1)
    (p1 : power (g:ZMod n) depth (n-1)=1)
    (units : (F.all fun q => decide (power (g:ZMod n) depth ((n-1)/q.val)≠1))=true) :
    n.Prime := by
  refine lucas_primality n (g:ZMod n) ((power_eq _ _ _ (by omega)).symm.trans p1) ?_
  intro q hq hd
  rw [←fac] at hd
  obtain ⟨r,hr,d⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hr
  have eq := (Nat.prime_dvd_prime_iff_eq hq r.property).mp d
  subst q
  have hn := (List.all_eq_true.mp units r hm)
  rw [power_eq _ _ _ ((Nat.div_le_self _ _).trans_lt (by omega))] at hn
  exact of_decide_eq_true hn

end FourBinaryPratt
