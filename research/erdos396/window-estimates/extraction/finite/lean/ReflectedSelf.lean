import TopWindow
import Aligned727

/-! Exact finite tests for individual self-dividing sites near an odd half-period. -/
namespace Erdos396.ReflectedSelf
open Finset Erdos396.AnchorCrossing Erdos396.TopWindow

private theorem carry_step (p n : ℕ) :
    (n+1).factorization p + carries p (n+1) =
    (2:ℕ).factorization p+(2*n+1).factorization p+carries p n := by
  have h := congrArg (fun z : ℕ => z.factorization p) (Nat.succ_mul_centralBinom_succ n)
  simpa only [carries,Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (show 2*(2*n+1)≠0 by positivity) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) (Nat.succ_ne_zero _),Finsupp.add_apply] using h

/-- Finite reflection around m≡−1/2 mod p^e. Both the demand and the carried
supply at m−b are exact, with no limiting subsequence. -/
theorem reflected_pair {p m e : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hm : p^e ∣ 2*m+1) (b : ℕ) (hsep : 2*b+1 < p^e) :
    (m-b).factorization p = (2*b+1).factorization p ∧
      carries p (m-b) = carries p m+carries p b := by
  have hpow := Nat.le_of_dvd (by omega : 0 < 2*m+1) hm
  have h2 : (2:ℕ).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have dbl (t : ℕ) (ht : t ≠ 0) : (2*t).factorization p=t.factorization p := by
    rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) ht,Finsupp.add_apply,h2,zero_add]
  have demand (u : ℕ) (hu : 2*u+1 < p^e) : (m-u).factorization p=(2*u+1).factorization p := by
    have h := Erdos727.Aligned.reflected_valuation hp (by omega) hm (by omega : 0<2*u+1) hu
    rwa [show 2*m+1-(2*u+1)=2*(m-u) by omega,dbl _ (by omega)] at h
  refine ⟨demand b hsep,?_⟩
  induction b with
  | zero => simp [carries]
  | succ b ih =>
    have hprev := ih (by omega)
    let z := m-(b+1)
    have hz : z+1=m-b := by dsimp [z]; omega
    have hn := carry_step p z
    rw [hz,demand b (by omega),hprev,h2,zero_add] at hn
    have hr := Erdos727.Aligned.reflected_valuation hp (by omega) hm
      (by omega : 0 < 2*(b+1)) (by omega : 2*(b+1)<p^e)
    rw [show 2*m+1-2*(b+1)=2*z+1 by dsimp [z]; omega,dbl _ (by omega)] at hr
    rw [hr] at hn
    have hb := carry_step p b
    rw [h2,zero_add] at hb
    change carries p z=_
    omega

/-- Only finitely many b and prime divisors of 2b+1 are tested. -/
def LocalPass (n j : ℕ) (E : ℕ → ℕ) : Prop :=
  ∀ b ∈ range j, ∀ p ∈ (2*b+1).primeFactors,
    p^(E p) ∣ 2*(n-j+b)+1 →
    (2*b+1).factorization p ≤ carries p (n-j+b)+carries p b

/-- Any exponent above the reflection radius and at most the available factorial
budget gives an exact finite local test for the shifted site. -/
theorem site_iff_local {L M n j : ℕ} (hwidth : Width L M) (hn : M ≤ n) (hj : j < L)
    (hw : n.descFactorial M ∣ n.centralBinom) (E : ℕ → ℕ)
    (hE : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 2*j-1 →
      Nat.log p (2*j-1) < E p ∧ E p ≤ 1+(M-1-j).factorial.factorization p+j.factorial.factorization p) :
    n-j ∣ (n-j).centralBinom ↔ LocalPass n j E := by
  let x := n-j
  have hleft : n-M < x := by have h:=hwidth.1; dsimp [x]; omega
  have htop : x ≤ n := Nat.sub_le ..
  have hnx : n-x=j := Nat.sub_sub_self (by have h:=hwidth.1; omega)
  have hx0 : x ≠ 0 := by omega
  constructor
  · intro hsite b hb p hmem hd
    have hbj := mem_range.mp hb
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hmem
    have ho : p≠2 := by rintro rfl; omega
    have hpmax := Nat.le_of_dvd (by omega : 0<2*b+1) hpd
    have hsep := Nat.lt_pow_of_log_lt hp.one_lt (hE p hp ho (by omega)).1
    have href := reflected_pair hp ho hd b (by omega)
    rw [Nat.add_sub_cancel] at href
    rw [←href.1,←href.2]
    exact (Nat.factorization_le_iff_dvd hx0 (Nat.centralBinom_ne_zero _)).mpr hsite p
  · intro hpass
    by_contra hsite
    obtain ⟨p,_,hp,ho,hdef,_,_,_⟩ := failed_top_site hwidth hn hj hw hsite
    obtain ⟨y,hxy,hyn,hy,_,hpd,hmax⟩ := all_deficiencies_anchor hp ho hn hleft htop hw hdef
    change p^(1+(M-1-(n-x)).factorial.factorization p+(n-x).factorial.factorization p) ∣ 2*y-1 at hy
    rw [hnx] at hy hmax
    let b := y-x-1
    have hbj : b < j := by dsimp [b]; omega
    have hyb : x+b+1=y := by dsimp [b]; omega
    have hoff : 2*(y-x)-1 = 2*b+1 := by dsimp [b]; omega
    rw [hoff] at hpd
    have hm : p^(E p) ∣ 2*(n-j+b)+1 := by
      have he := (Nat.pow_dvd_pow p (hE p hp ho hmax).2).trans hy
      change p^(E p) ∣ 2*(x+b)+1
      rwa [show 2*(x+b)+1=2*y-1 by omega]
    have hs := hpass b (mem_range.mpr hbj) p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩) hm
    have hsep := Nat.lt_pow_of_log_lt hp.one_lt (hE p hp ho hmax).1
    have href := reflected_pair hp ho hm b (by omega)
    rw [Nat.add_sub_cancel] at href
    rw [←href.1,←href.2] at hs
    exact (Nat.not_le_of_gt hdef) hs

/-- The smallest exponent that is independent of the unused descending width. -/
theorem site_iff_fixed_test {L M n j : ℕ} (hwidth : Width L M) (hn : M ≤ n) (hj : j < L)
    (hw : n.descFactorial M ∣ n.centralBinom) :
    n-j ∣ (n-j).centralBinom ↔ LocalPass n j (fun p => Nat.log p (2*j-1)+1) := by
  apply site_iff_local hwidth hn hj hw
  intro p hp ho hmax
  have hfl := hwidth.2.2 p hp ho (by omega)
  have hpun := punctured_flanks (j:=j) (l:=M-1-j) hp (by omega)
    (by have := hp.two_le; omega)
  exact ⟨by omega,by omega⟩

/-- An exact finite menu for any three consecutive shifted endpoints. -/
theorem three_iff_local {T M n j : ℕ} (hwidth : Width T M) (hn : M ≤ n) (hj : j+3 ≤ T)
    (hw : n.descFactorial M ∣ n.centralBinom) :
    (∀ i < 3, n-(j+i) ∣ (n-(j+i)).centralBinom) ↔
      ∀ i < 3, LocalPass n (j+i) (fun p => Nat.log p (2*(j+i)-1)+1) := by
  constructor
  · intro h i hi
    exact (site_iff_fixed_test hwidth hn (by omega : j+i<T) hw).mp (h i hi)
  · intro h i hi
    exact (site_iff_fixed_test hwidth hn (by omega : j+i<T) hw).mpr (h i hi)

end Erdos396.ReflectedSelf
#print axioms Erdos396.ReflectedSelf.reflected_pair
#print axioms Erdos396.ReflectedSelf.site_iff_local
#print axioms Erdos396.ReflectedSelf.three_iff_local
