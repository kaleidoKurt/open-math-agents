import RelativeWindow
import AnchorCrossing

/-! Uniform extraction of the top consecutive self-dividing sites in a
genuine descending window. A protected block of digits handles all offsets,
and the required length of the progression is independent of its step. -/
namespace Erdos396.TopWindow
open Finset Erdos396.AnchorCrossing Erdos396.Relative

private theorem floor_le_factorial_order {p K : ℕ} (hp : p.Prime) : K/p ≤ K.factorial.factorization p := by
  let b := Nat.log p K + 2
  have hlog : Nat.log p K < b := by dsimp [b]; omega
  rw [Nat.factorization_factorial hp hlog]
  have h1 : 1 ∈ Ico 1 b := mem_Ico.mpr ⟨le_rfl,by dsimp [b]; omega⟩
  simpa using (single_le_sum (fun j _ => Nat.zero_le (K/p^j)) h1)

private theorem double_le_pow {p : ℕ} (hp : 2 ≤ p) (t : ℕ) : 2*t ≤ p^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : t=0
    · simpa [h] using hp
    · rw [pow_succ]
      have hh := Nat.mul_le_mul_left (p^t) hp
      omega

/-- One multiple of p on the left, together with the j! on the right, pays
for every prime exponent up to floor(log_p(2j−1)). -/
theorem punctured_flanks {p j l : ℕ} (hp : p.Prime) (hpl : p ≤ l) (hj : 0 < j) :
    Nat.log p (2*j-1) ≤ l.factorial.factorization p+j.factorial.factorization p := by
  have hl : 1 ≤ l.factorial.factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hpl)
  have hr := floor_le_factorial_order (K:=j) hp
  let r := Nat.log p (2*j-1)
  have hpow : p^r ≤ 2*j-1 := Nat.pow_log_le_self _ (by omega)
  by_cases hz : r=0
  · change r ≤ _
    omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hs,pow_succ] at hpow
  have hlim := Nat.mul_le_mul_right p (double_le_pow hp.two_le s)
  rw [Nat.mul_assoc] at hlim
  have hdiv : s ≤ j/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  change r ≤ _
  omega

/-- At a deficient site, its entire p-power divides a positive odd distance,
provided the two factorial flanks cover the indicated logarithm. -/
theorem full_deficient_power_at_distance {p M n j : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hn : M ≤ n) (hj : j < M) (hw : n.descFactorial M ∣ n.centralBinom)
    (hfail : (n-j).centralBinom.factorization p < (n-j).factorization p)
    (hflanks : Nat.log p (2*j-1) ≤ (M-1-j).factorial.factorization p + j.factorial.factorization p) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ j ∧ p^((n-j).factorization p) ∣ 2*s-1 := by
  let x := n-j
  have htop : x ≤ n := Nat.sub_le ..
  have hleft : n-M < x := by dsimp [x]; omega
  have hx0 : x ≠ 0 := by omega
  have heq : n-x=j := Nat.sub_sub_self (by omega)
  obtain ⟨y,hxy,hyn,hy,_,_,_⟩ := all_deficiencies_anchor hp ho hn hleft htop hw hfail
  change p^(1+(M-1-(n-x)).factorial.factorization p+(n-x).factorial.factorization p) ∣ 2*y-1 at hy
  rw [heq] at hy
  let r := Nat.log p (2*j-1)
  have hbound : 2*j-1 < p^(r+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hhigh : p^(r+1) ∣ 2*y-1 :=
    (Nat.pow_dvd_pow p (by dsimp [r]; omega)).trans hy
  have hda : p^(x.factorization p) ∣ x := (hp.pow_dvd_iff_le_factorization hx0).mpr le_rfl
  have hdx : (2*y-1)-2*x = 2*(y-x)-1 := by omega
  have he : x.factorization p ≤ r := by
    by_contra! h
    have hx' := (Nat.pow_dvd_pow p (Nat.succ_le_of_lt h)).trans hda
    have hd := Nat.dvd_sub hhigh (dvd_mul_of_dvd_right hx' 2)
    rw [hdx] at hd
    have hle := Nat.le_of_dvd (by omega : 0 < 2*(y-x)-1) hd
    omega
  have hy' : p^(x.factorization p) ∣ 2*y-1 := (Nat.pow_dvd_pow p (by omega)).trans hhigh
  exact ⟨y-x,by omega,by omega,hdx ▸ Nat.dvd_sub hy' (dvd_mul_of_dvd_right hda 2)⟩

/-- M has enough space to the left of every top-L position for all odd primes
which could occur as a deficient prime there. Binary deficiencies need two
sites on the left, except that the top single site is immediate. -/
def Width (L M : ℕ) : Prop := L ≤ M ∧ (L ≤ 1 ∨ L+2 ≤ M) ∧
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 2*L-3 → L+p ≤ M

theorem failed_top_site {L M n j : ℕ} (hs : Width L M) (hn : M ≤ n) (hj : j < L)
    (hw : n.descFactorial M ∣ n.centralBinom) (hsite : ¬ n-j ∣ (n-j).centralBinom) :
    ∃ p s : ℕ, p.Prime ∧ p ≠ 2 ∧ (n-j).centralBinom.factorization p < (n-j).factorization p ∧
      1 ≤ s ∧ s ≤ j ∧ p^((n-j).factorization p) ∣ 2*s-1 := by
  obtain ⟨hLM,hbin,hpwidth⟩ := hs
  have hleft : n-M < n-j := by omega
  have hxn : n-j ≤ n := Nat.sub_le ..
  have heq : n-(n-j)=j := Nat.sub_sub_self (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd (by omega : n-j≠0) (Nat.centralBinom_ne_zero _)] at hsite
  push Not at hsite
  obtain ⟨p,hp,hfail⟩ := hsite
  have ho : p ≠ 2 := by
    rintro rfl
    obtain ⟨hl,hr,_⟩ := binary_deficient_positions hn hleft hxn hw hfail
    rw [heq] at hl hr
    omega
  obtain ⟨y,hxy,hyn,_,_,hmax⟩ := deficient_member_anchor hp ho hn hleft hxn hw hfail
  rw [heq] at hmax
  have hfront := hpwidth p hp ho (by omega)
  have hflanks := punctured_flanks (j:=j) (l:=M-1-j) hp (by omega) (by omega)
  obtain ⟨s,hs,hjs,hpow⟩ := full_deficient_power_at_distance hp ho hn (hj.trans_le hLM) hw hfail hflanks
  exact ⟨p,s,hp,ho,hfail,hs,hjs,hpow⟩

def oddBand (L : ℕ) := (Nat.primesLE (2*L-3)).erase 2

def period (L : ℕ) := ∏ p ∈ oddBand L, p^(Nat.log p L+1+Nat.log p (2*L-3))

/-- The successful top window lies at a supplied endpoint, with a single
index class working for every wider descending divisibility at that endpoint. -/
theorem top_window_class (L a d : ℕ) (hd : 0 < d) :
    ∃ u < period L, ∀ t M : ℕ, let n := a+d*(u+period L*t)
      Width L M → M ≤ n → n.descFactorial M ∣ n.centralBinom → ∀ j < L, n-j ∣ (n-j).centralBinom := by
  let m (p : ℕ) := Nat.log p L+1+Nat.log p (2*L-3)
  have hP : ∀ p ∈ oddBand L, p.Prime := fun p h => Nat.prime_of_mem_primesLE (mem_of_mem_erase h)
  obtain ⟨u,hu,hall⟩ := force_quotients (oddBand L) d.factorization m hP a d hd (by simp)
  refine ⟨u,hu,?_⟩
  intro t M n hwidth hn hw j hj
  by_contra hno
  obtain ⟨p,s,hp,ho,hdef,hs,hjs,hpow⟩ := failed_top_site hwidth hn hj hw hno
  have hv : 0 < (n-j).factorization p := by omega
  have hpos : 0 < 2*s-1 := by omega
  have hlim := Nat.le_of_dvd hpos hpow
  have hpmax := Nat.le_of_dvd hpos ((dvd_pow_self p hv.ne').trans hpow)
  have hmem : p ∈ oddBand L := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  have hblock := hall t p hmem
  have hk : L < p^(Nat.log p L+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  change p^(Nat.log p L+1+Nat.log p (2*L-3)) ∣ n/p^(d.factorization p)+1 at hblock
  have hc := (protected_block hp hk hblock j hj).1
  have hv' : (n-j).factorization p ≤ Nat.log p (2*L-3) :=
    Nat.le_log_of_pow_le hp.one_lt (by omega)
  omega

/-- The uniform width 3L−2 suffices at every L. -/
theorem triple_width (L M : ℕ) (hm : 3*L-2 ≤ M) : Width L M := by
  refine ⟨by omega,by omega,?_⟩
  intro p hp ho hmax
  omega

/-- Prime-spacing specialization of the uniform criterion. -/
theorem fifty_nineteen : Width 19 50 := by
  refine ⟨by decide,Or.inr (by decide),?_⟩
  intro p hp ho hmax
  have ht : ∀ q : Fin 36, q.val.Prime → q.val ≤ 31 := by decide
  have := ht ⟨p,by omega⟩ hp
  change p ≤ 31 at this
  omega

theorem eighteen_seven : Width 7 18 := by
  refine ⟨by decide,Or.inr (by decide),?_⟩
  intro p hp ho hmax
  omega

theorem nineteen_seven : Width 7 19 := by
  refine ⟨by decide,Or.inr (by decide),?_⟩
  intro p hp ho hmax
  omega

/-- One actual progression of exactly the indicated length suffices. -/
theorem extract_top {L M a d : ℕ} (hd : 0 < d) (hwidth : Width L M)
    (h : ∀ t < period L, M ≤ a+d*t ∧ (a+d*t).descFactorial M ∣ (a+d*t).centralBinom) :
    ∃ t < period L, ∀ j < L, a+d*t-j ∣ (a+d*t-j).centralBinom := by
  obtain ⟨u,hu,hs⟩ := top_window_class L a d hd
  obtain ⟨hn,hw⟩ := h u hu
  have hx := hs 0 M
  simp only [Nat.mul_zero,Nat.add_zero] at hx
  exact ⟨u,hu,hx hwidth hn hw⟩

end Erdos396.TopWindow
#print axioms Erdos396.TopWindow.full_deficient_power_at_distance
#print axioms Erdos396.TopWindow.failed_top_site
#print axioms Erdos396.TopWindow.top_window_class
#print axioms Erdos396.TopWindow.extract_top
#print axioms Erdos396.TopWindow.fifty_nineteen
#print axioms Erdos396.TopWindow.eighteen_seven
