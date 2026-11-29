import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @kaleidoKurt
/-!
# A self-dividing run at the top of a descending window

The supplied progression may have arbitrary positive common difference. Every prime
power causing a failure at offset j in the top window is odd and at most 2j−1.
Otherwise the low and high blocks in the central-binomial recurrence split exactly
and the factorials on the two sides of the site cover its possible carry gain.

For each relevant prime the proof forces one block of maximal digits for all shifts.
This gives a width criterion linear in the desired length, and places the self-dividing
run at the top of one of the supplied windows. In particular width 50 suffices for
19 sites and width 18 for 7, with progression length depending only on the run length.

The arithmetic extends kaleidoKurt's finite progression argument for Erdős 396 and 727.
The digit proof uses Kummer's identity in Mathlib; compare DPS0340's R2.H2.R1.H1 and
Hankyone's R5.H1. The central-binomial recurrence is also used in mattdorman's R4
reduction. The registered aligned endpoint and carry-count ancestor is weed1231's
reduction 64257, with sibling proof 64264.
-/
namespace OMA.TopRunExtraction
open Finset
abbrev carries (p x : ℕ) := x.centralBinom.factorization p

/-- Removing the marked window factor leaves factorials on both sides. -/
theorem punctured_factorial_demand {p K x n : ℕ} (hk : K≤n) (hx : n-K<x) (hxn : x≤n)
    (hd : n.descFactorial K ∣ n.centralBinom) :
    let r := n-x
    let l := K-1-r
    x.factorization p+l.factorial.factorization p+r.factorial.factorization p ≤ carries p n := by
  let r := n-x
  let l := K-1-r
  have hlen : l+r+1=K := by dsimp [l,r]; omega
  have hsplit : x.descFactorial (l+1)=x*(x-1).descFactorial l := by
    have h := Nat.succ_descFactorial_succ (x-1) l
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤x by omega)] using h
  have hprod : x*l.factorial*r.factorial ∣ n.descFactorial K := by
    rw [←Nat.descFactorial_mul_descFactorial (n:=n) (k:=r) (m:=K) (by omega),
      show n-r=x by dsimp [r]; omega, show K-r=l+1 by omega, hsplit]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left x (Nat.factorial_dvd_descFactorial (x-1) l))
      (Nat.factorial_dvd_descFactorial n r)
  have hx0 : x≠0 := by omega
  have hh := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hx0 (Nat.factorial_ne_zero l)) (Nat.factorial_ne_zero r))
    (Nat.centralBinom_ne_zero n)).mpr (hprod.trans hd) p
  rw [Nat.factorization_mul (mul_ne_zero hx0 (Nat.factorial_ne_zero l)) (Nat.factorial_ne_zero r),
    Finsupp.add_apply,Nat.factorization_mul hx0 (Nat.factorial_ne_zero l),Finsupp.add_apply] at hh
  change x.factorization p+l.factorial.factorization p+r.factorial.factorization p ≤ carries p n at hh
  exact hh

/-- The binary carry count complements the factorial order in its index. -/
private theorem binary_balance (m : ℕ) : carries 2 m+m.factorial.factorization 2=m := by
  have he : m.factorial*m.factorial*m.centralBinom=(2*m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial m m
  have h := congrArg (fun z : ℕ => z.factorization 2) he
  rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.centralBinom_ne_zero _),Finsupp.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply,
    Nat.factorization_factorial_mul Nat.prime_two] at h
  change m.centralBinom.factorization 2+_=_
  omega

private theorem binary_subadd (x r : ℕ) : carries 2 (x+r) ≤ carries 2 x+carries 2 r := by
  have hd : x.factorial*r.factorial ∣ (x+r).factorial := by
    refine ⟨(x+r).choose r,?_⟩
    simpa only [mul_comm,mul_left_comm,mul_assoc] using (Nat.add_choose_mul_factorial_mul_factorial x r).symm
  have h := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.factorial_ne_zero x) (Nat.factorial_ne_zero r))
    (Nat.factorial_ne_zero _)).mpr hd 2
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply] at h
  have hx := binary_balance x
  have hr := binary_balance r
  have hxr := binary_balance (x+r)
  omega

/-- A nonzero low word keeps the exact p-adic order of the full integer. -/
theorem order_low_word {p : ℕ} (hp : p.Prime) {m w : ℕ} (hr : m % p^w ≠ 0) :
    (m % p^w).factorization p = m.factorization p := by
  have hm : m ≠ 0 := by rintro rfl; simp at hr
  have notdvd : ¬p^w ∣ m := fun h => hr (Nat.mod_eq_zero_of_dvd h)
  have hlt : m.factorization p < w := by
    by_contra! h
    exact notdvd ((pow_dvd_pow p h).trans (Nat.ordProj_dvd m p))
  have hlt' : (m % p^w).factorization p < w := by
    by_contra! h
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hr)
      ((pow_dvd_pow p h).trans (Nat.ordProj_dvd (m % p^w) p))
    exact (Nat.mod_lt m (pow_pos hp.pos w)).not_ge hle
  apply le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hm).mp
      ((Nat.dvd_mod_iff (pow_dvd_pow p hlt'.le)).mp (Nat.ordProj_dvd _ _))
  · exact (hp.pow_dvd_iff_le_factorization hr).mp
      ((Nat.dvd_mod_iff (pow_dvd_pow p hlt.le)).mpr (Nat.ordProj_dvd _ _))

private theorem carry_step {p : ℕ} (n : ℕ) :
    (n+1).factorization p + carries p (n+1) =
      (2:ℕ).factorization p + (2*n+1).factorization p + carries p n := by
  have h := congrArg (fun z : ℕ => z.factorization p) (Nat.succ_mul_centralBinom_succ n)
  simpa only [carries, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (show 2*(2*n+1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (Nat.succ_ne_zero _), Finsupp.add_apply] using h

/-- Matching step valuations give an identical change in the total carry count. -/
theorem translated_carry_balance {p : ℕ} (A x t : ℕ)
    (hd : ∀ j<t, (A+x+j+1).factorization p = (x+j+1).factorization p)
    (ho : ∀ j<t, (2*(A+x+j)+1).factorization p = (2*(x+j)+1).factorization p) :
    carries p (A+x+t) + carries p x = carries p (A+x) + carries p (x+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih (fun j hj => hd j (by omega)) (fun j hj => ho j (by omega))
    have ht := carry_step (p := p) (A+x+t)
    have hx := carry_step (p := p) (x+t)
    rw [hd t (by omega), ho t (by omega)] at ht
    simp only [← Nat.add_assoc] at *
    omega

private theorem order_translate {p : ℕ} (hp : p.Prime) (e s r : ℕ)
    (h : r % p^e ≠ 0) : (p^e*s+r).factorization p = r.factorization p := by
  have hmod : (p^e*s+r) % p^e = r % p^e := by simp
  rw [← order_low_word hp (m := p^e*s+r) (w:=e) (hmod ▸ h), hmod, order_low_word hp h]

/-- A low block too small to send a carry across its upper boundary. -/
theorem right_pivot_split {p : ℕ} (hp : p.Prime) (e u b : ℕ) (hb : 2*b < p^e) :
    carries p (p^e*u+b) = carries p (p^e*u) + carries p b := by
  have ht := translated_carry_balance (p:=p) (p^e*u) 0 b (by
    intro j hj
    simpa only [Nat.add_zero, Nat.zero_add, Nat.add_assoc] using
      order_translate hp e u (j+1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)) (by
    intro j hj
    simp only [Nat.add_zero, Nat.zero_add]
    rw [show 2*(p^e*u+j)+1 = p^e*(2*u)+(2*j+1) by ring]
    exact order_translate hp e (2*u) (2*j+1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
  simpa [carries] using ht

/-- Any consecutive block of e forced Kummer inequalities contributes at least e. -/
theorem valuation_of_carry_interval {p m t e : ℕ} (hp : p.Prime)
    (h : ∀ k, 1 ≤ k → k ≤ e → p^(t+k) ≤ 2*(m % p^(t+k))) :
    e ≤ m.centralBinom.factorization p := by
  let b := max (t+e+1) (Nat.log p (m+m)+1)
  have hlog : Nat.log p (m+m) < b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hs : Ico (t+1) (t+e+1) ⊆
      (Ico 1 b).filter (fun i => p^i ≤ m%p^i + m%p^i) := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    simpa only [show t+(i-t)=i by omega, two_mul] using h (i-t) (by omega) (by omega)
  simpa using Finset.card_le_card hs

/-- A block of b digits equal to p−1 above the first e digits forces b carries. -/
theorem carries_of_quotient {p n e b : ℕ} (hp : p.Prime) (h : p^b ∣ n/p^e + 1) :
    b ≤ n.centralBinom.factorization p := by
  apply valuation_of_carry_interval (t := e) hp
  intro k hk hkb
  let q := p^k
  have hq : 2 ≤ q := by
    apply hp.two_le.trans
    simpa [q] using (Nat.pow_le_pow_right hp.pos hk : p^1 ≤ p^k)
  have hd : q ∣ n/p^e + 1 := (Nat.pow_dvd_pow p hkb).trans h
  have hm : n/p^e + 1 ≡ (q-1)+1 [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have hr₀ : n/p^e % q = (q-1)%q := Nat.ModEq.add_right_cancel' 1 hm
  have hr : n/p^e % q = q-1 := hr₀.trans (Nat.mod_eq_of_lt (by omega))
  have hmul := Nat.mul_div_le (n % (p^e*q)) (p^e)
  rw [Nat.mod_mul_right_div_self,hr] at hmul
  rw [pow_add]
  change p^e*q ≤ 2*(n % (p^e*q))
  calc
    p^e*q ≤ p^e*(2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(p^e*(q-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmul

private theorem residue_zero {m u : ℕ} (hm : 0 < m) (hu : m.Coprime u) (v : ℕ) :
    ∃ k < m, (v+u*k)%m = 0 := by
  let f (x : Fin m) : Fin m := ⟨(v+u*x.val)%m,Nat.mod_lt _ hm⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hc : v+u*x.val ≡ v+u*y.val [MOD m] := congrArg Fin.val h
    have hxy := (Nat.ModEq.add_left_cancel' v hc).cancel_left_of_coprime hu
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hxy
  obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp hinj) (⟨0,hm⟩ : Fin m)
  exact ⟨k,k.isLt,congrArg Fin.val hk⟩

/-- The first k maximal digits protect the remaining b digits from subtraction of
any shift j < M. This allows one digit block per prime to cover every shift. -/
private theorem uniform_carries {p n e k b M : ℕ} (hp : p.Prime) (hM : M ≤ p^k)
    (hblock : p^(k+b) ∣ n/p^e+1) :
    ∀ j < M, b ≤ (n-j).centralBinom.factorization p := by
  let q := p^e
  let z := p^k
  have hq : 0 < q := pow_pos hp.pos _
  have hz : 0 < z := pow_pos hp.pos _
  have hd : z ∣ n/q+1 := (Nat.pow_dvd_pow p (by omega : k ≤ k+b)).trans hblock
  have hmod : n/q+1 ≡ (z-1)+1 [MOD z] := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z)]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl z)).symm
  have hr₀ : n/q % z = (z-1)%z := Nat.ModEq.add_right_cancel' 1 hmod
  have hr : n/q % z = z-1 := hr₀.trans (Nat.mod_eq_of_lt (by omega))
  have hn := Nat.mod_add_div (n/q) z
  rw [hr] at hn
  have he : n/q+1=z*(n/q/z+1) := by rw [Nat.mul_succ]; omega
  have hdiv : z*p^b ∣ n/q+1 := by simpa only [q,z,pow_add] using hblock
  rw [he] at hdiv
  have hu : p^b ∣ n/(q*z)+1 := by
    rw [←Nat.div_div_eq_div_mul]
    exact (Nat.mul_dvd_mul_iff_left hz).mp hdiv
  have hlow := Nat.mul_div_le (n%(q*z)) q
  rw [Nat.mod_mul_right_div_self,hr] at hlow
  have hqz : 0 < q*z := Nat.mul_pos hq hz
  intro j hj
  have hlow' : j ≤ n%(q*z) := by
    have hcap : z-1 ≤ q*(z-1) := Nat.le_mul_of_pos_left _ hq
    change M ≤ z at hM
    omega
  have hsplit := Nat.mod_add_div n (q*z)
  have heq : n-j = (n%(q*z)-j)+(q*z)*(n/(q*z)) := by omega
  have hsame : (n-j)/(q*z)=n/(q*z) := by
    rw [heq,Nat.add_mul_div_left _ _ hqz,Nat.div_eq_of_lt (by
      have := Nat.mod_lt n hqz
      omega : n%(q*z)-j < q*z),zero_add]
  apply carries_of_quotient (e:=e+k) hp
  rw [pow_add]
  change p^b ∣ (n-j)/(q*z)+1
  rwa [hsame]

private theorem escape_all_shifts_one (a d p M k b : ℕ) (hd : 0 < d)
    (hp : p.Prime) (hM : M ≤ p^k) :
    ∃ t < p^(k+b), ∀ s : ℕ, ∀ j < M,
      b ≤ (a+d*(t+p^(k+b)*s)-j).centralBinom.factorization p := by
  obtain ⟨e,u,hu,hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
  let q := p^e
  let m := p^(k+b)
  have hq : 0 < q := pow_pos hp.pos _
  have hm : 0 < m := pow_pos hp.pos _
  have hu' : m.Coprime u := (hp.coprime_iff_not_dvd.mpr hu).pow_left _
  obtain ⟨t,ht,hzero⟩ := residue_zero hm hu' (a/q+1)
  refine ⟨t,ht,?_⟩
  intro s
  apply uniform_carries (e:=e) hp hM
  apply Nat.dvd_of_mod_eq_zero
  change ((a+d*(t+m*s))/q+1)%m=0
  rw [show d*(t+m*s)=q*(u*(t+m*s)) by rw [hdu]; dsimp [q]; ring,
    Nat.add_mul_div_left _ _ hq,show a/q+u*(t+m*s)+1=(a/q+1+u*t)+m*(u*s) by ring,
    Nat.add_mul_mod_self_left]
  exact hzero

/-- All shifts share the same protected block for each prime in P. -/
theorem escape_all_shifts (P : Finset ℕ) (M : ℕ) (k b : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ p ∈ P, M ≤ p^(k p))
    (a d : ℕ) (hd : 0 < d) :
    ∃ t < ∏ p ∈ P, p^(k p+b p), ∀ s : ℕ, ∀ p ∈ P, ∀ j < M,
      b p ≤ (a+d*(t+(∏ p ∈ P, p^(k p+b p))*s)-j).centralBinom.factorization p := by
  classical
  induction P using Finset.induction_on generalizing a d with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert p P hp ih =>
    have hprime := hP p (mem_insert_self ..)
    obtain ⟨v,hv,he⟩ := escape_all_shifts_one a d p M (k p) (b p) hd hprime (hM p (mem_insert_self ..))
    let q := p^(k p+b p)
    let R := ∏ r ∈ P, r^(k r+b r)
    have hq : 0 < q := pow_pos hprime.pos _
    obtain ⟨w,hw,hs⟩ := ih (fun r hr => hP _ (mem_insert_of_mem hr))
      (fun r hr => hM _ (mem_insert_of_mem hr)) (a+d*v) (d*q) (Nat.mul_pos hd hq)
    rw [Finset.prod_insert hp]
    refine ⟨v+q*w,?_,?_⟩
    · calc
        v+q*w < q*(w+1) := by rw [Nat.mul_succ]; change v < q at hv; omega
        _ ≤ q*R := Nat.mul_le_mul_left _ hw
    · intro s r hr
      have ha : a+d*(v+q*w+(q*R)*s)=a+d*(v+q*(w+R*s)) := by ring
      have hb : a+d*(v+q*w+(q*R)*s)=a+d*v+(d*q)*(w+R*s) := by ring
      rcases mem_insert.mp hr with rfl | hr'
      · exact ha ▸ he (w+R*s)
      · exact hb ▸ hs s r hr'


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
    Nat.log p (2*j) ≤ l.factorial.factorization p+j.factorial.factorization p := by
  have hl : 1 ≤ l.factorial.factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hpl)
  have hr := floor_le_factorial_order (K:=j) hp
  let r := Nat.log p (2*j)
  have hpow : p^r ≤ 2*j := Nat.pow_log_le_self _ (by omega)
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

/-- M has enough space to the left of every top-L position for all odd primes
which could occur as a deficient prime there. Binary deficiencies need two
sites on the left, except that the top single site is immediate. -/
def Width (L M : ℕ) : Prop := L ≤ M ∧ (L ≤ 1 ∨ L+2 ≤ M) ∧
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 2*L-3 → L+p ≤ M

/-- The deficient order at a top site is always carried by an odd prime
power of size at most 2j−1. -/
theorem failed_top_site {L M n j : ℕ} (hs : Width L M) (hn : M ≤ n) (hj : j < L)
    (hw : n.descFactorial M ∣ n.centralBinom) (hsite : ¬ n-j ∣ (n-j).centralBinom) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (n-j).centralBinom.factorization p < (n-j).factorization p ∧
      p^((n-j).factorization p) ≤ 2*j-1 := by
  obtain ⟨hLM,hbin,hwidth⟩ := hs
  let x := n-j
  have hx : n-M < x := by dsimp [x]; omega
  have htop : x ≤ n := Nat.sub_le ..
  have hx0 : x ≠ 0 := by omega
  have hnx : n-x=j := Nat.sub_sub_self (by omega)
  have hxj : x+j=n := by dsimp [x]; omega
  rw [←Nat.factorization_prime_le_iff_dvd hx0 (Nat.centralBinom_ne_zero _)] at hsite
  push Not at hsite
  obtain ⟨p,hp,hfail⟩ := hsite
  have hflanks := punctured_factorial_demand (p:=p) hn hx htop hw
  change x.factorization p + (M-1-(n-x)).factorial.factorization p +
    (n-x).factorial.factorization p ≤ carries p n at hflanks
  rw [hnx] at hflanks
  change carries p x < x.factorization p at hfail
  have hjpos : 0 < j := by
    by_contra! hz
    have hj0 : j=0 := by omega
    have hx' : x=n := by simpa [hj0] using hxj
    rw [hx'] at hflanks hfail
    omega
  have ho : p ≠ 2 := by
    rintro rfl
    have hleft : 2 ≤ M-1-j := by omega
    have hL := Nat.prime_two.factorization_pos_of_dvd (Nat.factorial_ne_zero _)
      (Nat.dvd_factorial (by decide : 0<2) hleft)
    have hR := floor_le_factorial_order (K:=j) Nat.prime_two
    have hbal := binary_balance j
    have hsub := binary_subadd x j
    rw [hxj] at hsub
    omega
  refine ⟨p,hp,ho,hfail,?_⟩
  by_contra! hhigh
  have hodd : Odd (p^(x.factorization p)) := (hp.odd_of_ne_two ho).pow
  obtain ⟨t,ht⟩ := hodd
  have hsep : 2*j < p^(x.factorization p) := by change 2*j-1 < p^(x.factorization p) at hhigh; omega
  obtain ⟨u,hu⟩ := (hp.pow_dvd_iff_le_factorization hx0).mpr (le_rfl (a:=x.factorization p))
  have hsplit := right_pivot_split hp (x.factorization p) u j hsep
  rw [←hu,hxj] at hsplit
  have hlog : carries p j ≤ Nat.log p (2*j) := by
    rw [carries,Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose_le_log
  by_cases hlim : p ≤ 2*j
  · obtain ⟨r,hr⟩ := hp.odd_of_ne_two ho
    have hbound := hwidth p hp ho (by omega)
    have hpay := punctured_flanks (j:=j) (l:=M-1-j) hp (by omega) hjpos
    omega
  · rw [Nat.log_of_lt (by omega)] at hlog
    omega

def oddBand (L : ℕ) := (Nat.primesLE (2*L-3)).erase 2

def period (L : ℕ) := ∏ p ∈ oddBand L, p^(Nat.log p L+1+Nat.log p (2*L-3))

/-- The successful top window lies at a supplied endpoint, with a single
index class working for every wider descending divisibility at that endpoint. -/
theorem top_window_class (L a d : ℕ) (hd : 0 < d) :
    ∃ u < period L, ∀ t M : ℕ, let n := a+d*(u+period L*t)
      Width L M → M ≤ n → n.descFactorial M ∣ n.centralBinom → ∀ j < L, n-j ∣ (n-j).centralBinom := by
  let k (p : ℕ) := Nat.log p L+1
  let b (p : ℕ) := Nat.log p (2*L-3)
  have hP : ∀ p ∈ oddBand L, p.Prime := fun _ h => Nat.prime_of_mem_primesLE (mem_of_mem_erase h)
  obtain ⟨u,hu,hall⟩ := escape_all_shifts (oddBand L) L k b hP
    (fun p hp => (Nat.lt_pow_succ_log_self (hP p hp).one_lt L).le) a d hd
  refine ⟨u,hu,?_⟩
  intro t M n hwidth hn hw j hj
  by_contra hno
  obtain ⟨p,hp,ho,hdef,hpow⟩ := failed_top_site hwidth hn hj hw hno
  have hv : 0 < (n-j).factorization p := by omega
  have hpos := pow_pos hp.pos ((n-j).factorization p)
  have hpmax := Nat.le_of_dvd hpos (dvd_pow_self p hv.ne')
  have hmem : p ∈ oddBand L := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  have hc := hall t p hmem j hj
  change Nat.log p (2*L-3) ≤ (n-j).centralBinom.factorization p at hc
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


end OMA.TopRunExtraction
open Finset OMA.TopRunExtraction

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro L M a d Q hπ hd ha
  have hM : 2 ≤ M := by
    by_contra! h
    have hle := Nat.div_le_self M L
    interval_cases M
    · omega
    · change Nat.primeCounting 2 < 1/L at hπ
      rw [show Nat.primeCounting 2=1 by decide] at hπ
      omega
  have htwo : 2 ≤ (2*M).primeCounting := by
    have hm := Nat.monotone_primeCounting (show 3 ≤ 2*M by omega)
    exact (by decide : 2 ≤ (3:ℕ).primeCounting).trans hm
  have hML : 3*L ≤ M := (Nat.mul_le_mul_right L (show 3 ≤ M/L by omega)).trans
    (Nat.div_mul_le_self M L)
  have hsub : oddBand L ⊆ Nat.primesLE (M-1) := by
    intro p hp
    obtain ⟨hmax,hp'⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
    exact Nat.mem_primesLE.mpr ⟨by omega,hp'⟩
  have hshort : period L ∣ Q := by
    change (∏ p ∈ oddBand L, p^(Nat.log p L+1+Nat.log p (2*L-3))) ∣ _
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p^(2*Nat.log p (M-1)+1)) hsub)
    have h1 := Nat.log_mono_right (b:=p) (show L≤M-1 by omega)
    have h2 := Nat.log_mono_right (b:=p) (show 2*L-3≤M-1 by omega)
    exact Nat.pow_dvd_pow p (by omega)
  have hpos : 0 < Q := prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have hle := Nat.le_of_dvd hpos hshort
  have hwidth := triple_width L M (by omega)
  obtain ⟨u,hu,hrun⟩ := extract_top hd hwidth (fun t ht => ha t (ht.trans_le hle))
  have H := (ha u (hu.trans_le hle)).1
  let n := a+d*u
  refine ⟨u,hu.trans_le hle,n-L,by dsimp [n]; omega,by dsimp [n]; omega,?_⟩
  intro i hi
  have heq : n-L+i+1 = n-(L-1-i) := by dsimp [n]; omega
  rw [heq]
  exact hrun (L-1-i) (by omega)

example : _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 := @_root_.OMA.solution
#print axioms OMA.solution
