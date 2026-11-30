import WindowDenominators
import RelativeWindow

/-! Eliminating a bounded number of distinct missing primes, of arbitrary orders.
The digit-block lemma is from kaleidoKurt's earlier RelativeWindow.lean. -/

namespace WindowDenominators
open Finset

theorem valuation_from_rows (n l p : ℕ) :
    (denominator n l).factorization p =
      2*((n+l).descFactorial l).factorization p - n.centralBinom.factorization p := by
  have hw : n.factorial*(n+l).descFactorial l = (n+l).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : l ≤ n+l))
  have hc : n.factorial^2*n.centralBinom = (2*n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa only [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      Nat.add_choose_mul_factorial_mul_factorial n n
  have hwin : (n+l).descFactorial l ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  rw [valuation, ← hw, ← hc, Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero _))
    (Nat.centralBinom_ne_zero _), Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_mul (Nat.factorial_ne_zero _) hwin]
  simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
  omega

private theorem occurs_in_row {p n l : ℕ} (hp : p.Prime) (hd : p ∣ denominator n l) :
    ∃ i < l, p ∣ n+l-i := by
  have hpos := hp.factorization_pos_of_dvd (denominator_ne_zero n l) hd
  rw [valuation_from_rows] at hpos
  have hd' : p ∣ (n+l).descFactorial l := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hpos
    omega
  rw [Nat.descFactorial_eq_prod_range] at hd'
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd'
  exact ⟨i,mem_range.mp hi,hpi⟩

def escapeWidth (l : ℕ) : ℕ :=
  (2*l+2)^(l+1+2*l*(l+1))+2*l+1

/-- One prime can be eliminated inside a fixed width depending only on the required length. -/
theorem escape_prime (p n l : ℕ) (hp : p.Prime) :
    ∃ t, t+l ≤ escapeWidth l ∧ ¬ p ∣ denominator (n+t) l := by
  by_cases hlarge : 2*l < p
  · by_cases hd : p ∣ denominator n l
    · refine ⟨l, by unfold escapeWidth; omega, ?_⟩
      intro hd'
      obtain ⟨i,hi,hai⟩ := occurs_in_row hp hd
      obtain ⟨j,hj,hbj⟩ := occurs_in_row hp hd'
      have hpdiv := Nat.dvd_sub hbj hai
      have hpos : 0 < (n+l+l-j)-(n+l-i) := by omega
      have := Nat.le_of_dvd hpos hpdiv
      omega
    · exact ⟨0,by unfold escapeWidth; omega,by simpa using hd⟩
  let k := l+1
  let b := 2*l*k
  let q := p^(k+b)
  have hq : 0 < q := pow_pos hp.pos _
  let t := q-1-(n+l)%q
  have hrem := Nat.mod_lt (n+l) hq
  have hmt := Nat.mod_add_div (n+l) q
  have hpow : q ≤ (2*l+2)^(l+1+2*l*(l+1)) := Nat.pow_le_pow_left (by omega : p≤2*l+2) _
  refine ⟨t, by unfold escapeWidth; dsimp only [t]; omega, ?_⟩
  let x := n+t+l
  have hx : q ∣ x+1 := by
    refine ⟨(n+l)/q + 1, ?_⟩
    rw [Nat.mul_succ]
    dsimp only [x,t]
    omega
  have hk : l+1 < p^k := Nat.lt_pow_self hp.one_lt
  have hblock := Erdos396.Relative.protected_block (p:=p) (n:=x) (e:=0) (k:=k) (b:=b)
    (M:=l+1) hp hk (by simpa using hx)
  have hcarry := (hblock l (by omega)).1
  rw [show x-l = n+t by dsimp only [x]; omega] at hcarry
  have hsum : ((n+t+l).descFactorial l).factorization p ≤ l*k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (by
      intro i hi
      have := mem_range.mp hi
      omega)]
    calc
      _ ≤ ∑ _i ∈ range l, k := sum_le_sum fun i hi => by
        simpa only [x,zero_add] using ((hblock i (by have := mem_range.mp hi; omega)).2).le
      _ = _ := by simp
  intro hd
  have hpos := hp.factorization_pos_of_dvd (denominator_ne_zero _ _) hd
  rw [valuation_from_rows] at hpos
  dsimp only [b] at hcarry
  rw [Nat.mul_assoc] at hcarry
  omega

def supportWidth (l : ℕ) : ℕ → ℕ
  | 0 => l
  | s+1 => escapeWidth (supportWidth l s)

private theorem in_whole {n l k u : ℕ} (h : u+l ≤ k) :
    denominator (n+u) l ∣ denominator n k := by
  have hd := subwindow_dvd n u l (k-(u+l))
  rwa [Nat.add_sub_of_le h] at hd

theorem extract_support (l s : ℕ) {n k : ℕ} (hwidth : supportWidth l s ≤ k)
    (hcount : (denominator n k).primeFactors.card ≤ s) :
    ∃ u, u+l ≤ k ∧ denominator (n+u) l = 1 := by
  induction s generalizing n k with
  | zero =>
    have he : (denominator n k).primeFactors = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hcount)
    have hone : denominator n k = 1 :=
      (Nat.primeFactors_eq_empty.mp he).resolve_left (denominator_ne_zero _ _)
    refine ⟨0, by simpa [supportWidth] using hwidth, Nat.dvd_one.mp ?_⟩
    rw [← hone]
    exact in_whole (by simpa [supportWidth] using hwidth)
  | succ s ih =>
    have hw : escapeWidth (supportWidth l s) ≤ k := hwidth
    by_cases hzero : (denominator n k).primeFactors = ∅
    · have hk1 : denominator n k = 1 :=
        (Nat.primeFactors_eq_empty.mp hzero).resolve_left (denominator_ne_zero _ _)
      have hle : supportWidth l s ≤ k := by unfold escapeWidth at hw; omega
      exact ih hle (by rw [hk1]; simp)
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hzero
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨t,ht,hn⟩ := escape_prime p n (supportWidth l s) hprime
    have hdvd := in_whole (n:=n) (ht.trans hw)
    have hsub : (denominator (n+t) (supportWidth l s)).primeFactors ⊆
        (denominator n k).primeFactors.erase p := by
      intro r hr
      apply mem_erase.mpr
      obtain ⟨hpr,hdr,_⟩ := Nat.mem_primeFactors.mp hr
      exact ⟨fun e => hn (e ▸ hdr), Nat.mem_primeFactors.mpr
        ⟨hpr,hdr.trans hdvd,denominator_ne_zero _ _⟩⟩
    have hsm := card_le_card hsub
    rw [card_erase_of_mem hp] at hsm
    obtain ⟨u,hu,he⟩ := ih (n:=n+t) le_rfl (by omega)
    exact ⟨t+u,by omega,by simpa [Nat.add_assoc] using he⟩

/-- The bound on the number of primes is fixed. Their values and exponents may vary freely. -/
theorem cofinal_bounded_support_iff :
    (∃ s : ℕ, ∀ B : ℕ, ∃ k ≥ B, ∃ n : ℕ, (denominator n k).primeFactors.card ≤ s) ↔
      (type_of% @Erdos727.erdos_727) := by
  constructor
  · rintro ⟨s,supply⟩ l _
    apply Set.infinite_of_forall_exists_gt
    intro a
    let v := a+1
    obtain ⟨k,hk,n,hn⟩ := supply (v+supportWidth l s)
    have hsub := in_whole (n:=n) hk
    have hcnt : (denominator (n+v) (supportWidth l s)).primeFactors.card ≤ s := by
      apply le_trans _ hn
      apply card_le_card
      intro p hp
      obtain ⟨hp1,hp2,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp1,hp2.trans hsub,denominator_ne_zero _ _⟩
    obtain ⟨u,_,he⟩ := extract_support l s le_rfl hcnt
    exact ⟨n+v+u, (denominator_eq_one_iff ..).mp he, by dsimp [v]; omega⟩
  · intro full
    refine ⟨0,fun B => ?_⟩
    obtain ⟨n,hn⟩ := (full (max 2 B) (le_max_left ..)).nonempty
    exact ⟨_,le_max_right ..,n,by rw [(denominator_eq_one_iff ..).mpr hn]; simp⟩

end WindowDenominators

#print axioms WindowDenominators.escape_prime
#print axioms WindowDenominators.extract_support
#print axioms WindowDenominators.cofinal_bounded_support_iff
