import PellOrbit

/-! The simultaneous finite-prime part of the square-row Pell construction,
with the width, starting index, and finite set of test primes explicit. -/
namespace Erdos396.PellSupply
open Finset

/-- The image of each p-adic parameter distance acquires precisely this
constant extra valuation on the selected period of the Pell coordinates. -/
theorem pell_scales {p r D K : ℕ} (hp : p.Prime) (hr : 0<r) (hD : 0<D)
    (hK : (W (4*r)).factorization p<K)
    (hper : ∀ k : ℕ,U (2*D*k) ≡ 1 [MOD p^K] ∧ W (2*D*k) ≡ 0 [MOD p^K]) :
    Scales (fun t=>endpoint (r+D*t)) p
      ((49:ℕ).factorization p+(W (4*r)).factorization p+(W (2*D)).factorization p) := by
  intro s t hst
  have hwpos {u : ℕ} (hu : 0<u) : 0<W u := hu.trans_le (Pell.yn_ge_n _ _)
  have hbase := hwpos (show 0<4*r by omega)
  have hstep := hwpos (show 0<2*D by omega)
  have hdt := Nat.sub_pos_of_lt hst
  have hdvd : p^K ∣ W (2*D) := Nat.modEq_zero_iff_dvd.mp (by simpa only [Nat.mul_one] using (hper 1).2)
  have hpin : p∣W (2*D) := (dvd_pow_self p (show K≠0 by omega)).trans hdvd
  have hu := (hper (s+t)).1
  have hw := (hper (s+t)).2
  have hmod : W (4*r+2*D*(s+t)) ≡ W (4*r) [MOD p^K] := by
    have he : W (4*r+2*D*(s+t))=U (4*r)*W (2*D*(s+t))+W (4*r)*U (2*D*(s+t)) :=
      Pell.yn_add _ _ _
    rw [he]
    simpa only [Nat.mul_zero,Nat.mul_one,Nat.zero_add] using
      (hw.mul_left (U (4*r))).add (hu.mul_left (W (4*r)))
  have hfirst := stable_order hp (hwpos (by positivity : 0<4*r+2*D*(s+t))).ne' hbase.ne' hmod hK
  have hsecond := lift_index hp (by omega : 0<2*D) hdt hpin
  have ht : r+D*t=r+D*s+D*(t-s) := by
    rw [Nat.add_assoc,←Nat.mul_add,show s+(t-s)=t by omega]
  have he := endpoint_difference (r+D*s) (D*(t-s))
  have hi : 4*(r+D*s)+2*(D*(t-s))=4*r+2*D*(s+t) := by
    have ht' : D*(t-s)+D*s=D*t := by rw [←Nat.mul_add,Nat.sub_add_cancel hst.le]
    nlinarith only [ht']
  rw [←ht,hi,←Nat.mul_assoc 2 D (t-s)] at he
  change (endpoint (r+D*t)-endpoint (r+D*s)).factorization p=_
  rw [he,Nat.add_sub_cancel_left,
    Nat.factorization_mul (mul_ne_zero (by decide : (49:ℕ)≠0) (hwpos (by positivity : 0<4*r+2*D*(s+t))).ne') (hwpos (Nat.mul_pos (by omega : 0<2*D) hdt)).ne',
    Finsupp.add_apply,Nat.factorization_mul (by decide : (49:ℕ)≠0) (hwpos (by positivity : 0<4*r+2*D*(s+t))).ne',
    Finsupp.add_apply,hfirst,hsecond]
  omega

/-- Uniformly for each finite set of primes, all their descending valuations
pass on a positive-step arithmetic progression of Pell indices. The starting
index and common difference respect any prescribed index divisibility. -/
theorem fixed_primes_on_multiples (N L : ℕ) (hN : 0<N) (hL : L≤endpoint N)
    (S : Finset ℕ) (hp : ∀ p∈S,p.Prime) :
    ∃ R T : ℕ, 0<R ∧ 0<T ∧ N∣R ∧ N∣T ∧ ∀ i : ℕ, ∀ p∈S,
      ((endpoint (R+T*i)).descFactorial L).factorization p=
        ((endpoint N).descFactorial L).factorization p ∧
      ((endpoint N).descFactorial L).factorization p≤(endpoint (R+T*i)).centralBinom.factorization p := by
  let V := fun p=>((endpoint N).descFactorial L).factorization p
  let K := fun p=>max (V p) ((W (4*N)).factorization p)+1
  let q := ∏ p ∈ S,p^(K p)
  have hq : 0<q := prod_pos (fun p h=>pow_pos (hp p h).pos _)
  obtain ⟨d,hd,period⟩ := simultaneous_period q hq
  let D := d*N
  have hD : 0<D := Nat.mul_pos hd hN
  let c := fun p=>(49:ℕ).factorization p+(W (4*N)).factorization p+(W (2*D)).factorization p
  have localPeriod (p : ℕ) (hmem : p∈S) (k : ℕ) :
      U (2*D*k) ≡ 1 [MOD p^(K p)] ∧ W (2*D*k) ≡ 0 [MOD p^(K p)] := by
    have hpow : p^(K p)∣q := dvd_prod_of_mem _ hmem
    have he : 2*D*k=d*(2*N*k) := by dsimp only [D]; ring
    rw [he]
    exact ⟨(period (2*N*k)).1.of_dvd hpow,(period (2*N*k)).2.of_dvd hpow⟩
  let f := fun t=>endpoint (N+D*t)
  have hf : StrictMono f := fun s t h=>endpoint_strict (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h hD) N)
  have hF : f 0=endpoint N := by simp [f]
  have hc (p : ℕ) (hmem : p∈S) : ((f 0).descFactorial L).factorization p < c p := by
    have hdvd : p^(K p)∣W (2*D) := Nat.modEq_zero_iff_dvd.mp (by simpa only [Nat.mul_one] using (localPeriod p hmem 1).2)
    have hwp : 0<W (2*D) := (show 0<2*D by omega).trans_le (Pell.yn_ge_n _ _)
    have hk := ((hp p hmem).pow_dvd_iff_le_factorization hwp.ne').mp hdvd
    have hv : V p < K p := (le_max_left ..).trans_lt (Nat.lt_succ_self _)
    rw [hF]
    change V p < (49:ℕ).factorization p+(W (4*N)).factorization p+(W (2*D)).factorization p
    omega
  have hs (p : ℕ) (hmem : p∈S) : Scales f p (c p) :=
    pell_scales (hp p hmem) hN hD ((le_max_right ..).trans_lt (Nat.lt_succ_self _)) (localPeriod p hmem)
  let E := ∏ p ∈ S,p^(V p)
  obtain ⟨hE,a,_,hall⟩ := progression_of_scaling hf L (hF ▸ hL) S c hp hc hs
  rw [hF] at hE hall
  change 0<E at hE
  refine ⟨N+D*a,D*E,by omega,Nat.mul_pos hD hE,dvd_add (dvd_refl _)
    (dvd_mul_of_dvd_left (dvd_mul_left N d) a),dvd_mul_of_dvd_left (dvd_mul_left N d) E,?_⟩
  intro i p hmem
  have hh := hall i p hmem
  change ((endpoint (N+D*(a+E*i))).descFactorial L).factorization p=_ ∧
    _≤(endpoint (N+D*(a+E*i))).centralBinom.factorization p at hh
  simpa only [show N+D*(a+E*i)=N+D*a+D*E*i by ring] using hh

/-- The requested nineteen consecutive descending factors. The starting index
may in particular be any primorial selected by the cyclotomic size argument. -/
theorem width_nineteen (N : ℕ) (hN : 0<N) (S : Finset ℕ) (hp : ∀ p∈S,p.Prime) :
    ∃ R T : ℕ, 0<R ∧ 0<T ∧ N∣R ∧ N∣T ∧ ∀ i : ℕ, ∀ p∈S,
      ((endpoint (R+T*i)).descFactorial 19).factorization p≤
        (endpoint (R+T*i)).centralBinom.factorization p := by
  have hsmall : 19≤endpoint N := by
    have h := Pell.yn_ge_n (a:=5) (by decide) (2*N)
    change 2*N≤W (2*N) at h
    unfold endpoint
    nlinarith
  obtain ⟨R,T,hR,hT,hr,ht,hall⟩ := fixed_primes_on_multiples N 19 hN hsmall S hp
  exact ⟨R,T,hR,hT,hr,ht,fun i p h=>(hall i p h).1.trans_le (hall i p h).2⟩

end Erdos396.PellSupply

#print axioms Erdos396.PellSupply.pell_scales
#print axioms Erdos396.PellSupply.fixed_primes_on_multiples
#print axioms Erdos396.PellSupply.width_nineteen
