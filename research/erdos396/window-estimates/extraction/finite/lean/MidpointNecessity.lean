import SingleEndpoint

/-! Every residue below the midpoint threshold contains arbitrarily large endpoints
which pass the descending test at p and have a failed self-site at this same p.
The statement only makes a local claim at this prime. -/
namespace Erdos396.MidpointNecessity
open Finset Erdos396.AnchorCrossing

/-- For q odd, the reduced residue of 2z is odd exactly when doubling z
crosses the midpoint at modulus q. -/
theorem carry_iff_odd {q z c : ℕ} (ho : q%2=1) (hc : c<q)
    (hm : 2*z ≡ c [MOD q]) : q≤2*(z%q) ↔ c%2=1 := by
  have hr := Nat.mod_lt z (by omega : 0<q)
  have he : (2*(z%q))%q=c :=
    Eq.trans (show (2*(z%q))%q=c%q from ((Nat.mod_modEq z q).mul_left 2).trans hm) (Nat.mod_eq_of_lt hc)
  by_cases h : 2*(z%q)<q
  · rw [Nat.mod_eq_of_lt h] at he; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he; omega

/-- If 2x+p=p^T then x is divisible by p and doubling x has no carries. -/
theorem midpoint_zero {p T x : ℕ} (hp : p.Prime) (ho : p≠2) (hT : 0<T)
    (hx : 2*x+p=p^T) : p∣x ∧ carries p x=0 := by
  have hdp : p∣2*x+p := hx ▸ dvd_pow_self p hT.ne'
  have hpx : p∣2*x := by simpa using Nat.dvd_sub hdp (dvd_refl p)
  refine ⟨(hp.dvd_mul.mp hpx).resolve_left (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)),?_⟩
  let b := Nat.log p (x+x)+1
  rw [carries,Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose' hp (show Nat.log p (x+x)<b by dsimp [b]; omega)]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨hi,hcarry⟩ := mem_filter.mp hh
  obtain ⟨hpos,_⟩ := mem_Ico.mp hi
  let q := p^h
  have hq : 0<q := pow_pos hp.pos _
  by_cases hle : h≤T
  · have hqp : q∣2*x+p := hx ▸ Nat.pow_dvd_pow p hle
    have hpq : p≤q := by simpa [q] using (Nat.pow_le_pow_right hp.pos hpos : p^1≤p^h)
    have hm : 2*x+p ≡ (q-p)+p [MOD q] := by
      rw [Nat.sub_add_cancel hpq]
      exact (Nat.modEq_zero_iff_dvd.mpr hqp).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
    have hodd := (hp.odd_of_ne_two ho).pow (n:=h)
    have hoddq : q%2=1 := Nat.odd_iff.mp hodd
    have hoddp := Nat.odd_iff.mp (hp.odd_of_ne_two ho)
    have hcrit := (carry_iff_odd hoddq (by have := hp.pos; omega : q-p<q)
      (Nat.ModEq.add_right_cancel' p hm)).mp (by simpa only [two_mul,q] using hcarry)
    omega
  · have hgt : p^T<q := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hxx := Nat.mod_le x q
    change q≤x%q+x%q at hcarry
    omega

/-- At the endpoint 2n=p^T+(2a+1), all levels above the fixed offset radius
and at most T carry. -/
theorem midpoint_supply {p n a T w S : ℕ} (hp : p.Prime) (ho : p≠2)
    (he : 2*n=p^T+(2*a+1)) (hw : 2*a+1<p^w) (hst : w+S≤T) :
    S≤carries p n := by
  apply Erdos396.Relative.valuation_of_carry_interval (t:=w) hp
  intro h hh hS
  let q := p^(w+h)
  have hd : q∣p^T := Nat.pow_dvd_pow p (by omega)
  have hm : 2*n ≡ 2*a+1 [MOD q] := by
    rw [he]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right (2*a+1)
  have hodd : q%2=1 := Nat.odd_iff.mp ((hp.odd_of_ne_two ho).pow)
  exact (carry_iff_odd hodd (hw.trans_le (Nat.pow_le_pow_right hp.pos (by omega))) hm).mpr (by omega)

/-- A bound uniform in T for the descending demand. The offset difference
2a+1−2i is always odd and hence nonzero. -/
theorem midpoint_demand {p n a T w L : ℕ} (hp : p.Prime) (hn : L≤n)
    (he : 2*n=p^T+(2*a+1)) (hw : max (2*a+1) (2*L)<p^w) (hwT : w≤T) :
    (n.descFactorial L).factorization p ≤ L*w := by
  rw [Nat.descFactorial_eq_prod_range,Nat.factorization_prod_apply (by
    intro i hi; have := mem_range.mp hi; omega)]
  have each (i : ℕ) (hi : i∈range L) : (n-i).factorization p≤w := by
    have hil := mem_range.mp hi
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization (by omega : n-i≠0)).mpr h.le
    have hd2 := dvd_mul_of_dvd_right hd 2
    have hdp := Nat.pow_dvd_pow p hwT
    have hbalance : 2*(n-i)+2*i=p^T+(2*a+1) := by omega
    by_cases his : 2*i≤2*a+1
    · have ht := Nat.dvd_sub hd2 hdp
      have hle := Nat.le_of_dvd (by omega : 0<2*(n-i)-p^T) ht
      omega
    · have ht := Nat.dvd_sub hdp hd2
      have hle := Nat.le_of_dvd (by omega : 0<p^T-2*(n-i)) ht
      omega
  exact (sum_le_sum each).trans (by simp)

private theorem choose_offset {p e : ℕ} (hp : p.Prime) (ho : p≠2) (r : ℕ) :
    ∃ a<p^e, 2*a+1 ≡ 2*r [MOD p^e] := by
  let q := p^e
  have hq := pow_pos hp.pos e
  have hodd : q%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two ho).pow
  let u := (q+1)/2
  let a := (r+q-u)%q
  have hu : 2*u=q+1 := by dsimp [u]; omega
  have hqu : u≤q := by omega
  refine ⟨a,Nat.mod_lt _ hq,?_⟩
  have hcon : 2*a+1 ≡ 2*(r+q-u)+1 [MOD q] := ((Nat.mod_modEq (r+q-u) q).mul_left 2).add_right 1
  have hi : 2*(r+q-u)+1=2*r+q := by omega
  exact hcon.trans (by rw [hi]; exact Nat.add_mod_right ..)

theorem local_counterexamples {p L e : ℕ} (hp : p.Prime) (ho : p≠2)
    (hshort : p^e+(p-1)/2<L) (r A : ℕ) :
    ∃ n≥A, L≤n ∧ n ≡ r [MOD p^e] ∧
      (n.descFactorial L).factorization p ≤ carries p n ∧
      ∃ j<L, p∣n-j ∧ carries p (n-j)=0 ∧ ¬n-j∣(n-j).centralBinom := by
  obtain ⟨a,ha,hres⟩ := choose_offset (e:=e) hp ho r
  let w := Nat.log p (max (2*a+1) (2*L))+1
  let T := w+L*w+e+2*A+2*L+2*p+2
  let n := (p^T+1)/2+a
  let j := a+(p+1)/2
  have hw : max (2*a+1) (2*L)<p^w := Nat.lt_pow_succ_log_self hp.one_lt _
  have big := Nat.lt_pow_self hp.one_lt (n:=T)
  have heo : p^T%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two ho).pow
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two ho)
  have hn : 2*n=p^T+(2*a+1) := by dsimp [n]; omega
  have hAL : A≤n ∧ L≤n := by
    have hA : 2*A≤T := by dsimp [T]; omega
    have hL : 2*L≤T := by dsimp [T]; omega
    omega
  have hT : 0<T := by dsimp [T]; omega
  have heT : e≤T := by dsimp [T]; omega
  have hST : w+L*w≤T := by dsimp [T]; omega
  have hj : j<L := by dsimp [j]; omega
  have heq : 2*(n-j)+p=p^T := by dsimp [j] at *; omega
  have hz := midpoint_zero hp ho hT heq
  have hnpos : n-j≠0 := by omega
  have vpos := hp.factorization_pos_of_dvd hnpos hz.1
  have hm : 2*n ≡ 2*r [MOD p^e] := by
    rw [hn]
    exact (by simpa using (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow p heT)).add_right (2*a+1) :
      p^T+(2*a+1) ≡ 2*a+1 [MOD p^e]).trans hres
  have hc : (p^e).Coprime 2 := (hp.coprime_iff_not_dvd.mpr (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).pow_left _
  refine ⟨n,hAL.1,hAL.2,hm.cancel_left_of_coprime hc,
    (midpoint_demand hp hAL.2 hn hw (by omega)).trans (midpoint_supply hp ho hn (by omega) hST),
    j,hj,hz.1,hz.2,?_⟩
  intro hd
  have hh := (Nat.factorization_le_iff_dvd hnpos (Nat.centralBinom_ne_zero _)).mpr hd p
  change (n-j).factorization p ≤ carries p (n-j) at hh
  omega

end Erdos396.MidpointNecessity
#print axioms Erdos396.MidpointNecessity.midpoint_zero
#print axioms Erdos396.MidpointNecessity.midpoint_supply
#print axioms Erdos396.MidpointNecessity.midpoint_demand
#print axioms Erdos396.MidpointNecessity.local_counterexamples
