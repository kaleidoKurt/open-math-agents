import ReusableSquare

namespace OMA.ElevenPrimeInputs
open Finset E11EightMod48 ElevenSquareBand

set_option maxHeartbeats 1000000 in
theorem squareImpossible {a p : ℕ} {R : Finset ℕ}
    (mod16 : a%16=8) (cutoff : 262≤a)
    (ordinary : ∀q∈R,q.Prime ∧ q≠2 ∧ q∉insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ))
    (balance : (2^a+1)*2^18*(∏q∈R,(q+1))=2^(a+1)*(3^6*257)*(∏q∈R,q))
    (budget : (∑q∈R,(q+1).factorization 3)≤6) (five : 5∈R)
    (pp : p.Prime) (mod3 : p%3=2) (quotient : a/8=p^2) : False := by
  classical
  have form : a = 8*p^2 := by omega
  have large : 7 ≤ p := by
    by_contra! low
    interval_cases p <;> norm_num at form mod3 <;> omega
  have odd := pp.odd_of_ne_two (by omega)
  have mod6 : p%6=5 := by obtain ⟨k,hk⟩ := odd; omega
  let S := (2^a+1)/257
  have src_initial : S*257 = 2^a+1 := by
    dsimp only [S]
    rw [form]
    exact ElevenEight.initial_form (odd.pow (n:=2))
  have H : ((∀r∈R, r.Prime ∧ r≠2 ∧ r≠3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) ∧ 5∈R ∧
      S*257=2^a+1 ∧ S*2^18*(∏r∈R,(r+1))=2^(a+1)*3^6*(∏r∈R,r) ∧
      (∑r∈R,(r+1).factorization 3)≤6) := by
    refine ⟨fun r hr => ⟨(ordinary r hr).1,(ordinary r hr).2.1,
      fun eq => (ordinary r hr).2.2 (mem_insert.mpr (Or.inl eq))⟩, ?_, five,
      src_initial, ?_, budget⟩
    · apply disjoint_left.mpr
      intro r hr bad
      exact (ordinary r hr).2.2 ((show ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ)=
        insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ) by decide) ▸ bad)
    · rw [←src_initial] at balance
      nlinarith only [balance]
  have au : a=8*(p*p) := by simpa [pow_two] using form
  obtain ⟨D,src,tail⟩ := ElevenEight.split_shapes au odd odd H.2.2.2.1
  have ds : D∣S := src ▸ dvd_mul_left _ _
  have cs : (2^(8*p)+1)/257 ∣ S := src ▸ dvd_mul_right _ _
  obtain ⟨T,ct⟩ := ElevenEight.piece_exists H cs
  obtain ⟨U,du⟩ := ElevenEight.piece_exists H ds
  have no3 : ¬3∣S := by
    intro d
    have all : 3∣2^(a)+1 := H.2.2.2.1 ▸ d.mul_right 257
    have rem := Nat.mod_eq_zero_of_dvd all
    rw [form,pow_mul,Nat.add_mod,Nat.pow_mod] at rem
    norm_num at rem
  have free := ElevenEight.second_free H ct du src no3 large pp.two_le (ElevenEight.initial_form odd) tail
  obtain ⟨t,val⟩ := ElevenEight.piece_numeric H du ds no3
  obtain ⟨ord,close,unique,square,lo,hi,_⟩ := ElevenEight.piece_properties H du
  rw [free,pow_zero,one_mul] at val
  have sPos : 0<S := by omega
  have cr : 0<(D:ℚ) := by exact_mod_cast Nat.pos_of_dvd_of_pos ds sPos
  have div : (∏q∈U,(((q:ℚ)+1)/q))=(2:ℚ)^t/D := (eq_div_iff cr.ne').mpr val
  have low : D≤2^t := by
    change 1≤(∏q∈U,(((q:ℚ)+1)/q)) at lo
    rw [div] at lo
    exact_mod_cast (by simpa using (le_div_iff₀ cr).mp lo : (D:ℚ) ≤ 2^t)
  have high : 2^t≤2*D := by
    have upper : (∏q∈U,(((q:ℚ)+1)/q))≤2 := hi.trans (by norm_num)
    rw [div] at upper
    exact_mod_cast (div_le_iff₀ cr).mp upper
  have no3succ (r : ℕ) (hr : r∈U) : ¬3∣r+1 := by
    intro d
    have cost := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) d
    have one := Finset.single_le_sum (f:=fun x : ℕ => (x+1).factorization 3)
      (fun x _ => Nat.zero_le _) hr
    change (r+1).factorization 3≤(fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U at one
    rw [free] at one
    exact (Nat.not_le_of_lt cost) one
  have mem := ElevenEight.free_mersenne H du ds no3 (show Even (8*p) from ⟨4*p,by omega⟩)
    (by omega) pp.two_le tail free
  exfalso
  apply no_square_forest p large mod6 (Nat.pow_le_pow_right (by decide) (by omega)) U
    (fun q h => ⟨(ord q h).1,(ord q h).2.1⟩) ?_ unique ?_ ?_ mem no3succ
  · intro r hr q qp nt d
    exact close r hr q qp nt (fun eq => no3succ r hr (eq ▸ d)) d
  · intro r hr q qp nt d2
    have d := (dvd_pow_self q (by decide : 2≠0)).trans d2
    exact square r hr q qp nt (fun eq => no3succ r hr (eq ▸ d)) d d2
  · rw [← EvenLayer.dyadic_value (by omega : 1≤8*p) pp.two_le tail low high,←div]
    apply prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (ord q hq).1.ne_zero
    rw [add_div,div_self nz]

end OMA.ElevenPrimeInputs
#print axioms OMA.ElevenPrimeInputs.squareImpossible
