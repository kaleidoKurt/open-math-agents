import PellFinite

/-! Critical values and digit permutations for the shifted Pell endpoints. -/
namespace Erdos396.PellSupply

theorem critical_product (r : ℕ) :
    (49 * W (4*r))^2 = 4*(endpoint r-2)*(24*endpoint r+1) := by
  have hw : W (4*r) = U (2*r)*W (2*r) + W (2*r)*U (2*r) := by
    rw [show 4*r=2*r+2*r by omega]
    exact Pell.yn_add _ _ _
  have hu : U (2*r)^2 = 1+24*W (2*r)^2 := by
    have eq : U (2*r)*U (2*r)-24*W (2*r)*W (2*r)=1 := Pell.pell_eq _ _
    rw [←pow_two,show 24*W (2*r)*W (2*r)=24*W (2*r)^2 by ring] at eq
    omega
  calc
    (49*W (4*r))^2 = 4*(49*W (2*r)^2)*(49*U (2*r)^2) := by rw [hw]; ring
    _ = 4*(endpoint r-2)*(24*endpoint r+1) := by
      rw [hu]
      simp only [endpoint,Nat.add_sub_cancel_left]
      ring

/-- Taking an arbitrary positive-step subsequence and subtracting a fixed
offset preserves the distance law with the indicated change in scale. -/
theorem scaled_subsequence {f : ℕ → ℕ} {p c : ℕ}
    (mono : StrictMono f) (scale : Scales f p c) {a h d : ℕ}
    (hh : 0<h) (hd : d≤f a) :
    StrictMono (fun t => f (a+h*t)-d) ∧
    Scales (fun t => f (a+h*t)-d) p (c+h.factorization p) := by
  have inc {s t : ℕ} (st : s<t) : a+h*s<a+h*t :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left st hh) _
  have above (t : ℕ) : d≤f (a+h*t) :=
    hd.trans (mono.monotone (Nat.le_add_right _ _))
  constructor
  · intro s t st
    have := mono (inc st)
    have := above s
    dsimp only
    omega
  · intro s t st
    have f_lt := mono (inc st)
    have ds := above s
    have cut : (f (a+h*t)-d) - (f (a+h*s)-d) = f (a+h*t)-f (a+h*s) := by omega
    have dist : a+h*t-(a+h*s) = h*(t-s) := by
      rw [Nat.add_sub_add_left,Nat.mul_sub]
    change ((f (a+h*t)-d)-(f (a+h*s)-d)).factorization p = _
    rw [cut,scale _ _ (inc st),dist,
      Nat.factorization_mul hh.ne' (Nat.sub_pos_of_lt st).ne',Finsupp.add_apply,Nat.add_assoc]

theorem shifted_pell_digit_class {p r D K a h d : ℕ} (hp : p.Prime)
    (hr : 0<r) (hD : 0<D) (hh : 0<h) (hd : d≤endpoint (r+D*a))
    (regular : (W (4*r)).factorization p<K)
    (period : ∀ k : ℕ,U (2*D*k) ≡ 1 [MOD p^K] ∧ W (2*D*k) ≡ 0 [MOD p^K])
    (length word : ℕ) :
    let scale := (49:ℕ).factorization p + (W (4*r)).factorization p +
      (W (2*D)).factorization p + h.factorization p
    ∃! t : Fin (p^length),
      (endpoint (r+D*(a+h*t.val))-d)/p^scale ≡ word [MOD p^length] := by
  let f := fun t => endpoint (r+D*t)
  have inc : StrictMono f := fun _ _ st =>
    endpoint_strict (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left st hD) _)
  obtain ⟨hm,hs⟩ := scaled_subsequence (f:=f) inc
    (pell_scales hp hr hD regular period) hh hd
  exact unique_digit_class hm hp hs length word

end Erdos396.PellSupply

#print axioms Erdos396.PellSupply.critical_product
#print axioms Erdos396.PellSupply.scaled_subsequence
#print axioms Erdos396.PellSupply.shifted_pell_digit_class
