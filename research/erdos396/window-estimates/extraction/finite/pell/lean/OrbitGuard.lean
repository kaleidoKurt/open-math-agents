import PellFinite

/-! Exact final statement using the original Pell-coordinate formula. -/
namespace Erdos396.PellSupply

theorem square_row (r : ℕ) : endpoint r-2=(14*U r*W r)^2 := by
  have hw : W (r+r)=U r*W r+W r*U r := Pell.yn_add _ _ _
  rw [endpoint,two_mul,hw,Nat.add_sub_cancel_left]
  ring

theorem infinitely_many_fixed_prime_tests (N : ℕ) (hN : 0<N) (S : Finset ℕ)
    (hp : ∀ p∈S,p.Prime) : ∀ A : ℕ, ∃ r≥A, N∣r ∧
    let n := (49*(2*(Pell.xn (a:=5) (by decide) r)^2-1)^2-1)/24
    ∀ p∈S,(n.descFactorial 19).factorization p≤n.centralBinom.factorization p := by
  obtain ⟨R,T,_,hT,hR,hNT,hall⟩ := width_nineteen N hN S hp
  intro A
  refine ⟨R+T*A,(Nat.le_mul_of_pos_left A hT).trans (Nat.le_add_left _ _),
    dvd_add hR (dvd_mul_of_dvd_left hNT A),?_⟩
  dsimp only
  intro p h
  simpa only [endpoint_formula,U] using hall A p h

end Erdos396.PellSupply

example : ∀ (N : ℕ), 0<N → ∀ S : Finset ℕ, (∀ p∈S,p.Prime) → ∀ A : ℕ,
    ∃ r≥A, N∣r ∧
    let n := (49*(2*(Pell.xn (a:=5) (by decide) r)^2-1)^2-1)/24
    ∀ p∈S,(n.descFactorial 19).factorization p ≤ n.centralBinom.factorization p :=
  @_root_.Erdos396.PellSupply.infinitely_many_fixed_prime_tests

#print axioms Erdos396.PellSupply.square_row
#print axioms Erdos396.PellSupply.infinitely_many_fixed_prime_tests
