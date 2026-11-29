import PolynomialCarry
import WindowBridge
namespace Erdos396.Hypothesis

/-- Here f = X³+X and H = X.  At X = 13 the quotient modulo H² is
13, its residue modulo 5 is 3, and the polynomial site is 442. -/
example : 13^2 ≤ 2*(442%13^2) ∧ 1 ≤ (442:ℕ).centralBinom.factorization 13 :=
  evaluated_quotient (M:=5) (A:=1) (b:=1) (H:=13) (Q:=13) (R:=13) (f:=2210)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

example : (13:ℤ)/25=1/2 ∧ (25:ℤ) ≤ 2*(13%25) :=
  midpoint (P:=25) (s:=13) (M:=2) (c:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
example : ¬((25:ℤ) ≤ 2*(12%25)) := by decide

example : (24:ℤ)/25=5/5-1 ∧ (25:ℤ) ≤ 2*(24%25) :=
  zero_from_below (P:=25) (s:=24) (M:=5) (c:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
example : ¬((25:ℤ) ≤ 2*(25%25)) := by decide

end Erdos396.Hypothesis
