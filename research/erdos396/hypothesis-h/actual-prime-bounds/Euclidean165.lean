import Signs165

/-! Exact leading coefficient and degree drop of the actual monic division remainder in Mathlib. -/
open Erdos396.Horner Polynomial
namespace Erdos396.Rows165
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem coeff_ev (s : List ℤ) (i : ℕ) : (ev (X:ℤ[X]) s).coeff i = (s[i]?).getD 0 := by
  induction s generalizing i with
  | nil => simp [ev]
  | cons a s ih =>
    have e : (a:ℤ[X]) = C a := (map_intCast (C:ℤ →+* ℤ[X]) a).symm
    cases i with
    | zero =>
      change ((a:ℤ[X])+X*ev X s).coeff 0 = a
      rw [coeff_add,intCast_coeff_zero,coeff_X_mul_zero,add_zero]
      rfl
    | succ i =>
      change ((a:ℤ[X])+X*ev X s).coeff (i+1) = (s[i]?).getD 0
      rw [coeff_add,e,coeff_C_of_ne_zero (by omega),zero_add,coeff_X_mul,ih]

private theorem degree_ev {s : List ℤ} {d : ℕ} {c : ℤ}
    (hlen : s.length = d+1) (hc : (s[d]?).getD 0 = c) (h0 : c ≠ 0) :
    (ev (X:ℤ[X]) s).natDegree = d ∧ (ev (X:ℤ[X]) s).leadingCoeff=c := by
  have hcap : (ev (X:ℤ[X]) s).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_ev,List.getElem?_eq_none (by omega : s.length ≤ i)]
    rfl
  have hh : (ev (X:ℤ[X]) s).coeff d = c := (coeff_ev s d).trans hc
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hcap (by rwa [hh])
  exact ⟨hd,by rwa [← coeff_natDegree,hd]⟩

private def degR (h : ℕ) := (remn h).length-1

private theorem deg_data {h : ℕ} (hd : h ∣ 165) :
    (remn h).length = degR h+1 ∧ (remn h)[degR h]?.getD 0 = -coef h ∧ 0<coef h ∧
      degR h+drop h=level h * (2*h).totient ∧ 0<drop h ∧
      zero (add (add (mon 165) [1]) (scale (-1) (add (mul (quot h) (power (row h) (level h))) (remn h)))) = true := by
  have hh : h ∈ (165:ℕ).divisors := Nat.mem_divisors.mpr ⟨hd,by decide⟩
  rw [show (165:ℕ).divisors = {1,3,5,11,15,33,55,165} by decide] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem euclidean_remainder {h : ℕ} (hd : h∣165) :
    let H := cyclotomic (2*h) ℤ
    let R := ((X:ℤ[X])^165+1) %ₘ H^(level h)
    R = ev X (remn h) ∧ R.leadingCoeff = -coef h ∧ R.leadingCoeff < 0 ∧
      R.natDegree + drop h = (H^(level h)).natDegree := by
  obtain ⟨hlen,hlc,hpos,hdegree,hdrop,ha⟩ := deg_data hd
  obtain ⟨hrd,hl⟩ := degree_ev hlen hlc (by omega)
  have hs := check_eq (X:ℤ[X]) _ _ ha
  simp only [ev_add,ev_mon,ev,Int.cast_one,mul_zero,add_zero,ev_mul,ev_power,canonical hd] at hs
  let H := cyclotomic (2*h) ℤ
  have hdeg : (ev (X:ℤ[X]) (remn h)).natDegree + drop h = (H^(level h)).natDegree := by
    rw [hrd,natDegree_pow,natDegree_cyclotomic]
    exact hdegree
  have hr := (div_modByMonic_unique (f := (X:ℤ[X])^165+1) (ev (X:ℤ[X]) (quot h)) (ev X (remn h))
    ((cyclotomic.monic (2*h) ℤ).pow (level h)) ⟨by simpa only [add_comm,mul_comm] using hs.symm,
      degree_lt_degree (by change _ < (H^(level h)).natDegree; omega)⟩).2
  dsimp only
  rw [hr]
  exact ⟨rfl,hl,by omega,hdeg⟩

end Erdos396.Rows165
#print axioms Erdos396.Rows165.euclidean_remainder
