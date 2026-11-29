import BinaryQuotientIndex

example {a k d : ℕ} (ha : 0<a) (ok : Odd k) (dprime : d.Prime) (dodd : Odd d) (dk : d∣k)
    (large : ∀p : ℕ, p.Prime → p∣(2^(a*k)+1)/(2^a+1) → 2^a<p) :
    ordCompl[d] (ordCompl[2] a) ≤ d-2 :=
  BinaryQuotientIndex.odd_coprime_part_bound ha ok dprime dodd dk large

-- Equality m=d−2 occurs under the numerical prime-divisor hypothesis.
example : 3=5-2 ∧ 3∣3 ∧ ¬5∣3 ∧ ∀p : ℕ, p.Prime → p∣(2^(3*5)+1)/(2^3+1) → 2^3<p := by
  refine ⟨rfl,dvd_refl 3,by decide,?_⟩
  intro p pr div
  rw [show (2^(3*5)+1)/(2^3+1)=11*331 by decide] at div
  rcases pr.dvd_mul.mp div with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp h
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 331)).mp h
    omega

#print axioms BinaryQuotientIndex.index_bound
