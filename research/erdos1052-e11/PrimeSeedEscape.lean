import Mathlib

namespace OMA.ElevenPrimeSeedEscape

/-- A genuine cyclotomic seed can look like 1 at every prescribed odd
modulus, even for arbitrarily large prime multipliers in the required class. -/
theorem residual_one_at_odd_modulus (m H : ℕ) (hm : Odd m) :
    ∃ p S : ℕ, p.Prime ∧ H < p ∧ p ≡ 1 [MOD 3] ∧
      257*S = 2^(8*p)+1 ∧ S ≡ 1 [MOD m] := by
  let N := 257*m
  have oddN : Odd N := (by decide : Odd (257:ℕ)).mul hm
  have posN : 0 < N := by rcases oddN with ⟨n, hn⟩; omega
  have cp : (256:ℕ).Coprime N := by
    simpa only [show (2:ℕ)^8=256 by decide] using oddN.coprime_two_left.pow_left 8
  have phi := Nat.totient_pos.mpr posN
  obtain ⟨p, pp, Hp, modp⟩ := Nat.exists_prime_gt_modEq_one (k:=3*N.totient) H (by positivity)
  have mod3 : p ≡ 1 [MOD 3] := modp.of_dvd (Nat.dvd_mul_right 3 _)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' pp.pos).mp modp.symm
  have exp : p = N.totient*(3*k)+1 := by rw [← Nat.mul_assoc, Nat.mul_comm N.totient 3]; omega
  have powmod : 256^p ≡ 256 [MOD N] := by
    rw [exp, pow_succ, pow_mul]
    simpa using ((Nat.ModEq.pow_totient cp).pow (3*k)).mul_right 256
  have plus : 256^p+1 ≡ 257 [MOD 257*m] := powmod.add_right 1
  have div : 257 ∣ 256^p+1 := by
    have h := plus.of_dvd (Nat.dvd_mul_right 257 m)
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (by decide))
  rcases div with ⟨S, hS⟩
  refine ⟨p, S, pp, Hp, mod3, ?_, ?_⟩
  · rw [pow_mul, show (2:ℕ)^8=256 by decide]
    exact hS.symm
  · apply Nat.ModEq.mul_left_cancel' (c:=257) (by decide)
    simpa [hS] using plus

/-- All final divisibility-sieve tests except the two displayed indices
hold automatically for a prime multiplier. -/
theorem only_two_sieve_indices {p d : ℕ} (pp : p.Prime)
    (h : (8*p)%(2*d)=d) : d=8 ∨ d=8*p := by
  let k := 8*p/(2*d)
  have eq : 8*p=(2*k+1)*d := by
    have hdiv := Nat.mod_add_div (8*p) (2*d)
    change (8*p)%(2*d)+(2*d)*k=8*p at hdiv
    rw [h] at hdiv
    nlinarith
  have cop : (2*k+1).Coprime 8 := by
    have ho : Odd (2*k+1) := ⟨k,rfl⟩
    simpa only [show (2:ℕ)^3=8 by decide] using ho.coprime_two_right.pow_right 3
  have dv : 2*k+1 ∣ 8*p := ⟨d,eq⟩
  rcases pp.eq_one_or_self_of_dvd _ (cop.dvd_of_dvd_mul_left dv) with h|h
  · right; rw [h,one_mul] at eq; exact eq.symm
  · left; rw [h] at eq
    exact Nat.eq_of_mul_eq_mul_left pp.pos (by simpa only [Nat.mul_comm 8 p] using eq.symm)

/-- The true residual seed can avoid an arbitrary fixed set of odd primes. -/
theorem avoid_finite_primes (F : Finset ℕ) (H : ℕ)
    (hf : ∀q∈F, q.Prime ∧ Odd q) :
    ∃ p S : ℕ, p.Prime ∧ H < p ∧ p ≡ 1 [MOD 3] ∧
      257*S = 2^(8*p)+1 ∧ ∀ q∈F, ¬q∣S := by
  have odd_prod (T : Finset ℕ) (hT : ∀q∈T, Odd q) : Odd (∏q∈T,q) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert t T ht ih =>
      rw [Finset.prod_insert ht]
      exact (hT t (by simp)).mul (ih fun q hq => hT q (by simp [hq]))
  obtain ⟨p,S,pp,hH,pm,eq,sm⟩ := residual_one_at_odd_modulus _ H (odd_prod F fun q h => (hf q h).2)
  refine ⟨p,S,pp,hH,pm,eq,?_⟩
  intro q hq qs
  have q1 : (1:ℕ) ≡ 0 [MOD q] :=
    ((sm.of_dvd (Finset.dvd_prod_of_mem (fun r : ℕ => r) hq)).symm).trans (Nat.modEq_zero_iff_dvd.mpr qs)
  exact (hf q hq).1.not_dvd_one (Nat.modEq_zero_iff_dvd.mp q1)

/-- Four successive exact, three-free, unary suppliers on the open socket
19. Each remains ineligible as a seed since it is 3 modulo 4. -/
theorem unary_prefix :
    (151:ℕ).Prime ∧ (4831:ℕ).Prime ∧ (154591:ℕ).Prime ∧ (1236727:ℕ).Prime ∧
    151+1=2^3*19 ∧ 4831+1=2^5*151 ∧ 154591+1=2^5*4831 ∧ 1236727+1=2^3*154591 ∧
    (∀q ∈ [151,4831,154591,1236727], q%4=3 ∧ q%3=1 ∧ q%5≠4) ∧
    282007899=257*3^4*23*31*19 ∧ 18356146468767=257*3^4*23*31*1236727 ∧
    2^(29+3+5+5+3)<2*18356146468767 := by
  norm_num

#print axioms residual_one_at_odd_modulus
#print axioms only_two_sieve_indices
#print axioms avoid_finite_primes
#print axioms unary_prefix

end OMA.ElevenPrimeSeedEscape
