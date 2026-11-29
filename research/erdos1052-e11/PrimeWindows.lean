import BoundedSeed
import PrimeSeedEscape

/-! Uniform consequences of the prime-multiplier theorem for the exponent-eleven sieve. -/
namespace OMA.ElevenPrimeWindows
open ElevenBoundedSeed ElevenPrimeSeedEscape ElevenSquareBand

/-- At the binary exponents in the registered statement, a window `a mod (2d) = d`
can only see the fixed binary part or the entire exponent. -/
theorem window_dichotomy {n d : ℕ} (hn : Candidate n)
    (hit : padicValNat 2 n % (2*d) = d) : d=8 ∨ d=padicValNat 2 n := by
  obtain ⟨perfect, repeated, eleven, residue, large, _⟩ := hn
  let p := 2 * (padicValNat 2 n / 16) + 1
  have form : padicValNat 2 n = 8*p := by dsimp [p]; omega
  have odd : Odd p := ⟨_,rfl⟩
  have prime := multiplier_is_prime perfect repeated eleven form odd large
  rw [form] at hit ⊢
  exact only_two_sieve_indices prime hit

/-- Any finite collection of noninitial windows bounds the exponent by its largest index. -/
theorem finite_window_bound {n : ℕ} (hn : Candidate n) (D : Finset ℕ) (skip : 8 ∉ D)
    (hit : ∃d ∈ D, padicValNat 2 n % (2*d) = d) : padicValNat 2 n ≤ D.sup id := by
  obtain ⟨d,hd,eq⟩ := hit
  have da := (window_dichotomy hn eq).resolve_left (fun h => skip (h ▸ hd))
  rw [←da]
  exact Finset.le_sup (f:=id) hd

/-- On any branch, removing finitely many noninitial divisibility windows preserves
the uniform-bound problem in both directions. -/
theorem bound_iff_away_from_finite_windows (branch : ℕ → Prop) (D : Finset ℕ) (skip : 8 ∉ D) :
    (∃A : ℕ, ∀n, Candidate n → branch n → padicValNat 2 n ≤ A) ↔
    (∃B : ℕ, ∀n, Candidate n → branch n →
      (∀d ∈ D, padicValNat 2 n % (2*d) ≠ d) → padicValNat 2 n ≤ B) := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨A,fun n hn hb _ => h n hn hb⟩
  · rintro ⟨B,h⟩
    refine ⟨max B (D.sup id),fun n hn hb => ?_⟩
    by_cases free : ∀d ∈ D, padicValNat 2 n % (2*d) ≠ d
    · exact (h n hn hb free).trans (le_max_left ..)
    · push Not at free
      exact (finite_window_bound hn D skip free).trans (le_max_right ..)

private theorem geom257 (k : ℕ) :
    ∃S : ℕ, 257*S=256^(2*k+1)+1 ∧ S ≡ 2*k+1 [MOD 257] := by
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨S,form,sm⟩ := ih
    have pos : 0<S := by omega
    let S' := 65536*S-255
    have val : S'+255=65536*S := Nat.sub_add_cancel (by omega)
    refine ⟨S',?_,?_⟩
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add]
      norm_num only [Nat.reducePow]
      omega
    · change S%257=(2*k+1)%257 at sm
      change S'%257=(2*(k+1)+1)%257
      omega

/-- The distinguished prime 257 divides the stripped source only when it divides
the multiplier itself. -/
theorem stripped_mod257 {p S : ℕ} (odd : Odd p) (form : 257*S = 2^(8*p)+1) :
    S ≡ p [MOD 257] := by
  obtain ⟨k,hk⟩ := odd
  have eq : p=2*k+1 := by omega
  rw [eq] at form ⊢
  obtain ⟨T,hT,tm⟩ := geom257 k
  rw [pow_mul,show (2:ℕ)^8=256 by decide] at form
  have same : S=T := Nat.eq_of_mul_eq_mul_left (by decide : 0<257) (form.trans hT.symm)
  exact same ▸ tm

/-- For every sufficiently large prime multiplier in either residue class, every
prime of the genuine stripped source is larger than 32 times the multiplier. -/
theorem all_stripped_primes_large {p S q : ℕ} (pp : p.Prime) (odd : Odd p) (ne : p≠257)
    (form : 257*S=2^(8*p)+1) (qp : q.Prime) (qs : q∣S) :
    32*p ∣ q-1 ∧ 32*p < q := by
  have ne257 : q≠257 := by
    intro eq
    have z : S ≡ 0 [MOD 257] := Nat.modEq_zero_iff_dvd.mpr (eq ▸ qs)
    have dp := Nat.modEq_zero_iff_dvd.mp ((stripped_mod257 odd form).symm.trans z)
    exact ne ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) pp).mp dp).symm
  have d : q∣2^(8*p)+1 := form ▸ qs.mul_left 257
  have div := seed_progression pp odd ⟨qp,ne257,d⟩
  have pos := qp.two_le
  have lower := Nat.le_of_dvd (show 0<q-1 by omega) div
  exact ⟨div,by omega⟩

#print axioms window_dichotomy
#print axioms finite_window_bound
#print axioms bound_iff_away_from_finite_windows
#print axioms stripped_mod257
#print axioms all_stripped_primes_large
end OMA.ElevenPrimeWindows
