import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Exclusions for the exponent-eleven case of Erdős 1052. The modular exponentiation proof is adapted from MatriX- (PR 42675). The balance and prime-source lemmas are from the accepted ancestor reductions. The Cunningham Project lists the numerical divisors of the powers of two. FactorDB supplied three auxiliary factorizations for the full table. All primality certificates, divisibilities and modular computations are checked here in the kernel. The parent desk already reported the exclusion for the divisor 53 (see note 192437). -/
namespace OMA.ElevenPow
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

end OMA.ElevenPow

namespace OMA.ElevenPratt
open OMA.ElevenPow

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)


end OMA.ElevenPratt

namespace OMA.ElevenSeedPrimes
theorem prime_101 : Nat.Prime 101 := by
  apply OMA.ElevenPratt.certify 101 2 7 [2, 2, 5, 5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_103 : Nat.Prime 103 := by
  apply OMA.ElevenPratt.certify 103 5 7 [2, 3, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_107 : Nat.Prime 107 := by
  apply OMA.ElevenPratt.certify 107 2 7 [2, 53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_109 : Nat.Prime 109 := by
  apply OMA.ElevenPratt.certify 109 6 7 [2, 2, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_113 : Nat.Prime 113 := by
  apply OMA.ElevenPratt.certify 113 3 7 [2, 2, 2, 2, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_127 : Nat.Prime 127 := by
  apply OMA.ElevenPratt.certify 127 3 7 [2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_131 : Nat.Prime 131 := by
  apply OMA.ElevenPratt.certify 131 2 8 [2, 5, 13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_137 : Nat.Prime 137 := by
  apply OMA.ElevenPratt.certify 137 3 8 [2, 2, 2, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_139 : Nat.Prime 139 := by
  apply OMA.ElevenPratt.certify 139 2 8 [2, 3, 23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_149 : Nat.Prime 149 := by
  apply OMA.ElevenPratt.certify 149 2 8 [2, 2, 37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_151 : Nat.Prime 151 := by
  apply OMA.ElevenPratt.certify 151 6 8 [2, 3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_163 : Nat.Prime 163 := by
  apply OMA.ElevenPratt.certify 163 2 8 [2, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_167 : Nat.Prime 167 := by
  apply OMA.ElevenPratt.certify 167 5 8 [2, 83] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_173 : Nat.Prime 173 := by
  apply OMA.ElevenPratt.certify 173 2 8 [2, 2, 43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_179 : Nat.Prime 179 := by
  apply OMA.ElevenPratt.certify 179 2 8 [2, 89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_181 : Nat.Prime 181 := by
  apply OMA.ElevenPratt.certify 181 2 8 [2, 2, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_193 : Nat.Prime 193 := by
  apply OMA.ElevenPratt.certify 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_197 : Nat.Prime 197 := by
  apply OMA.ElevenPratt.certify 197 2 8 [2, 2, 7, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_239 : Nat.Prime 239 := by
  apply OMA.ElevenPratt.certify 239 7 8 [2, 7, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_251 : Nat.Prime 251 := by
  apply OMA.ElevenPratt.certify 251 6 8 [2, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_257 : Nat.Prime 257 := by
  apply OMA.ElevenPratt.certify 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_271 : Nat.Prime 271 := by
  apply OMA.ElevenPratt.certify 271 6 9 [2, 3, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_281 : Nat.Prime 281 := by
  apply OMA.ElevenPratt.certify 281 3 9 [2, 2, 2, 5, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_307 : Nat.Prime 307 := by
  apply OMA.ElevenPratt.certify 307 5 9 [2, 3, 3, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_347 : Nat.Prime 347 := by
  apply OMA.ElevenPratt.certify 347 2 9 [2, 173] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_173
  · decide +kernel

theorem prime_379 : Nat.Prime 379 := by
  apply OMA.ElevenPratt.certify 379 2 9 [2, 3, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_421 : Nat.Prime 421 := by
  apply OMA.ElevenPratt.certify 421 2 9 [2, 2, 3, 5, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_431 : Nat.Prime 431 := by
  apply OMA.ElevenPratt.certify 431 7 9 [2, 5, 43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_443 : Nat.Prime 443 := by
  apply OMA.ElevenPratt.certify 443 2 9 [2, 13, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_503 : Nat.Prime 503 := by
  apply OMA.ElevenPratt.certify 503 5 9 [2, 251] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_251
  · decide +kernel

theorem prime_571 : Nat.Prime 571 := by
  apply OMA.ElevenPratt.certify 571 3 10 [2, 3, 5, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_593 : Nat.Prime 593 := by
  apply OMA.ElevenPratt.certify 593 3 10 [2, 2, 2, 2, 37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_653 : Nat.Prime 653 := by
  apply OMA.ElevenPratt.certify 653 2 10 [2, 2, 163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_163
  · decide +kernel

theorem prime_659 : Nat.Prime 659 := by
  apply OMA.ElevenPratt.certify 659 2 10 [2, 7, 47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_757 : Nat.Prime 757 := by
  apply OMA.ElevenPratt.certify 757 2 10 [2, 2, 3, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_773 : Nat.Prime 773 := by
  apply OMA.ElevenPratt.certify 773 2 10 [2, 2, 193] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_193
  · decide +kernel

theorem prime_881 : Nat.Prime 881 := by
  apply OMA.ElevenPratt.certify 881 3 10 [2, 2, 2, 2, 5, 11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_887 : Nat.Prime 887 := by
  apply OMA.ElevenPratt.certify 887 5 10 [2, 443] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_443
  · decide +kernel

theorem prime_1009 : Nat.Prime 1009 := by
  apply OMA.ElevenPratt.certify 1009 11 10 [2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1049 : Nat.Prime 1049 := by
  apply OMA.ElevenPratt.certify 1049 3 11 [2, 2, 2, 131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_131
  · decide +kernel

theorem prime_1051 : Nat.Prime 1051 := by
  apply OMA.ElevenPratt.certify 1051 7 11 [2, 3, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1117 : Nat.Prime 1117 := by
  apply OMA.ElevenPratt.certify 1117 2 11 [2, 2, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1129 : Nat.Prime 1129 := by
  apply OMA.ElevenPratt.certify 1129 11 11 [2, 2, 2, 3, 47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1187 : Nat.Prime 1187 := by
  apply OMA.ElevenPratt.certify 1187 2 11 [2, 593] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_593
  · decide +kernel

theorem prime_1289 : Nat.Prime 1289 := by
  apply OMA.ElevenPratt.certify 1289 6 11 [2, 2, 2, 7, 23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1381 : Nat.Prime 1381 := by
  apply OMA.ElevenPratt.certify 1381 2 11 [2, 2, 3, 5, 23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1567 : Nat.Prime 1567 := by
  apply OMA.ElevenPratt.certify 1567 3 11 [2, 3, 3, 3, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1669 : Nat.Prime 1669 := by
  apply OMA.ElevenPratt.certify 1669 2 11 [2, 2, 3, 139] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_139
  · decide +kernel

theorem prime_1783 : Nat.Prime 1783 := by
  apply OMA.ElevenPratt.certify 1783 10 11 [2, 3, 3, 3, 3, 11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_2437 : Nat.Prime 2437 := by
  apply OMA.ElevenPratt.certify 2437 2 12 [2, 2, 3, 7, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_2683 : Nat.Prime 2683 := by
  apply OMA.ElevenPratt.certify 2683 2 12 [2, 3, 3, 149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_149
  · decide +kernel

theorem prime_2687 : Nat.Prime 2687 := by
  apply OMA.ElevenPratt.certify 2687 5 12 [2, 17, 79] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_2711 : Nat.Prime 2711 := by
  apply OMA.ElevenPratt.certify 2711 7 12 [2, 5, 271] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_271
  · decide +kernel

theorem prime_2741 : Nat.Prime 2741 := by
  apply OMA.ElevenPratt.certify 2741 2 12 [2, 2, 5, 137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_137
  · decide +kernel

theorem prime_3109 : Nat.Prime 3109 := by
  apply OMA.ElevenPratt.certify 3109 6 12 [2, 2, 3, 7, 37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_3373 : Nat.Prime 3373 := by
  apply OMA.ElevenPratt.certify 3373 5 12 [2, 2, 3, 281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_281
  · decide +kernel

theorem prime_3581 : Nat.Prime 3581 := by
  apply OMA.ElevenPratt.certify 3581 2 12 [2, 2, 5, 179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_179
  · decide +kernel

theorem prime_3617 : Nat.Prime 3617 := by
  apply OMA.ElevenPratt.certify 3617 3 12 [2, 2, 2, 2, 2, 113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_113
  · decide +kernel

theorem prime_3919 : Nat.Prime 3919 := by
  apply OMA.ElevenPratt.certify 3919 3 12 [2, 3, 653] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_653
  · decide +kernel

theorem prime_4177 : Nat.Prime 4177 := by
  apply OMA.ElevenPratt.certify 4177 5 13 [2, 2, 2, 2, 3, 3, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_4289 : Nat.Prime 4289 := by
  apply OMA.ElevenPratt.certify 4289 3 13 [2, 2, 2, 2, 2, 2, 67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_5081 : Nat.Prime 5081 := by
  apply OMA.ElevenPratt.certify 5081 3 13 [2, 2, 2, 5, 127] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_127
  · decide +kernel

theorem prime_5483 : Nat.Prime 5483 := by
  apply OMA.ElevenPratt.certify 5483 2 13 [2, 2741] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_2741
  · decide +kernel

theorem prime_5527 : Nat.Prime 5527 := by
  apply OMA.ElevenPratt.certify 5527 5 13 [2, 3, 3, 307] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_307
  · decide +kernel

theorem prime_5791 : Nat.Prime 5791 := by
  apply OMA.ElevenPratt.certify 5791 6 13 [2, 3, 5, 193] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_193
  · decide +kernel

theorem prime_7043 : Nat.Prime 7043 := by
  apply OMA.ElevenPratt.certify 7043 2 13 [2, 7, 503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_503
  · decide +kernel

theorem prime_7151 : Nat.Prime 7151 := by
  apply OMA.ElevenPratt.certify 7151 7 13 [2, 5, 5, 11, 13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_10163 : Nat.Prime 10163 := by
  apply OMA.ElevenPratt.certify 10163 2 14 [2, 5081] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_5081
  · decide +kernel

theorem prime_10313 : Nat.Prime 10313 := by
  apply OMA.ElevenPratt.certify 10313 3 14 [2, 2, 2, 1289] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1289
  · decide +kernel

theorem prime_11171 : Nat.Prime 11171 := by
  apply OMA.ElevenPratt.certify 11171 2 14 [2, 5, 1117] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_1117
  · decide +kernel

theorem prime_11369 : Nat.Prime 11369 := by
  apply OMA.ElevenPratt.certify 11369 3 14 [2, 2, 2, 7, 7, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_12437 : Nat.Prime 12437 := by
  apply OMA.ElevenPratt.certify 12437 2 14 [2, 2, 3109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_3109
  · decide +kernel

theorem prime_14303 : Nat.Prime 14303 := by
  apply OMA.ElevenPratt.certify 14303 5 14 [2, 7151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_7151
  · decide +kernel

theorem prime_15809 : Nat.Prime 15809 := by
  apply OMA.ElevenPratt.certify 15809 3 14 [2, 2, 2, 2, 2, 2, 13, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_19267 : Nat.Prime 19267 := by
  apply OMA.ElevenPratt.certify 19267 3 15 [2, 3, 13, 13, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_19777 : Nat.Prime 19777 := by
  apply OMA.ElevenPratt.certify 19777 11 15 [2, 2, 2, 2, 2, 2, 3, 103] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_103
  · decide +kernel

theorem prime_20327 : Nat.Prime 20327 := by
  apply OMA.ElevenPratt.certify 20327 5 15 [2, 10163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_10163
  · decide +kernel

theorem prime_20627 : Nat.Prime 20627 := by
  apply OMA.ElevenPratt.certify 20627 2 15 [2, 10313] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_10313
  · decide +kernel

theorem prime_21397 : Nat.Prime 21397 := by
  apply OMA.ElevenPratt.certify 21397 2 15 [2, 2, 3, 1783] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1783
  · decide +kernel

theorem prime_22739 : Nat.Prime 22739 := by
  apply OMA.ElevenPratt.certify 22739 2 15 [2, 11369] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_11369
  · decide +kernel

theorem prime_28607 : Nat.Prime 28607 := by
  apply OMA.ElevenPratt.certify 28607 5 15 [2, 14303] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact prime_14303
  · decide +kernel

theorem prime_40879 : Nat.Prime 40879 := by
  apply OMA.ElevenPratt.certify 40879 6 16 [2, 3, 3, 3, 757] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_757
  · decide +kernel

theorem prime_41771 : Nat.Prime 41771 := by
  apply OMA.ElevenPratt.certify 41771 2 16 [2, 5, 4177] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_4177
  · decide +kernel

theorem prime_43441 : Nat.Prime 43441 := by
  apply OMA.ElevenPratt.certify 43441 11 16 [2, 2, 2, 2, 3, 5, 181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_181
  · decide +kernel

theorem prime_66701 : Nat.Prime 66701 := by
  apply OMA.ElevenPratt.certify 66701 3 17 [2, 2, 5, 5, 23, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_69439 : Nat.Prime 69439 := by
  apply OMA.ElevenPratt.certify 69439 3 17 [2, 3, 71, 163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_163
  · decide +kernel

theorem prime_77069 : Nat.Prime 77069 := by
  apply OMA.ElevenPratt.certify 77069 2 17 [2, 2, 19267] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_19267
  · decide +kernel

theorem prime_80833 : Nat.Prime 80833 := by
  apply OMA.ElevenPratt.certify 80833 5 17 [2, 2, 2, 2, 2, 2, 3, 421] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_421
  · decide +kernel

theorem prime_85819 : Nat.Prime 85819 := by
  apply OMA.ElevenPratt.certify 85819 2 17 [2, 3, 14303] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_14303
  · decide +kernel

theorem prime_92657 : Nat.Prime 92657 := by
  apply OMA.ElevenPratt.certify 92657 3 17 [2, 2, 2, 2, 5791] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_5791
  · decide +kernel

theorem prime_126961 : Nat.Prime 126961 := by
  apply OMA.ElevenPratt.certify 126961 17 17 [2, 2, 2, 2, 3, 5, 23, 23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_203617 : Nat.Prime 203617 := by
  apply OMA.ElevenPratt.certify 203617 13 18 [2, 2, 2, 2, 2, 3, 3, 7, 101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_101
  · decide +kernel

theorem prime_209333 : Nat.Prime 209333 := by
  apply OMA.ElevenPratt.certify 209333 2 18 [2, 2, 59, 887] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_887
  · decide +kernel

theorem prime_214457 : Nat.Prime 214457 := by
  apply OMA.ElevenPratt.certify 214457 6 18 [2, 2, 2, 11, 2437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2437
  · decide +kernel

theorem prime_255973 : Nat.Prime 255973 := by
  apply OMA.ElevenPratt.certify 255973 5 18 [2, 2, 3, 83, 257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_257
  · decide +kernel

theorem prime_290497 : Nat.Prime 290497 := by
  apply OMA.ElevenPratt.certify 290497 5 19 [2, 2, 2, 2, 2, 2, 3, 17, 89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_356299 : Nat.Prime 356299 := by
  apply OMA.ElevenPratt.certify 356299 2 19 [2, 3, 43, 1381] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1381
  · decide +kernel

theorem prime_522827 : Nat.Prime 522827 := by
  apply OMA.ElevenPratt.certify 522827 2 19 [2, 73, 3581] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_3581
  · decide +kernel

theorem prime_603131 : Nat.Prime 603131 := by
  apply OMA.ElevenPratt.certify 603131 2 20 [2, 5, 11, 5483] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_5483
  · decide +kernel

theorem prime_647617 : Nat.Prime 647617 := by
  apply OMA.ElevenPratt.certify 647617 15 20 [2, 2, 2, 2, 2, 2, 3, 3373] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_3373
  · decide +kernel

theorem prime_744721 : Nat.Prime 744721 := by
  apply OMA.ElevenPratt.certify 744721 33 20 [2, 2, 2, 2, 3, 5, 29, 107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_107
  · decide +kernel

theorem prime_782209 : Nat.Prime 782209 := by
  apply OMA.ElevenPratt.certify 782209 17 20 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_1071241 : Nat.Prime 1071241 := by
  apply OMA.ElevenPratt.certify 1071241 7 21 [2, 2, 2, 3, 5, 79, 113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_113
  · decide +kernel

theorem prime_1489441 : Nat.Prime 1489441 := by
  apply OMA.ElevenPratt.certify 1489441 11 21 [2, 2, 2, 2, 2, 3, 5, 29, 107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_107
  · decide +kernel

theorem prime_1742677 : Nat.Prime 1742677 := by
  apply OMA.ElevenPratt.certify 1742677 2 21 [2, 2, 3, 13, 11171] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_11171
  · decide +kernel

theorem prime_2054113 : Nat.Prime 2054113 := by
  apply OMA.ElevenPratt.certify 2054113 5 21 [2, 2, 2, 2, 2, 3, 21397] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_21397
  · decide +kernel

theorem prime_2371351 : Nat.Prime 2371351 := by
  apply OMA.ElevenPratt.certify 2371351 3 22 [2, 3, 5, 5, 15809] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_15809
  · decide +kernel

theorem prime_2607359 : Nat.Prime 2607359 := by
  apply OMA.ElevenPratt.certify 2607359 29 22 [2, 13, 17, 17, 347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_347
  · decide +kernel

theorem prime_2643581 : Nat.Prime 2643581 := by
  apply OMA.ElevenPratt.certify 2643581 2 22 [2, 2, 5, 131, 1009] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_131
    · exact prime_1009
  · decide +kernel

theorem prime_2690041 : Nat.Prime 2690041 := by
  apply OMA.ElevenPratt.certify 2690041 11 22 [2, 2, 2, 3, 5, 29, 773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_773
  · decide +kernel

theorem prime_4032409 : Nat.Prime 4032409 := by
  apply OMA.ElevenPratt.certify 4032409 7 22 [2, 2, 2, 3, 19, 37, 239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_239
  · decide +kernel

theorem prime_4443181 : Nat.Prime 4443181 := by
  apply OMA.ElevenPratt.certify 4443181 10 23 [2, 2, 3, 5, 7, 71, 149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_149
  · decide +kernel

theorem prime_10272247 : Nat.Prime 10272247 := by
  apply OMA.ElevenPratt.certify 10272247 3 24 [2, 3, 83, 20627] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_20627
  · decide +kernel

theorem prime_11795239 : Nat.Prime 11795239 := by
  apply OMA.ElevenPratt.certify 11795239 6 24 [2, 3, 3, 7, 13, 19, 379] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_379
  · decide +kernel

theorem prime_12062621 : Nat.Prime 12062621 := by
  apply OMA.ElevenPratt.certify 12062621 2 24 [2, 2, 5, 603131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_603131
  · decide +kernel

theorem prime_15751691 : Nat.Prime 15751691 := by
  apply OMA.ElevenPratt.certify 15751691 2 24 [2, 5, 17, 92657] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_92657
  · decide +kernel

theorem prime_20597041 : Nat.Prime 20597041 := by
  apply OMA.ElevenPratt.certify 20597041 7 25 [2, 2, 2, 2, 3, 3, 5, 28607] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_28607
  · decide +kernel

theorem prime_24649357 : Nat.Prime 24649357 := by
  apply OMA.ElevenPratt.certify 24649357 2 25 [2, 2, 3, 2054113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2054113
  · decide +kernel

theorem prime_30237091 : Nat.Prime 30237091 := by
  apply OMA.ElevenPratt.certify 30237091 2 25 [2, 3, 5, 13, 31, 41, 61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem prime_31722973 : Nat.Prime 31722973 := by
  apply OMA.ElevenPratt.certify 31722973 5 25 [2, 2, 3, 2643581] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2643581
  · decide +kernel

theorem prime_41088989 : Nat.Prime 41088989 := by
  apply OMA.ElevenPratt.certify 41088989 2 26 [2, 2, 10272247] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_10272247
  · decide +kernel

theorem prime_59593691 : Nat.Prime 59593691 := by
  apply OMA.ElevenPratt.certify 59593691 2 26 [2, 5, 13, 19, 23, 1049] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1049
  · decide +kernel

theorem prime_212312431 : Nat.Prime 212312431 := by
  apply OMA.ElevenPratt.certify 212312431 3 28 [2, 3, 3, 5, 11, 214457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_214457
  · decide +kernel

theorem prime_231388057 : Nat.Prime 231388057 := by
  apply OMA.ElevenPratt.certify 231388057 5 28 [2, 2, 2, 3, 3, 3, 1071241] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1071241
  · decide +kernel

theorem prime_14254355329 : Nat.Prime 14254355329 := by
  apply OMA.ElevenPratt.certify 14254355329 13 34 [2, 2, 2, 2, 2, 2, 2, 3, 71, 522827] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_522827
  · decide +kernel

theorem prime_23913791599 : Nat.Prime 23913791599 := by
  apply OMA.ElevenPratt.certify 23913791599 3 35 [2, 3, 97, 41088989] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_41088989
  · decide +kernel

theorem prime_30003977429 : Nat.Prime 30003977429 := by
  apply OMA.ElevenPratt.certify 30003977429 2 35 [2, 2, 107, 1051, 66701] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_107
    · exact prime_1051
    · exact prime_66701
  · decide +kernel

theorem prime_33137243899 : Nat.Prime 33137243899 := by
  apply OMA.ElevenPratt.certify 33137243899 2 35 [2, 3, 11, 113, 4443181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_113
    · exact prime_4443181
  · decide +kernel

theorem prime_131101681409 : Nat.Prime 131101681409 := by
  apply OMA.ElevenPratt.certify 131101681409 3 37 [2, 2, 2, 2, 2, 2, 2, 2, 127, 4032409] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_127
    · exact prime_4032409
  · decide +kernel

theorem prime_132025508897 : Nat.Prime 132025508897 := by
  apply OMA.ElevenPratt.certify 132025508897 3 37 [2, 2, 2, 2, 2, 43, 1187, 80833] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1187
    · exact prime_80833
  · decide +kernel

theorem prime_205719441953 : Nat.Prime 205719441953 := by
  apply OMA.ElevenPratt.certify 205719441953 3 38 [2, 2, 2, 2, 2, 2711, 2371351] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2711
    · exact prime_2371351
  · decide +kernel

theorem prime_286297736737 : Nat.Prime 286297736737 := by
  apply OMA.ElevenPratt.certify 286297736737 7 39 [2, 2, 2, 2, 2, 3, 11, 79, 79, 43441] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_43441
  · decide +kernel

theorem prime_7070469846317 : Nat.Prime 7070469846317 := by
  apply OMA.ElevenPratt.certify 7070469846317 2 43 [2, 2, 85819, 20597041] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_85819
    · exact prime_20597041
  · decide +kernel

theorem prime_29039512946627 : Nat.Prime 29039512946627 := by
  apply OMA.ElevenPratt.certify 29039512946627 2 45 [2, 7, 13, 13, 7043, 1742677] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_7043
    · exact prime_1742677
  · decide +kernel

theorem prime_39654649898881 : Nat.Prime 39654649898881 := by
  apply OMA.ElevenPratt.certify 39654649898881 11 46 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_103
    · exact prime_11795239
  · decide +kernel

theorem prime_195748758767437 : Nat.Prime 195748758767437 := by
  apply OMA.ElevenPratt.certify 195748758767437 5 48 [2, 2, 3, 7, 30237091, 77069] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_30237091
    · exact prime_77069
  · decide +kernel

theorem prime_2964586199370767 : Nat.Prime 2964586199370767 := by
  apply OMA.ElevenPratt.certify 2964586199370767 10 52 [2, 17, 2683, 126961, 255973] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_2683
    · exact prime_126961
    · exact prime_255973
  · decide +kernel

theorem prime_4382485688481880477 : Nat.Prime 4382485688481880477 := by
  apply OMA.ElevenPratt.certify 4382485688481880477 5 62 [2, 2, 3, 7, 7, 7, 47, 97, 3919, 59593691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_3919
    · exact prime_59593691
  · decide +kernel

theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  apply OMA.ElevenPratt.certify 32871186029052837857 3 65 [2, 2, 2, 2, 2, 13, 73, 163, 209333, 31722973] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_163
    · exact prime_209333
    · exact prime_31722973
  · decide +kernel

theorem prime_601209015715120237651 : Nat.Prime 601209015715120237651 := by
  apply OMA.ElevenPratt.certify 601209015715120237651 3 70 [2, 3, 3, 5, 5, 127, 659, 647617, 24649357] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_127
    · exact prime_659
    · exact prime_647617
    · exact prime_24649357
  · decide +kernel

theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  apply OMA.ElevenPratt.certify 3508428556083287152033 5 72 [2, 2, 2, 2, 2, 3, 71, 83, 151, 2607359, 15751691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_151
    · exact prime_2607359
    · exact prime_15751691
  · decide +kernel

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  apply OMA.ElevenPratt.certify 25342605037666235678081 3 75 [2, 2, 2, 2, 2, 2, 2, 5, 59, 69439, 41771, 231388057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_69439
    · exact prime_41771
    · exact prime_231388057
  · decide +kernel

theorem prime_34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  apply OMA.ElevenPratt.certify 34905874893880942231853 2 75 [2, 2, 11, 13, 22739, 20327, 132025508897] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_22739
    · exact prime_20327
    · exact prime_132025508897
  · decide +kernel

theorem prime_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  apply OMA.ElevenPratt.certify 4664179543917902803696459 3 82 [2, 3, 3, 431, 601209015715120237651] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_431
    · exact prime_601209015715120237651
  · decide +kernel

theorem prime_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  apply OMA.ElevenPratt.certify 6542463879821190980177083 2 83 [2, 3, 3, 197, 421, 4382485688481880477] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_197
    · exact prime_421
    · exact prime_4382485688481880477
  · decide +kernel

theorem prime_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  apply OMA.ElevenPratt.certify 143934205356066201563895827 2 87 [2, 11, 6542463879821190980177083] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_6542463879821190980177083
  · decide +kernel

theorem prime_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  apply OMA.ElevenPratt.certify 406910649418155548474076559 3 89 [2, 3, 3, 19, 30003977429, 39654649898881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_30003977429
    · exact prime_39654649898881
  · decide +kernel

theorem prime_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  apply OMA.ElevenPratt.certify 17547835073985096343806660481 11 94 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 109, 881, 2687, 356299, 33137243899] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_109
    · exact prime_881
    · exact prime_2687
    · exact prime_356299
    · exact prime_33137243899
  · decide +kernel

theorem prime_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  apply OMA.ElevenPratt.certify 248411481702484405280107514962673 3 108 [2, 2, 2, 2, 31, 12437, 205719441953, 195748758767437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_12437
    · exact prime_205719441953
    · exact prime_195748758767437
  · decide +kernel

theorem prime_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  apply OMA.ElevenPratt.certify 981624360245576690649742817048370330199387 2 140 [2, 3, 103, 1567, 29039512946627, 34905874893880942231853] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_103
    · exact prime_1567
    · exact prime_29039512946627
    · exact prime_34905874893880942231853
  · decide +kernel

theorem prime_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  apply OMA.ElevenPratt.certify 151170151477818810360060393825449030850705599 11 147 [2, 7, 11, 981624360245576690649742817048370330199387] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_981624360245576690649742817048370330199387
  · decide +kernel

theorem prime_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  apply OMA.ElevenPratt.certify 172636312987669081431188969748662793231505794059 2 157 [2, 571, 151170151477818810360060393825449030850705599] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact prime_571
    · exact prime_151170151477818810360060393825449030850705599
  · decide +kernel

theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  apply OMA.ElevenPratt.certify 1035817877926014488587133818491976759389034764353 3 160 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879, 23913791599, 406910649418155548474076559] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_40879
    · exact prime_23913791599
    · exact prime_406910649418155548474076559
  · decide +kernel

theorem prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  apply OMA.ElevenPratt.certify 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 338 [2, 2, 2, 7, 5527, 7070469846317, 4664179543917902803696459, 143934205356066201563895827, 248411481702484405280107514962673] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_5527
    · exact prime_7070469846317
    · exact prime_4664179543917902803696459
    · exact prime_143934205356066201563895827
    · exact prime_248411481702484405280107514962673
  · decide +kernel

theorem prime_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  apply OMA.ElevenPratt.certify 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 406 [2, 2, 2, 2, 2, 53, 281, 2690041, 212312431, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_281
    · exact prime_2690041
    · exact prime_212312431
    · exact prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057
  · decide +kernel

end OMA.ElevenSeedPrimes

open Finset
namespace OMA.ElevenSeedCutoff

def Sieve (a : ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ 400 →
    d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
    a % (2*d) ≠ d

theorem divisor_min {a e : ℕ} (h8 : a%16=8) (hs : Sieve a) (hd : e ∣ a/8)
    (he : e ≠ 1) : 53 ≤ e := by
  have odd_b : (a / 8) % 2 = 1 := by omega
  have d3 : ¬3 ∣ a/8 := by
    rintro ⟨k,hk⟩
    have exc := hs 24 (by decide) (by decide) (by decide)
    omega
  obtain ⟨k,hk⟩ := hd
  have hh := odd_b
  rw [hk,Nat.mul_mod] at hh
  have odd_e : e%2 = 1 := by
    by_contra h
    rw [show e%2=0 by omega] at hh
    simp at hh
  have odd_k : k%2 = 1 := by
    by_contra h
    rw [show k%2=0 by omega] at hh
    simp at hh
  by_contra! small
  have he51 : e ≠ 51 := by
    rintro rfl
    exact d3 (hk ▸ dvd_mul_of_dvd_left (by decide : 3 ∣ 51) k)
  have he50 : e ≤ 50 := by omega
  have nonzero : 0 < e := by omega
  have leftout : 8*e ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    omega
  apply hs (8*e) (by omega) (by omega) leftout
  have ha : a = 8*(a/8) := by omega
  conv_lhs => arg 1; rw [ha, hk, show k = 1+2*(k/2) by omega]
  rw [show 8*(e*(1+2*(k/2))) = 8*e + (2*(8*e))*(k/2) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end OMA.ElevenSeedCutoff

namespace OMA.ElevenSeedWindow
open Finset OMA.ElevenSeedPrimes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def excluded : Finset ℕ := {53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127}

set_option maxHeartbeats 2000000 in
theorem odd_parts {a : ℕ} {P : Finset ℕ} (h8 : a%16=8)
    (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+3^11)*(∏ p∈P,(p+1))=2^(a+1)*3^11*(∏ p∈P,p)) :
    ∀ d∈excluded, ¬d∣a/8 := by
  obtain ⟨child,seed,unique,_,_,_,fromThree,spentThree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) bal
  have seed257 : 257∣2^a+1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d := 8) h8
  have q257 := seed 257 (by decide +kernel) (by decide) (by decide) seed257
  have q43 := child 43 (by decide) (by decide) (by decide) 257 q257 (by decide)
  have q67 := fromThree 67 (by decide) (by decide) (by decide) (by decide)
  have q661 := fromThree 661 (by decide +kernel) (by decide) (by decide) (by decide)
  have q331 := child 331 (by decide +kernel) (by decide) (by decide) 661 q661 (by decide)
  have q83 := child 83 (by decide) (by decide) (by decide) 331 q331 (by decide)
  intro d hd dvd
  simp only [excluded, mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have residue : a%(2*424)=424 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := seed 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 prime_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide) (by decide)
      ((show 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273∣2^424+1 by decide +kernel).trans divides)
    have p1129 := child 1129 prime_1129 (by decide) (by decide) 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 p99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide +kernel)
    have p113 := child 113 prime_113 (by decide) (by decide) 1129 p1129 (by decide +kernel)
    have p19 := child 19 (by decide +kernel) (by decide) (by decide) 113 p113 (by decide +kernel)
    exact (by decide : 19≠1129) (unique 5 (by decide) (by decide) (by decide) 19 p19 1129 p1129 (by decide) (by decide))
  · have residue : a%(2*472)=472 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p25342605037666235678081 := seed 25342605037666235678081 prime_25342605037666235678081 (by decide) (by decide)
      ((show 25342605037666235678081∣2^472+1 by decide +kernel).trans divides)
    have p2964586199370767 := child 2964586199370767 prime_2964586199370767 (by decide) (by decide) 25342605037666235678081 p25342605037666235678081 (by decide +kernel)
    exact (by decide : 2964586199370767≠83) (unique 7 (by decide) (by decide) (by decide) 2964586199370767 p2964586199370767 83 q83 (by decide +kernel) (by decide))
  · have residue : a%(2*488)=488 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p1035817877926014488587133818491976759389034764353 := seed 1035817877926014488587133818491976759389034764353 prime_1035817877926014488587133818491976759389034764353 (by decide) (by decide)
      ((show 1035817877926014488587133818491976759389034764353∣2^488+1 by decide +kernel).trans divides)
    have p172636312987669081431188969748662793231505794059 := child 172636312987669081431188969748662793231505794059 prime_172636312987669081431188969748662793231505794059 (by decide) (by decide) 1035817877926014488587133818491976759389034764353 p1035817877926014488587133818491976759389034764353 (by decide +kernel)
    exact (by decide : 172636312987669081431188969748662793231505794059≠43) (unique 11 (by decide) (by decide) (by decide) 172636312987669081431188969748662793231505794059 p172636312987669081431188969748662793231505794059 43 q43 (by decide +kernel) (by decide))
  · have residue : a%(2*536)=536 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p4289 := seed 4289 prime_4289 (by decide) (by decide)
      ((show 4289∣2^536+1 by decide +kernel).trans divides)
    exact (by decide : 4289≠43) (unique 11 (by decide) (by decide) (by decide) 4289 p4289 43 q43 (by decide +kernel) (by decide))
  · have residue : a%(2*568)=568 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p14254355329 := seed 14254355329 prime_14254355329 (by decide) (by decide)
      ((show 14254355329∣2^568+1 by decide +kernel).trans divides)
    exact (by decide : 14254355329≠67) (unique 17 (by decide) (by decide) (by decide) 14254355329 p14254355329 67 q67 (by decide +kernel) (by decide))
  · have residue : a%(2*584)=584 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p32871186029052837857 := seed 32871186029052837857 prime_32871186029052837857 (by decide) (by decide)
      ((show 32871186029052837857∣2^584+1 by decide +kernel).trans divides)
    exact (by decide : 32871186029052837857≠83) (unique 7 (by decide) (by decide) (by decide) 32871186029052837857 p32871186029052837857 83 q83 (by decide +kernel) (by decide))
  · have residue : a%(2*632)=632 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p286297736737 := seed 286297736737 prime_286297736737 (by decide) (by decide)
      ((show 286297736737∣2^632+1 by decide +kernel).trans divides)
    have p13 := child 13 (by decide +kernel) (by decide) (by decide) 286297736737 p286297736737 (by decide +kernel)
    exact (by decide : 13≠83) (unique 7 (by decide) (by decide) (by decide) 13 p13 83 q83 (by decide +kernel) (by decide))
  · have residue : a%(2*664)=664 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p3508428556083287152033 := seed 3508428556083287152033 prime_3508428556083287152033 (by decide) (by decide)
      ((show 3508428556083287152033∣2^664+1 by decide +kernel).trans divides)
    have p12062621 := child 12062621 prime_12062621 (by decide) (by decide) 3508428556083287152033 p3508428556083287152033 (by decide +kernel)
    exact (by decide : 12062621≠43) (unique 11 (by decide) (by decide) (by decide) 12062621 p12062621 43 q43 (by decide +kernel) (by decide))
  · have residue : a%(2*712)=712 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p290497 := seed 290497 prime_290497 (by decide) (by decide)
      ((show 290497∣2^712+1 by decide +kernel).trans divides)
    have p13 := child 13 (by decide +kernel) (by decide) (by decide) 290497 p290497 (by decide +kernel)
    exact (by decide : 13≠83) (unique 7 (by decide) (by decide) (by decide) 13 p13 83 q83 (by decide +kernel) (by decide))
  · have residue : a%(2*776)=776 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p782209 := seed 782209 prime_782209 (by decide) (by decide)
      ((show 782209∣2^776+1 by decide +kernel).trans divides)
    exact (by decide : 782209≠43) (unique 11 (by decide) (by decide) (by decide) 782209 p782209 43 q43 (by decide +kernel) (by decide))
  · have residue : a%(2*808)=808 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p203617 := seed 203617 prime_203617 (by decide) (by decide)
      ((show 203617∣2^808+1 by decide +kernel).trans divides)
    have p1669 := child 1669 prime_1669 (by decide) (by decide) 203617 p203617 (by decide +kernel)
    have p167 := child 167 prime_167 (by decide) (by decide) 1669 p1669 (by decide +kernel)
    exact (by decide : 167≠83) (unique 7 (by decide) (by decide) (by decide) 167 p167 83 q83 (by decide +kernel) (by decide))
  · have residue : a%(2*824)=824 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p19777 := seed 19777 prime_19777 (by decide) (by decide)
      ((show 19777∣2^824+1 by decide +kernel).trans divides)
    exact (by decide : 19777≠43) (unique 11 (by decide) (by decide) (by decide) 19777 p19777 43 q43 (by decide +kernel) (by decide))
  · have residue : a%(2*856)=856 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p1489441 := seed 1489441 prime_1489441 (by decide) (by decide)
      ((show 1489441∣2^856+1 by decide +kernel).trans divides)
    have p744721 := child 744721 prime_744721 (by decide) (by decide) 1489441 p1489441 (by decide +kernel)
    exact (by decide : 744721≠43) (unique 11 (by decide) (by decide) (by decide) 744721 p744721 43 q43 (by decide +kernel) (by decide))
  · have residue : a%(2*872)=872 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p17547835073985096343806660481 := seed 17547835073985096343806660481 prime_17547835073985096343806660481 (by decide) (by decide)
      ((show 17547835073985096343806660481∣2^872+1 by decide +kernel).trans divides)
    exact (by decide : 17547835073985096343806660481≠43) (unique 11 (by decide) (by decide) (by decide) 17547835073985096343806660481 p17547835073985096343806660481 43 q43 (by decide +kernel) (by decide))
  · have residue : a%(2*904)=904 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p3617 := seed 3617 prime_3617 (by decide) (by decide)
      ((show 3617∣2^904+1 by decide +kernel).trans divides)
    exact spentThree 67 (by decide) (by decide) (by decide) (by decide) 3617 p3617 (by decide)
  · have residue : a%(2*1016)=1016 := by omega
    have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
    have p131101681409 := seed 131101681409 prime_131101681409 (by decide) (by decide)
      ((show 131101681409∣2^1016+1 by decide +kernel).trans divides)
    exact (by decide : 131101681409≠83) (unique 7 (by decide) (by decide) (by decide) 131101681409 p131101681409 83 q83 (by decide +kernel) (by decide))


theorem exponent_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (h8 : padicValNat 2 n%16=8) :
    ∀ d∈excluded, ¬d∣(padicValNat 2 n)/8 := by
  have hn0 : n≠0 := hn.2.ne'
  have simple : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨prime,hr2,(prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at bal
  exact odd_parts h8 hP bal

theorem divisor_cutoff {a : ℕ} (h8 : a%16=8) (ha : 262≤a)
    (sieve : OMA.ElevenSeedCutoff.Sieve a) (blocked : ∀d∈excluded, ¬d∣a/8)
    {d : ℕ} (hd : d∣a/8) (nontrivial : d≠1) : 131≤d := by
  have pos : 0<a/8 := by omega
  have dpos : 0<d := Nat.pos_of_dvd_of_pos hd pos
  obtain ⟨p,prime,pd⟩ := Nat.exists_prime_and_dvd nontrivial
  have hp53 := OMA.ElevenSeedCutoff.divisor_min h8 sieve (pd.trans hd) prime.ne_one
  have hpd := Nat.le_of_dvd dpos pd
  by_contra! small
  have table : (List.range 131).all (fun q => decide ((53≤q ∧ q.Prime) → q∈excluded)) = true := by decide +kernel
  have entry := of_decide_eq_true (List.all_eq_true.mp table p (List.mem_range.mpr (by omega)))
  exact blocked p (entry ⟨hp53,prime⟩) (pd.trans hd)

theorem lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (h8 : padicValNat 2 n%16=8)
    (start : 262≤padicValNat 2 n) (sieve : OMA.ElevenSeedCutoff.Sieve (padicValNat 2 n)) :
    1048≤padicValNat 2 n ∧ (((padicValNat 2 n)/8).Prime ∨ 137288≤padicValNat 2 n) := by
  let a := padicValNat 2 n
  have excludedDiv := exponent_divisors hn unique he h8
  have all : ∀ d, d∣a/8 → d≠1 → 131≤d :=
    fun _ hd hne => divisor_cutoff h8 start sieve excludedDiv hd hne
  have ab : a=8*(a/8) := by dsimp [a]; omega
  have bv : 1<a/8 := by dsimp [a]; omega
  have large := all (a/8) (dvd_refl _) (by omega)
  change 1048≤a ∧ ((a/8).Prime ∨ 137288≤a)
  refine ⟨by omega,?_⟩
  by_cases hp : (a/8).Prime
  · exact Or.inl hp
  · right
    have lower := all (a/8).minFac (Nat.minFac_dvd _) (Nat.minFac_prime (by omega)).ne_one
    have small := Nat.minFac_sq_le_self (by omega : 0<a/8) hp
    have grow := Nat.pow_le_pow_left lower 2
    norm_num at grow
    omega

end OMA.ElevenSeedWindow

#print axioms OMA.ElevenSeedWindow.lower_bound
#print axioms OMA.ElevenSeedWindow.odd_parts
