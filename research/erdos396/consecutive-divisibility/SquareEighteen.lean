import Mathlib

/-! # An explicit width-18 factorial-square witness

At `a = 70020105129170771310930234`, `(a+18)!² ∣ (2a)!`, and each of the
eighteen integers `a+1,…,a+18` divides its own central binomial coefficient.
Both one-step extensions fail, as do all width-19 windows meeting these eighteen.

Credit: Salofe found and certified the underlying descending width-18 endpoint
in https://github.com/lefttosolve2/open-math-agents/pull/58665 . The binary
modular powering routine and its Lucas soundness proof below are adapted from
that file. The prime-product/Kummer argument also follows the method used by
Genbox for Justin Dehorty's earlier seventeen-term descending witness. Here
Kummer's test is computed eighteen places earlier and with double exponents.
Every numerical certificate is checked by the Lean kernel. -/
namespace Erdos727.SquareEighteen
open Finset

set_option maxRecDepth 10000

-- Binary modular exponentiation with fuel: modPow m a f e = a ^ e % m when e < 2 ^ f.
def modPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((modPow m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

lemma modPow_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → modPow m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [modPow]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [modPow]
    · have hstep : modPow m a (f + 1) e =
          ((modPow m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [modPow, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

lemma lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)
    (ha : modPow p a 64 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → modPow p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← modPow_eq p a 64 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [modPow_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]

private structure Row where
  p : ℕ
  root : ℕ
  factors : List ℕ

/-- Starting with primes already verified, a row either verifies another prime
using Lucas's criterion or leaves the verified set unchanged. -/
private def accept (s : Finset ℕ) (r : Row) : Finset ℕ :=
  if 1 < r.p ∧ r.p-1 < 2^64 ∧ r.factors.prod = r.p-1 ∧ modPow r.p r.root 64 (r.p-1) = 1 ∧
      ∀ q ∈ r.factors.toFinset, q ∈ s ∧ modPow r.p r.root 64 ((r.p-1)/q) ≠ 1 then
    insert r.p s else s

private theorem accept_sound (rows : List Row) (s : Finset ℕ) (hs : ∀ q∈s, Nat.Prime q) :
    ∀ q ∈ rows.foldl accept s, Nat.Prime q := by
  induction rows generalizing s with
  | nil => exact hs
  | cons r rs ih =>
    apply ih
    intro q hq
    unfold accept at hq
    split at hq
    · rename_i hc
      obtain ⟨h1,h2,hprod,hpow,hsup⟩ := hc
      rcases mem_insert.mp hq with rfl | hq
      · apply lucas r.p r.root h1 h2 hpow
        intro q hp hdiv
        rw [← hprod] at hdiv
        obtain ⟨u,hu,hdu⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hdiv
        have h := hsup u (List.mem_toFinset.mpr hu)
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (hs u h.1)).mp hdu
        exact h.2
      · exact hs _ hq
    · exact hs _ hq

private def rows : List Row := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨733, 6, [2, 2, 3, 61]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨829, 2, [2, 2, 3, 3, 23]⟩,
  ⟨853, 2, [2, 2, 3, 71]⟩,
  ⟨877, 2, [2, 2, 3, 73]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨997, 7, [2, 2, 3, 83]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨1447, 3, [2, 3, 241]⟩,
  ⟨1493, 2, [2, 2, 373]⟩,
  ⟨1627, 3, [2, 3, 271]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨1949, 2, [2, 2, 487]⟩,
  ⟨2081, 3, [2, 2, 2, 2, 2, 5, 13]⟩,
  ⟨2207, 5, [2, 1103]⟩,
  ⟨2221, 2, [2, 2, 3, 5, 37]⟩,
  ⟨2267, 2, [2, 11, 103]⟩,
  ⟨2699, 2, [2, 19, 71]⟩,
  ⟨3461, 2, [2, 2, 5, 173]⟩,
  ⟨3469, 2, [2, 2, 3, 17, 17]⟩,
  ⟨3541, 7, [2, 2, 3, 5, 59]⟩,
  ⟨3719, 7, [2, 11, 13, 13]⟩,
  ⟨4001, 3, [2, 2, 2, 2, 2, 5, 5, 5]⟩,
  ⟨4111, 12, [2, 3, 5, 137]⟩,
  ⟨4129, 13, [2, 2, 2, 2, 2, 3, 43]⟩,
  ⟨4201, 11, [2, 2, 2, 3, 5, 5, 7]⟩,
  ⟨4217, 3, [2, 2, 2, 17, 31]⟩,
  ⟨4441, 21, [2, 2, 2, 3, 5, 37]⟩,
  ⟨4481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 7]⟩,
  ⟨4519, 3, [2, 3, 3, 251]⟩,
  ⟨4789, 2, [2, 2, 3, 3, 7, 19]⟩,
  ⟨4861, 11, [2, 2, 3, 3, 3, 3, 3, 5]⟩,
  ⟨4933, 2, [2, 2, 3, 3, 137]⟩,
  ⟨5009, 3, [2, 2, 2, 2, 313]⟩,
  ⟨5153, 5, [2, 2, 2, 2, 2, 7, 23]⟩,
  ⟨5227, 2, [2, 3, 13, 67]⟩,
  ⟨5351, 11, [2, 5, 5, 107]⟩,
  ⟨5503, 3, [2, 3, 7, 131]⟩,
  ⟨6011, 2, [2, 5, 601]⟩,
  ⟨6133, 5, [2, 2, 3, 7, 73]⟩,
  ⟨6481, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5]⟩,
  ⟨6577, 5, [2, 2, 2, 2, 3, 137]⟩,
  ⟨6737, 3, [2, 2, 2, 2, 421]⟩,
  ⟨7129, 7, [2, 2, 2, 3, 3, 3, 3, 11]⟩,
  ⟨7193, 3, [2, 2, 2, 29, 31]⟩,
  ⟨7757, 2, [2, 2, 7, 277]⟩,
  ⟨8963, 2, [2, 4481]⟩,
  ⟨9811, 3, [2, 3, 3, 5, 109]⟩,
  ⟨10301, 2, [2, 2, 5, 5, 103]⟩,
  ⟨11489, 3, [2, 2, 2, 2, 2, 359]⟩,
  ⟨12583, 5, [2, 3, 3, 3, 233]⟩,
  ⟨13327, 3, [2, 3, 2221]⟩,
  ⟨18077, 2, [2, 2, 4519]⟩,
  ⟨18553, 5, [2, 2, 2, 3, 773]⟩,
  ⟨19157, 2, [2, 2, 4789]⟩,
  ⟨20903, 5, [2, 7, 1493]⟩,
  ⟨22907, 5, [2, 13, 881]⟩,
  ⟨23929, 7, [2, 2, 2, 3, 997]⟩,
  ⟨27551, 17, [2, 5, 5, 19, 29]⟩,
  ⟨30941, 2, [2, 2, 5, 7, 13, 17]⟩,
  ⟨35083, 2, [2, 3, 3, 1949]⟩,
  ⟨40123, 2, [2, 3, 3, 3, 743]⟩,
  ⟨40639, 7, [2, 3, 13, 521]⟩,
  ⟨41023, 5, [2, 3, 3, 43, 53]⟩,
  ⟨49333, 2, [2, 2, 3, 4111]⟩,
  ⟨49549, 6, [2, 2, 3, 4129]⟩,
  ⟨51383, 5, [2, 23, 1117]⟩,
  ⟨53309, 2, [2, 2, 13327]⟩,
  ⟨55103, 5, [2, 27551]⟩,
  ⟨59197, 2, [2, 2, 3, 4933]⟩,
  ⟨69221, 2, [2, 2, 5, 3461]⟩,
  ⟨72019, 2, [2, 3, 3, 4001]⟩,
  ⟨81551, 7, [2, 5, 5, 7, 233]⟩,
  ⟨87671, 11, [2, 5, 11, 797]⟩,
  ⟨92413, 2, [2, 2, 3, 3, 17, 151]⟩,
  ⟨95717, 2, [2, 2, 23929]⟩,
  ⟨140729, 3, [2, 2, 2, 7, 7, 359]⟩,
  ⟨144103, 3, [2, 3, 7, 47, 73]⟩,
  ⟨150077, 2, [2, 2, 17, 2207]⟩,
  ⟨180239, 11, [2, 227, 397]⟩,
  ⟨184157, 5, [2, 2, 7, 6577]⟩,
  ⟨227719, 3, [2, 3, 3, 3, 4217]⟩,
  ⟨230203, 2, [2, 3, 3, 3, 3, 7, 7, 29]⟩,
  ⟨242621, 2, [2, 2, 5, 7, 1733]⟩,
  ⟨245321, 3, [2, 2, 2, 5, 6133]⟩,
  ⟨262819, 7, [2, 3, 3, 3, 31, 157]⟩,
  ⟨390809, 3, [2, 2, 2, 11, 4441]⟩,
  ⟨401231, 17, [2, 5, 40123]⟩,
  ⟨407707, 3, [2, 3, 13, 5227]⟩,
  ⟨667103, 5, [2, 43, 7757]⟩,
  ⟨802463, 5, [2, 401231]⟩,
  ⟨1051277, 2, [2, 2, 262819]⟩,
  ⟨1183993, 10, [2, 2, 2, 3, 49333]⟩,
  ⟨1432679, 23, [2, 13, 55103]⟩,
  ⟨1519423, 3, [2, 3, 73, 3469]⟩,
  ⟨1815799, 6, [2, 3, 47, 47, 137]⟩,
  ⟨1969307, 2, [2, 23, 31, 1381]⟩,
  ⟨2279447, 7, [2, 13, 87671]⟩,
  ⟨2382943, 3, [2, 3, 19, 20903]⟩,
  ⟨2407469, 2, [2, 2, 7, 7, 71, 173]⟩,
  ⟨2523347, 2, [2, 7, 180239]⟩,
  ⟨2630399, 7, [2, 19, 69221]⟩,
  ⟨3085547, 2, [2, 229, 6737]⟩,
  ⟨3809089, 13, [2, 2, 2, 2, 2, 2, 3, 3, 17, 389]⟩,
  ⟨4036171, 2, [2, 3, 5, 19, 73, 97]⟩,
  ⟨4814779, 2, [2, 3, 802463]⟩,
  ⟨9531773, 2, [2, 2, 2382943]⟩,
  ⟨11461433, 3, [2, 2, 2, 1432679]⟩,
  ⟨15236357, 2, [2, 2, 3809089]⟩,
  ⟨15754457, 3, [2, 2, 2, 1969307]⟩,
  ⟨28837519, 7, [2, 3, 97, 49549]⟩,
  ⟨31055489, 3, [2, 2, 2, 2, 2, 2, 2, 242621]⟩,
  ⟨31243253, 2, [2, 2, 421, 18553]⟩,
  ⟨32684383, 5, [2, 3, 3, 1815799]⟩,
  ⟨56040433, 5, [2, 2, 2, 2, 3, 7, 17, 9811]⟩,
  ⟨82432397, 2, [2, 2, 223, 92413]⟩,
  ⟨196106299, 3, [2, 3, 32684383]⟩,
  ⟨203616431, 7, [2, 5, 83, 245321]⟩,
  ⟨216698693, 2, [2, 2, 7, 2081, 3719]⟩,
  ⟨221761433, 3, [2, 2, 2, 1447, 19157]⟩,
  ⟨416399407, 3, [2, 3, 23, 37, 81551]⟩,
  ⟨428523481, 17, [2, 2, 2, 3, 3, 3, 5, 7, 11, 5153]⟩,
  ⟨489009011, 7, [2, 5, 7, 97, 72019]⟩,
  ⟨499642747, 3, [2, 3, 37, 463, 4861]⟩,
  ⟨1040026609, 7, [2, 2, 2, 2, 3, 3, 3, 2407469]⟩,
  ⟨1330568599, 3, [2, 3, 221761433]⟩,
  ⟨2579517293, 2, [2, 2, 11, 19, 3085547]⟩,
  ⟨2811892771, 2, [2, 3, 3, 5, 31243253]⟩,
  ⟨4205234533, 2, [2, 2, 3, 23, 15236357]⟩,
  ⟨5634166019, 2, [2, 13, 216698693]⟩,
  ⟨93478338199, 12, [2, 3, 3, 3, 3, 7, 82432397]⟩,
  ⟨127699997339, 2, [2, 149, 428523481]⟩,
  ⟨152601406289, 3, [2, 2, 2, 2, 149, 3541, 18077]⟩,
  ⟨326707829479, 3, [2, 3, 3, 7193, 2523347]⟩,
  ⟨341614073503, 3, [2, 3, 3, 13, 29, 1627, 30941]⟩,
  ⟨3416140735031, 13, [2, 5, 341614073503]⟩,
  ⟨3759509492579, 6, [2, 7, 7, 19, 853, 877, 2699]⟩,
  ⟨3763096156583, 5, [2, 7, 17, 6011, 2630399]⟩,
  ⟨6543483673931, 2, [2, 5, 7, 93478338199]⟩,
  ⟨6832281470059, 2, [2, 3, 3, 3, 11, 19, 4201, 144103]⟩,
  ⟨10228561149857, 3, [2, 2, 2, 2, 2, 7, 41, 733, 1519423]⟩,
  ⟨173808565282829, 3, [2, 2, 7, 19, 326707829479]⟩,
  ⟨7789946459403533897, 3, [2, 2, 2, 37, 2267, 59197, 196106299]⟩]

private def certified := rows.foldl accept ∅

private theorem prime_of_certified (p : ℕ) (hp : p ∈ certified) : p.Prime :=
  accept_sound rows ∅ (by simp) p hp

theorem factorial_iff_square_window (a k : ℕ) :
    (a+k).factorial ^ 2 ∣ (2*a).factorial ↔ ((a+k).descFactorial k)^2 ∣ a.centralBinom := by
  have hw : a.factorial * (a+k).descFactorial k = (a+k).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : k ≤ a+k))
  have hc : a.factorial^2 * a.centralBinom = (2*a).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa only [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial a a)
  rw [← hw, ← hc, mul_pow, Nat.mul_dvd_mul_iff_left (by positivity)]

/-- A rising-square certificate at a gives an ordinary descending window at a+k. -/
theorem square_window_implies_descending (a k : ℕ)
    (hs : ((a+k).descFactorial k)^2 ∣ a.centralBinom) :
    (a+k).descFactorial k ∣ (a+k).centralBinom := by
  let A (j : ℕ) := (a+j).descFactorial j
  have iterated (j : ℕ) : a.centralBinom ∣ A j * (a+j).centralBinom := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      change a.centralBinom ∣ (a+j+1).descFactorial (j+1) * (a+j+1).centralBinom
      rw [Nat.succ_descFactorial_succ, show (a+j+1)*(a+j).descFactorial j*(a+j+1).centralBinom =
        (a+j).descFactorial j * ((a+j+1)*(a+j+1).centralBinom) by ring,
        Nat.succ_mul_centralBinom_succ, show (a+j).descFactorial j *
           (2 * (2*(a+j)+1) * (a+j).centralBinom) =
         (2 * (2*(a+j)+1)) * (A j * (a+j).centralBinom) by dsimp [A]; ring]
      exact dvd_mul_of_dvd_right ih _
  have hd := hs.trans (iterated k)
  rw [pow_two] at hd
  exact (Nat.mul_dvd_mul_iff_left (Nat.descFactorial_pos.mpr (show k ≤ a+k by omega))).mp hd

def anchor : ℕ := 70020105129170771310930234

private def factors : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 47, 71, 79, 89, 107, 127, 137, 151, 157, 163,
  191, 293, 347, 379, 563, 829, 1373, 4201, 5009, 5351, 5503, 6481, 7129, 8963, 10301,
  11489, 12583, 22907, 35083, 40639, 41023, 51383, 53309, 95717, 140729, 144103, 150077,
  184157, 227719, 230203, 390809, 407707, 667103, 1051277, 1183993, 2279447, 4036171,
  4814779, 9531773, 11461433, 15754457, 28837519, 31055489, 56040433, 203616431, 416399407,
  489009011, 499642747, 1040026609, 1330568599, 2579517293, 2811892771, 4205234533,
  5634166019, 127699997339, 152601406289, 341614073503, 3416140735031, 3759509492579,
  3763096156583, 6543483673931, 6832281470059, 10228561149857}

private def exponent (p : ℕ) := 2 * padicValNat p ((anchor + 18).descFactorial 18)

set_option maxHeartbeats 2000000 in
private theorem verified_factors : factors ⊆ certified := by decide +kernel

private theorem carriesEnough : ∀ p ∈ factors, Nat.log p (anchor + anchor) < 90 ∧
    exponent p ≤ ((Ico 1 90).filter fun i => p^i ≤ anchor%p^i + anchor%p^i).card := by
  decide +kernel

private theorem factorProduct : ((anchor + 18).descFactorial 18)^2 = ∏ p ∈ factors, p^exponent p := by
  decide +kernel

theorem square_at_anchor : ((anchor + 18).descFactorial 18)^2 ∣ anchor.centralBinom := by
  rw [factorProduct, ← lcm_eq_prod (f := fun p => p ^ exponent p)]
  · apply Finset.lcm_dvd
    intro p hp
    have hprime := prime_of_certified p (verified_factors hp)
    obtain ⟨hlog,hcarry⟩ := carriesEnough p hp
    apply (hprime.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    rwa [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hprime hlog]
  · intro p hp q hq hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (prime_of_certified p (verified_factors hp))
      (prime_of_certified q (verified_factors hq))).mpr hne)

theorem factorial_square : (70020105129170771310930252 : ℕ).factorial^2 ∣
    (140040210258341542621860468 : ℕ).factorial := by
  rw [← show anchor+18 = 70020105129170771310930252 by decide,
    ← show 2*anchor = 140040210258341542621860468 by decide]
  exact (factorial_iff_square_window anchor 18).mpr square_at_anchor

private theorem prefix_dvd (a : ℕ) {j L : ℕ} (hl : j ≤ L) :
    (a+j).descFactorial j ∣ (a+L).descFactorial L := by
  induction L, hl using Nat.le_induction with
  | base => exact dvd_refl _
  | succ K _ ih =>
    rw [Nat.add_succ,Nat.succ_descFactorial_succ]
    exact dvd_mul_of_dvd_right ih _

theorem eighteen_self_divisors (i : ℕ) (hi : i < 18) :
    70020105129170771310930234+i+1 ∣ (70020105129170771310930234+i+1).centralBinom := by
  have hs := (pow_dvd_pow_of_dvd (prefix_dvd anchor (show i+1 ≤ 18 from hi)) 2).trans square_at_anchor
  have hd := square_window_implies_descending anchor (i+1) hs
  change anchor+i+1 ∣ (anchor+i+1).centralBinom
  rw [← Nat.add_assoc,Nat.succ_descFactorial_succ] at hd
  exact (dvd_mul_right _ _).trans hd

lemma kummer_carries (p n : ℕ) (hp : p.Prime) :
    padicValNat p ((2 * n).choose n) =
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p (2 * n) < 2 * n + 1 :=
    lt_of_le_of_lt (Nat.log_le_self p (2 * n)) (Nat.lt_succ_self _)
  rw [padicValNat_choose (by omega : n ≤ 2 * n) hlog]
  have h2 : 2 * n - n = n := by omega
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [h2, two_mul]

private theorem factor_dvd (n : ℕ) {i k : ℕ} (hi : i<k) : n-i ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases he : i=k
    · subst i; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem no_carries_two_digits {p n : ℕ} (hp : p.Prime) (hs : 2*n<p^2) (hu : 2*(n%p)<p) :
    ¬ p ∣ n.centralBinom := by
  intro hd
  have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hd
  have logb := Nat.log_lt_of_lt_pow' (by decide : 2≠0) (by simpa [two_mul] using hs : n+n<p^2)
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp logb] at hpos
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨hI,hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hI
  have he : i=1 := by omega
  subst i
  simp only [pow_one] at hc
  omega

theorem blocked {p t n L : ℕ} (hp : p.Prime) (hdiv : p∣t) (hmin : t≤n)
    (hwidth : n-t<L) (hlow : 2*(n-t)<p) (hsq : 2*n<p^2) :
    ¬n.descFactorial L ∣ n.centralBinom := by
  have hres : n%p=n-t := by
    calc n%p = (t+(n-t))%p := by congr 1; omega
         _ = n-t := by simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,Nat.mod_eq_of_lt (show n-t<p by omega)]
  have hterm := factor_dvd n hwidth
  rw [show n-(n-t)=t by omega] at hterm
  exact fun h => no_carries_two_digits hp hsq (hres ▸ hlow) (hdiv.trans (hterm.trans h))

def witness : ℕ := 70020105129170771310930252

theorem all_overlapping_nineteens_fail (n : ℕ) (hl : witness-17≤n) (hu : n≤witness+18) :
    ¬n.descFactorial 19 ∣ n.centralBinom := by
  unfold witness at hl hu
  by_cases hc : n≤70020105129170771310930252
  · apply blocked (t:=70020105129170771310930234) (prime_of_certified 7789946459403533897 (by decide +kernel)) (by decide)
    all_goals norm_num at *; omega
  · apply blocked (t:=70020105129170771310930253) (prime_of_certified 173808565282829 (by decide +kernel)) (by decide)
    all_goals norm_num at *; omega

theorem all_overlapping_square_nineteens_fail (a : ℕ)
    (hl : 70020105129170771310930252-17 ≤ a+19) (hu : a+19 ≤ 70020105129170771310930252+18) :
    ¬(a+19).factorial^2 ∣ (2*a).factorial := by
  intro hs
  apply all_overlapping_nineteens_fail (a+19) hl hu
  exact square_window_implies_descending a 19 ((factorial_iff_square_window a 19).mp hs)

end Erdos727.SquareEighteen
#print axioms Erdos727.SquareEighteen.factorial_square
#print axioms Erdos727.SquareEighteen.eighteen_self_divisors
#print axioms Erdos727.SquareEighteen.all_overlapping_square_nineteens_fail
