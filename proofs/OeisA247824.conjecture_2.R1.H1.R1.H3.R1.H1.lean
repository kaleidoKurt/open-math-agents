import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1

-- Credit: @kaleidoKurt
-- Prime-table input to the A247824 semiprime correction proposed by @7fff-zip in PR 110776.
-- The recurrence is from the merged reduction in PR 9315. Small-prime testing follows
-- the certificate by @connoranderson in PR 13200.

open Finset

namespace A247824Ranks

/-- The ranks immediately preceding the primes through x are exactly the first π(x) integers. -/
theorem total_rank (x : ℕ) :
    ∑ p ∈ x.primesLE, Nat.primeCounting (p - 1) = (Nat.primeCounting x).choose 2 := by
  induction x with
  | zero => decide
  | succ x ih =>
    have hnot : x + 1 ∉ x.primesLE := fun h => by
      have := Nat.le_of_mem_primesLE h
      omega
    by_cases hp : (x + 1).Prime
    · have hc : Nat.primeCounting (x+1) = Nat.primeCounting x + 1 := by
        rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ, if_pos hp,
          card_insert_of_notMem hnot, Nat.primesLE_card_eq_primeCounting]
      rw [Nat.primesLE_succ, if_pos hp, sum_insert hnot, ih, hc, Nat.choose_succ_succ]
      simp
    · have he : (x+1).primesLE = x.primesLE := by rw [Nat.primesLE_succ, if_neg hp]
      have hc := congrArg Finset.card he
      simp only [Nat.primesLE_card_eq_primeCounting] at hc
      rwa [he,hc]

/-- Local ranks can be recovered from the prime counts at the two ends of an interval. -/
theorem interval_rank {l u : ℕ} (h : l ≤ u) :
    (∑ p ∈ (u.primesLE.filter (l < ·)), Nat.primeCounting (p-1)) =
        (Nat.primeCounting u).choose 2 - (Nat.primeCounting l).choose 2 := by
  have he : u.primesLE.filter (fun p => ¬ l < p) = l.primesLE := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun hp => ⟨⟨hp.1.trans h, hp.2⟩, hp.1⟩⟩
  have hs := Finset.sum_filter_add_sum_filter_not u.primesLE (l < ·)
    (fun p => Nat.primeCounting (p-1))
  rw [he, total_rank, total_rank] at hs
  omega

end A247824Ranks

namespace A247824Ranks
open OMA.R_OeisA247824_conjecture_2_R1_H1_R1

/- The small-factor test and the Legendre evaluation follow @connoranderson's
   merged proof of the first A247824 prime index, PR 13200. -/
private def quick (n : ℕ) := if n ≤ 55 then decide n.Prime else n.gcd 12696403353658275925965100847566516959580321051449436762275840000000000000 == 1

private theorem quick_iff {n : ℕ} (h : n ≤ 3007) : quick n = true ↔ n.Prime := by
  unfold quick
  split_ifs with small
  · simp
  · have fac : Nat.factorial 55 = 12696403353658275925965100847566516959580321051449436762275840000000000000 := by decide +kernel
    rw [← fac, beq_iff_eq]
    constructor
    · intro hg
      by_contra hnp
      have hp := Nat.minFac_prime (n := n) (by omega)
      have hs := Nat.minFac_sq_le_self (n := n) (by omega) hnp
      have hm : n.minFac ≤ 55 := by
        by_contra! hi
        have z := Nat.mul_le_mul hi hi
        rw [pow_two] at hs
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hm)
      rw [hg] at hd
      exact hp.not_dvd_one hd
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)

private def primes (y : ℕ) := ((List.range (y+1)).filter quick).reverse

private def phi : List ℕ → ℕ → ℕ
  | [], x => x
  | p::ps, x =>
    if x < p then if x = 0 then 0 else 1 else phi ps x - phi ps (x/p)

private theorem phi_fold (ps : List ℕ) :
    ps.foldr (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) =>
      if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id = phi ps := by
  induction ps with
  | nil => rfl
  | cons p ps h => simp only [List.foldr_cons, h]; rfl

private theorem by_sieve {x y r v : ℕ} {ps : List ℕ}
    (hx : 1 ≤ x) (hy : y ≤ x) (hz : y ≤ 3007) (hcube : x < (y+1)^3)
    (hsq : x < (y+1)^2) (hle : y*y ≤ x) (hlist : primes y = ps)
    (hv : phi ps x = v) (hm : 1+r = v+ps.length) : Nat.primeCounting x = r := by
  have leq : ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse = ps := by
    rw [← hlist, primes]
    apply congrArg List.reverse
    apply List.filter_congr
    intro t ht
    have hl := List.mem_range.mp ht
    exact Bool.eq_iff_iff.mpr (by simpa using (quick_iff (n := t) (by omega)).symm)
  have hn : ps.Nodup := by rw [←leq]; exact List.nodup_reverse.mpr ((List.nodup_range).filter _)
  have heq : y.primesLE = ps.toFinset := by
    rw [←leq]
    ext n
    simp [Nat.mem_primesLE]
  apply rank_of_parts (z := y) hx hy hcube hsq hle _ (empty_correction x y) (by omega : 1+r+0 = v+ps.length)
  rw [leq, phi_fold, hv, heq, List.toFinset_card_of_nodup hn]

private def list208 : List ℕ := [199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem list_ok208 : primes 208 = list208 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem value43399 : phi list208 43399 = 4480 := by decide +kernel

theorem pi43399 : Nat.primeCounting 43399 = 4525 :=
  by_sieve (y := 208) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    list_ok208 value43399 (by decide +kernel)

private def list2896 : List ℕ := [2887, 2879, 2861, 2857, 2851, 2843, 2837, 2833, 2819, 2803, 2801, 2797, 2791, 2789, 2777, 2767, 2753, 2749, 2741, 2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 2671, 2663, 2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297, 2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243, 2239, 2237, 2221, 2213, 2207, 2203, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem list_ok2896 : primes 2896 = list2896 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem value8388607 : phi list2896 8388607 = 563746 := by decide +kernel

theorem pi8388607 : Nat.primeCounting 8388607 = 564163 :=
  by_sieve (y := 2896) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    list_ok2896 value8388607 (by decide +kernel)

private def list3006 : List ℕ := [3001, 2999, 2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917, 2909, 2903, 2897, 2887, 2879, 2861, 2857, 2851, 2843, 2837, 2833, 2819, 2803, 2801, 2797, 2791, 2789, 2777, 2767, 2753, 2749, 2741, 2731, 2729, 2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687, 2683, 2677, 2671, 2663, 2659, 2657, 2647, 2633, 2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551, 2549, 2543, 2539, 2531, 2521, 2503, 2477, 2473, 2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411, 2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357, 2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297, 2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243, 2239, 2237, 2221, 2213, 2207, 2203, 2179, 2161, 2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111, 2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053, 2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997, 1993, 1987, 1979, 1973, 1951, 1949, 1933, 1931, 1913, 1907, 1901, 1889, 1879, 1877, 1873, 1871, 1867, 1861, 1847, 1831, 1823, 1811, 1801, 1789, 1787, 1783, 1777, 1759, 1753, 1747, 1741, 1733, 1723, 1721, 1709, 1699, 1697, 1693, 1669, 1667, 1663, 1657, 1637, 1627, 1621, 1619, 1613, 1609, 1607, 1601, 1597, 1583, 1579, 1571, 1567, 1559, 1553, 1549, 1543, 1531, 1523, 1511, 1499, 1493, 1489, 1487, 1483, 1481, 1471, 1459, 1453, 1451, 1447, 1439, 1433, 1429, 1427, 1423, 1409, 1399, 1381, 1373, 1367, 1361, 1327, 1321, 1319, 1307, 1303, 1301, 1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223, 1217, 1213, 1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097, 1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911, 907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821, 811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719, 709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619, 617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem list_ok3006 : primes 3006 = list3006 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
private theorem value9041289 : phi list3006 9041289 = 604580 := by decide +kernel

theorem pi9041289 : Nat.primeCounting 9041289 = 605010 :=
  by_sieve (y := 3006) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    list_ok3006 value9041289 (by decide +kernel)


/-- The three entries of hypothesis H1 in proposed reduction 110776. -/
theorem prime_table :
    ((Nat.primesLE 9041289).filter (43399 < ·)).card = 600485 ∧
    Nat.primeCounting' 8388608 = 564163 ∧
    ∑ p ∈ (Nat.primesLE 9041289).filter (43399 < ·), Nat.primeCounting (p-1) = 183008011995 := by
  have p := prime_row (p := 43400) (t := 9041289) (by decide) (by decide)
  rw [show (43400:ℕ)-1 = 43399 by decide, pi43399, pi9041289] at p
  refine ⟨p, pi8388607, ?_⟩
  rw [interval_rank (by decide), pi43399, pi9041289]
  decide +kernel
end A247824Ranks

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1.H1 :=
  A247824Ranks.prime_table
