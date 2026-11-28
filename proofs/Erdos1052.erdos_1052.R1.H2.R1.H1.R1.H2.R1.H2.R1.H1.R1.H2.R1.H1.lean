import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! Exclude the 49 residual prime indices in adammcarter's sieve through 2237.
For 47 indices the binary seed has two odd factors, both 2 modulo 3 and
coprime to 5. They cannot both occur, since 3 has only one source and other
odd seed primes are simple. For 1723 a forced factor leads to 17 and then
a second power of 3. For 1979 a forced factor supplies both 29 and 197.

The simple factor and single-supplier facts, the registered sieve and the
Lucas certificate format come from adammcarter. The algebraic factors use
the Cunningham Aurifeuillean identities, also used by RGerhardt-Pressmind,
aroth01 and DPS0340. The other factors come from the Cunningham Project and
FactorDB. All divisibilities and primality certificates are verified here.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
https://factordb.com/index.php?id=1000000000012153470
https://factordb.com/index.php?id=1000000000012153982 -/
namespace Core625Residual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
private theorem certPrime_16271191 : Nat.Prime 16271191 := by
  refine lucas_primality 16271191 (3 : ZMod 16271191) ?_ (fun q hq hd => ?_)
  · rw [show 16271191 - 1 = 16271190 from by norm_num]
    reduce_mod_char
  · have fac : 16271191 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 13 ^ 1, 13907 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16271191 - 1) / 2 = 8135595 from by norm_num]
      have h2 : (3 : ZMod 16271191) ^ 8135595 = ((16271190 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16271191 - 1) / 3 = 5423730 from by norm_num]
      have h2 : (3 : ZMod 16271191) ^ 5423730 = ((8194362 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16271191 - 1) / 5 = 3254238 from by norm_num]
      have h2 : (3 : ZMod 16271191) ^ 3254238 = ((8919392 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16271191 - 1) / 13 = 1251630 from by norm_num]
      have h2 : (3 : ZMod 16271191) ^ 1251630 = ((1707681 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16271191 - 1) / 13907 = 1170 from by norm_num]
      have h2 : (3 : ZMod 16271191) ^ 1170 = ((8578763 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem certPrime_2099331561841897633 : Nat.Prime 2099331561841897633 := by
  refine lucas_primality 2099331561841897633 (5 : ZMod 2099331561841897633) ?_ (fun q hq hd => ?_)
  · rw [show 2099331561841897633 - 1 = 2099331561841897632 from by norm_num]
    reduce_mod_char
  · have fac : 2099331561841897633 - 1 = [2 ^ 5, 3 ^ 1, 103 ^ 1, 1723 ^ 1, 7573 ^ 1, 16271191 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2099331561841897633 - 1) / 2 = 1049665780920948816 from by norm_num]
      have h2 : (5 : ZMod 2099331561841897633) ^ 1049665780920948816 = ((2099331561841897632 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2099331561841897633 - 1) / 3 = 699777187280632544 from by norm_num]
      have h2 : (5 : ZMod 2099331561841897633) ^ 699777187280632544 = ((1058763549603042455 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2099331561841897633 - 1) / 103 = 20381859823707744 from by norm_num]
      have h2 : (5 : ZMod 2099331561841897633) ^ 20381859823707744 = ((675176481286211120 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2099331561841897633 - 1) / 1723 = 1218416460732384 from by norm_num]
      have h2 : (5 : ZMod 2099331561841897633) ^ 1218416460732384 = ((152153450199180832 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2099331561841897633 - 1) / 7573 = 277212671575584 from by norm_num]
      have h2 : (5 : ZMod 2099331561841897633) ^ 277212671575584 = ((1195501153986876115 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq certPrime_16271191).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2099331561841897633 - 1) / 16271191 = 129021382752 from by norm_num]
      have h2 : (5 : ZMod 2099331561841897633) ^ 129021382752 = ((91376326722939956 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem certPrime_28136152951 : Nat.Prime 28136152951 := by
  refine lucas_primality 28136152951 (3 : ZMod 28136152951) ?_ (fun q hq hd => ?_)
  · rw [show 28136152951 - 1 = 28136152950 from by norm_num]
    reduce_mod_char
  · have fac : 28136152951 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 2, 89 ^ 1, 409 ^ 1, 5153 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28136152951 - 1) / 2 = 14068076475 from by norm_num]
      have h2 : (3 : ZMod 28136152951) ^ 14068076475 = ((28136152950 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28136152951 - 1) / 3 = 9378717650 from by norm_num]
      have h2 : (3 : ZMod 28136152951) ^ 9378717650 = ((11386162250 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28136152951 - 1) / 5 = 5627230590 from by norm_num]
      have h2 : (3 : ZMod 28136152951) ^ 5627230590 = ((26390882960 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28136152951 - 1) / 89 = 316136550 from by norm_num]
      have h2 : (3 : ZMod 28136152951) ^ 316136550 = ((20452359429 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28136152951 - 1) / 409 = 68792550 from by norm_num]
      have h2 : (3 : ZMod 28136152951) ^ 68792550 = ((6473505318 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28136152951 - 1) / 5153 = 5460150 from by norm_num]
      have h2 : (3 : ZMod 28136152951) ^ 5460150 = ((1203028526 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem certPrime_6415042872829 : Nat.Prime 6415042872829 := by
  refine lucas_primality 6415042872829 (2 : ZMod 6415042872829) ?_ (fun q hq hd => ?_)
  · rw [show 6415042872829 - 1 = 6415042872828 from by norm_num]
    reduce_mod_char
  · have fac : 6415042872829 - 1 = [2 ^ 2, 3 ^ 1, 19 ^ 1, 28136152951 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6415042872829 - 1) / 2 = 3207521436414 from by norm_num]
      have h2 : (2 : ZMod 6415042872829) ^ 3207521436414 = ((6415042872828 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6415042872829 - 1) / 3 = 2138347624276 from by norm_num]
      have h2 : (2 : ZMod 6415042872829) ^ 2138347624276 = ((5513590596486 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6415042872829 - 1) / 19 = 337633835412 from by norm_num]
      have h2 : (2 : ZMod 6415042872829) ^ 337633835412 = ((5595927131180 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq certPrime_28136152951).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6415042872829 - 1) / 28136152951 = 228 from by norm_num]
      have h2 : (2 : ZMod 6415042872829) ^ 228 = ((4725953501725 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem certPrime_252587078442657646537 : Nat.Prime 252587078442657646537 := by
  refine lucas_primality 252587078442657646537 (7 : ZMod 252587078442657646537) ?_ (fun q hq hd => ?_)
  · rw [show 252587078442657646537 - 1 = 252587078442657646536 from by norm_num]
    reduce_mod_char
  · have fac : 252587078442657646537 - 1 = [2 ^ 3, 3 ^ 1, 829 ^ 1, 1979 ^ 1, 6415042872829 ^ 1].prod := by norm_num
    rw [fac] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252587078442657646537 - 1) / 2 = 126293539221328823268 from by norm_num]
      have h2 : (7 : ZMod 252587078442657646537) ^ 126293539221328823268 = ((252587078442657646536 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252587078442657646537 - 1) / 3 = 84195692814219215512 from by norm_num]
      have h2 : (7 : ZMod 252587078442657646537) ^ 84195692814219215512 = ((91113023978569296893 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252587078442657646537 - 1) / 829 = 304688876287886184 from by norm_num]
      have h2 : (7 : ZMod 252587078442657646537) ^ 304688876287886184 = ((41419836156254860211 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252587078442657646537 - 1) / 1979 = 127633692997805784 from by norm_num]
      have h2 : (7 : ZMod 252587078442657646537) ^ 127633692997805784 = ((155956975335571249879 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq certPrime_6415042872829).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (252587078442657646537 - 1) / 6415042872829 = 39374184 from by norm_num]
      have h2 : (7 : ZMod 252587078442657646537) ^ 39374184 = ((246987769618861362929 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private def certificates : List (ℕ × ℕ) := [
  (653, (2^653+1+2^327)),
  (683, 4247404264818657138999305956174050798533446150193040233),
  (821, (2^821+1+2^411)),
  (977, 415313933724293297909),
  (983, (2^983+1-2^492)),
  (1021, (2^1021+1+2^511)),
  (1061, (2^1061+1+2^531)),
  (1153, 109361035361),
  (1193, 55665356141),
  (1213, (2^1213+1+2^607)),
  (1277, (2^1277+1+2^639)),
  (1279, (2^1279+1-2^640)),
  (1291, 5024694586458429351986046167371826130316951956646312584533),
  (1321, 57179215517),
  (1373, (2^1373+1+2^687)),
  (1423, (2^1423+1-2^712)),
  (1433, 44461655778705001209464244077),
  (1447, (2^1447+1-2^724)),
  (1459, 30277164043193),
  (1499, 36123396542237915182866917),
  (1523, 108020109149),
  (1531, 108970457),
  (1553, 16733127737),
  (1559, (2^1559+1-2^780)),
  (1613, (2^1613+1+2^807)),
  (1637, (2^1637+1+2^819)),
  (1669, (2^1669+1+2^835)),
  (1741, (2^1741+1+2^871)),
  (1759, (2^1759+1-2^880)),
  (1787, 264375929),
  (1801, 23233706849),
  (1871, (2^1871+1-2^936)),
  (1877, (2^1877+1+2^939)),
  (1901, (2^1901+1+2^951)),
  (1907, 948679334770882116578007929),
  (1913, 1591150987961),
  (1973, (2^1973+1+2^987)),
  (1997, (2^1997+1+2^999)),
  (1999, (2^1999+1-2^1000)),
  (2003, 250739578049),
  (2053, (2^2053+1+2^1027)),
  (2087, (2^2087+1-2^1044)),
  (2113, 1216494706859915129),
  (2129, 451991976928000319496195197770521473),
  (2161, 14170964957),
  (2179, 409199473997),
  (2203, 379808347181)]

private def checkPair (i c : ℕ) : Bool :=
  let t := 2^(2*i)+1
  let d := t/(5*c)
  decide (c%2=1 ∧ c%3=2 ∧ c%5≠0 ∧ d%2=1 ∧ d%3=2 ∧ d%5≠0 ∧ c*d ∣ t)

set_option maxRecDepth 10000 in
private theorem table_ok : certificates.all (fun x => checkPair x.1 x.2)=true := by decide +kernel

private theorem residual_odd : ∀ i ∈ ({653, 683, 821, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203} : Finset ℕ), i%2=1 := by decide +kernel

private theorem coverage : ({653, 683, 821, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203} : Finset ℕ) =
    insert 1723 (insert 1979 ((certificates.map Prod.fst).toFinset)) := by decide +kernel

private theorem reject_pair {a i c : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^4)*∏p∈P,(p+1) = 2^(a+1)*5^4*∏p∈P,p)
    (hd : 2^(2*i)+1∣2^a+1) (h : checkPair i c=true) : False := by
  let d := (2^(2*i)+1)/(5*c)
  change decide (c%2=1 ∧ c%3=2 ∧ c%5≠0 ∧ d%2=1 ∧ d%3=2 ∧ d%5≠0 ∧ c*d∣2^(2*i)+1)=true at h
  obtain ⟨c2,c3,c5,d2,d3,d5,cd⟩ := of_decide_eq_true h
  obtain ⟨p,hp,hpc,p3⟩ := exists_prime_mod3 c c3
  obtain ⟨r,hr,hrd,r3⟩ := exists_prime_mod3 d d3
  have pd2 : p≠2 := by rintro rfl; omega
  have rd2 : r≠2 := by rintro rfl; omega
  have pd5 : p∉({5}:Finset ℕ) := by simp only [Finset.mem_singleton]; rintro rfl; omega
  have rd5 : r∉({5}:Finset ℕ) := by simp only [Finset.mem_singleton]; rintro rfl; omega
  obtain ⟨_,seed,uniq,_,sq,_,_,_⟩ := facts hP (hK5 4) E
  have div := cd.trans hd
  have pp := seed p hp pd2 pd5 ((hpc.mul_right d).trans div)
  have rp := seed r hr rd2 rd5 ((hrd.mul_left c).trans div)
  have hpr := uniq 3 (by decide) (by decide) (by decide) p pp r rp (by omega) (by omega)
  subst r
  exact sq p hp pd2 pd5 ((Nat.mul_dvd_mul hpc hrd).trans div)

set_option maxRecDepth 8192 in
theorem indices_excluded {n i : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : n.factorization 5=4)
    (hm : padicValNat 2 n%4=2) (hi : i∈({653, 683, 821, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203} : Finset ℕ)) : ¬i∣padicValNat 2 n := by
  intro idiv
  obtain ⟨hP,_,E⟩ := setup hn hs
  rw [he] at E
  have hd : 2^(2*i)+1∣2^padicValNat 2 n+1 := by
    rw [Nat.add_comm (2^(2*i)),Nat.add_comm (2^padicValNat 2 n)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four idiv (residual_odd i hi) hm)
  rw [coverage] at hi
  simp only [Finset.mem_insert,List.mem_toFinset] at hi
  rcases hi with rfl|rfl|hi
  · obtain ⟨child,seed,_,_,_,sq,_,_⟩ := facts hP (hK5 4) E
    have pp := seed 2099331561841897633 certPrime_2099331561841897633 (by decide) (by decide)
      ((by decide +kernel : 2099331561841897633∣2^(2*1723)+1).trans hd)
    have p17 := child 17 (by decide) (by decide) (by decide) _ pp (by decide)
    exact sq 3 (by decide) (by decide) (by decide) 17 p17 (by decide)
  · obtain ⟨child,seed,uniq,_,_,_,_,_⟩ := facts hP (hK5 4) E
    have pp := seed 252587078442657646537 certPrime_252587078442657646537 (by decide) (by decide)
      ((by decide +kernel : 252587078442657646537∣2^(2*1979)+1).trans hd)
    have p29 := child 29 (by decide) (by decide) (by decide) _ pp (by decide)
    have p197 := child 197 (by decide) (by decide) (by decide) _ pp (by decide)
    have := uniq 3 (by decide) (by decide) (by decide) 29 p29 197 p197 (by decide) (by decide)
    omega
  · obtain ⟨⟨j,c⟩,hc,hj⟩ := List.mem_map.mp hi
    change j=i at hj
    subst j
    exact reject_pair hP E hd ((List.all_eq_true.mp table_ok) _ hc)

end Core625Residual

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨127, ?_⟩
  intro n hn hs he hm _ _ _ _ _ _ _ _ _ hx
  obtain ⟨q,hq,hd⟩ := hx
  exact (Core625Residual.indices_excluded hn hs he hm hq hd).elim
