import TowerSmallIndices
import TowerSeedCapacity

/-! The binary divisors come from the Cunningham Project, Table 2+(4k),
November 15, 2026. Each divisor, every prime on its successor path, and
all seven contradictions are verified by the kernel. The Lucas
certificate checker in TowerSmallIndices adapts MatriX-'s PR 42675.
The earlier sixteen-index proof is from the exponent-eleven work of
kaleidoKurt. The two finite sieves are b-ionut-r's PRs 63548 and 74693. -/
namespace OMA.ElevenCunningham
open Finset ElevenUnitaryWitness ElevenPow

private theorem certify (p g bits : ℕ) (fs : List {r : ℕ // r.Prime}) (size : 1<p)
    (bound : p-1<2^bits) (product : (fs.map Subtype.val).prod=p-1)
    (checks : modPow p g bits (p-1)=1 ∧
      (fs.map Subtype.val).all (fun r=>!(modPow p g bits ((p-1)/r)==1))=true) : p.Prime :=
  ElevenPratt.certify p g bits _ size bound product
    (by intro r hr; obtain ⟨v,_,rfl⟩:=List.mem_map.mp hr; exact v.property) checks

private theorem prime457229 : Nat.Prime 457229 :=
  certify 457229 2 19 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨151,OMA.ElevenSeedPrimes.prime_151⟩, ⟨757,OMA.ElevenSeedPrimes.prime_757⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime457024161409 : Nat.Prime 457024161409 :=
  certify 457024161409 11 39 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨19,(by decide +kernel)⟩, ⟨137,OMA.ElevenSeedPrimes.prime_137⟩, ⟨457229,prime457229⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime229 : Nat.Prime 229 :=
  certify 229 6 8 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨19,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38219 : Nat.Prime 38219 :=
  certify 38219 2 16 [⟨2,(by decide +kernel)⟩, ⟨97,(by decide +kernel)⟩, ⟨197,OMA.ElevenSeedPrimes.prime_197⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17504303 : Nat.Prime 17504303 :=
  certify 17504303 5 25 [⟨2,(by decide +kernel)⟩, ⟨229,prime229⟩, ⟨38219,prime38219⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime934309676929 : Nat.Prime 934309676929 :=
  certify 934309676929 11 40 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨139,OMA.ElevenSeedPrimes.prime_139⟩, ⟨17504303,prime17504303⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime683 : Nat.Prime 683 :=
  certify 683 5 10 [⟨2,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩, ⟨31,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime286314449 : Nat.Prime 286314449 :=
  certify 286314449 3 29 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨29,(by decide +kernel)⟩, ⟨257,OMA.ElevenSeedPrimes.prime_257⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17599749180031 : Nat.Prime 17599749180031 :=
  certify 17599749180031 3 45 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨683,prime683⟩, ⟨286314449,prime286314449⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime255373980342366346612993 : Nat.Prime 255373980342366346612993 :=
  certify 255373980342366346612993 5 78 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨73,(by decide +kernel)⟩, ⟨149,OMA.ElevenSeedPrimes.prime_149⟩, ⟨193,OMA.ElevenSeedPrimes.prime_193⟩, ⟨17599749180031,prime17599749180031⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime127686990171183173306497 : Nat.Prime 127686990171183173306497 :=
  certify 127686990171183173306497 5 77 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨73,(by decide +kernel)⟩, ⟨149,OMA.ElevenSeedPrimes.prime_149⟩, ⟨193,OMA.ElevenSeedPrimes.prime_193⟩, ⟨17599749180031,prime17599749180031⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime677 : Nat.Prime 677 :=
  certify 677 2 10 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨13,(by decide +kernel)⟩, ⟨13,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5737 : Nat.Prime 5737 :=
  certify 5737 5 13 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨239,OMA.ElevenSeedPrimes.prime_239⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime173624569 : Nat.Prime 173624569 :=
  certify 173624569 7 28 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨13,(by decide +kernel)⟩, ⟨97,(by decide +kernel)⟩, ⟨5737,prime5737⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15361 : Nat.Prime 15361 :=
  certify 15361 7 14 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35790914947 : Nat.Prime 35790914947 :=
  certify 35790914947 2 36 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨17,(by decide +kernel)⟩, ⟨53,(by decide +kernel)⟩, ⟨431,OMA.ElevenSeedPrimes.prime_431⟩, ⟨15361,prime15361⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53058511043237064262021661839681 : Nat.Prime 53058511043237064262021661839681 :=
  certify 53058511043237064262021661839681 19 106 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨151,OMA.ElevenSeedPrimes.prime_151⟩, ⟨677,prime677⟩, ⟨1381,OMA.ElevenSeedPrimes.prime_1381⟩, ⟨173624569,prime173624569⟩, ⟨35790914947,prime35790914947⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2281 : Nat.Prime 2281 :=
  certify 2281 7 12 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨19,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime609912029 : Nat.Prime 609912029 :=
  certify 609912029 2 30 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩, ⟨59,(by decide +kernel)⟩, ⟨103,(by decide +kernel)⟩, ⟨2281,prime2281⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime157 : Nat.Prime 157 :=
  certify 157 5 8 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨13,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime907 : Nat.Prime 907 :=
  certify 907 2 10 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨151,OMA.ElevenSeedPrimes.prime_151⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20897 : Nat.Prime 20897 :=
  certify 20897 3 15 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨653,OMA.ElevenSeedPrimes.prime_653⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21341 : Nat.Prime 21341 :=
  certify 21341 2 15 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩, ⟨97,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2024020769633129857 : Nat.Prime 2024020769633129857 :=
  certify 2024020769633129857 5 61 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨83,(by decide +kernel)⟩, ⟨157,prime157⟩, ⟨907,prime907⟩, ⟨20897,prime20897⟩, ⟨21341,prime21341⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime787 : Nat.Prime 787 :=
  certify 787 2 10 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨131,OMA.ElevenSeedPrimes.prime_131⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime199 : Nat.Prime 199 :=
  certify 199 3 8 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13762841 : Nat.Prime 13762841 :=
  certify 13762841 12 24 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨13,(by decide +kernel)⟩, ⟨19,(by decide +kernel)⟩, ⟨199,prime199⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67878331813 : Nat.Prime 67878331813 :=
  certify 67878331813 5 36 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨137,OMA.ElevenSeedPrimes.prime_137⟩, ⟨13762841,prime13762841⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime397 : Nat.Prime 397 :=
  certify 397 5 9 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2927 : Nat.Prime 2927 :=
  certify 2927 5 12 [⟨2,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩, ⟨19,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1849934249 : Nat.Prime 1849934249 :=
  certify 1849934249 3 31 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨199,prime199⟩, ⟨397,prime397⟩, ⟨2927,prime2927⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime937 : Nat.Prime 937 :=
  certify 937 5 10 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨13,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime331 : Nat.Prime 331 :=
  certify 331 3 9 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime48989 : Nat.Prime 48989 :=
  certify 48989 2 16 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨37,(by decide +kernel)⟩, ⟨331,prime331⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime509071 : Nat.Prime 509071 :=
  certify 509071 6 19 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨71,(by decide +kernel)⟩, ⟨239,OMA.ElevenSeedPrimes.prime_239⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime981444652784527 : Nat.Prime 981444652784527 :=
  certify 981444652784527 5 50 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨7,(by decide +kernel)⟩, ⟨937,prime937⟩, ⟨48989,prime48989⟩, ⟨509071,prime509071⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 :=
  certify 128272710617725286334033004951 3 97 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨157,prime157⟩, ⟨1849934249,prime1849934249⟩, ⟨981444652784527,prime981444652784527⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 :=
  certify 109857033950628973150800380121227622775122904993 5 157 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨167,OMA.ElevenSeedPrimes.prime_167⟩, ⟨787,prime787⟩, ⟨67878331813,prime67878331813⟩, ⟨128272710617725286334033004951,prime128272710617725286334033004951⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4637 : Nat.Prime 4637 :=
  certify 4637 2 13 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨19,(by decide +kernel)⟩, ⟨61,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1297 : Nat.Prime 1297 :=
  certify 1297 10 11 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20753 : Nat.Prime 20753 :=
  certify 20753 3 15 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨1297,prime1297⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime415061 : Nat.Prime 415061 :=
  certify 415061 2 19 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨20753,prime20753⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime54788053 : Nat.Prime 54788053 :=
  certify 54788053 5 26 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩, ⟨415061,prime415061⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime328728319 : Nat.Prime 328728319 :=
  certify 328728319 3 29 [⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨54788053,prime54788053⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7889479657 : Nat.Prime 7889479657 :=
  certify 7889479657 5 33 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨328728319,prime328728319⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20481089189573 : Nat.Prime 20481089189573 :=
  certify 20481089189573 2 45 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨11,(by decide +kernel)⟩, ⟨59,(by decide +kernel)⟩, ⟨7889479657,prime7889479657⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime311 : Nat.Prime 311 :=
  certify 311 17 9 [⟨2,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩, ⟨31,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime120047 : Nat.Prime 120047 :=
  certify 120047 5 17 [⟨2,(by decide +kernel)⟩, ⟨193,OMA.ElevenSeedPrimes.prime_193⟩, ⟨311,prime311⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime241 : Nat.Prime 241 :=
  certify 241 7 8 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨5,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime269 : Nat.Prime 269 :=
  certify 269 2 9 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨67,(by decide +kernel)⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1869149729 : Nat.Prime 1869149729 :=
  certify 1869149729 3 31 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨17,(by decide +kernel)⟩, ⟨53,(by decide +kernel)⟩, ⟨241,prime241⟩, ⟨269,prime269⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2692629810207157 : Nat.Prime 2692629810207157 :=
  certify 2692629810207157 2 52 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨3,(by decide +kernel)⟩, ⟨120047,prime120047⟩, ⟨1869149729,prime1869149729⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 :=
  certify 314001128134468111824455232504871308929 3 128 [⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨2,(by decide +kernel)⟩, ⟨53,(by decide +kernel)⟩, ⟨181,OMA.ElevenSeedPrimes.prime_181⟩, ⟨4637,prime4637⟩, ⟨20481089189573,prime20481089189573⟩, ⟨2692629810207157,prime2692629810207157⟩]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def seven : Finset ℕ := {137,139,149,151,157,167,181}

theorem seven_windows {a : ℕ} {T : Finset ℕ} (sup : Support T) (bal : Balance a T)
    {k : ℕ} (mem : k∈seven) : a%(16*k)≠8*k := by
  intro residue
  obtain ⟨pr,_,eq⟩:=restore sup bal
  obtain ⟨step,root,unique,_,_,_,_,_⟩:=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts pr
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=11) Nat.prime_three) eq
  simp only [seven,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have lift:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d:=1096) (m:=a) residue
    have m0:=root 457024161409 prime457024161409 (by decide) (by decide)
      ((by decide +kernel : 457024161409∣2^1096+1).trans lift)
    exact (by decide : 457024161409≠19) (unique 5 (by decide) (by decide) (by decide)
      _ m0 19 (mem_union_left T (by decide : 19∈fixed)) (by decide +kernel) (by decide))
  · have lift:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d:=1112) (m:=a) residue
    have m0:=root 934309676929 prime934309676929 (by decide) (by decide)
      ((by decide +kernel : 934309676929∣2^1112+1).trans lift)
    exact (by decide : 934309676929≠19) (unique 5 (by decide) (by decide) (by decide)
      _ m0 19 (mem_union_left T (by decide : 19∈fixed)) (by decide +kernel) (by decide))
  · have lift:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d:=1192) (m:=a) residue
    have m0:=root 255373980342366346612993 prime255373980342366346612993 (by decide) (by decide)
      ((by decide +kernel : 255373980342366346612993∣2^1192+1).trans lift)
    have m1:=step 127686990171183173306497 prime127686990171183173306497 (by decide) (by decide) _ m0 (by decide +kernel)
    have m2:=step 13 (by decide +kernel) (by decide) (by decide) _ m1 (by decide +kernel)
    exact (by decide : 13≠83) (unique 7 (by decide) (by decide) (by decide)
      _ m2 83 (mem_union_left T (by decide : 83∈fixed)) (by decide +kernel) (by decide))
  · have lift:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d:=1208) (m:=a) residue
    have m0:=root 53058511043237064262021661839681 prime53058511043237064262021661839681 (by decide) (by decide)
      ((by decide +kernel : 53058511043237064262021661839681∣2^1208+1).trans lift)
    have m1:=step 609912029 prime609912029 (by decide) (by decide) _ m0 (by decide +kernel)
    exact (by decide : 609912029≠19) (unique 5 (by decide) (by decide) (by decide)
      _ m1 19 (mem_union_left T (by decide : 19∈fixed)) (by decide +kernel) (by decide))
  · have lift:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d:=1256) (m:=a) residue
    have m0:=root 2024020769633129857 prime2024020769633129857 (by decide) (by decide)
      ((by decide +kernel : 2024020769633129857∣2^1256+1).trans lift)
    have m1:=step 167 OMA.ElevenSeedPrimes.prime_167 (by decide) (by decide) _ m0 (by decide +kernel)
    exact (by decide : 167≠83) (unique 7 (by decide) (by decide) (by decide)
      _ m1 83 (mem_union_left T (by decide : 83∈fixed)) (by decide +kernel) (by decide))
  · have lift:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d:=1336) (m:=a) residue
    have m0:=root 109857033950628973150800380121227622775122904993 prime109857033950628973150800380121227622775122904993 (by decide) (by decide)
      ((by decide +kernel : 109857033950628973150800380121227622775122904993∣2^1336+1).trans lift)
    exact (by decide : 109857033950628973150800380121227622775122904993≠83) (unique 7 (by decide) (by decide) (by decide)
      _ m0 83 (mem_union_left T (by decide : 83∈fixed)) (by decide +kernel) (by decide))
  · have lift:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d:=1448) (m:=a) residue
    have m0:=root 314001128134468111824455232504871308929 prime314001128134468111824455232504871308929 (by decide) (by decide)
      ((by decide +kernel : 314001128134468111824455232504871308929∣2^1448+1).trans lift)
    exact (by decide : 314001128134468111824455232504871308929≠19) (unique 5 (by decide) (by decide) (by decide)
      _ m0 19 (mem_union_left T (by decide : 19∈fixed)) (by decide +kernel) (by decide))

private def earlier : Finset ℕ := {131,163,173,179,191,193}

private theorem earlier_mem {r : ℕ} (mem : r∈earlier) : 8*r∈ElevenVisitSieve.table1∪ElevenVisitSieve.table2 := by
  apply mem_union_left
  simp only [earlier,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem index_floor {q : ℕ} (pr : q.Prime) (large : 53≤q) (yes : ElevenWhole.passes (8*q)) : 197≤q := by
  have odd:=Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  obtain ⟨actual,at2,at3,rep,_⟩:=ElevenWhole.witness_of_pass (by omega : 0<8*q) yes
  have bound:=ElevenSeedWindow.lower_bound actual rep at3 (by omega) (by omega)
    (by rw [at2]; exact ElevenWhole.prime_sieve pr large)
  rw [at2] at bound
  by_contra! small
  have table : (List.range 197).all (fun r=>decide ((131≤r ∧ r.Prime) → r∈seven ∨ r∈earlier))=true := by decide +kernel
  have choice:=of_decide_eq_true (List.all_eq_true.mp table q (List.mem_range.mpr small))
  rcases choice ⟨by omega,pr⟩ with h|h
  · exact seven_windows (ElevenWhole.candidate_support _) yes h (Nat.mod_eq_of_lt (by omega))
  · exact ElevenVisitSieve.normalized_sieve (ElevenWhole.candidate_support _) yes (earlier_mem h)
      (Nat.mod_eq_of_lt (by omega))

theorem witness_floor {q : ℕ} (pr : q.Prime) (large : 53≤q) (yes : ElevenWhole.passes (8*q)) :
    2^1576≤ElevenWhole.witness (8*q) := by
  obtain ⟨actual,at2,_,_,_⟩:=ElevenWhole.witness_of_pass (by omega : 0<8*q) yes
  have hi:=index_floor pr large yes
  have exp : 1576≤(ElevenWhole.witness (8*q)).factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two,at2];omega
  exact Nat.le_of_dvd actual.2 ((Nat.prime_two.pow_dvd_iff_le_factorization actual.2.ne').mpr exp)

theorem remaining : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 ↔
    ∃B : ℕ,∀q : ℕ,q.Prime → 197≤q → ElevenWhole.passes (8*q) → q≤B := by
  rw [ElevenWhole.parent_iff_prime_bound]
  constructor
  · exact fun ⟨B,h⟩=>⟨B,fun q pr hi yes=>h q pr (by omega) yes⟩
  · exact fun ⟨B,h⟩=>⟨B,fun q pr hi yes=>h q pr (index_floor pr hi yes) yes⟩
end OMA.ElevenCunningham
#print axioms OMA.ElevenCunningham.seven_windows
#print axioms OMA.ElevenCunningham.index_floor
#print axioms OMA.ElevenCunningham.witness_floor
#print axioms OMA.ElevenCunningham.remaining
#print axioms OMA.ElevenSeedClasses.seed_product_mod
#print axioms OMA.ElevenSeedClasses.distinct_binary_primes
#print axioms OMA.ElevenSeedClasses.odd_slots
#print axioms OMA.ElevenSeedClasses.seed_successor_gcd
