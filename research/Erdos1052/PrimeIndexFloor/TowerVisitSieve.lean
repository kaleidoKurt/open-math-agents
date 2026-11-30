import TowerWhole
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H2_R1

/-! Transport the two registered forced-prime sieves through the restored balance. -/
namespace OMA.ElevenVisitSieve
open Finset ElevenUnitaryWitness ElevenTowerMass

def table1 : Finset ℕ := (({536, 712, 776, 808, 824, 856, 904, 1048, 1304, 1384, 1432, 1528, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824} : Finset ℕ) ∪
      ({3064, 3112, 3176, 3272, 3352, 3544, 3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568} : Finset ℕ) ∪
      ({6616, 6856, 7016, 7048, 7096, 7256, 7528, 7624, 7768, 8104, 8152, 8728, 9208, 9304, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 10552, 11416, 11624} : Finset ℕ) ∪
      ({11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256, 13336, 13544, 13768, 13864, 13928, 14216, 14296, 14312, 14648, 14968, 14984, 15032, 15256} : Finset ℕ) ∪
      ({15304, 15464, 15608, 15944, 16024, 16504, 16648, 16712, 16792, 17032, 17096, 17656, 17944, 18152, 18248, 18344, 18376, 18472, 18488, 18712, 18776, 18968, 19048, 19144, 19192} : Finset ℕ) ∪
      ({19288, 19336, 19384, 19672, 19736, 19784, 19816, 20248, 20312, 20392, 20408, 20728, 20968, 21416, 21464, 21496, 21592, 21752, 21832, 21928, 22024, 22216, 22312, 22328, 22408} : Finset ℕ) ∪
      ({22552, 23032, 23272, 23336, 23752, 23992, 24088, 24184, 24664, 24872, 24952, 25016, 25336, 25448, 25496, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656} : Finset ℕ) ∪
      ({27688, 27736, 27752, 27928, 28136, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30104, 30232, 30344, 30376, 30424, 30568, 30664, 30776, 31048, 31544} : Finset ℕ) ∪
      ({31576, 31912, 32216, 32408, 32584, 32744, 33064, 33496, 33848, 33928, 34088, 34184, 34312, 34648, 34792, 35176, 35272, 35704, 35848, 36104, 36728, 36776, 36968, 37096, 37112} : Finset ℕ) ∪
      ({37256, 37288, 37432, 37768, 37784, 37864, 38392, 38408, 38648, 39448, 39496, 39752, 39896, 39992, 40184, 40648, 40792, 41176, 41336, 41672, 41864, 41896} : Finset ℕ))

def table2 : Finset ℕ := (({42088, 42184, 42472, 42632, 42664, 42808, 43096, 43192, 43256, 43304, 44056, 44152, 44504, 44984, 45208, 45224, 45352, 45928, 46568, 46744, 46856, 46888, 47176, 47512, 47624} : Finset ℕ) ∪
      ({47896, 48584, 48632, 49208, 49768, 49928, 49976, 50296, 50488, 50536, 50632, 50936, 50984, 51032, 51112, 51448, 51752, 51784, 51848, 52456, 52552, 52856, 53224, 53512, 53528} : Finset ℕ) ∪
      ({53608, 53864, 54088, 54328, 54344, 54584, 54632, 54664, 54728, 54952, 54968, 55064, 55288, 55768, 55928, 56008, 56104, 56152, 56344, 56456, 56552, 56968, 57416, 58568, 58664} : Finset ℕ) ∪
      ({58936, 59288, 60296, 60616, 60664, 60712, 60856, 61112, 61736, 62312, 62344, 62584, 62728, 62984, 63064, 63592, 63608, 63704, 64024, 64072, 64088, 64312, 64744, 64984, 65368} : Finset ℕ) ∪
      ({65752, 66152, 66328, 67432, 67688, 68344, 68504, 68648, 68776, 68792, 68872, 68984, 69128, 69304, 69512, 69656, 70264, 70568, 70808, 70888, 70936, 71432, 71464, 71608, 71752} : Finset ℕ) ∪
      ({72104, 72136, 72232, 72344, 72392, 72872, 73016, 73064, 73096, 73592, 73768, 73816, 73928, 74056, 74264, 74344, 74968, 75016, 75176, 75352, 75496, 75736, 75832, 75976, 76408} : Finset ℕ) ∪
      ({76696, 76744, 76984, 77432, 77512, 77752, 77912, 78296, 78536, 79208, 79432, 80264, 80488, 80632, 80824, 80888, 81112, 81128, 81304, 81688, 82024, 82136, 82184, 82424, 82504} : Finset ℕ) ∪
      ({82664, 82696, 83128, 83464, 83624, 83672, 84232, 84328, 84712, 84776, 85048, 85208, 86824, 87064, 87112, 87272, 87496, 87512, 87848, 88216, 88552, 88696, 88936, 89192, 89944} : Finset ℕ) ∪
      ({90184, 90824, 90952, 90968, 91384, 91736, 91912, 91976, 92152, 92296, 92408, 92632, 92744, 92968, 93256, 93448, 93848, 94168, 94232, 94408, 94568, 94648} : Finset ℕ))

def indices := ((table1 ∪ table2).filter (fun x=>8*(x/8)=x ∧ 7≤x/8 ∧ (x/8).Prime)).image (fun x=>x/8)
def original : Finset ℕ := {67,89,97,101,103,107,113,131,163,173,179,191,193,211,223,227,229,233,239,257,263,271,277,317,331,353,359,373,383,389,397,409,419,443,449,457,463,479,487,503,523,547}

theorem normalized_sieve {a : ℕ} {T : Finset ℕ} (support : Support T) (bal : Balance a T)
    {c : ℕ} (mem : c∈table1∪table2) : a%(2*c)≠c := by
  obtain ⟨pr,no3,eq⟩:=restore support bal
  rcases mem_union.mp mem with h|h
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1.x64_sieve pr no3 eq c h
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H2_R1.hd896dbc_sieve pr no3 eq c h

theorem index_multiple_fails {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {d k : ℕ} (odd : Odd d) (high : 7≤d) (mem : 8*k∈table1∪table2)
    (multiple : d%(2*k)=k) : ¬eligible v (256^d+1) := by
  intro good
  obtain ⟨T,h⟩:=physical_of_good vm vt vs odd high good
  apply normalized_sieve h.support h.balance mem
  rw [show 2*(8*k)=8*(2*k) by ring,Nat.mul_mod_mul_left,multiple]

theorem prime_fails {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {q : ℕ} (mem : q∈indices) : ¬eligible v (256^q+1) := by
  obtain ⟨x,hit,rfl⟩:=mem_image.mp mem
  obtain ⟨mem,eq,high,prime⟩:=mem_filter.mp hit
  exact index_multiple_fails vm vt vs (prime.odd_of_ne_two (by omega)) high
    (by rwa [eq]) (Nat.mod_eq_of_lt (by omega))

theorem whole_prime_fails {q : ℕ} (mem : q∈indices) : ¬ElevenWhole.passes (8*q) := by
  intro yes
  obtain ⟨x,hit,rfl⟩:=mem_image.mp mem
  obtain ⟨mem,eq,high,_⟩:=mem_filter.mp hit
  have exclude:=normalized_sieve (ElevenWhole.candidate_support _) yes mem
  apply exclude
  rw [eq,Nat.mod_eq_of_lt (by omega)]
end OMA.ElevenVisitSieve
#print axioms OMA.ElevenVisitSieve.normalized_sieve
#print axioms OMA.ElevenVisitSieve.index_multiple_fails
#print axioms OMA.ElevenVisitSieve.prime_fails
#print axioms OMA.ElevenVisitSieve.whole_prime_fails
