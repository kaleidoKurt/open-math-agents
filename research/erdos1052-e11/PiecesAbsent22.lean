import CensusLayers

/-! Independently checked finite pieces of one exponent-eleven census tree. -/
namespace OMA.ElevenPiecesAbsent22
open OMA.ElevenCensusReplay

private def node0 : Node := ⟨[127, 579583, 1048573, 12058531, 71892991, 79152991],[],1361129480321083107887139816272083454711,131,79152992⟩
private def point0 : ℕ × Node := (41,node0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass0 : run false 41 node0 = true := by decide +kernel

private def node1 : Node := ⟨[23, 127, 151, 16381, 131071, 579583, 1048573, 17973247],[],2658456159367208222020087046996029081,122,17973248⟩
private def point1 : ℕ × Node := (43,node1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1 : run false 43 node1 = true := by decide +kernel

private def node2 : Node := ⟨[23, 127, 151, 1097, 16381, 131071, 579583, 1048573],[],162259296098575144466441455489631,108,1048574⟩
private def point2 : ℕ × Node := (44,node2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass2 : run false 44 node2 = true := by
  apply cut_sound (refs := [point0, point1])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass0
    · exact pass1
  · decide +kernel

private def node3 : Node := ⟨[23, 127, 151, 16381, 131071, 524287, 579583, 1123327],[],83076764874875068840234984211189299,117,1123328⟩
private def point3 : ℕ × Node := (44,node3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass3 : run false 44 node3 = true := by decide +kernel

private def node4 : Node := ⟨[23, 151, 16381, 2229103, 4194271, 4636663, 16777183],[],10633825137327539768401223285593468357,124,16777184⟩
private def point4 : ℕ × Node := (41,node4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass4 : run false 41 node4 = true := by decide +kernel

private def node5 : Node := ⟨[23, 151, 16381, 131071, 524287, 579583, 2229103],[],1298075024401667802881682575598493,111,2229104⟩
private def point5 : ℕ × Node := (44,node5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass5 : run false 44 node5 = true := by
  apply cut_sound (refs := [point4])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass4
  · decide +kernel

private def node6 : Node := ⟨[151, 1097, 16381, 2991103, 4194271, 4636663, 16777183],[],680564886568043978729696711851665319723,130,16777184⟩
private def point6 : ℕ × Node := (41,node6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass6 : run false 41 node6 = true := by decide +kernel

private def node7 : Node := ⟨[151, 1097, 16381, 524287, 579583, 2991103, 4194271],[],2658457319968704894243146421641675827,122,4194272⟩
private def point7 : ℕ × Node := (43,node7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass7 : run false 43 node7 = true := by
  apply cut_sound (refs := [point6])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass6
  · decide +kernel

private def node8 : Node := ⟨[23, 127, 151, 1097, 16381, 131071, 524287, 579583],[],81129725420770577505693157628789,107,579584⟩
private def point8 : ℕ × Node := (45,node8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass8 : run false 45 node8 = true := by
  apply cut_sound (refs := [point2, point3, point5, point7])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass2
    · exact pass3
    · exact pass5
    · exact pass7
  · decide +kernel

private def node9 : Node := ⟨[127, 283, 1097, 16381, 131071, 889087, 1048573],[],20282424194515005657346185556789,105,1048574⟩
private def point9 : ℕ × Node := (44,node9)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass9 : run false 44 node9 = true := by decide +kernel

private def node10 : Node := ⟨[23, 127, 151, 283, 16381, 131071, 1048573, 1123327],[],81129715805925299488424609177821,107,1123328⟩
private def point10 : ℕ × Node := (44,node10)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass10 : run false 44 node10 = true := by decide +kernel

private def node11 : Node := ⟨[23, 127, 151, 283, 1097, 16381, 131071, 524287],[],39614192089964808205401406889,96,524288⟩
private def point11 : ℕ × Node := (46,node11)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass11 : run false 46 node11 = true := by
  apply cut_sound (refs := [point8, point9, point10])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass8
    · exact pass9
    · exact pass10
  · decide +kernel

private def node12 : Node := ⟨[23, 127, 151, 283, 1097, 16381, 131071],[],75558219238632291484247,77,131072⟩
private def point12 : ℕ × Node := (47,node12)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass12 : run false 47 node12 = true := by
  apply cut_sound (refs := [point11])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass11
  · decide +kernel

private def node13 : Node := ⟨[23, 127, 151, 283, 1097, 16381],[],576467862750969257,60,16382⟩
private def point13 : ℕ × Node := (48,node13)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass13 : run false 48 node13 = true := by
  apply cut_sound (refs := [point12])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass12
  · decide +kernel

private def node14 : Node := ⟨[127, 151, 283, 17551, 94207, 262111, 524287],[],316912671125719158846318186563,99,524288⟩
private def point14 : ℕ × Node := (45,node14)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass14 : run false 45 node14 = true := by decide +kernel

private def node15 : Node := ⟨[127, 8191, 17551, 94207, 341863, 524287],[],79228238296603231159821665033,97,524288⟩
private def point15 : ℕ × Node := (45,node15)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass15 : run false 45 node15 = true := by decide +kernel

private def node16 : Node := ⟨[127, 151, 94207, 2096893, 2246527, 16777183, 593492863],[],21778071559026211157428211825007943288037,135,593492864⟩
private def point16 : ℕ × Node := (39,node16)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass16 : run false 39 node16 = true := by decide +kernel

private def node17 : Node := ⟨[127, 151, 94207, 2096893, 2246527, 4636663, 16777183],[],170141184341570000149832576714872484237,128,16777184⟩
private def point17 : ℕ × Node := (40,node17)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass17 : run false 40 node17 = true := by
  apply cut_sound (refs := [point16])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass16
  · decide +kernel

private def node18 : Node := ⟨[127, 151, 94207, 524287, 579583, 2096893, 2246527],[],664614184287288479456482757030006213,120,2246528⟩
private def point18 : ℕ × Node := (42,node18)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass18 : run false 42 node18 = true := by
  apply cut_sound (refs := [point17])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass17
  · decide +kernel

private def node19 : Node := ⟨[127, 151, 17551, 94207, 524287, 579583, 1048447],[],2596151551093909476398437764202151,112,1048448⟩
private def point19 : ℕ × Node := (44,node19)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass19 : run false 44 node19 = true := by
  apply cut_sound (refs := [point18])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass18
  · decide +kernel

private def node20 : Node := ⟨[127, 151, 283, 17551, 94207, 524287, 1048447],[],1267654311737191018060843550051,101,1048448⟩
private def point20 : ℕ × Node := (45,node20)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass20 : run false 45 node20 = true := by decide +kernel

private def node21 : Node := ⟨[127, 151, 283, 8191, 17551, 94207],[],18889575282945216138269,75,94208⟩
private def point21 : ℕ × Node := (47,node21)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass21 : run false 47 node21 = true := by
  apply cut_sound (refs := [point14, point15, point19, point20])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass14
    · exact pass15
    · exact pass19
    · exact pass20
  · decide +kernel

private def node22 : Node := ⟨[127, 283, 8191, 140407, 889087, 4194271],[],39614092711481560078708554413,96,4194272⟩
private def point22 : ℕ × Node := (44,node22)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass22 : run false 44 node22 = true := by decide +kernel

private def node23 : Node := ⟨[23, 127, 151, 283, 131071, 140407, 2096893],[],1237940313650508593232850921,91,2096894⟩
private def point23 : ℕ × Node := (44,node23)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass23 : run false 44 node23 = true := by decide +kernel

private def node24 : Node := ⟨[23, 127, 151, 283, 131071, 140407, 1048447],[],618970452009680409562721059,90,1048448⟩
private def point24 : ℕ × Node := (45,node24)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass24 : run false 45 node24 = true := by
  apply cut_sound (refs := [point23])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass23
  · decide +kernel

private def node25 : Node := ⟨[23, 127, 151, 283, 8191, 131071, 140407],[],4835711268582286214494627,83,140408⟩
private def point25 : ℕ × Node := (46,node25)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass25 : run false 46 node25 = true := by
  apply cut_sound (refs := [point22, point24])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass22
    · exact pass24
  · decide +kernel

private def node26 : Node := ⟨[127, 17551, 524221, 524287, 503223241, 536866807],[],42535295900551553532478385080466358461,126,536866808⟩
private def point26 : ℕ × Node := (40,node26)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass26 : run false 40 node26 = true := by decide +kernel

private def node27 : Node := ⟨[127, 283, 17551, 131071, 524221, 524287, 889087],[],5192296960221700285767152089910273,113,889088⟩
private def point27 : ℕ × Node := (43,node27)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass27 : run false 43 node27 = true := by
  apply cut_sound (refs := [point26])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass26
  · decide +kernel

private def node28 : Node := ⟨[23, 127, 131071, 524221, 1048573, 5469823, 143777791],[],42535295902541787172252167967521753103,126,143777792⟩
private def point28 : ℕ × Node := (41,node28)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass28 : run false 41 node28 = true := by decide +kernel

private def node29 : Node := ⟨[127, 151, 131071, 524221, 524287, 2246527, 13330423],[],5316912111034248049479499592605900973,123,13330424⟩
private def point29 : ℕ × Node := (41,node29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass29 : run false 41 node29 = true := by decide +kernel

private def node30 : Node := ⟨[127, 151, 131071, 524221, 1666303, 2246527, 16777183],[],21267648771905722546025033626521687077,125,16777184⟩
private def point30 : ℕ × Node := (41,node30)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass30 : run false 41 node30 = true := by decide +kernel

private def node31 : Node := ⟨[127, 151, 17551, 131071, 524221, 524287, 1666303],[],5192299684194448544737423265358389,113,1666304⟩
private def point31 : ℕ × Node := (43,node31)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass31 : run false 43 node31 = true := by
  apply cut_sound (refs := [point29, point30])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass29
    · exact pass30
  · decide +kernel

private def node32 : Node := ⟨[151, 283, 131071, 524221, 524287, 2246527, 2991103],[],2658456961578562321432323916050217337,122,2991104⟩
private def point32 : ℕ × Node := (42,node32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass32 : run false 42 node32 = true := by decide +kernel

private def node33 : Node := ⟨[23, 127, 151, 283, 524221, 524287, 4194271, 4493053],[],166153539053411847594646050829827901,118,4493054⟩
private def point33 : ℕ × Node := (41,node33)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass33 : run false 41 node33 = true := by decide +kernel

private def node34 : Node := ⟨[23, 127, 151, 283, 131071, 524221, 524287, 2246527],[],2596150244498762008832132547352159,112,2246528⟩
private def point34 : ℕ × Node := (43,node34)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass34 : run false 43 node34 = true := by
  apply cut_sound (refs := [point32, point33])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass32
    · exact pass33
  · decide +kernel

private def node35 : Node := ⟨[23, 127, 151, 283, 17551, 131071, 524221, 524287],[],20282432813492903498160831513967,105,524288⟩
private def point35 : ℕ × Node := (44,node35)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass35 : run false 44 node35 = true := by
  apply cut_sound (refs := [point27, point28, point31, point34])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass27
    · exact pass28
    · exact pass31
    · exact pass34
  · decide +kernel

private def node36 : Node := ⟨[23, 127, 151, 131071, 524221, 579583, 2246527],[],10141213738005498858617849094157,104,2246528⟩
private def point36 : ℕ × Node := (43,node36)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass36 : run false 43 node36 = true := by decide +kernel

private def node37 : Node := ⟨[23, 127, 151, 283, 17551, 131071, 524221],[],38685744284128546956458641,86,524222⟩
private def point37 : ℕ × Node := (45,node37)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass37 : run false 45 node37 = true := by
  apply cut_sound (refs := [point35, point36])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass35
    · exact pass36
  · decide +kernel

private def node38 : Node := ⟨[151, 262111, 2246527, 2991103, 16777183, 33554167, 593492863],[],22835963126805016613646021305857745066497880591,155,593492864⟩
private def point38 : ℕ × Node := (37,node38)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass38 : run false 37 node38 = true := by decide +kernel

private def node39 : Node := ⟨[151, 262111, 2246527, 2991103, 4636663, 16777183, 33554167],[],178405962228767574492092589976237489840317191,148,33554168⟩
private def point39 : ℕ × Node := (38,node39)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass39 : run false 38 node39 = true := by
  apply cut_sound (refs := [point38])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass38
  · decide +kernel

private def node40 : Node := ⟨[151, 262111, 524287, 579583, 2246527, 2991103, 4194271],[],87112312820704671443478140026158059415767,137,4194272⟩
private def point40 : ℕ × Node := (41,node40)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass40 : run false 41 node40 = true := by
  apply cut_sound (refs := [point39])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass39
  · decide +kernel

private def node41 : Node := ⟨[23, 127, 151, 131071, 262111, 524287, 579583, 2246527],[],2658458334774108470015302638671368369,122,2246528⟩
private def point41 : ℕ × Node := (43,node41)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass41 : run false 43 node41 = true := by
  apply cut_sound (refs := [point40])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass40
  · decide +kernel

private def node42 : Node := ⟨[23, 127, 151, 17551, 131071, 262111, 524287, 579583],[],20769214985451044103738159662145697,115,579584⟩
private def point42 : ℕ × Node := (44,node42)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass42 : run false 44 node42 = true := by
  apply cut_sound (refs := [point41])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass41
  · decide +kernel

private def node43 : Node := ⟨[127, 283, 262111, 1048573, 4493053, 28450783, 33554167],[],10889035767925564602355713884113998178763,134,33554168⟩
private def point43 : ℕ × Node := (38,node43)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass43 : run false 38 node43 = true := by decide +kernel

private def node44 : Node := ⟨[127, 283, 131071, 262111, 889087, 1048573, 2246527],[],664614349052487072646445747555456369,120,2246528⟩
private def point44 : ℕ × Node := (42,node44)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass44 : run false 42 node44 = true := by
  apply cut_sound (refs := [point43])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass43
  · decide +kernel

private def node45 : Node := ⟨[23, 127, 151, 283, 17551, 131071, 262111, 1048573],[],20282452161198724965988192219663,105,1048574⟩
private def point45 : ℕ × Node := (44,node45)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass45 : run false 44 node45 = true := by decide +kernel

private def node46 : Node := ⟨[23, 127, 151, 283, 17551, 131071, 262111, 524287],[],10141235752053882673159666836997,104,524288⟩
private def point46 : ℕ × Node := (45,node46)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass46 : run false 45 node46 = true := by
  apply cut_sound (refs := [point42, point44, point45])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass42
    · exact pass44
    · exact pass45
  · decide +kernel

private def node47 : Node := ⟨[23, 127, 151, 283, 17551, 131071, 262111],[],19342909040380331141454331,85,262112⟩
private def point47 : ℕ × Node := (46,node47)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass47 : run false 46 node47 = true := by
  apply cut_sound (refs := [point37, point46])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass37
    · exact pass46
  · decide +kernel

private def node48 : Node := ⟨[23, 127, 17551, 131071, 341863, 524287, 1048447],[],324519523372723457683021618126159,109,1048448⟩
private def point48 : ℕ × Node := (44,node48)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass48 : run false 44 node48 = true := by decide +kernel

private def node49 : Node := ⟨[127, 17551, 131071, 524287, 579583, 889087, 1048447],[],21267713079226269766339392341579885711,125,1048448⟩
private def point49 : ℕ × Node := (43,node49)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass49 : run false 43 node49 = true := by decide +kernel

private def node50 : Node := ⟨[23, 127, 151, 17551, 131071, 524287, 579583, 1048447],[],83077097656531739749312170352627969,117,1048448⟩
private def point50 : ℕ × Node := (44,node50)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass50 : run false 44 node50 = true := by decide +kernel

private def node51 : Node := ⟨[23, 127, 151, 283, 8191, 17551, 131071, 524287],[],316914826333398266291192781157,99,524288⟩
private def point51 : ℕ × Node := (46,node51)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass51 : run false 46 node51 = true := by
  apply cut_sound (refs := [point49, point50])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass49
    · exact pass50
  · decide +kernel

private def node52 : Node := ⟨[23, 127, 151, 283, 140407, 524221, 524287],[],1237942083905773123366974889,91,524288⟩
private def point52 : ℕ × Node := (44,node52)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass52 : run false 44 node52 = true := by decide +kernel

private def node53 : Node := ⟨[23, 127, 151, 283, 140407, 262111, 524287],[],618972222697347300353936899,90,524288⟩
private def point53 : ℕ × Node := (45,node53)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass53 : run false 45 node53 = true := by decide +kernel

private def node54 : Node := ⟨[23, 127, 151, 283, 140407, 262111],[],1180598074522822996477,71,262112⟩
private def point54 : ℕ × Node := (46,node54)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass54 : run false 46 node54 = true := by
  apply cut_sound (refs := [point52, point53])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass52
    · exact pass53
  · decide +kernel

private def node55 : Node := ⟨[23, 127, 151, 283, 8191, 140407, 524287],[],19342955755820899302963619,85,524288⟩
private def point55 : ℕ × Node := (46,node55)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass55 : run false 46 node55 = true := by decide +kernel

private def node56 : Node := ⟨[23, 127, 151, 283, 8191, 17551],[],4611761668535671141,63,17552⟩
private def point56 : ℕ × Node := (48,node56)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass56 : run false 48 node56 = true := by
  apply cut_sound (refs := [point21, point25, point47, point48, point51, point54, point55])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass21
    · exact pass25
    · exact pass47
    · exact pass48
    · exact pass51
    · exact pass54
    · exact pass55
  · decide +kernel

private def node57 : Node := ⟨[23, 127, 151, 283, 1097, 8191],[],288251527000377827,59,8192⟩
private def point57 : ℕ × Node := (49,node57)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass57 : run false 49 node57 = true := by
  apply cut_sound (refs := [point13, point56])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass13
    · exact pass56
  · decide +kernel

private def node58 : Node := ⟨[61, 127, 151, 283, 4603, 94207, 524287, 4194271],[],81129684658022139338765520799619,107,4194272⟩
private def point58 : ℕ × Node := (45,node58)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass58 : run false 45 node58 = true := by decide +kernel

private def node59 : Node := ⟨[61, 127, 151, 283, 4603, 94207, 131071, 524287],[],2535303250031202043280306774819,102,524288⟩
private def point59 : ℕ × Node := (46,node59)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass59 : run false 46 node59 = true := by
  apply cut_sound (refs := [point58])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass58
  · decide +kernel

private def node60 : Node := ⟨[61, 127, 151, 4603, 94207, 579583, 4194271],[],316912888365148085478172215737,99,4194272⟩
private def point60 : ℕ × Node := (45,node60)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass60 : run false 45 node60 = true := by decide +kernel

private def node61 : Node := ⟨[61, 127, 151, 283, 4603, 94207],[],36893869819480941347,66,94208⟩
private def point61 : ℕ × Node := (48,node61)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass61 : run false 48 node61 = true := by
  apply cut_sound (refs := [point59, point60])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass59
    · exact pass60
  · decide +kernel

private def node62 : Node := ⟨[23, 61, 127, 151, 283, 4603, 131071],[],1180607358853495904293,71,131072⟩
private def point62 : ℕ × Node := (48,node62)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass62 : run false 48 node62 = true := by decide +kernel

private def node63 : Node := ⟨[23, 61, 127, 151, 283, 4603],[],9007388048107483,54,4604⟩
private def point63 : ℕ × Node := (49,node63)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass63 : run false 49 node63 = true := by
  apply cut_sound (refs := [point61, point62])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass61
    · exact pass62
  · decide +kernel

private def node64 : Node := ⟨[23, 1151, 71881, 131071, 154591, 499711],[],4951766099228733391292691311,93,499712⟩
private def point64 : ℕ × Node := (45,node64)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass64 : run false 45 node64 = true := by decide +kernel

private def node65 : Node := ⟨[23, 61, 1151, 71881, 154591, 1048573, 4194271],[],20282411666401913957145133887353,105,4194272⟩
private def point65 : ℕ × Node := (43,node65)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass65 : run false 43 node65 = true := by decide +kernel

private def node66 : Node := ⟨[23, 61, 71881, 154591, 524287, 1178623, 4194271],[],10384595865960724475143371734045011,114,4194272⟩
private def point66 : ℕ × Node := (43,node66)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass66 : run false 43 node66 = true := by decide +kernel

private def node67 : Node := ⟨[23, 61, 1151, 71881, 131071, 524287, 2473453],[],5070602811225386370474207973481,103,2473454⟩
private def point67 : ℕ × Node := (43,node67)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass67 : run false 43 node67 = true := by decide +kernel

private def node68 : Node := ⟨[23, 1151, 71881, 1236727, 4194271, 7995391, 16777183],[],340282388057800528977206199562466787641,129,16777184⟩
private def point68 : ℕ × Node := (41,node68)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass68 : run false 41 node68 = true := by decide +kernel

private def node69 : Node := ⟨[23, 1151, 71881, 524287, 1236727, 4194271, 7995391],[],10633825260632852722407123219077185049,124,7995392⟩
private def point69 : ℕ × Node := (42,node69)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass69 : run false 42 node69 = true := by
  apply cut_sound (refs := [point68])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass68
  · decide +kernel

private def node70 : Node := ⟨[23, 61, 1151, 71881, 1236727, 4194271, 16777183],[],2596148915234518520433782184424811,112,16777184⟩
private def point70 : ℕ × Node := (42,node70)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass70 : run false 42 node70 = true := by decide +kernel

private def node71 : Node := ⟨[23, 61, 1151, 71881, 131071, 524287, 1236727],[],2535302430617577293685166366379,102,1236728⟩
private def point71 : ℕ × Node := (44,node71)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass71 : run false 44 node71 = true := by
  apply cut_sound (refs := [point67, point69, point70])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass67
    · exact pass69
    · exact pass70
  · decide +kernel

private def node72 : Node := ⟨[23, 61, 1151, 71881, 131071, 154591, 524287],[],316913060078418188822661390707,99,524288⟩
private def point72 : ℕ × Node := (45,node72)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass72 : run false 45 node72 = true := by
  apply cut_sound (refs := [point65, point66, point71])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass65
    · exact pass66
    · exact pass71
  · decide +kernel

private def node73 : Node := ⟨[23, 61, 1151, 4831, 71881, 131071],[],18889648589905576866701,75,131072⟩
private def point73 : ℕ × Node := (47,node73)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass73 : run false 47 node73 = true := by
  apply cut_sound (refs := [point64, point72])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass64
    · exact pass72
  · decide +kernel

private def node74 : Node := ⟨[23, 61, 1151, 4831, 71881],[],144117681179708531,58,71882⟩
private def point74 : ℕ × Node := (48,node74)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass74 : run false 48 node74 = true := by
  apply cut_sound (refs := [point73])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass73
  · decide +kernel

private def node75 : Node := ⟨[127, 283, 94207, 131071, 154591, 280843],[],4951774702295772873819462857,93,280844⟩
private def point75 : ℕ × Node := (45,node75)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass75 : run false 45 node75 = true := by decide +kernel

private def node76 : Node := ⟨[127, 1151, 94207, 131071, 499711, 524287, 579583, 1236727],[],87112290775250670631605565709849532896521,137,1236728⟩
private def point76 : ℕ × Node := (42,node76)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass76 : run false 42 node76 = true := by decide +kernel

private def node77 : Node := ⟨[127, 283, 1151, 94207, 131071, 499711, 1048573, 2473453],[],170141255431541655610991715192034319101,128,2473454⟩
private def point77 : ℕ × Node := (41,node77)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass77 : run false 41 node77 = true := by decide +kernel

private def node78 : Node := ⟨[127, 283, 94207, 131071, 499711, 524287, 1178623, 2473453],[],87112331947712251592389867084602935541887,137,2473454⟩
private def point78 : ℕ × Node := (41,node78)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass78 : run false 41 node78 = true := by decide +kernel

private def node79 : Node := ⟨[127, 283, 1151, 94207, 131071, 154591, 499711, 524287],[],5316925751636213963977683338532514693,123,524288⟩
private def point79 : ℕ × Node := (44,node79)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass79 : run false 44 node79 = true := by
  apply cut_sound (refs := [point76, point77, point78])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass76
    · exact pass77
    · exact pass78
  · decide +kernel

private def node80 : Node := ⟨[127, 1151, 94207, 131071, 154591, 499711, 579583],[],20769244996781270913327935654889439,115,579584⟩
private def point80 : ℕ × Node := (44,node80)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass80 : run false 44 node80 = true := by decide +kernel

private def node81 : Node := ⟨[61, 94207, 131071, 524287, 579583, 584707, 1236727],[],42535310603530552642196653070525468561,126,1236728⟩
private def point81 : ℕ × Node := (42,node81)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass81 : run false 42 node81 = true := by decide +kernel

private def node82 : Node := ⟨[61, 127, 94207, 579583, 1048573, 1178623, 1236727, 4194271],[],696898298751380867185772315124584213809457,140,4194272⟩
private def point82 : ℕ × Node := (40,node82)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass82 : run false 40 node82 = true := by decide +kernel

private def node83 : Node := ⟨[127, 94207, 131071, 1048573, 1178623, 1236727, 4636663, 31981567],[],91343853035699590024591807157708683864276021619,157,31981568⟩
private def point83 : ℕ × Node := (39,node83)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass83 : run false 39 node83 = true := by decide +kernel

private def node84 : Node := ⟨[61, 127, 94207, 131071, 1048573, 1178623, 1236727, 4636663],[],174224578651123473452695430359001162004377,138,4636664⟩
private def point84 : ℕ × Node := (40,node84)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass84 : run false 40 node84 = true := by
  apply cut_sound (refs := [point83])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass83
  · decide +kernel

private def node85 : Node := ⟨[61, 127, 94207, 131071, 579583, 1048573, 1178623, 1236727],[],21778077028318447149196216247279772215057,135,1236728⟩
private def point85 : ℕ × Node := (41,node85)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass85 : run false 41 node85 = true := by
  apply cut_sound (refs := [point82, point84])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass82
    · exact pass84
  · decide +kernel

private def node86 : Node := ⟨[61, 127, 1151, 94207, 1048573, 2473453, 4194271, 4636663],[],10889038405939434971023885152274359551011,134,4636664⟩
private def point86 : ℕ × Node := (39,node86)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass86 : run false 39 node86 = true := by decide +kernel

private def node87 : Node := ⟨[61, 127, 1151, 94207, 131071, 579583, 1048573, 2473453],[],42535325588179590774655808210748883051,126,2473454⟩
private def point87 : ℕ × Node := (41,node87)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass87 : run false 41 node87 = true := by
  apply cut_sound (refs := [point86])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass86
  · decide +kernel

private def node88 : Node := ⟨[61, 127, 1151, 94207, 131071, 154591, 579583, 1048573],[],2658461073649780738685884084762427497,122,1048574⟩
private def point88 : ℕ × Node := (43,node88)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass88 : run false 43 node88 = true := by
  apply cut_sound (refs := [point85, point87])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass85
    · exact pass87
  · decide +kernel

private def node89 : Node := ⟨[61, 127, 94207, 524287, 1178623, 2473453, 4194271, 4636663],[],5575188250513713223450958769396708515609057,143,4636664⟩
private def point89 : ℕ × Node := (39,node89)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass89 : run false 39 node89 = true := by decide +kernel

private def node90 : Node := ⟨[61, 127, 94207, 131071, 524287, 579583, 1178623, 2473453],[],21778088992839313453883043172128195500537,135,2473454⟩
private def point90 : ℕ × Node := (41,node90)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass90 : run false 41 node90 = true := by
  apply cut_sound (refs := [point89])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass89
  · decide +kernel

private def node91 : Node := ⟨[61, 127, 1151, 94207, 131071, 154591, 524287, 579583],[],1329231804481540716901356518952747043,121,579584⟩
private def point91 : ℕ × Node := (44,node91)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass91 : run false 44 node91 = true := by
  apply cut_sound (refs := [point81, point88, point90])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass81
    · exact pass88
    · exact pass90
  · decide +kernel

private def node92 : Node := ⟨[61, 127, 283, 1151, 94207, 131071, 154591, 1048573],[],1298078935791574199119203282338797,111,1048574⟩
private def point92 : ℕ × Node := (44,node92)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass92 : run false 44 node92 = true := by decide +kernel

private def node93 : Node := ⟨[61, 127, 283, 1151, 94207, 131071, 154591, 524287],[],649040086869828864689067648401743,110,524288⟩
private def point93 : ℕ × Node := (45,node93)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass93 : run false 45 node93 = true := by
  apply cut_sound (refs := [point91, point92])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass91
    · exact pass92
  · decide +kernel

private def node94 : Node := ⟨[61, 127, 283, 1151, 94207, 131071, 154591],[],1237948083530258932014464689,91,154592⟩
private def point94 : ℕ × Node := (46,node94)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass94 : run false 46 node94 = true := by
  apply cut_sound (refs := [point75, point79, point80, point93])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass75
    · exact pass79
    · exact pass80
    · exact pass93
  · decide +kernel

private def node95 : Node := ⟨[61, 127, 283, 1151, 4831, 94207, 131071],[],38686127856955973507913649,86,131072⟩
private def point95 : ℕ × Node := (47,node95)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass95 : run false 47 node95 = true := by
  apply cut_sound (refs := [point94])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass94
  · decide +kernel

private def node96 : Node := ⟨[61, 127, 283, 1151, 94207, 154591],[],9444866397069213876559,74,154592⟩
private def point96 : ℕ × Node := (47,node96)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass96 : run false 47 node96 = true := by decide +kernel

private def node97 : Node := ⟨[23, 61, 127, 283, 1151, 131071, 154591],[],302236627014934722858521,79,154592⟩
private def point97 : ℕ × Node := (47,node97)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass97 : run false 47 node97 = true := by decide +kernel

private def node98 : Node := ⟨[23, 61, 127, 283, 1151, 4831],[],72059843063951591,57,4832⟩
private def point98 : ℕ × Node := (49,node98)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass98 : run false 49 node98 = true := by
  apply cut_sound (refs := [point74, point95, point96, point97])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass74
    · exact pass95
    · exact pass96
    · exact pass97
  · decide +kernel

private def node99 : Node := ⟨[127, 151, 283, 1151, 16381, 22447, 131071, 1048573],[],81129640443101514420489660730597,107,1048574⟩
private def point99 : ℕ × Node := (44,node99)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass99 : run false 44 node99 = true := by decide +kernel

private def node100 : Node := ⟨[127, 151, 283, 16381, 22447, 131071, 1178623, 16777183],[],1329228089665097435545532312377028951,121,16777184⟩
private def point100 : ℕ × Node := (43,node100)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass100 : run false 43 node100 = true := by decide +kernel

private def node101 : Node := ⟨[127, 151, 283, 1151, 16381, 22447, 131071, 524287],[],40564858907288632923959765085943,106,524288⟩
private def point101 : ℕ × Node := (45,node101)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass101 : run false 45 node101 = true := by
  apply cut_sound (refs := [point99, point100])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass99
    · exact pass100
  · decide +kernel

private def node102 : Node := ⟨[127, 151, 16381, 22447, 131071, 579583, 1178623],[],162259327487521283817597881802197,108,1178624⟩
private def point102 : ℕ × Node := (44,node102)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass102 : run false 44 node102 = true := by decide +kernel

private def node103 : Node := ⟨[127, 151, 283, 1151, 16381, 22447, 131071],[],77371475751427429869441289,87,131072⟩
private def point103 : ℕ × Node := (46,node103)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass103 : run false 46 node103 = true := by
  apply cut_sound (refs := [point101, point102])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass101
    · exact pass102
  · decide +kernel

private def node104 : Node := ⟨[127, 151, 283, 1151, 16381, 22447],[],590302017619667431159,70,22448⟩
private def point104 : ℕ × Node := (47,node104)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass104 : run false 47 node104 = true := by
  apply cut_sound (refs := [point103])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass103
  · decide +kernel

private def node105 : Node := ⟨[23, 151, 1151, 16381, 31231, 71881, 131071],[],4951767603011189995616655371,93,131072⟩
private def point105 : ℕ × Node := (45,node105)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass105 : run false 45 node105 = true := by decide +kernel

private def node106 : Node := ⟨[94207, 579583, 1048573, 18863521, 33548287, 67108351, 149685247],[],93536105141687843436898095365776825356675768913379,167,149685248⟩
private def point106 : ℕ × Node := (37,node106)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass106 : run false 37 node106 = true := by decide +kernel

private def node107 : Node := ⟨[127, 1151, 94207, 579583, 1048573, 18863521, 33548287, 67108351],[],91343853287669050578347596849562328611869103389,157,67108352⟩
private def point107 : ℕ × Node := (38,node107)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass107 : run false 38 node107 = true := by
  apply cut_sound (refs := [point106])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass106
  · decide +kernel

private def node108 : Node := ⟨[1151, 131071, 579583, 1048573, 9431761, 23928577, 33548287],[],178405968112908403774297683719376565376918797,148,33548288⟩
private def point108 : ℕ × Node := (39,node108)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass108 : run false 39 node108 = true := by decide +kernel

private def node109 : Node := ⟨[127, 1151, 16381, 94207, 131071, 579583, 1048573, 9431761],[],43556147677383975066935566280706014620327,136,9431762⟩
private def point109 : ℕ × Node := (41,node109)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass109 : run false 41 node109 = true := by
  apply cut_sound (refs := [point107, point108])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass107
    · exact pass108
  · decide +kernel

private def node110 : Node := ⟨[127, 151, 1151, 16381, 31231, 94207, 131071, 579583, 1048573],[],21778076147706586047148052759969443769167,135,1048574⟩
private def point110 : ℕ × Node := (42,node110)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass110 : run false 42 node110 = true := by
  apply cut_sound (refs := [point109])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass109
  · decide +kernel

private def node111 : Node := ⟨[127, 31231, 94207, 579583, 1178623, 4194271, 16777183, 79152991],[],365375412535544734377703671295468585273101178721,159,79152992⟩
private def point111 : ℕ × Node := (39,node111)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass111 : run false 39 node111 = true := by decide +kernel

private def node112 : Node := ⟨[127, 151, 16381, 31231, 94207, 524287, 579583, 1178623, 4194271],[],356811952079809855723156689016082121607821029,149,4194272⟩
private def point112 : ℕ × Node := (41,node112)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass112 : run false 41 node112 = true := by
  apply cut_sound (refs := [point111])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass111
  · decide +kernel

private def node113 : Node := ⟨[127, 151, 31231, 94207, 131071, 1178623, 4636663, 16777183, 33548287],[],5846006633154832687146030719200090910226082542767,163,33548288⟩
private def point113 : ℕ × Node := (39,node113)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass113 : run false 39 node113 = true := by decide +kernel

private def node114 : Node := ⟨[127, 31231, 94207, 1178623, 4636663, 16777183, 67108351, 158305981],[],93536105752204572083386065682747844743205331105851,167,158305982⟩
private def point114 : ℕ × Node := (37,node114)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass114 : run false 37 node114 = true := by decide +kernel

private def node115 : Node := ⟨[127, 151, 16381, 31231, 94207, 131071, 1178623, 4636663, 16777183],[],2854495511431308377925201641777319038686340621,152,16777184⟩
private def point115 : ℕ × Node := (40,node115)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass115 : run false 40 node115 = true := by
  apply cut_sound (refs := [point113, point114])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass113
    · exact pass114
  · decide +kernel

private def node116 : Node := ⟨[151, 16381, 31231, 131071, 524287, 1178623, 4636663, 23928577],[],178405972642531870574631517893682792283828717,148,23928578⟩
private def point116 : ℕ × Node := (40,node116)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass116 : run false 40 node116 = true := by decide +kernel

private def node117 : Node := ⟨[127, 16381, 94207, 131071, 579583, 1178623, 9431761, 16777183],[],713623956104971205875721939595605935412122541,150,16777184⟩
private def point117 : ℕ × Node := (40,node117)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass117 : run false 40 node117 = true := by decide +kernel

private def node118 : Node := ⟨[127, 151, 16381, 31231, 94207, 131071, 524287, 579583, 1178623],[],11150376160971181308859124836241363460124229,144,1178624⟩
private def point118 : ℕ × Node := (42,node118)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass118 : run false 42 node118 = true := by
  apply cut_sound (refs := [point112, point115, point116, point117])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass112
    · exact pass115
    · exact pass116
    · exact pass117
  · decide +kernel

private def node119 : Node := ⟨[151, 283, 16381, 31231, 94207, 131071, 524287, 584707],[],21267673092035868122049743017309686443,125,584708⟩
private def point119 : ℕ × Node := (43,node119)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass119 : run false 43 node119 = true := by decide +kernel

private def node120 : Node := ⟨[127, 151, 283, 1151, 16381, 31231, 94207, 131071, 524287],[],5316927366312575519836200498781916473,123,524288⟩
private def point120 : ℕ × Node := (44,node120)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass120 : run false 44 node120 = true := by
  apply cut_sound (refs := [point110, point118, point119])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass110
    · exact pass118
    · exact pass119
  · decide +kernel

private def node121 : Node := ⟨[127, 151, 283, 1151, 16381, 31231, 94207],[],77372214187773256049397049,87,94208⟩
private def point121 : ℕ × Node := (46,node121)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass121 : run false 46 node121 = true := by
  apply cut_sound (refs := [point120])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass120
  · decide +kernel

private def node122 : Node := ⟨[23, 127, 151, 283, 1151, 16381, 31231],[],18889901242145327726561,75,31232⟩
private def point122 : ℕ × Node := (47,node122)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass122 : run false 47 node122 = true := by
  apply cut_sound (refs := [point105, point121])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass105
    · exact pass121
  · decide +kernel

private def node123 : Node := ⟨[23, 61, 127, 151, 283, 1151, 16381],[],36895519700645672291,66,16382⟩
private def point123 : ℕ × Node := (48,node123)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass123 : run false 48 node123 = true := by
  apply cut_sound (refs := [point104, point122])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass104
    · exact pass122
  · decide +kernel

private def node124 : Node := ⟨[23, 61, 127, 151, 283, 1151, 8191],[],18448886018435303201,65,8192⟩
private def point124 : ℕ × Node := (49,node124)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass124 : run false 49 node124 = true := by
  apply cut_sound (refs := [point123])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass123
  · decide +kernel

private def node125 : Node := ⟨[127, 16381, 131071, 281023, 341863, 12050431, 16777183],[],1361129525034435211924331698560224623253,131,16777184⟩
private def point125 : ℕ × Node := (41,node125)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass125 : run false 41 node125 = true := by decide +kernel

private def node126 : Node := ⟨[127, 1471, 16381, 131071, 281023, 341863, 524287],[],5192297817676583707516411844991797,113,524288⟩
private def point126 : ℕ × Node := (43,node126)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass126 : run false 43 node126 = true := by
  apply cut_sound (refs := [point125])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass125
  · decide +kernel

private def node127 : Node := ⟨[127, 151, 1471, 16381, 281023, 579583, 1048573, 4194271],[],85070608097317731658429984228359047633,127,4194272⟩
private def point127 : ℕ × Node := (41,node127)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass127 : run false 41 node127 = true := by decide +kernel

private def node128 : Node := ⟨[151, 281023, 1048573, 4636663, 5978143, 33548287, 67108351],[],713623848605999401403679406853028339284945549,150,67108352⟩
private def point128 : ℕ × Node := (38,node128)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass128 : run false 38 node128 = true := by decide +kernel

private def node129 : Node := ⟨[127, 151, 1471, 16381, 131071, 281023, 1048573, 4636663],[],21267652508128133466330750883029453113,125,4636664⟩
private def point129 : ℕ × Node := (41,node129)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass129 : run false 41 node129 = true := by
  apply cut_sound (refs := [point128])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass128
  · decide +kernel

private def node130 : Node := ⟨[127, 151, 1471, 16381, 131071, 281023, 524287, 579583],[],1329229836090567156018569320106996027,121,579584⟩
private def point130 : ℕ × Node := (43,node130)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass130 : run false 43 node130 = true := by
  apply cut_sound (refs := [point127, point129])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass127
    · exact pass129
  · decide +kernel

private def node131 : Node := ⟨[127, 151, 283, 1471, 4391, 16381, 131071],[],19342978991543077582960657,85,131072⟩
private def point131 : ℕ × Node := (46,node131)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass131 : run false 46 node131 = true := by
  apply cut_sound (refs := [point126, point130])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass126
    · exact pass130
  · decide +kernel

private def node132 : Node := ⟨[127, 151, 283, 1471, 4391, 16381],[],147576344054314665967,68,16382⟩
private def point132 : ℕ × Node := (47,node132)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass132 : run false 47 node132 = true := by
  apply cut_sound (refs := [point131])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass131
  · decide +kernel

private def node133 : Node := ⟨[1471, 4831, 8191, 15493, 40751],[],9444817070820110823541,74,40752⟩
private def point133 : ℕ × Node := (46,node133)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass133 : run false 46 node133 = true := by decide +kernel

private def node134 : Node := ⟨[283, 1471, 15493, 73727, 131071, 154591, 262111, 524287],[],340282387283723863991425685788254138247,129,524288⟩
private def point134 : ℕ × Node := (42,node134)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass134 : run false 42 node134 = true := by decide +kernel

private def node135 : Node := ⟨[1471, 15493, 73727, 131071, 154591, 262111, 579583],[],1329228317211382290229734065328498181,121,579584⟩
private def point135 : ℕ × Node := (42,node135)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass135 : run false 42 node135 = true := by decide +kernel

private def node136 : Node := ⟨[283, 1471, 15493, 73727, 131071, 262111, 1236727],[],5192302874363238706171889174996257,113,1236728⟩
private def point136 : ℕ × Node := (42,node136)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass136 : run false 42 node136 = true := by decide +kernel

private def node137 : Node := ⟨[1471, 15493, 73727, 154591, 579583, 1048447, 1048573, 4194271],[],178405962256546601069209966053079184611378801,148,4194272⟩
private def point137 : ℕ × Node := (39,node137)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass137 : run false 39 node137 = true := by decide +kernel

private def node138 : Node := ⟨[1471, 15493, 73727, 524287, 579583, 1048447, 1236727, 4194271],[],713623952566612244713511524262979425659667443,150,4194272⟩
private def point138 : ℕ × Node := (39,node138)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass138 : run false 39 node138 = true := by decide +kernel

private def node139 : Node := ⟨[1471, 15493, 73727, 131071, 524287, 579583, 1048447, 1236727],[],22300753834661239945355144909967185310781843,145,1236728⟩
private def point139 : ℕ × Node := (40,node139)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass139 : run false 40 node139 = true := by
  apply cut_sound (refs := [point138])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass138
  · decide +kernel

private def node140 : Node := ⟨[1471, 73727, 131071, 154591, 524287, 579583, 1983103, 2096893],[],713623999558701795547126057608756746107008931,150,2096894⟩
private def point140 : ℕ × Node := (39,node140)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass140 : run false 39 node140 = true := by decide +kernel

private def node141 : Node := ⟨[1471, 73727, 154591, 524287, 579583, 1048447, 1983103, 4194271],[],11417986715849166574695121478097003422060427649,154,4194272⟩
private def point141 : ℕ × Node := (39,node141)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass141 : run false 39 node141 = true := by decide +kernel

private def node142 : Node := ⟨[1471, 15493, 73727, 154591, 524287, 579583, 2096893, 4194271],[],178406047317077278258763124791543795875154161,148,4194272⟩
private def point142 : ℕ × Node := (39,node142)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass142 : run false 39 node142 = true := by decide +kernel

private def node143 : Node := ⟨[1471, 15493, 73727, 131071, 154591, 524287, 579583, 1048447],[],2787596483342011409464172130774808946824219,142,1048448⟩
private def point143 : ℕ × Node := (41,node143)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass143 : run false 41 node143 = true := by
  apply cut_sound (refs := [point137, point139, point140, point141, point142])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass137
    · exact pass139
    · exact pass140
    · exact pass141
    · exact pass142
  · decide +kernel

private def node144 : Node := ⟨[1471, 8191, 15493, 73727, 131071, 579583, 1048573, 1236727],[],348449278706517872765208856716968780560441,139,1236728⟩
private def point144 : ℕ × Node := (40,node144)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass144 : run false 40 node144 = true := by decide +kernel

private def node145 : Node := ⟨[1471, 8191, 73727, 131071, 154591, 579583, 1048573, 1983103],[],5575190155976258384633135675705884255680163,143,1983104⟩
private def point145 : ℕ × Node := (40,node145)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass145 : run false 40 node145 = true := by decide +kernel

private def node146 : Node := ⟨[1471, 8191, 73727, 524287, 579583, 1983103, 2473453, 4194271],[],1427247969699151394128582806999961220977859251,151,4194272⟩
private def point146 : ℕ × Node := (38,node146)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass146 : run false 38 node146 = true := by decide +kernel

private def node147 : Node := ⟨[8191, 73727, 131071, 524287, 1983103, 2473453, 4636663, 12050431],[],2923003665872406881477323166727662428778524144171,162,12050432⟩
private def point147 : ℕ × Node := (37,node147)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass147 : run false 37 node147 = true := by decide +kernel

private def node148 : Node := ⟨[1471, 8191, 73727, 524287, 579583, 1236727, 1983103, 4194271],[],713624273362834226567660606105165952591896809,150,4194272⟩
private def point148 : ℕ × Node := (39,node148)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass148 : run false 39 node148 = true := by decide +kernel

private def node149 : Node := ⟨[1471, 8191, 73727, 131071, 524287, 579583, 1236727, 1983103],[],22300763859545567015209518722755445838424009,145,1983104⟩
private def point149 : ℕ × Node := (40,node149)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass149 : run false 40 node149 = true := by
  apply cut_sound (refs := [point146, point147, point148])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass146
    · exact pass147
    · exact pass148
  · decide +kernel

private def node150 : Node := ⟨[1471, 8191, 15493, 73727, 524287, 579583, 2473453, 4194271],[],11150380385965304146700465598030157382954881,144,4194272⟩
private def point150 : ℕ × Node := (39,node150)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass150 : run false 39 node150 = true := by decide +kernel

private def node151 : Node := ⟨[1471, 8191, 15493, 73727, 131071, 154591, 524287, 579583],[],21778118297877160652775995279853402302107,135,579584⟩
private def point151 : ℕ × Node := (42,node151)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass151 : run false 42 node151 = true := by
  apply cut_sound (refs := [point143, point144, point145, point149, point150])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass143
    · exact pass144
    · exact pass145
    · exact pass149
    · exact pass150
  · decide +kernel

private def node152 : Node := ⟨[283, 1471, 73727, 131071, 1048447, 1048573, 1236727, 1983103],[],2787594974847581159284065145273596737587687,142,1983104⟩
private def point152 : ℕ × Node := (39,node152)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass152 : run false 39 node152 = true := by decide +kernel

private def node153 : Node := ⟨[283, 1471, 15493, 73727, 131071, 1048447, 1048573, 1236727],[],21778096722819528234684744713574551727997,135,1236728⟩
private def point153 : ℕ × Node := (40,node153)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass153 : run false 40 node153 = true := by
  apply cut_sound (refs := [point152])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass152
  · decide +kernel

private def node154 : Node := ⟨[283, 1471, 15493, 73727, 131071, 524287, 1048447, 1236727],[],10889058746045227179774952007772335356543,134,1236728⟩
private def point154 : ℕ × Node := (41,node154)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass154 : run false 41 node154 = true := by decide +kernel

private def node155 : Node := ⟨[283, 1471, 8191, 15493, 73727, 131071, 154591, 524287],[],10633865172545151366992487122980682407,124,524288⟩
private def point155 : ℕ × Node := (43,node155)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass155 : run false 43 node155 = true := by
  apply cut_sound (refs := [point151, point153, point154])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass151
    · exact pass153
    · exact pass154
  · decide +kernel

private def node156 : Node := ⟨[1471, 15493, 73727, 131071, 579583, 1048447, 1236727],[],42535393467053808210684500874458426989,126,1236728⟩
private def point156 : ℕ × Node := (41,node156)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass156 : run false 41 node156 = true := by decide +kernel

private def node157 : Node := ⟨[283, 1471, 8191, 15493, 73727, 131071, 154591],[],20282526884216376463640119100761,105,154592⟩
private def point157 : ℕ × Node := (44,node157)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass157 : run false 44 node157 = true := by
  apply cut_sound (refs := [point134, point135, point136, point155, point156])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass134
    · exact pass135
    · exact pass136
    · exact pass155
    · exact pass156
  · decide +kernel

private def node158 : Node := ⟨[283, 1471, 4831, 8191, 15493, 73727, 131071],[],633833065169701436020501939801,100,131072⟩
private def point158 : ℕ × Node := (45,node158)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass158 : run false 45 node158 = true := by
  apply cut_sound (refs := [point157])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass157
  · decide +kernel

private def node159 : Node := ⟨[283, 1471, 15493, 73727, 154591, 262111],[],4951807677505007974045970311,93,262112⟩
private def point159 : ℕ × Node := (44,node159)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass159 : run false 44 node159 = true := by decide +kernel

private def node160 : Node := ⟨[283, 1471, 15493, 131071, 154591, 262111],[2],79229392988787419825784507327,97,262112⟩
private def point160 : ℕ × Node := (44,node160)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass160 : run false 44 node160 = true := by decide +kernel

private def node161 : Node := ⟨[283, 1471, 4831, 8191, 15493, 131071],[2],77373249779962739894265567,87,131072⟩
private def point161 : ℕ × Node := (46,node161)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass161 : run false 46 node161 = true := by
  apply cut_sound (refs := [point160])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass160
  · decide +kernel

private def node162 : Node := ⟨[283, 1471, 4831, 8191, 15493],[2],590315552486535846177,70,15494⟩
private def point162 : ℕ × Node := (47,node162)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass162 : run false 47 node162 = true := by
  apply cut_sound (refs := [point133, point158, point159, point161])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass133
    · exact pass158
    · exact pass159
    · exact pass161
  · decide +kernel

private def node163 : Node := ⟨[127, 4831, 31231, 1048573, 4636663, 12050431, 33548287],[2],87112286698953406783188469879301575730733,137,33548288⟩
private def point163 : ℕ × Node := (40,node163)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass163 : run false 40 node163 = true := by decide +kernel

private def node164 : Node := ⟨[127, 1471, 4831, 16381, 31231, 1048573, 4636663],[2],5192297489914563603952569296839239,113,4636664⟩
private def point164 : ℕ × Node := (42,node164)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass164 : run false 42 node164 = true := by
  apply cut_sound (refs := [point163])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass163
  · decide +kernel

private def node165 : Node := ⟨[127, 4831, 16381, 31231, 579583, 1048573, 12050431],[2],5316913335161708847403173392570356239,123,12050432⟩
private def point165 : ℕ × Node := (42,node165)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass165 : run false 42 node165 = true := by decide +kernel

private def node166 : Node := ⟨[127, 1471, 4831, 16381, 31231, 579583, 1048573],[2],649037326218694892699694148737999,110,1048574⟩
private def point166 : ℕ × Node := (43,node166)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass166 : run false 43 node166 = true := by
  apply cut_sound (refs := [point164, point165])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass164
    · exact pass165
  · decide +kernel

private def node167 : Node := ⟨[127, 283, 1471, 4831, 16381, 31231, 524287],[2],158456802985048263701914065081,98,524288⟩
private def point167 : ℕ × Node := (45,node167)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass167 : run false 45 node167 = true := by
  apply cut_sound (refs := [point166])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass166
  · decide +kernel

private def node168 : Node := ⟨[61, 127, 1471, 4831, 16381, 40751, 131071],[],1237945949513882428037638279,91,131072⟩
private def point168 : ℕ × Node := (45,node168)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass168 : run false 45 node168 = true := by decide +kernel

private def node169 : Node := ⟨[127, 1471, 16381, 40751, 154591, 499711],[],2475889818308929327170750739,92,499712⟩
private def point169 : ℕ × Node := (44,node169)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass169 : run false 44 node169 = true := by decide +kernel

private def node170 : Node := ⟨[61, 127, 1471, 4831, 16381, 40751],[],9444850115692124329849,74,40752⟩
private def point170 : ℕ × Node := (46,node170)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass170 : run false 46 node170 = true := by
  apply cut_sound (refs := [point168, point169])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass168
    · exact pass169
  · decide +kernel

private def node171 : Node := ⟨[1471, 16381, 71881, 154591, 524287, 4497343],[],162259309599160393330773005326277,108,4497344⟩
private def point171 : ℕ × Node := (42,node171)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass171 : run false 42 node171 = true := by decide +kernel

private def node172 : Node := ⟨[127, 283, 1471, 4831, 16381, 70271],[],75559579823962384535887,77,70272⟩
private def point172 : ℕ × Node := (46,node172)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass172 : run false 46 node172 = true := by
  apply cut_sound (refs := [point171])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass171
  · decide +kernel

private def node173 : Node := ⟨[16381, 71881, 73727, 499711, 1236727, 12050431],[],166153517085329468548318669005493453,118,12050432⟩
private def point173 : ℕ × Node := (41,node173)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass173 : run false 41 node173 = true := by decide +kernel

private def node174 : Node := ⟨[61, 16381, 71881, 154591, 1048573, 12050431, 18874111],[],680564735019401515415300707800333904211,130,18874112⟩
private def point174 : ℕ × Node := (40,node174)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass174 : run false 40 node174 = true := by decide +kernel

private def node175 : Node := ⟨[61, 1471, 16381, 71881, 73727, 154591, 1048573],[],324518598343798562473990435961107,109,1048574⟩
private def point175 : ℕ × Node := (42,node175)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass175 : run false 42 node175 = true := by
  apply cut_sound (refs := [point174])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass174
  · decide +kernel

private def node176 : Node := ⟨[1471, 16381, 71881, 73727, 524287, 1236727, 7995391],[],170141210294526800248917134982262982131,128,7995392⟩
private def point176 : ℕ × Node := (41,node176)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass176 : run false 41 node176 = true := by decide +kernel

private def node177 : Node := ⟨[61, 16381, 71881, 1236727, 12050431, 16777183, 18874111],[],87112293529387982805898493258637361400057,137,18874112⟩
private def point177 : ℕ × Node := (39,node177)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass177 : run false 39 node177 = true := by decide +kernel

private def node178 : Node := ⟨[61, 16381, 71881, 73727, 524287, 1236727, 12050431],[],10633826090958742144328088337118598361,124,12050432⟩
private def point178 : ℕ × Node := (41,node178)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass178 : run false 41 node178 = true := by
  apply cut_sound (refs := [point177])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass177
  · decide +kernel

private def node179 : Node := ⟨[61, 1471, 16381, 71881, 73727, 524287, 1236727],[],1298074581714156920553847239480601,111,1236728⟩
private def point179 : ℕ × Node := (42,node179)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass179 : run false 42 node179 = true := by
  apply cut_sound (refs := [point176, point178])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass176
    · exact pass178
  · decide +kernel

private def node180 : Node := ⟨[61, 1471, 4831, 16381, 71881, 73727],[],9671498120283897709635919,84,73728⟩
private def point180 : ℕ × Node := (45,node180)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass180 : run false 45 node180 = true := by
  apply cut_sound (refs := [point173, point175, point179])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass173
    · exact pass175
    · exact pass179
  · decide +kernel

private def node181 : Node := ⟨[16381, 71881, 154591, 179461, 1048573, 4194271],[2],332307085707478106349183662462398269,119,4194272⟩
private def point181 : ℕ × Node := (40,node181)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass181 : run false 40 node181 = true := by decide +kernel

private def node182 : Node := ⟨[16381, 71881, 131071, 179461, 524287, 2473453],[2],83076769700403742137933265304069613,117,2473454⟩
private def point182 : ℕ × Node := (40,node182)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass182 : run false 40 node182 = true := by decide +kernel

private def node183 : Node := ⟨[16381, 71881, 131071, 154591, 179461, 524287],[2],5192304403906245601127347645830111,113,524288⟩
private def point183 : ℕ × Node := (42,node183)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass183 : run false 42 node183 = true := by
  apply cut_sound (refs := [point181, point182])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass181
    · exact pass182
  · decide +kernel

private def node184 : Node := ⟨[16381, 71881, 294911, 499711, 524287, 2473453, 4194271, 12050431],[],2923003564402748922509079971772952787492454829087,162,12050432⟩
private def point184 : ℕ × Node := (37,node184)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass184 : run false 37 node184 = true := by decide +kernel

private def node185 : Node := ⟨[1471, 16381, 71881, 294911, 499711, 524287, 2473453, 4194271],[],356811988155149277649144386493563055993715167,149,4194272⟩
private def point185 : ℕ × Node := (38,node185)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass185 : run false 38 node185 = true := by
  apply cut_sound (refs := [point184])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass184
  · decide +kernel

private def node186 : Node := ⟨[1471, 16381, 71881, 131071, 294911, 499711, 524287, 1236727],[],5575190898173246206333164326952447297354253,143,1236728⟩
private def point186 : ℕ × Node := (40,node186)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass186 : run false 40 node186 = true := by
  apply cut_sound (refs := [point185])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass185
  · decide +kernel

private def node187 : Node := ⟨[61, 1471, 16381, 71881, 131071, 154591, 294911],[],162260176058517983201557119212977,108,294912⟩
private def point187 : ℕ × Node := (43,node187)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass187 : run false 43 node187 = true := by
  apply cut_sound (refs := [point186])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass186
  · decide +kernel

private def node188 : Node := ⟨[61, 1471, 16381, 71881, 131071, 154591],[2],4951804390228448070143243463,93,154592⟩
private def point188 : ℕ × Node := (44,node188)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass188 : run false 44 node188 = true := by
  apply cut_sound (refs := [point183, point187])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass183
    · exact pass187
  · decide +kernel

private def node189 : Node := ⟨[61, 1471, 4831, 16381, 71881],[2],1180618811053685615673,71,71882⟩
private def point189 : ℕ × Node := (46,node189)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass189 : run false 46 node189 = true := by
  apply cut_sound (refs := [point180, point188])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass180
    · exact pass188
  · decide +kernel

private def node190 : Node := ⟨[127, 16381, 73727, 131071, 154591, 179461, 524287, 579583],[],43556146281940946316177264686147205274513,136,579584⟩
private def point190 : ℕ × Node := (41,node190)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass190 : run false 41 node190 = true := by decide +kernel

private def node191 : Node := ⟨[127, 283, 16381, 73727, 131071, 179461, 1048573, 1236727],[],340282380276272448555789158474457233719,129,1236728⟩
private def point191 : ℕ × Node := (40,node191)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass191 : run false 40 node191 = true := by decide +kernel

private def node192 : Node := ⟨[127, 283, 16381, 73727, 179461, 524287, 2473453, 4194271],[],10889039554930098380679536970149212173679,134,4194272⟩
private def point192 : ℕ × Node := (39,node192)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass192 : run false 39 node192 = true := by decide +kernel

private def node193 : Node := ⟨[127, 283, 16381, 73727, 131071, 154591, 179461, 524287],[],21267686246472529055334897514557292213,125,524288⟩
private def point193 : ℕ × Node := (42,node193)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass193 : run false 42 node193 = true := by
  apply cut_sound (refs := [point190, point191, point192])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass190
    · exact pass191
    · exact pass192
  · decide +kernel

private def node194 : Node := ⟨[127, 1471, 16381, 73727, 131071, 154591, 499711, 524287, 579583],[],178406612272395303505449045832103684174529373,148,579584⟩
private def point194 : ℕ × Node := (41,node194)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass194 : run false 41 node194 = true := by decide +kernel

private def node195 : Node := ⟨[61, 127, 283, 1471, 16381, 73727, 131071, 154591],[],20282597847317088083185408576429,105,154592⟩
private def point195 : ℕ × Node := (44,node195)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass195 : run false 44 node195 = true := by
  apply cut_sound (refs := [point193, point194])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass193
    · exact pass194
  · decide +kernel

private def node196 : Node := ⟨[61, 127, 283, 1471, 4831, 16381, 73727],[],4835816334512925078699859,83,73728⟩
private def point196 : ℕ × Node := (46,node196)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass196 : run false 46 node196 = true := by
  apply cut_sound (refs := [point195])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass195
  · decide +kernel

private def node197 : Node := ⟨[61, 127, 283, 1471, 16381, 131071, 154591],[2],2475936639573749003060868843,92,154592⟩
private def point197 : ℕ × Node := (45,node197)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass197 : run false 45 node197 = true := by decide +kernel

private def node198 : Node := ⟨[61, 127, 283, 1471, 4831, 16381],[2],590317617841717765653,70,16382⟩
private def point198 : ℕ × Node := (47,node198)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass198 : run false 47 node198 = true := by
  apply cut_sound (refs := [point167, point170, point172, point189, point196, point197])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass167
    · exact pass170
    · exact pass172
    · exact pass189
    · exact pass196
    · exact pass197
  · decide +kernel

private def node199 : Node := ⟨[1471, 4831, 8191, 18287, 31231, 524287, 579583, 67108351],[],174224573420089719595333098925547332259569,138,67108352⟩
private def point199 : ℕ × Node := (42,node199)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass199 : run false 42 node199 = true := by decide +kernel

private def node200 : Node := ⟨[283, 1471, 4831, 18287, 31231, 131071, 524287, 2096893],[],42535309413688701484360539304057262527,126,2096894⟩
private def point200 : ℕ × Node := (42,node200)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass200 : run false 42 node200 = true := by decide +kernel

private def node201 : Node := ⟨[283, 1471, 4831, 8191, 18287, 31231, 131071, 524287],[],166153790111142606636770296548051349,118,524288⟩
private def point201 : ℕ × Node := (44,node201)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass201 : run false 44 node201 = true := by
  apply cut_sound (refs := [point199, point200])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass199
    · exact pass200
  · decide +kernel

private def node202 : Node := ⟨[1471, 4831, 18287, 31231, 2096893, 4194271, 4636663],[],42535297839014611052892217910507721781,126,4636664⟩
private def point202 : ℕ × Node := (40,node202)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass202 : run false 40 node202 = true := by decide +kernel

private def node203 : Node := ⟨[1471, 4831, 18287, 31231, 131071, 579583, 1048447],[],83076830935379714828172209988041359,117,1048448⟩
private def point203 : ℕ × Node := (43,node203)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass203 : run false 43 node203 = true := by
  apply cut_sound (refs := [point202])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass202
  · decide +kernel

private def node204 : Node := ⟨[1471, 8191, 31231, 154591, 1048573, 4636663, 74903551],[],5444517881073103931121855092433707828933,133,74903552⟩
private def point204 : ℕ × Node := (40,node204)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass204 : run false 40 node204 = true := by decide +kernel

private def node205 : Node := ⟨[1471, 8191, 18287, 31231, 524287, 579583, 1236727],[],664614247795784152883000561851706023,120,1236728⟩
private def point205 : ℕ × Node := (42,node205)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass205 : run false 42 node205 = true := by decide +kernel

private def node206 : Node := ⟨[1471, 8191, 18287, 31231, 154591, 524287, 579583],[],83076848149185768547412597814406159,117,579584⟩
private def point206 : ℕ × Node := (43,node206)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass206 : run false 43 node206 = true := by
  apply cut_sound (refs := [point204, point205])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass204
    · exact pass205
  · decide +kernel

private def node207 : Node := ⟨[283, 1471, 18287, 31231, 154591, 524287, 1048447],[],5192307015632560639858019794004203,113,1048448⟩
private def point207 : ℕ × Node := (43,node207)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass207 : run false 43 node207 = true := by decide +kernel

private def node208 : Node := ⟨[1471, 18287, 31231, 154591, 579583, 1048447],[],20282452970683748877641678253169,105,1048448⟩
private def point208 : ℕ × Node := (43,node208)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass208 : run false 43 node208 = true := by decide +kernel

private def node209 : Node := ⟨[283, 1471, 8191, 18287, 31231, 154591],[],77371625178749690149956757,87,154592⟩
private def point209 : ℕ × Node := (45,node209)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass209 : run false 45 node209 = true := by
  apply cut_sound (refs := [point206, point207, point208])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass206
    · exact pass207
    · exact pass208
  · decide +kernel

private def node210 : Node := ⟨[283, 1471, 4831, 8191, 18287, 31231],[],2417878927224351696505237,82,31232⟩
private def point210 : ℕ × Node := (46,node210)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass210 : run false 46 node210 = true := by
  apply cut_sound (refs := [point201, point203, point209])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass201
    · exact pass203
    · exact pass209
  · decide +kernel

private def node211 : Node := ⟨[61, 283, 1471, 4831, 8191, 18287],[],4722570989103309323647,73,18288⟩
private def point211 : ℕ × Node := (47,node211)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass211 : run false 47 node211 = true := by
  apply cut_sound (refs := [point210])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass210
  · decide +kernel

private def node212 : Node := ⟨[127, 283, 1471, 4831, 8191, 31231],[2],151125696605098375299693,78,31232⟩
private def point212 : ℕ × Node := (47,node212)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass212 : run false 47 node212 = true := by decide +kernel

private def node213 : Node := ⟨[61, 127, 283, 1471, 4831, 8191],[2],295176827284140786183,69,8192⟩
private def point213 : ℕ × Node := (48,node213)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass213 : run false 48 node213 = true := by
  apply cut_sound (refs := [point162, point198, point211, point212])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass162
    · exact pass198
    · exact pass211
    · exact pass212
  · decide +kernel

private def node214 : Node := ⟨[127, 283, 1471, 8783, 9661, 524287],[],604463395847638734197887,80,524288⟩
private def point214 : ℕ × Node := (46,node214)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass214 : run false 46 node214 = true := by decide +kernel

private def node215 : Node := ⟨[61, 127, 283, 1471, 9661],[2],72065993652025803,57,9662⟩
private def point215 : ℕ × Node := (48,node215)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass215 : run false 48 node215 = true := by decide +kernel

private def node216 : Node := ⟨[61, 127, 283, 1471, 4831],[2],36036726563806713,56,4832⟩
private def point216 : ℕ × Node := (49,node216)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass216 : run false 49 node216 = true := by
  apply cut_sound (refs := [point213, point214, point215])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass213
    · exact pass214
    · exact pass215
  · decide +kernel

private def node217 : Node := ⟨[61, 127, 151, 283, 1471],[2],1126380813731073,51,1472⟩
private def point217 : ℕ × Node := (50,node217)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass217 : run false 50 node217 = true := by
  apply cut_sound (refs := [point132, point216])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass132
    · exact pass216
  · decide +kernel

private def node218 : Node := ⟨[9661, 40751, 131071, 499423, 2991103, 16777183, 33548287],[],11150372797931054732323110974501467691349133,144,33548288⟩
private def point218 : ℕ × Node := (38,node218)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass218 : run false 38 node218 = true := by decide +kernel

private def node219 : Node := ⟨[23, 127, 9661, 16381, 40751, 131071, 499423, 524287],[],166153572838918577190465282789771617,118,524288⟩
private def point219 : ℕ × Node := (41,node219)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass219 : run false 41 node219 = true := by
  apply cut_sound (refs := [point218])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass218
  · decide +kernel

private def node220 : Node := ⟨[23, 127, 9661, 15607, 16381, 40751],[],75558768962676525327689,77,40752⟩
private def point220 : ℕ × Node := (44,node220)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass220 : run false 44 node220 = true := by
  apply cut_sound (refs := [point219])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass219
  · decide +kernel

private def node221 : Node := ⟨[9661, 71881, 499423, 13565807, 16777183, 33548287, 33554167],[],22835963597710712090567237445619873321260169699,155,33554168⟩
private def point221 : ℕ × Node := (35,node221)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass221 : run false 35 node221 = true := by decide +kernel

private def node222 : Node := ⟨[9661, 16381, 71881, 499423, 4194271, 13565807, 16777183],[],1393796689390274892725107521492025528658881,141,16777184⟩
private def point222 : ℕ × Node := (37,node222)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass222 : run false 37 node222 = true := by
  apply cut_sound (refs := [point221])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass221
  · decide +kernel

private def node223 : Node := ⟨[9661, 16381, 71881, 499423, 524287, 4194271, 13565807],[],43556149139599839417747809457671743125409,136,13565808⟩
private def point223 : ℕ × Node := (38,node223)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass223 : run false 38 node223 = true := by
  apply cut_sound (refs := [point222])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass222
  · decide +kernel

private def node224 : Node := ⟨[9661, 16381, 71881, 94207, 499423, 4194271, 16777183, 18874367],[],182687723459396341004555365391887733427290955727,158,18874368⟩
private def point224 : ℕ × Node := (37,node224)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass224 : run false 37 node224 = true := by decide +kernel

private def node225 : Node := ⟨[9661, 16381, 71881, 94207, 499423, 4194271, 16777183],[2],87112299508352628145939849984213489164729,137,16777184⟩
private def point225 : ℕ × Node := (38,node225)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass225 : run false 38 node225 = true := by
  apply cut_sound (refs := [point224])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass224
  · decide +kernel

private def node226 : Node := ⟨[9661, 16381, 71881, 94207, 499423, 524287, 4194271],[2],2722259521895640904241812593250806025881,132,4194272⟩
private def point226 : ℕ × Node := (39,node226)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass226 : run false 39 node226 = true := by
  apply cut_sound (refs := [point223, point225])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass223
    · exact pass225
  · decide +kernel

private def node227 : Node := ⟨[9661, 16381, 71881, 94207, 131071, 499423],[2],162259659960693916466494033993863,108,499424⟩
private def point227 : ℕ × Node := (41,node227)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass227 : run false 41 node227 = true := by
  apply cut_sound (refs := [point226])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass226
  · decide +kernel

private def node228 : Node := ⟨[9661, 15607, 16381, 71881, 94207],[2],38686090185601172244390177,86,94208⟩
private def point228 : ℕ × Node := (43,node228)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass228 : run false 43 node228 = true := by
  apply cut_sound (refs := [point227])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass227
  · decide +kernel

private def node229 : Node := ⟨[9661, 15607, 16381, 71881, 105983, 131071],[],633828813399146471041559924647,100,131072⟩
private def point229 : ℕ × Node := (42,node229)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass229 : run false 42 node229 = true := by decide +kernel

private def node230 : Node := ⟨[23, 9661, 15607, 16381, 71881],[2],9444946493029466617353,74,71882⟩
private def point230 : ℕ × Node := (44,node230)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass230 : run false 44 node230 = true := by
  apply cut_sound (refs := [point228, point229])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass228
    · exact pass229
  · decide +kernel

private def node231 : Node := ⟨[127, 283, 9661, 16381, 73727, 94207, 499423, 524287, 4194271],[],11150378885643277415285796560900786335051123,144,4194272⟩
private def point231 : ℕ × Node := (39,node231)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass231 : run false 39 node231 = true := by decide +kernel

private def node232 : Node := ⟨[9661, 15607, 16381, 131071, 579583, 1048573, 18874111, 23928577],[],22835963783985452272292745040045312390490248397,155,23928578⟩
private def point232 : ℕ × Node := (37,node232)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass232 : run false 37 node232 = true := by decide +kernel

private def node233 : Node := ⟨[127, 9661, 15607, 16381, 73727, 94207, 131071, 524287, 579583],[],22300769264033164430473137077279097674596207,145,579584⟩
private def point233 : ℕ × Node := (40,node233)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass233 : run false 40 node233 = true := by
  apply cut_sound (refs := [point232])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass232
  · decide +kernel

private def node234 : Node := ⟨[127, 283, 9661, 15607, 16381, 73727, 94207, 131071],[],20769285295899451949359923419355061,115,131072⟩
private def point234 : ℕ × Node := (42,node234)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass234 : run false 42 node234 = true := by
  apply cut_sound (refs := [point231, point233])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass231
    · exact pass233
  · decide +kernel

private def node235 : Node := ⟨[127, 283, 9661, 15607, 16381, 94207, 131071],[2],2535347534323857847793065101987,102,131072⟩
private def point235 : ℕ × Node := (43,node235)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass235 : run false 43 node235 = true := by decide +kernel

private def node236 : Node := ⟨[23, 127, 283, 9661, 15607, 16381],[2],4722538945005941204133,73,16382⟩
private def point236 : ℕ × Node := (45,node236)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass236 : run false 45 node236 = true := by
  apply cut_sound (refs := [point220, point230, point234, point235])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass220
    · exact pass230
    · exact pass234
    · exact pass235
  · decide +kernel

private def node237 : Node := ⟨[23, 127, 283, 8191, 9661, 15607],[2],2361413619348248849463,72,15608⟩
private def point237 : ℕ × Node := (46,node237)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass237 : run false 46 node237 = true := by
  apply cut_sound (refs := [point236])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass236
  · decide +kernel

private def node238 : Node := ⟨[23, 127, 283, 1951, 9661, 16381],[2],590355192010417843869,70,16382⟩
private def point238 : ℕ × Node := (46,node238)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass238 : run false 46 node238 = true := by decide +kernel

private def node239 : Node := ⟨[23, 127, 283, 1951, 4831, 8191],[2],147613085452310232789,68,8192⟩
private def point239 : ℕ × Node := (48,node239)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass239 : run false 48 node239 = true := by
  apply cut_sound (refs := [point237, point238])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass237
    · exact pass238
  · decide +kernel

private def node240 : Node := ⟨[23, 127, 151, 283, 1951],[2],563284553326659,50,1952⟩
private def point240 : ℕ × Node := (50,node240)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass240 : run false 50 node240 = true := by
  apply cut_sound (refs := [point239])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass239
  · decide +kernel

private def node241 : Node := ⟨[23, 61, 127, 151, 283],[2],17611664660649,45,284⟩
private def point241 : ℕ × Node := (51,node241)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass241 : run false 51 node241 = true := by
  apply cut_sound (refs := [point57, point63, point98, point124, point217, point240])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass57
    · exact pass63
    · exact pass98
    · exact pass124
    · exact pass217
    · exact pass240
  · decide +kernel

private def node242 : Node := ⟨[151, 733, 1951, 36067],[2],18014567668125543,55,36068⟩
private def point242 : ℕ × Node := (48,node242)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass242 : run false 48 node242 = true := by decide +kernel

private def node243 : Node := ⟨[127, 733, 249727, 524287, 5566333, 37224163],[],649037116317639623662760601317477,110,37224164⟩
private def point243 : ℕ × Node := (42,node243)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass243 : run false 42 node243 = true := by decide +kernel

private def node244 : Node := ⟨[71, 127, 733, 131071, 249727, 524287, 5566333],[],162259283438387140122673015617439,108,5566334⟩
private def point244 : ℕ × Node := (43,node244)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass244 : run false 43 node244 = true := by
  apply cut_sound (refs := [point243])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass243
  · decide +kernel

private def node245 : Node := ⟨[71, 127, 733, 43487, 131071, 249727, 524287],[],1267651335068372941847834369621,101,524288⟩
private def point245 : ℕ × Node := (45,node245)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass245 : run false 45 node245 = true := by
  apply cut_sound (refs := [point244])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass244
  · decide +kernel

private def node246 : Node := ⟨[71, 43487, 131071, 249727, 744727],[],19342835247129827334519551,85,744728⟩
private def point246 : ℕ × Node := (45,node246)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass246 : run false 45 node246 = true := by decide +kernel

private def node247 : Node := ⟨[71, 127, 733, 1951, 131071, 524287, 695791],[],158456823665872014394018354789,98,695792⟩
private def point247 : ℕ × Node := (45,node247)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass247 : run false 45 node247 = true := by decide +kernel

private def node248 : Node := ⟨[71, 127, 733, 1951, 43487, 131071, 524287],[],9903565712631776337941531573,94,524288⟩
private def point248 : ℕ × Node := (46,node248)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass248 : run false 46 node248 = true := by
  apply cut_sound (refs := [point247])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass247
  · decide +kernel

private def node249 : Node := ⟨[71, 127, 733, 1951, 43487],[],144117223115623349,58,43488⟩
private def point249 : ℕ × Node := (48,node249)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass249 : run false 48 node249 = true := by
  apply cut_sound (refs := [point245, point246, point248])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass245
    · exact pass246
    · exact pass248
  · decide +kernel

private def node250 : Node := ⟨[71, 127, 151, 733, 1951, 73727, 131071],[],4835780278241797868119709,83,131072⟩
private def point250 : ℕ × Node := (47,node250)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass250 : run false 47 node250 = true := by decide +kernel

private def node251 : Node := ⟨[71, 127, 151, 733, 1951],[2],4503766785801093,53,1952⟩
private def point251 : ℕ × Node := (49,node251)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass251 : run false 49 node251 = true := by
  apply cut_sound (refs := [point242, point249, point250])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass242
    · exact pass249
    · exact pass250
  · decide +kernel

private def node252 : Node := ⟨[127, 733, 4391, 9661, 131071, 1163263, 2147477503],[],332306999091536970032120310621120703,119,2147477504⟩
private def point252 : ℕ × Node := (42,node252)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass252 : run false 42 node252 = true := by decide +kernel

private def node253 : Node := ⟨[733, 4391, 9661, 131071, 1048573, 2147483647, 4727500831],[],11150372601782435035745424138603253587122461,144,4727500832⟩
private def point253 : ℕ × Node := (41,node253)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass253 : run false 41 node253 = true := by decide +kernel

private def node254 : Node := ⟨[127, 733, 4391, 9661, 131071, 1048573, 1163263, 2147483647],[],348449143879407934117243907388219059912131,139,2147483648⟩
private def point254 : ℕ × Node := (42,node254)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass254 : run false 42 node254 = true := by
  apply cut_sound (refs := [point253])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass253
  · decide +kernel

private def node255 : Node := ⟨[127, 733, 4391, 9661, 131071, 1048573, 1163263],[],162259276975722616116035042099773,108,1163264⟩
private def point255 : ℕ × Node := (43,node255)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass255 : run false 43 node255 = true := by
  apply cut_sound (refs := [point252, point254])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass252
    · exact pass254
  · decide +kernel

private def node256 : Node := ⟨[71, 127, 733, 4391, 9661, 131071, 524287],[],4951769140781404404730415879,93,524288⟩
private def point256 : ℕ × Node := (45,node256)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass256 : run false 45 node256 = true := by
  apply cut_sound (refs := [point255])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass255
  · decide +kernel

private def node257 : Node := ⟨[71, 127, 733, 4391, 9661],[],72058411968613127,57,9662⟩
private def point257 : ℕ × Node := (47,node257)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass257 : run false 47 node257 = true := by
  apply cut_sound (refs := [point256])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass256
  · decide +kernel

private def node258 : Node := ⟨[71, 127, 733, 8191, 8783, 9661, 524287],[],618970780162573345494309167,90,524288⟩
private def point258 : ℕ × Node := (45,node258)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass258 : run false 45 node258 = true := by decide +kernel

private def node259 : Node := ⟨[71, 127, 733, 8191, 8783, 9661],[],1180595323100846188241,71,9662⟩
private def point259 : ℕ × Node := (46,node259)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass259 : run false 46 node259 = true := by
  apply cut_sound (refs := [point258])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass258
  · decide +kernel

private def node260 : Node := ⟨[733, 8783, 16381, 36067, 131071, 154591, 1048573],[],20769206339471291517351148885857313,115,1048574⟩
private def point260 : ℕ × Node := (41,node260)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass260 : run false 41 node260 = true := by decide +kernel

private def node261 : Node := ⟨[733, 8783, 16381, 36067, 131071, 524287, 1236727],[],83076837411588089206120916395891459,117,1236728⟩
private def point261 : ℕ × Node := (41,node261)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass261 : run false 41 node261 = true := by decide +kernel

private def node262 : Node := ⟨[733, 4831, 8783, 16381, 36067],[],4722450869336821456651,73,36068⟩
private def point262 : ℕ × Node := (45,node262)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass262 : run false 45 node262 = true := by
  apply cut_sound (refs := [point260, point261])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass260
    · exact pass261
  · decide +kernel

private def node263 : Node := ⟨[71, 127, 733, 4831, 8783, 16381],[],1180645451210528158001,71,16382⟩
private def point263 : ℕ × Node := (46,node263)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass263 : run false 46 node263 = true := by
  apply cut_sound (refs := [point262])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass262
  · decide +kernel

private def node264 : Node := ⟨[61, 9661, 163567, 262111, 744727, 33554167],[],162259277272808551184228500541801,108,33554168⟩
private def point264 : ℕ × Node := (40,node264)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass264 : run false 40 node264 = true := by decide +kernel

private def node265 : Node := ⟨[61, 127, 733, 9661, 131071, 163567, 262111],[],79228290367220523685569240629,97,262112⟩
private def point265 : ℕ × Node := (43,node265)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass265 : run false 43 node265 = true := by
  apply cut_sound (refs := [point264])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass264
  · decide +kernel

private def node266 : Node := ⟨[127, 733, 8191, 9661, 327133, 16777183, 33554167, 255852511],[],89202981497523630909408949590099951907130291,147,255852512⟩
private def point266 : ℕ × Node := (37,node266)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass266 : run false 37 node266 = true := by decide +kernel

private def node267 : Node := ⟨[127, 733, 8191, 9661, 327133, 524287, 4194271, 7995391],[],10889036843453775113599050337408370676347,134,7995392⟩
private def point267 : ℕ × Node := (40,node267)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass267 : run false 40 node267 = true := by
  apply cut_sound (refs := [point266])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass266
  · decide +kernel

private def node268 : Node := ⟨[61, 127, 733, 8191, 9661, 131071, 327133],[],4951771902949147213582711151,93,327134⟩
private def point268 : ℕ × Node := (43,node268)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass268 : run false 43 node268 = true := by
  apply cut_sound (refs := [point267])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass267
  · decide +kernel

private def node269 : Node := ⟨[127, 8191, 9661, 131071, 163567, 524287, 2861623],[],83076781013817753789816547108792373,117,2861624⟩
private def point269 : ℕ × Node := (41,node269)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass269 : run false 41 node269 = true := by decide +kernel

private def node270 : Node := ⟨[733, 9661, 131071, 2096893, 16777183, 127926013, 166184071, 2147483647],[],383123885281211993505668667212347542716989984581403529,179,2147483648⟩
private def point270 : ℕ × Node := (35,node270)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass270 : run false 35 node270 = true := by decide +kernel

private def node271 : Node := ⟨[127, 733, 9661, 131071, 163567, 2096893, 16777183, 127926013],[],22300745346876605109396774725749711561080353,145,127926014⟩
private def point271 : ℕ × Node := (37,node271)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass271 : run false 37 node271 = true := by
  apply cut_sound (refs := [point270])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass270
  · decide +kernel

private def node272 : Node := ⟨[127, 733, 9661, 163567, 499711, 2096893, 16777183, 67108351],[],44601491075086144596730008245407772338210571,146,67108352⟩
private def point272 : ℕ × Node := (38,node272)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass272 : run false 38 node272 = true := by decide +kernel

private def node273 : Node := ⟨[127, 733, 9661, 131071, 163567, 499711, 524287, 2096893],[],2722259179575594104260267603199273155499,132,2096894⟩
private def point273 : ℕ × Node := (40,node273)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass273 : run false 40 node273 = true := by
  apply cut_sound (refs := [point271, point272])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass271
    · exact pass272
  · decide +kernel

private def node274 : Node := ⟨[127, 733, 8191, 9661, 131071, 163567, 499711, 524287],[],10633840133904634765815829390343353913,124,524288⟩
private def point274 : ℕ × Node := (42,node274)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass274 : run false 42 node274 = true := by
  apply cut_sound (refs := [point273])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass273
  · decide +kernel

private def node275 : Node := ⟨[61, 9661, 163567, 744727, 1048447, 1048573, 1073733343],[],21778071529862119883920635192153831324509,135,1073733344⟩
private def point275 : ℕ × Node := (37,node275)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass275 : run false 37 node275 = true := by decide +kernel

private def node276 : Node := ⟨[61, 9661, 163567, 744727, 1048447, 1048573, 33554167],[],680564735942021554190567413518057011621,130,33554168⟩
private def point276 : ℕ × Node := (38,node276)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass276 : run false 38 node276 = true := by
  apply cut_sound (refs := [point275])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass275
  · decide +kernel

private def node277 : Node := ⟨[61, 9661, 131071, 163567, 744727, 1048447, 1048573],[],2658456712832617991360413192710915773,122,1048574⟩
private def point277 : ℕ × Node := (40,node277)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass277 : run false 40 node277 = true := by
  apply cut_sound (refs := [point276])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass276
  · decide +kernel

private def node278 : Node := ⟨[131071, 163567, 524287, 744727, 1048447, 1178641],[],2658456992614425755341357443528619127,122,1178642⟩
private def point278 : ℕ × Node := (40,node278)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass278 : run false 40 node278 = true := by decide +kernel

private def node279 : Node := ⟨[61, 9661, 131071, 163567, 524287, 744727, 2096893],[],2658457980333635982599534843844405053,122,2096894⟩
private def point279 : ℕ × Node := (40,node279)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass279 : run false 40 node279 = true := by decide +kernel

private def node280 : Node := ⟨[8191, 131071, 163567, 744727, 1048573, 1178641],[],41538390514361144399114595825502949,116,1178642⟩
private def point280 : ℕ × Node := (40,node280)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass280 : run false 40 node280 = true := by decide +kernel

private def node281 : Node := ⟨[127, 733, 163567, 1048573, 1178641, 2096893, 4194271],[],42535298005966589443539037220959732091,126,4194272⟩
private def point281 : ℕ × Node := (38,node281)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass281 : run false 38 node281 = true := by decide +kernel

private def node282 : Node := ⟨[61, 127, 733, 9661, 131071, 163567, 1048447, 1048573],[],332307535317372999010016052221353409,119,1048574⟩
private def point282 : ℕ × Node := (41,node282)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass282 : run false 41 node282 = true := by
  apply cut_sound (refs := [point281])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass281
  · decide +kernel

private def node283 : Node := ⟨[61, 127, 733, 8191, 9661, 131071, 163567, 524287],[],1298078785874600960784864837497963,111,524288⟩
private def point283 : ℕ × Node := (43,node283)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass283 : run false 43 node283 = true := by
  apply cut_sound (refs := [point277, point278, point279, point280, point282])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass277
    · exact pass278
    · exact pass279
    · exact pass280
    · exact pass282
  · decide +kernel

private def node284 : Node := ⟨[61, 127, 733, 8191, 9661, 131071, 163567],[],2475893519912950274915961749,92,163568⟩
private def point284 : ℕ × Node := (44,node284)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass284 : run false 44 node284 = true := by
  apply cut_sound (refs := [point265, point268, point269, point274, point283])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass265
    · exact pass268
    · exact pass269
    · exact pass274
    · exact pass283
  · decide +kernel

private def node285 : Node := ⟨[61, 127, 733, 9661, 10223, 131071, 262111],[],4951798421589290099088290101,93,262112⟩
private def point285 : ℕ × Node := (44,node285)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass285 : run false 44 node285 = true := by decide +kernel

private def node286 : Node := ⟨[61, 127, 733, 8191, 9661, 10223, 131071],[],154744291049356475697823381,88,131072⟩
private def point286 : ℕ × Node := (45,node286)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass286 : run false 45 node286 = true := by
  apply cut_sound (refs := [point284, point285])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass284
    · exact pass285
  · decide +kernel

private def node287 : Node := ⟨[61, 127, 733, 9661, 262111, 327133],[],1208933298412562118785201,81,327134⟩
private def point287 : ℕ × Node := (43,node287)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass287 : run false 43 node287 = true := by decide +kernel

private def node288 : Node := ⟨[61, 127, 733, 9661, 163567, 262111],[],604468496976604463882699,80,262112⟩
private def point288 : ℕ × Node := (44,node288)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass288 : run false 44 node288 = true := by
  apply cut_sound (refs := [point287])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass287
  · decide +kernel

private def node289 : Node := ⟨[61, 127, 733, 8191, 9661, 327133],[],37779309709616522446481,76,327134⟩
private def point289 : ℕ × Node := (44,node289)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass289 : run false 44 node289 = true := by decide +kernel

private def node290 : Node := ⟨[61, 127, 733, 8191, 9661, 10223],[],1180614255246061109611,71,10224⟩
private def point290 : ℕ × Node := (46,node290)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass290 : run false 46 node290 = true := by
  apply cut_sound (refs := [point286, point288, point289])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass286
    · exact pass288
    · exact pass289
  · decide +kernel

private def node291 : Node := ⟨[71, 9661, 15493, 26387, 131071, 262111, 524287],[],1298075764530978741919665594850859,111,524288⟩
private def point291 : ℕ × Node := (42,node291)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass291 : run false 42 node291 = true := by decide +kernel

private def node292 : Node := ⟨[71, 9661, 15493, 26387, 131071, 262111],[],2475887757146331573965529557,92,262112⟩
private def point292 : ℕ × Node := (43,node292)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass292 : run false 43 node292 = true := by
  apply cut_sound (refs := [point291])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass291
  · decide +kernel

private def node293 : Node := ⟨[71, 9661, 15493, 26387, 131071, 524287, 1048447],[],5192317915292418361035773523143243,113,1048448⟩
private def point293 : ℕ × Node := (42,node293)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass293 : run false 42 node293 = true := by decide +kernel

private def node294 : Node := ⟨[71, 733, 8191, 9661, 15493],[2],147581691965072729037,68,15494⟩
private def point294 : ℕ × Node := (46,node294)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass294 : run false 46 node294 = true := by
  apply cut_sound (refs := [point292, point293])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass292
    · exact pass293
  · decide +kernel

private def node295 : Node := ⟨[61, 71, 733, 9661, 16381, 18287],[],2361186214726361727737,72,18288⟩
private def point295 : ℕ × Node := (45,node295)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass295 : run false 45 node295 = true := by decide +kernel

private def node296 : Node := ⟨[61, 9661, 16381, 26387, 131071, 144271, 1048573],[],1298075023125350335330850258472787,111,1048574⟩
private def point296 : ℕ × Node := (41,node296)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass296 : run false 41 node296 = true := by decide +kernel

private def node297 : Node := ⟨[61, 71, 127, 9661, 16381, 26387, 131071],[],77372058299856152724889913,87,131072⟩
private def point297 : ℕ × Node := (44,node297)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass297 : run false 44 node297 = true := by
  apply cut_sound (refs := [point296])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass296
  · decide +kernel

private def node298 : Node := ⟨[127, 733, 16381, 31231, 4194271, 16777183, 18874111, 21949783],[],356811945003818449341739159151099497077444113,149,21949784⟩
private def point298 : ℕ × Node := (37,node298)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass298 : run false 37 node298 = true := by decide +kernel

private def node299 : Node := ⟨[127, 733, 16381, 31231, 73727, 524287, 2743723, 4194271],[],5444519064822039290309157345755351375869,133,4194272⟩
private def point299 : ℕ × Node := (40,node299)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass299 : run false 40 node299 = true := by
  apply cut_sound (refs := [point298])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass298
  · decide +kernel

private def node300 : Node := ⟨[71, 127, 733, 9661, 16381, 31231, 73727, 131071, 524287],[],42535330837982176765341668114629928093,126,524288⟩
private def point300 : ℕ × Node := (42,node300)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass300 : run false 42 node300 = true := by
  apply cut_sound (refs := [point299])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass299
  · decide +kernel

private def node301 : Node := ⟨[71, 127, 733, 9661, 16381, 31231, 73727],[],618976431575100248904574109,90,73728⟩
private def point301 : ℕ × Node := (44,node301)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass301 : run false 44 node301 = true := by
  apply cut_sound (refs := [point300])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass300
  · decide +kernel

private def node302 : Node := ⟨[71, 127, 733, 9661, 16381, 31231, 131071],[2],9903681673834818757274036613,94,131072⟩
private def point302 : ℕ × Node := (44,node302)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass302 : run false 44 node302 = true := by decide +kernel

private def node303 : Node := ⟨[61, 733, 9661, 16381, 36067],[2],590312466147213941643,70,36068⟩
private def point303 : ℕ × Node := (45,node303)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass303 : run false 45 node303 = true := by decide +kernel

private def node304 : Node := ⟨[61, 71, 127, 733, 9661, 16381],[2],147582208313678102193,68,16382⟩
private def point304 : ℕ × Node := (46,node304)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass304 : run false 46 node304 = true := by
  apply cut_sound (refs := [point295, point297, point301, point302, point303])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass295
    · exact pass297
    · exact pass301
    · exact pass302
    · exact pass303
  · decide +kernel

private def node305 : Node := ⟨[61, 71, 127, 733, 8191, 9661],[2],73795608833242008123,67,9662⟩
private def point305 : ℕ × Node := (47,node305)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass305 : run false 47 node305 = true := by
  apply cut_sound (refs := [point290, point294, point304])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass290
    · exact pass294
    · exact pass304
  · decide +kernel

private def node306 : Node := ⟨[127, 733, 10223, 16381, 31231, 131071, 154591],[],2535340533662303857107799200871,102,154592⟩
private def point306 : ℕ × Node := (43,node306)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass306 : run false 43 node306 = true := by decide +kernel

private def node307 : Node := ⟨[61, 127, 733, 4831, 10223, 16381],[],1180664384159602482571,71,16382⟩
private def point307 : ℕ × Node := (46,node307)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass307 : run false 46 node307 = true := by
  apply cut_sound (refs := [point306])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass306
  · decide +kernel

private def node308 : Node := ⟨[61, 71, 127, 733, 4831, 8191],[2],36901623669743519433,66,8192⟩
private def point308 : ℕ × Node := (48,node308)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass308 : run false 48 node308 = true := by
  apply cut_sound (refs := [point259, point263, point305, point307])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass259
    · exact pass263
    · exact pass305
    · exact pass307
  · decide +kernel

private def node309 : Node := ⟨[61, 71, 127, 151, 733],[2],140814850811823,48,734⟩
private def point309 : ℕ × Node := (50,node309)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass309 : run false 50 node309 = true := by
  apply cut_sound (refs := [point251, point257, point308])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass251
    · exact pass257
    · exact pass308
  · decide +kernel

private def node310 : Node := ⟨[71, 127, 367, 1951, 4603, 9661],[],73787293981745413159,67,9662⟩
private def point310 : ℕ × Node := (46,node310)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass310 : run false 46 node310 = true := by decide +kernel

private def node311 : Node := ⟨[127, 4603, 11743, 249727, 1048573, 1163263, 1236727, 67108351],[],44601490796026559363297634971680251626683751,146,67108352⟩
private def point311 : ℕ × Node := (38,node311)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass311 : run false 38 node311 = true := by decide +kernel

private def node312 : Node := ⟨[71, 127, 4603, 11743, 131071, 154591, 249727, 1048573],[],664615122475061769023617701943265431,120,1048574⟩
private def point312 : ℕ × Node := (41,node312)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass312 : run false 41 node312 = true := by
  apply cut_sound (refs := [point311])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass311
  · decide +kernel

private def node313 : Node := ⟨[71, 127, 1951, 4603, 11743, 131071, 154591],[],4951802531882646316001468611,93,154592⟩
private def point313 : ℕ × Node := (44,node313)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass313 : run false 44 node313 = true := by
  apply cut_sound (refs := [point312])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass312
  · decide +kernel

private def node314 : Node := ⟨[71, 127, 1951, 4603, 4831, 11743],[],1180618367983273681981,71,11744⟩
private def point314 : ℕ × Node := (46,node314)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass314 : run false 46 node314 = true := by
  apply cut_sound (refs := [point313])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass313
  · decide +kernel

private def node315 : Node := ⟨[367, 4603, 15607, 36067, 131071, 154591, 524287],[],2596148445001775977227260260994231,112,524288⟩
private def point315 : ℕ × Node := (42,node315)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass315 : run false 42 node315 = true := by decide +kernel

private def node316 : Node := ⟨[71, 127, 367, 4603, 4831, 15607],[],295160814430477094773,69,15608⟩
private def point316 : ℕ × Node := (46,node316)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass316 : run false 46 node316 = true := by
  apply cut_sound (refs := [point315])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass315
  · decide +kernel

private def node317 : Node := ⟨[151, 4603, 11743, 36067, 262111, 499423, 524287, 4194271],[],21778075024699454099802437550002422591481,135,4194272⟩
private def point317 : ℕ × Node := (39,node317)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass317 : run false 39 node317 = true := by decide +kernel

private def node318 : Node := ⟨[151, 4603, 11743, 36067, 131071, 262111, 499423],[],1298077211112306415977243066362663,111,499424⟩
private def point318 : ℕ × Node := (41,node318)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass318 : run false 41 node318 = true := by
  apply cut_sound (refs := [point317])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass317
  · decide +kernel

private def node319 : Node := ⟨[151, 4603, 8191, 11743, 15607, 36067, 131071],[],1267660901045984870783961978527,101,131072⟩
private def point319 : ℕ × Node := (43,node319)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass319 : run false 43 node319 = true := by
  apply cut_sound (refs := [point318])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass318
  · decide +kernel

private def node320 : Node := ⟨[71, 127, 151, 1951, 4603, 8191, 11743],[],302263962507721010990491,79,11744⟩
private def point320 : ℕ × Node := (46,node320)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass320 : run false 46 node320 = true := by
  apply cut_sound (refs := [point319])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass319
  · decide +kernel

private def node321 : Node := ⟨[127, 1151, 8191, 11743, 249727, 524287, 2743723, 4194271],[],5444518721143260045641586552180956597269,133,4194272⟩
private def point321 : ℕ × Node := (40,node321)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass321 : run false 40 node321 = true := by decide +kernel

private def node322 : Node := ⟨[127, 9661, 11743, 131071, 249727, 1048447, 1163263, 1178623],[],174224572655438087681689075858566487648547,138,1178624⟩
private def point322 : ℕ × Node := (40,node322)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass322 : run false 40 node322 = true := by decide +kernel

private def node323 : Node := ⟨[127, 11743, 249727, 1178623, 2096893, 2743723, 67108351],[],43556143311298302007484924068378923265313,136,67108352⟩
private def point323 : ℕ × Node := (38,node323)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass323 : run false 38 node323 = true := by decide +kernel

private def node324 : Node := ⟨[71, 127, 9661, 11743, 131071, 249727, 1048447, 1178623],[],10633833155989749717303760530471802699,124,1178624⟩
private def point324 : ℕ × Node := (41,node324)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass324 : run false 41 node324 = true := by
  apply cut_sound (refs := [point323])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass323
  · decide +kernel

private def node325 : Node := ⟨[71, 127, 1151, 8191, 9661, 11743, 131071, 249727],[],81129854741754220809674868184139,107,249728⟩
private def point325 : ℕ × Node := (43,node325)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass325 : run false 43 node325 = true := by
  apply cut_sound (refs := [point321, point322, point324])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass321
    · exact pass322
    · exact pass324
  · decide +kernel

private def node326 : Node := ⟨[71, 127, 1151, 1951, 9661, 11743, 131071, 524221],[],40564857664324294501306220319617,106,524222⟩
private def point326 : ℕ × Node := (42,node326)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass326 : run false 42 node326 = true := by decide +kernel

private def node327 : Node := ⟨[127, 1151, 9661, 11743, 262111, 16777183, 67108351, 148897663, 255721471],[],47890485819456852833575553056581023861144679628769053,176,255721472⟩
private def point327 : ℕ × Node := (37,node327)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass327 : run false 37 node327 = true := by decide +kernel

private def node328 : Node := ⟨[127, 1151, 1951, 9661, 11743, 262111, 16777183, 67108351, 148897663],[],365375412038672027967123276924171836760211933693,159,148897664⟩
private def point328 : ℕ × Node := (38,node328)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass328 : run false 38 node328 = true := by
  apply cut_sound (refs := [point327])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass327
  · decide +kernel

private def node329 : Node := ⟨[127, 1151, 1951, 9661, 11743, 262111, 1163263, 16777183, 67108351],[],2854495425722979542460110502101318429324135293,152,67108352⟩
private def point329 : ℕ × Node := (39,node329)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass329 : run false 39 node329 = true := by
  apply cut_sound (refs := [point328])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass328
  · decide +kernel

private def node330 : Node := ⟨[127, 1151, 1951, 9661, 11743, 131071, 262111, 1163263, 16777183],[],5575186461442580396734664864897692208976253,143,16777184⟩
private def point330 : ℕ × Node := (40,node330)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass330 : run false 40 node330 = true := by
  apply cut_sound (refs := [point329])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass329
  · decide +kernel

private def node331 : Node := ⟨[127, 1151, 1951, 9661, 11743, 131071, 262111, 524287, 1163263],[],174224587304695081913502835250865199191517,138,1163264⟩
private def point331 : ℕ × Node := (41,node331)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass331 : run false 41 node331 = true := by
  apply cut_sound (refs := [point330])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass330
  · decide +kernel

private def node332 : Node := ⟨[127, 9661, 11743, 262111, 1178623, 16777183, 37224163, 255721471],[],182687706393045070386166493821940025856875470519,158,255721472⟩
private def point332 : ℕ × Node := (38,node332)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass332 : run false 38 node332 = true := by decide +kernel

private def node333 : Node := ⟨[127, 1951, 9661, 11743, 262111, 1178623, 16777183, 37224163],[],1393796593532151753981623347718835038481239,141,37224164⟩
private def point333 : ℕ × Node := (39,node333)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass333 : run false 39 node333 = true := by
  apply cut_sound (refs := [point332])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass332
  · decide +kernel

private def node334 : Node := ⟨[71, 127, 1951, 9661, 11743, 262111, 1178623, 16777183, 67108351],[],178405966106385195231763151503614864522765013,148,67108352⟩
private def point334 : ℕ × Node := (39,node334)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass334 : run false 39 node334 = true := by decide +kernel

private def node335 : Node := ⟨[71, 127, 1951, 9661, 11743, 131071, 262111, 524287, 1178623],[],10889036828534355872959891169507482694197,134,1178624⟩
private def point335 : ℕ × Node := (41,node335)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass335 : run false 41 node335 = true := by
  apply cut_sound (refs := [point333, point334])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass333
    · exact pass334
  · decide +kernel

private def node336 : Node := ⟨[127, 1151, 11743, 131071, 262111, 524287, 2743723, 3995647],[],87112314987014789408203673770212247312789,137,3995648⟩
private def point336 : ℕ × Node := (40,node336)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass336 : run false 40 node336 = true := by decide +kernel

private def node337 : Node := ⟨[71, 127, 1151, 1951, 9661, 11743, 131071, 262111, 524287],[],10633834050110207937378478729927307189,124,524288⟩
private def point337 : ℕ × Node := (42,node337)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass337 : run false 42 node337 = true := by
  apply cut_sound (refs := [point331, point335, point336])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass331
    · exact pass335
    · exact pass336
  · decide +kernel

private def node338 : Node := ⟨[1951, 9661, 11743, 131071, 262111, 584707, 1163263],[],1329228375574127368766311728235794281,121,1163264⟩
private def point338 : ℕ × Node := (41,node338)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass338 : run false 41 node338 = true := by decide +kernel

private def node339 : Node := ⟨[71, 127, 1151, 1951, 9661, 11743, 131071, 262111],[],20282467522769414342485086851147,105,262112⟩
private def point339 : ℕ × Node := (43,node339)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass339 : run false 43 node339 = true := by
  apply cut_sound (refs := [point326, point337, point338])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass326
    · exact pass337
    · exact pass338
  · decide +kernel

private def node340 : Node := ⟨[1951, 9661, 11743, 131071, 584707, 1048447, 1048573, 1163263],[],5575187894546635467395297268857430635937701,143,1163264⟩
private def point340 : ℕ × Node := (39,node340)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass340 : run false 39 node340 = true := by decide +kernel

private def node341 : Node := ⟨[71, 1951, 9661, 11743, 131071, 584707, 1048447, 1048573],[],340282756790864248398742250109285325117,129,1048574⟩
private def point341 : ℕ × Node := (40,node341)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass341 : run false 40 node341 = true := by
  apply cut_sound (refs := [point340])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass340
  · decide +kernel

private def node342 : Node := ⟨[71, 1951, 8191, 9661, 11743, 131071, 524287, 584707],[],1329232054179225353027535188406509119,121,584708⟩
private def point342 : ℕ × Node := (42,node342)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass342 : run false 42 node342 = true := by
  apply cut_sound (refs := [point341])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass341
  · decide +kernel

private def node343 : Node := ⟨[71, 127, 1151, 1951, 9661, 11743, 131071, 1048447, 1048573],[],85070834690568375679071647670072362687,127,1048574⟩
private def point343 : ℕ × Node := (41,node343)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass343 : run false 41 node343 = true := by decide +kernel

private def node344 : Node := ⟨[71, 127, 1151, 1951, 9661, 11743, 131071, 524287, 1048447],[],42535457910335305200165784301139957653,126,1048448⟩
private def point344 : ℕ × Node := (42,node344)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass344 : run false 42 node344 = true := by
  apply cut_sound (refs := [point343])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass343
  · decide +kernel

private def node345 : Node := ⟨[71, 127, 1151, 1951, 8191, 9661, 11743, 131071],[],633829528249498391442157507307,100,131072⟩
private def point345 : ℕ × Node := (44,node345)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass345 : run false 44 node345 = true := by
  apply cut_sound (refs := [point325, point339, point342, point344])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass325
    · exact pass339
    · exact pass342
    · exact pass344
  · decide +kernel

private def node346 : Node := ⟨[1151, 1951, 8191, 9661, 11743, 144271],[],77371822594349537977959571,87,144272⟩
private def point346 : ℕ × Node := (44,node346)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass346 : run false 44 node346 = true := by decide +kernel

private def node347 : Node := ⟨[71, 9661, 11743, 249727, 524221, 524287, 584707],[],83076829115590456754460002714921443,117,584708⟩
private def point347 : ℕ × Node := (40,node347)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass347 : run false 40 node347 = true := by decide +kernel

private def node348 : Node := ⟨[127, 9661, 11743, 249727, 524221, 1048573, 1163263, 1178623],[],696898290222390232203520478043310003932923,140,1178624⟩
private def point348 : ℕ × Node := (38,node348)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass348 : run false 38 node348 = true := by decide +kernel

private def node349 : Node := ⟨[71, 127, 1151, 9661, 11743, 249727, 262111],[],19807168992228158973853909589,95,262112⟩
private def point349 : ℕ × Node := (43,node349)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass349 : run false 43 node349 = true := by
  apply cut_sound (refs := [point347, point348])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass347
    · exact pass348
  · decide +kernel

private def node350 : Node := ⟨[71, 127, 1151, 8191, 9661, 11743, 249727],[],618976392502950468140739509,90,249728⟩
private def point350 : ℕ × Node := (44,node350)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass350 : run false 44 node350 = true := by
  apply cut_sound (refs := [point349])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass349
  · decide +kernel

private def node351 : Node := ⟨[71, 127, 1151, 1951, 9661, 11743, 262111],[],154744127402472052112863157,88,262112⟩
private def point351 : ℕ × Node := (44,node351)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass351 : run false 44 node351 = true := by decide +kernel

private def node352 : Node := ⟨[367, 1151, 8191, 9661, 15607, 36067, 67108351],[],324518557499035669572251577140161,109,67108352⟩
private def point352 : ℕ × Node := (42,node352)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass352 : run false 42 node352 = true := by decide +kernel

private def node353 : Node := ⟨[367, 1151, 9661, 15607, 36067, 262111],[],154743099276141083637081631,88,262112⟩
private def point353 : ℕ × Node := (43,node353)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass353 : run false 43 node353 = true := by decide +kernel

private def node354 : Node := ⟨[367, 1151, 8191, 9661, 15607, 36067],[],4835740301516806299893311,83,36068⟩
private def point354 : ℕ × Node := (44,node354)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass354 : run false 44 node354 = true := by
  apply cut_sound (refs := [point352, point353])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass352
    · exact pass353
  · decide +kernel

private def node355 : Node := ⟨[71, 127, 367, 1151, 8191, 9661, 15607, 131071],[],158460722653145693437627522931,98,131072⟩
private def point355 : ℕ × Node := (44,node355)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass355 : run false 44 node355 = true := by decide +kernel

private def node356 : Node := ⟨[367, 1151, 1951, 9661, 16381, 36067, 131071, 1048573],[],166153531540493834401114906755434719,118,1048574⟩
private def point356 : ℕ × Node := (41,node356)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass356 : run false 41 node356 = true := by decide +kernel

private def node357 : Node := ⟨[367, 1951, 9661, 16381, 36067, 1178623, 4194271, 16777183],[],87112285949404088648130928568902170973877,137,16777184⟩
private def point357 : ℕ × Node := (39,node357)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass357 : run false 39 node357 = true := by decide +kernel

private def node358 : Node := ⟨[367, 1951, 9661, 36067, 524287, 1178623, 33548287, 33554167],[],44601490405846111917702279612949288961179487,146,33554168⟩
private def point358 : ℕ × Node := (38,node358)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass358 : run false 38 node358 = true := by decide +kernel

private def node359 : Node := ⟨[367, 1951, 9661, 16381, 36067, 524287, 1178623, 4194271],[],2722259098178473789375881525915525420053,132,4194272⟩
private def point359 : ℕ × Node := (40,node359)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass359 : run false 40 node359 = true := by
  apply cut_sound (refs := [point357, point358])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass357
    · exact pass358
  · decide +kernel

private def node360 : Node := ⟨[367, 1951, 9661, 16381, 36067, 131071, 524287, 1178623],[],85070617100647702079166121474571822453,127,1178624⟩
private def point360 : ℕ × Node := (41,node360)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass360 : run false 41 node360 = true := by
  apply cut_sound (refs := [point359])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass359
  · decide +kernel

private def node361 : Node := ⟨[71, 127, 367, 1151, 1951, 9661, 16381],[],302243063607415234958543,79,16382⟩
private def point361 : ℕ × Node := (45,node361)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass361 : run false 45 node361 = true := by
  apply cut_sound (refs := [point356, point360])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass356
    · exact pass360
  · decide +kernel

private def node362 : Node := ⟨[1151, 11743, 36067, 131071, 154591, 499423, 524221, 524287],[],348449936715532718313937556381627784281527,139,524288⟩
private def point362 : ℕ × Node := (38,node362)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass362 : run false 38 node362 = true := by decide +kernel

private def node363 : Node := ⟨[1151, 11743, 15607, 36067, 131071, 154591, 262111],[],10384677760056238332261743073350299,114,262112⟩
private def point363 : ℕ × Node := (41,node363)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass363 : run false 41 node363 = true := by
  apply cut_sound (refs := [point362])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass362
  · decide +kernel

private def node364 : Node := ⟨[1151, 8191, 11743, 15607, 36067, 131071, 154591],[],324522418107674413433835045129019,109,154592⟩
private def point364 : ℕ × Node := (42,node364)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass364 : run false 42 node364 = true := by
  apply cut_sound (refs := [point363])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass363
  · decide +kernel

private def node365 : Node := ⟨[1151, 4831, 8191, 11743, 15607, 36067],[],77373264618975356737847749,87,36068⟩
private def point365 : ℕ × Node := (44,node365)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass365 : run false 44 node365 = true := by
  apply cut_sound (refs := [point364])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass364
  · decide +kernel

private def node366 : Node := ⟨[71, 127, 1151, 1951, 4831, 8191, 11743],[],2418136488165499659613607,82,11744⟩
private def point366 : ℕ × Node := (46,node366)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass366 : run false 46 node366 = true := by
  apply cut_sound (refs := [point365])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass365
  · decide +kernel

private def node367 : Node := ⟨[71, 127, 367, 1151, 1951, 4831, 8191],[],75573200302881578393783,77,8192⟩
private def point367 : ℕ × Node := (47,node367)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass367 : run false 47 node367 = true := by
  apply cut_sound (refs := [point345, point346, point350, point351, point354, point355, point361, point366])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass345
    · exact pass346
    · exact pass350
    · exact pass351
    · exact pass354
    · exact pass355
    · exact pass361
    · exact pass366
  · decide +kernel

private def node368 : Node := ⟨[71, 127, 151, 367, 1151, 1951],[],288383758429246673,59,1952⟩
private def point368 : ℕ × Node := (49,node368)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass368 : run false 49 node368 = true := by
  apply cut_sound (refs := [point310, point314, point316, point320, point367])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass310
    · exact pass314
    · exact pass316
    · exact pass320
    · exact pass367
  · decide +kernel

private def node369 : Node := ⟨[61, 71, 127, 367, 4603, 4831],[],1153636809140712679,61,4832⟩
private def point369 : ℕ × Node := (48,node369)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass369 : run false 48 node369 = true := by decide +kernel

private def node370 : Node := ⟨[127, 1951, 4831, 5107, 8191, 11743, 131071],[],19807041371730857814463766099,95,131072⟩
private def point370 : ℕ × Node := (44,node370)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass370 : run false 44 node370 = true := by decide +kernel

private def node371 : Node := ⟨[127, 1951, 4831, 5107, 8191, 11743],[],151116886052069930148269,78,11744⟩
private def point371 : ℕ × Node := (45,node371)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass371 : run false 45 node371 = true := by
  apply cut_sound (refs := [point370])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass370
  · decide +kernel

private def node372 : Node := ⟨[5107, 131071, 154591, 372871, 499423, 524221],[],2596159446382896972578273481468527,112,524222⟩
private def point372 : ℕ × Node := (39,node372)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass372 : run false 39 node372 = true := by decide +kernel

private def node373 : Node := ⟨[5107, 15607, 131071, 154591, 262111, 372871],[],40565149955072124813785141564813,106,372872⟩
private def point373 : ℕ × Node := (41,node373)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass373 : run false 41 node373 = true := by
  apply cut_sound (refs := [point372])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass372
  · decide +kernel

private def node374 : Node := ⟨[5107, 8191, 15607, 131071, 154591, 372871],[],1267665772447534725172595177453,101,372872⟩
private def point374 : ℕ × Node := (42,node374)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass374 : run false 42 node374 = true := by decide +kernel

private def node375 : Node := ⟨[127, 367, 4831, 5107, 8191, 15607, 131071],[],4951864735701842537776883867,93,131072⟩
private def point375 : ℕ × Node := (44,node375)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass375 : run false 44 node375 = true := by
  apply cut_sound (refs := [point373, point374])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass373
    · exact pass374
  · decide +kernel

private def node376 : Node := ⟨[127, 367, 4831, 5107, 8191, 15607],[],37780017972715875653477,76,15608⟩
private def point376 : ℕ × Node := (45,node376)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass376 : run false 45 node376 = true := by
  apply cut_sound (refs := [point375])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass375
  · decide +kernel

private def node377 : Node := ⟨[127, 367, 1951, 4831, 5107, 16381],[],9445033085984965667351,74,16382⟩
private def point377 : ℕ × Node := (45,node377)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass377 : run false 45 node377 = true := by decide +kernel

private def node378 : Node := ⟨[127, 1277, 8191, 9661, 11743, 15607],[],604484599589837710648753,80,15608⟩
private def point378 : ℕ × Node := (44,node378)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass378 : run false 44 node378 = true := by decide +kernel

private def node379 : Node := ⟨[127, 367, 9661, 15607, 16381, 20431, 131071, 524287],[],41538437603863214159638700627119697,116,524288⟩
private def point379 : ℕ × Node := (41,node379)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass379 : run false 41 node379 = true := by decide +kernel

private def node380 : Node := ⟨[127, 367, 1277, 8191, 9661, 15607],[],18891752367322697761057,75,15608⟩
private def point380 : ℕ × Node := (45,node380)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass380 : run false 45 node380 = true := by
  apply cut_sound (refs := [point379])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass379
  · decide +kernel

private def node381 : Node := ⟨[127, 367, 1277, 1951, 4831, 8191],[],1180932401546478574771,71,8192⟩
private def point381 : ℕ × Node := (47,node381)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass381 : run false 47 node381 = true := by
  apply cut_sound (refs := [point378, point380])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass378
    · exact pass380
  · decide +kernel

private def node382 : Node := ⟨[127, 367, 1277, 1951, 4831],[],144174386710594381,58,4832⟩
private def point382 : ℕ × Node := (48,node382)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass382 : run false 48 node382 = true := by
  apply cut_sound (refs := [point371, point376, point377, point381])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass371
    · exact pass376
    · exact pass377
    · exact pass381
  · decide +kernel

private def node383 : Node := ⟨[61, 127, 367, 1277, 4831],[],4507758887414791,53,4832⟩
private def point383 : ℕ × Node := (49,node383)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass383 : run false 49 node383 = true := by decide +kernel

private def node384 : Node := ⟨[61, 127, 151, 367, 1277],[],140896624301311,48,1278⟩
private def point384 : ℕ × Node := (50,node384)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass384 : run false 50 node384 = true := by
  apply cut_sound (refs := [point382, point383])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass382
    · exact pass383
  · decide +kernel

private def node385 : Node := ⟨[61, 71, 127, 151, 367],[2],70503479192277,47,368⟩
private def point385 : ℕ × Node := (51,node385)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass385 : run false 51 node385 = true := by
  apply cut_sound (refs := [point309, point368, point369, point384])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass309
    · exact pass368
    · exact pass369
    · exact pass384
  · decide +kernel

private def node386 : Node := ⟨[23, 71, 127, 151, 487, 1151],[],4511326516222369,53,1152⟩
private def point386 : ℕ × Node := (50,node386)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass386 : run false 50 node386 = true := by decide +kernel

private def node387 : Node := ⟨[23, 71, 127, 151, 487],[2],35275359379671,46,488⟩
private def point387 : ℕ × Node := (51,node387)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass387 : run false 51 node387 = true := by
  apply cut_sound (refs := [point386])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass386
  · decide +kernel

private def node388 : Node := ⟨[127, 607, 4603, 8191, 15583, 131071, 207721, 524287],[],166153928346040622371132106213668019,118,524288⟩
private def point388 : ℕ × Node := (42,node388)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass388 : run false 42 node388 = true := by decide +kernel

private def node389 : Node := ⟨[283, 607, 4603, 15583, 131071, 262111, 372871],[],40564933016565352639757941811183,106,372872⟩
private def point389 : ℕ × Node := (42,node389)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass389 : run false 42 node389 = true := by decide +kernel

private def node390 : Node := ⟨[127, 283, 4603, 15583, 131071, 262111, 445537],[],10141237690009886838933390756761,104,445538⟩
private def point390 : ℕ × Node := (42,node390)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass390 : run false 42 node390 = true := by decide +kernel

private def node391 : Node := ⟨[127, 283, 367, 607, 4603, 15583, 131071, 524221, 524287],[],5316920875996158108440061937327208549,123,524288⟩
private def point391 : ℕ × Node := (41,node391)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass391 : run false 41 node391 = true := by decide +kernel

private def node392 : Node := ⟨[127, 283, 367, 607, 4603, 15583, 131071, 262111, 524287],[],2658465509257028997238441562727879959,122,524288⟩
private def point392 : ℕ × Node := (42,node392)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass392 : run false 42 node392 = true := by decide +kernel

private def node393 : Node := ⟨[127, 283, 367, 607, 4603, 15583, 131071, 262111],[],5070630225920209727188432218857,103,262112⟩
private def point393 : ℕ × Node := (43,node393)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass393 : run false 43 node393 = true := by
  apply cut_sound (refs := [point389, point390, point391, point392])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass389
    · exact pass390
    · exact pass391
    · exact pass392
  · decide +kernel

private def node394 : Node := ⟨[4603, 8191, 15583, 131071, 343561, 372871, 524287],[],1329230392044564607261074971167639781,121,524288⟩
private def point394 : ℕ × Node := (41,node394)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass394 : run false 41 node394 = true := by decide +kernel

private def node395 : Node := ⟨[4603, 372871, 687121, 1994623, 2096893, 4194271],[],5316912431313976664703639502342672409,123,4194272⟩
private def point395 : ℕ × Node := (37,node395)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass395 : run false 37 node395 = true := by decide +kernel

private def node396 : Node := ⟨[4603, 8191, 15583, 131071, 372871, 687121],[],5070613833854061753402690574643,103,687122⟩
private def point396 : ℕ × Node := (41,node396)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass396 : run false 41 node396 = true := by
  apply cut_sound (refs := [point395])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass395
  · decide +kernel

private def node397 : Node := ⟨[127, 367, 4603, 15583, 131071, 524287, 687121, 1048447],[],42535384147000667997196550578450523963,126,1048448⟩
private def point397 : ℕ × Node := (40,node397)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass397 : run false 40 node397 = true := by decide +kernel

private def node398 : Node := ⟨[127, 367, 4603, 8191, 15583, 131071, 343561],[],316914675763895422367855749277,99,343562⟩
private def point398 : ℕ × Node := (43,node398)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass398 : run false 43 node398 = true := by
  apply cut_sound (refs := [point394, point396, point397])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass394
    · exact pass396
    · exact pass397
  · decide +kernel

private def node399 : Node := ⟨[607, 4603, 15583, 131071, 524287, 745741, 2096893, 4636663],[],5575186303798237576351982643187308547005413,143,4636664⟩
private def point399 : ℕ × Node := (37,node399)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass399 : run false 37 node399 = true := by decide +kernel

private def node400 : Node := ⟨[607, 4603, 8191, 15583, 131071, 524287, 579583, 745741],[],2722263419221948277828362433720631113471,132,745742⟩
private def point400 : ℕ × Node := (40,node400)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass400 : run false 40 node400 = true := by
  apply cut_sound (refs := [point399])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass399
  · decide +kernel

private def node401 : Node := ⟨[607, 4603, 15583, 131071, 372871, 524287, 579583, 1048447],[],174224926282422578625203053242118906562717,138,1048448⟩
private def point401 : ℕ × Node := (40,node401)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass401 : run false 40 node401 = true := by decide +kernel

private def node402 : Node := ⟨[283, 607, 4603, 8191, 15583, 131071, 524287, 745741],[],1329232478592041800096667032578489371,121,745742⟩
private def point402 : ℕ × Node := (41,node402)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass402 : run false 41 node402 = true := by decide +kernel

private def node403 : Node := ⟨[283, 607, 4603, 8191, 15583, 131071, 372871],[],1267658993093333753532882257423,101,372872⟩
private def point403 : ℕ × Node := (43,node403)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass403 : run false 43 node403 = true := by
  apply cut_sound (refs := [point400, point401, point402])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass400
    · exact pass401
    · exact pass402
  · decide +kernel

private def node404 : Node := ⟨[127, 4603, 15583, 131071, 445537, 524287, 579583, 1048447],[],43556250622501294934169457526529670044539,136,1048448⟩
private def point404 : ℕ × Node := (40,node404)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass404 : run false 40 node404 = true := by decide +kernel

private def node405 : Node := ⟨[127, 283, 4603, 8191, 15583, 131071, 445537, 524287],[],166154355305390125234521345573823367,118,524288⟩
private def point405 : ℕ × Node := (42,node405)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass405 : run false 42 node405 = true := by
  apply cut_sound (refs := [point404])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass404
  · decide +kernel

private def node406 : Node := ⟨[127, 283, 367, 607, 4603, 8191, 15583, 131071, 524287],[],83077364117966527602351960964263479,117,524288⟩
private def point406 : ℕ × Node := (43,node406)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass406 : run false 43 node406 = true := by decide +kernel

private def node407 : Node := ⟨[4603, 15583, 262111, 343561, 372871],[],618974677005791154898535813,90,372872⟩
private def point407 : ℕ × Node := (42,node407)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass407 : run false 42 node407 = true := by decide +kernel

private def node408 : Node := ⟨[283, 607, 4603, 15583, 262111, 372871],[],309488239324986859333933073,89,372872⟩
private def point408 : ℕ × Node := (43,node408)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass408 : run false 43 node408 = true := by decide +kernel

private def node409 : Node := ⟨[127, 283, 367, 607, 4603, 15583, 262111],[],38686133667403237384230167,86,262112⟩
private def point409 : ℕ × Node := (44,node409)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass409 : run false 44 node409 = true := by
  apply cut_sound (refs := [point407, point408])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass407
    · exact pass408
  · decide +kernel

private def node410 : Node := ⟨[127, 283, 367, 607, 4603, 8191, 15583],[],1208946289433483972111927,81,15584⟩
private def point410 : ℕ × Node := (45,node410)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass410 : run false 45 node410 = true := by
  apply cut_sound (refs := [point388, point393, point398, point403, point405, point406, point409])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass388
    · exact pass393
    · exact pass398
    · exact pass403
    · exact pass405
    · exact pass406
    · exact pass409
  · decide +kernel

private def node411 : Node := ⟨[607, 4603, 16381, 131071, 275641, 372871],[],158457294601392904211054242817,98,372872⟩
private def point411 : ℕ × Node := (42,node411)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass411 : run false 42 node411 = true := by decide +kernel

private def node412 : Node := ⟨[127, 283, 367, 487, 607, 4603, 16381, 131071],[],9903643402298054342354929283,94,131072⟩
private def point412 : ℕ × Node := (44,node412)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass412 : run false 44 node412 = true := by
  apply cut_sound (refs := [point411])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass411
  · decide +kernel

private def node413 : Node := ⟨[127, 283, 367, 487, 607, 4603, 16381],[],75559379285258023074173,77,16382⟩
private def point413 : ℕ × Node := (45,node413)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass413 : run false 45 node413 = true := by
  apply cut_sound (refs := [point412])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass412
  · decide +kernel

private def node414 : Node := ⟨[367, 487, 4603, 19423, 71881, 131071, 524221, 524287],[],10633828721548388392235238491635525889,124,524288⟩
private def point414 : ℕ × Node := (40,node414)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass414 : run false 40 node414 = true := by decide +kernel

private def node415 : Node := ⟨[367, 487, 4603, 8191, 19423, 71881],[],2417889616041828429008747,82,71882⟩
private def point415 : ℕ × Node := (44,node415)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass415 : run false 44 node415 = true := by
  apply cut_sound (refs := [point414])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass414
  · decide +kernel

private def node416 : Node := ⟨[4603, 131071, 155383, 262111, 275641, 372871],[],649040630578985716295294410040963,110,372872⟩
private def point416 : ℕ × Node := (40,node416)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass416 : run false 40 node416 = true := by decide +kernel

private def node417 : Node := ⟨[283, 487, 4603, 131071, 155383, 262111, 372871],[],324521492619118311156663090346703,109,372872⟩
private def point417 : ℕ × Node := (41,node417)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass417 : run false 41 node417 = true := by decide +kernel

private def node418 : Node := ⟨[127, 283, 367, 487, 4603, 131071, 155383, 262111],[],40565295368866136987593323100937,106,262112⟩
private def point418 : ℕ × Node := (42,node418)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass418 : run false 42 node418 = true := by
  apply cut_sound (refs := [point416, point417])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass416
    · exact pass417
  · decide +kernel

private def node419 : Node := ⟨[127, 367, 4603, 8191, 131071, 155383, 275641],[],2535331435344410658401267854037,102,275642⟩
private def point419 : ℕ × Node := (42,node419)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass419 : run false 42 node419 = true := by decide +kernel

private def node420 : Node := ⟨[127, 283, 367, 487, 4603, 8191, 131071, 155383],[],1267670316645934463129654648297,101,155384⟩
private def point420 : ℕ × Node := (43,node420)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass420 : run false 43 node420 = true := by
  apply cut_sound (refs := [point418, point419])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass418
    · exact pass419
  · decide +kernel

private def node421 : Node := ⟨[127, 283, 367, 487, 4603, 19423, 131071, 262111],[],5070694554420283935244042878497,103,262112⟩
private def point421 : ℕ × Node := (43,node421)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass421 : run false 43 node421 = true := by decide +kernel

private def node422 : Node := ⟨[127, 283, 367, 487, 4603, 155383, 262111],[],309491003874740690065638647,89,262112⟩
private def point422 : ℕ × Node := (43,node422)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass422 : run false 43 node422 = true := by decide +kernel

private def node423 : Node := ⟨[127, 283, 367, 487, 4603, 8191, 19423],[],1208961626718595394707967,81,19424⟩
private def point423 : ℕ × Node := (45,node423)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass423 : run false 45 node423 = true := by
  apply cut_sound (refs := [point415, point420, point421, point422])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass415
    · exact pass420
    · exact pass421
    · exact pass422
  · decide +kernel

private def node424 : Node := ⟨[127, 283, 367, 487, 607, 4603],[],4612623117346805633,63,4604⟩
private def point424 : ℕ × Node := (47,node424)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass424 : run false 47 node424 = true := by
  apply cut_sound (refs := [point410, point413, point423])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass410
    · exact pass413
    · exact pass423
  · decide +kernel

private def node425 : Node := ⟨[127, 283, 607, 1151, 11743, 15583, 16381],[],19344514585568270205207601,85,16382⟩
private def point425 : ℕ × Node := (44,node425)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass425 : run false 44 node425 = true := by decide +kernel

private def node426 : Node := ⟨[127, 283, 367, 487, 607, 1151],[],1153406301991347661,61,1152⟩
private def point426 : ℕ × Node := (48,node426)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass426 : run false 48 node426 = true := by
  apply cut_sound (refs := [point424, point425])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass424
    · exact pass425
  · decide +kernel

private def node427 : Node := ⟨[127, 283, 367, 487, 1213, 8191],[2],147624534615833938431,68,8192⟩
private def point427 : ℕ × Node := (47,node427)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass427 : run false 47 node427 = true := by decide +kernel

private def node428 : Node := ⟨[127, 283, 87421, 524287, 1994623, 67108351, 384303103],[],21778071544123112644887905750024132182481,135,384303104⟩
private def point428 : ℕ × Node := (40,node428)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass428 : run false 40 node428 = true := by decide +kernel

private def node429 : Node := ⟨[127, 283, 733, 87421, 524287, 1994623, 67108351],[],41538375093063564383196861449145491,116,67108352⟩
private def point429 : ℕ × Node := (41,node429)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass429 : run false 41 node429 = true := by
  apply cut_sound (refs := [point428])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass428
  · decide +kernel

private def node430 : Node := ⟨[127, 283, 733, 15583, 87421, 524287, 4194271],[],20282415348444151649505343198931,105,4194272⟩
private def point430 : ℕ × Node := (42,node430)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass430 : run false 42 node430 = true := by decide +kernel

private def node431 : Node := ⟨[127, 283, 733, 15583, 87421, 131071, 524287],[],633825630755838952907982063731,100,524288⟩
private def point431 : ℕ × Node := (43,node431)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass431 : run false 43 node431 = true := by
  apply cut_sound (refs := [point429, point430])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass429
    · exact pass430
  · decide +kernel

private def node432 : Node := ⟨[733, 699367, 1994623, 4600447, 33554167],[],40564819702464839448408645050429,106,33554168⟩
private def point432 : ℕ × Node := (39,node432)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass432 : run false 39 node432 = true := by decide +kernel

private def node433 : Node := ⟨[127, 283, 733, 15583, 87421, 131071],[],1208928756112280016304013,81,131072⟩
private def point433 : ℕ × Node := (44,node433)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass433 : run false 44 node433 = true := by
  apply cut_sound (refs := [point431, point432])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass431
    · exact pass432
  · decide +kernel

private def node434 : Node := ⟨[127, 283, 733, 15583, 43711],[],4611785158144688273,63,43712⟩
private def point434 : ℕ × Node := (46,node434)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass434 : run false 46 node434 = true := by
  apply cut_sound (refs := [point433])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass433
  · decide +kernel

private def node435 : Node := ⟨[19, 127, 283, 367, 487],[2],282302299469583,49,488⟩
private def point435 : ℕ × Node := (50,node435)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass435 : run false 50 node435 = true := by
  apply cut_sound (refs := [point426, point427, point434])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass426
    · exact pass427
    · exact pass434
  · decide +kernel

private def node436 : Node := ⟨[127, 283, 733, 1097, 1213, 8191],[],73795793823875305771,67,8192⟩
private def point436 : ℕ × Node := (46,node436)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass436 : run false 46 node436 = true := by decide +kernel

private def node437 : Node := ⟨[61, 127, 283, 733, 1213, 4603],[],2305997675734453859,62,4604⟩
private def point437 : ℕ × Node := (46,node437)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass437 : run false 46 node437 = true := by decide +kernel

private def node438 : Node := ⟨[127, 283, 607, 733, 1151, 1951],[],9228870214518586447,64,1952⟩
private def point438 : ℕ × Node := (47,node438)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass438 : run false 47 node438 = true := by decide +kernel

private def node439 : Node := ⟨[61, 127, 283, 607, 733],[2],2256255562662603,52,734⟩
private def point439 : ℕ × Node := (49,node439)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass439 : run false 49 node439 = true := by
  apply cut_sound (refs := [point436, point437, point438])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass436
    · exact pass437
    · exact pass438
  · decide +kernel

private def node440 : Node := ⟨[19, 61, 127, 283, 367],[2],35360246956149,46,368⟩
private def point440 : ℕ × Node := (51,node440)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass440 : run false 51 node440 = true := by
  apply cut_sound (refs := [point435, point439])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass435
    · exact pass439
  · decide +kernel

private def node441 : Node := ⟨[19, 23, 61, 127, 283],[2],2216037275181,42,284⟩
private def point441 : ℕ × Node := (52,node441)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass441 : run false 52 node441 = true := by
  apply cut_sound (refs := [point440])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass440
  · decide +kernel

private def node442 : Node := ⟨[19, 61, 71, 127, 367],[2],8871298706313,44,368⟩
private def point442 : ℕ × Node := (52,node442)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass442 : run false 52 node442 = true := by decide +kernel

private def node443 : Node := ⟨[19, 23, 61, 71, 127],[2],555966948897,40,128⟩
private def point443 : ℕ × Node := (53,node443)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass443 : run false 53 node443 = true := by
  apply cut_sound (refs := [point241, point385, point387, point441, point442])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass241
    · exact pass385
    · exact pass387
    · exact pass441
    · exact pass442
  · decide +kernel

private def node444 : Node := ⟨[23, 61, 71, 151],[2],34791135219,36,152⟩
private def point444 : ℕ × Node := (53,node444)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass444 : run false 53 node444 = true := by decide +kernel

private def node445 : Node := ⟨[19, 23, 31],[2, 2],282007899,29,4⟩
private def point445 : ℕ × Node := (56,node445)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass445 : run false 56 node445 = true := by
  apply cut_sound (refs := [point443, point444])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass443
    · exact pass444
  · decide +kernel

theorem certified : run false 56 (start false [2, 2]) = true := pass445
#print axioms certified
end OMA.ElevenPiecesAbsent22
