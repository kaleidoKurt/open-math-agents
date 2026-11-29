import CensusLayers

/-! Independently checked finite pieces of one exponent-eleven census tree. -/
namespace OMA.ElevenPiecesPresent221
open OMA.ElevenCensusReplay

private def node0 : Node := ⟨[16381, 131071, 216967, 1994623, 18874367],[2],40564820444262205316050224041661,106,18874368⟩
private def point0 : ℕ × Node := (43,node0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass0 : run true 43 node0 = true := by decide +kernel

private def node1 : Node := ⟨[16381, 131071, 294911, 867871, 1994623],[2],2535301579150469587381669430469,102,1994624⟩
private def point1 : ℕ × Node := (43,node1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1 : run true 43 node1 = true := by decide +kernel

private def node2 : Node := ⟨[733, 16381, 681983, 1048573, 1994623, 4194271],[2],166153520525081690214757862709788403,118,4194272⟩
private def point2 : ℕ × Node := (41,node2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass2 : run true 41 node2 = true := by decide +kernel

private def node3 : Node := ⟨[16381, 131071, 867871, 1048573, 1994623],[2, 2],81129693516996341675441178312903,107,1994624⟩
private def point3 : ℕ × Node := (42,node3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass3 : run true 42 node3 = true := by decide +kernel

private def node4 : Node := ⟨[37, 733, 15583, 16381, 131071, 524287],[2, 2],9903552861838215273574822947,94,524288⟩
private def point4 : ℕ × Node := (45,node4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass4 : run true 45 node4 = true := by
  apply cut_sound (refs := [point2, point3])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass2
    · exact pass3
  · decide +kernel

private def node5 : Node := ⟨[37, 733, 15583, 16381, 131071],[2, 2],18889564039997587721181,75,131072⟩
private def point5 : ℕ × Node := (46,node5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass5 : run true 46 node5 = true := by
  apply cut_sound (refs := [point0, point1, point4])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass0
    · exact pass1
    · exact pass4
  · decide +kernel

private def node6 : Node := ⟨[37, 733, 8191, 15583],[2, 2],72062916963463521,57,15584⟩
private def point6 : ℕ × Node := (48,node6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass6 : run true 48 node6 = true := by
  apply cut_sound (refs := [point5])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass5
  · decide +kernel

private def node7 : Node := ⟨[16381, 26387, 36037, 131071],[2],4722384043687203712197,73,131072⟩
private def point7 : ℕ × Node := (45,node7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass7 : run true 45 node7 = true := by decide +kernel

private def node8 : Node := ⟨[37, 487, 733, 16381],[2, 2],4503946389376779,53,16382⟩
private def point8 : ℕ × Node := (48,node8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass8 : run true 48 node8 = true := by
  apply cut_sound (refs := [point7])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass7
  · decide +kernel

private def node9 : Node := ⟨[367, 487, 2663, 4603],[],563041349136517,50,4604⟩
private def point9 : ℕ × Node := (48,node9)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass9 : run true 48 node9 = true := by decide +kernel

private def node10 : Node := ⟨[1151, 10651, 11743, 15583, 131071, 262111, 524287],[],10384603344902562598725505302229051,114,524288⟩
private def point10 : ℕ × Node := (42,node10)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass10 : run true 42 node10 = true := by decide +kernel

private def node11 : Node := ⟨[1151, 8191, 10651, 11743, 15583, 131071, 524287],[],324520092625249952295632819418331,109,524288⟩
private def point11 : ℕ × Node := (43,node11)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass11 : run true 43 node11 = true := by decide +kernel

private def node12 : Node := ⟨[1151, 8191, 10651, 11743, 15583],[],4722433914355026064603,73,15584⟩
private def point12 : ℕ × Node := (45,node12)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass12 : run true 45 node12 = true := by
  apply cut_sound (refs := [point10, point11])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass10
    · exact pass11
  · decide +kernel

private def node13 : Node := ⟨[367, 487, 1151, 2663],[],140790917413889,48,2664⟩
private def point13 : ℕ × Node := (49,node13)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass13 : run true 49 node13 = true := by
  apply cut_sound (refs := [point9, point12])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass9
    · exact pass12
  · decide +kernel

private def node14 : Node := ⟨[37, 367, 487],[2, 2],137662258941,38,488⟩
private def point14 : ℕ × Node := (51,node14)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass14 : run true 51 node14 = true := by
  apply cut_sound (refs := [point6, point8, point13])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass6
    · exact pass8
    · exact pass13
  · decide +kernel

private def node15 : Node := ⟨[37, 61, 733, 1151],[2],4404397324203,43,1152⟩
private def point15 : ℕ × Node := (50,node15)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass15 : run true 50 node15 = true := by decide +kernel

private def node16 : Node := ⟨[37, 61, 367],[2, 2],17243116623,35,368⟩
private def point16 : ℕ × Node := (52,node16)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass16 : run true 52 node16 = true := by
  apply cut_sound (refs := [point14, point15])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass14
    · exact pass15
  · decide +kernel

private def node17 : Node := ⟨[1277, 75181, 524287, 730111],[],9444742015118671013113,74,730112⟩
private def point17 : ℕ × Node := (47,node17)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass17 : run true 47 node17 = true := by decide +kernel

private def node18 : Node := ⟨[23, 31, 1277, 75181],[],17592260550017,45,75182⟩
private def point18 : ℕ × Node := (49,node18)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass18 : run true 49 node18 = true := by
  apply cut_sound (refs := [point17])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass17
  · decide +kernel

private def node19 : Node := ⟨[23, 31, 1277, 37591, 131071],[],1152932926501178477,61,131072⟩
private def point19 : ℕ × Node := (49,node19)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass19 : run true 49 node19 = true := by decide +kernel

private def node20 : Node := ⟨[23, 31, 1277, 37591],[],8796247274387,44,37592⟩
private def point20 : ℕ × Node := (50,node20)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass20 : run true 50 node20 = true := by
  apply cut_sound (refs := [point18, point19])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass18
    · exact pass19
  · decide +kernel

private def node21 : Node := ⟨[37, 23, 31, 127, 1277],[],1099560159143,41,1278⟩
private def point21 : ℕ × Node := (51,node21)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass21 : run true 51 node21 = true := by
  apply cut_sound (refs := [point20])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass20
  · decide +kernel

private def node22 : Node := ⟨[37, 71, 1471, 62983, 524287],[2],295148656455916119741,69,524288⟩
private def point22 : ℕ × Node := (48,node22)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass22 : run true 48 node22 = true := by decide +kernel

private def node23 : Node := ⟨[37, 71, 1471, 62983],[2],562952460114243,50,62984⟩
private def point23 : ℕ × Node := (49,node23)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass23 : run true 49 node23 = true := by
  apply cut_sound (refs := [point22])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass22
  · decide +kernel

private def node24 : Node := ⟨[37, 71, 1471, 7873, 73727],[],576464652929861699,60,73728⟩
private def point24 : ℕ × Node := (49,node24)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass24 : run true 49 node24 = true := by decide +kernel

private def node25 : Node := ⟨[1471, 7873, 131071, 168127],[2],590299796436011842743,70,168128⟩
private def point25 : ℕ × Node := (48,node25)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass25 : run true 48 node25 = true := by decide +kernel

private def node26 : Node := ⟨[37, 71, 1471, 7873, 131071],[2],9223489179235953243,64,131072⟩
private def point26 : ℕ × Node := (49,node26)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass26 : run true 49 node26 = true := by
  apply cut_sound (refs := [point25])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass25
  · decide +kernel

private def node27 : Node := ⟨[37, 71, 1471, 7873],[2],70370174784933,47,7874⟩
private def point27 : ℕ × Node := (50,node27)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass27 : run true 50 node27 = true := by
  apply cut_sound (refs := [point23, point24, point26])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass23
    · exact pass24
    · exact pass26
  · decide +kernel

private def node28 : Node := ⟨[37, 71, 127, 63487, 131071, 589751, 24100861],[],10141205408664156748826316294191,104,24100862⟩
private def point28 : ℕ × Node := (45,node28)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass28 : run true 45 node28 = true := by decide +kernel

private def node29 : Node := ⟨[37, 71, 127, 1471, 63487, 131071, 589751],[],618970133728623827070888101,90,589752⟩
private def point29 : ℕ × Node := (47,node29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass29 : run true 47 node29 = true := by
  apply cut_sound (refs := [point28])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass28
  · decide +kernel

private def node30 : Node := ⟨[71, 127, 1471, 8191, 63487, 131071, 681983],[],158456390571472893611886013319,98,681984⟩
private def point30 : ℕ × Node := (47,node30)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass30 : run true 47 node30 = true := by decide +kernel

private def node31 : Node := ⟨[37, 127, 1471, 63487, 131071, 1048447, 1163263, 75497467],[],1361129468059611244284682781839972656647,131,75497468⟩
private def point31 : ℕ × Node := (44,node31)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass31 : run true 44 node31 = true := by decide +kernel

private def node32 : Node := ⟨[127, 1471, 63487, 131071, 1163263, 18874367, 77585077],[],680564734272359502748412375021633711221,130,77585078⟩
private def point32 : ℕ × Node := (44,node32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass32 : run true 44 node32 = true := by decide +kernel

private def node33 : Node := ⟨[127, 1471, 63487, 131071, 1048447, 18874367, 86081461],[],680564735138155838523967230932626541557,130,86081462⟩
private def point33 : ℕ × Node := (44,node33)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass33 : run true 44 node33 = true := by decide +kernel

private def node34 : Node := ⟨[37, 127, 1471, 63487, 131071, 1048447, 1163263],[2],162259287620027055988012750633869,108,1163264⟩
private def point34 : ℕ × Node := (46,node34)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass34 : run true 46 node34 = true := by
  apply cut_sound (refs := [point31, point32, point33])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass31
    · exact pass32
    · exact pass33
  · decide +kernel

private def node35 : Node := ⟨[37, 71, 127, 63487, 2096893, 18874367, 24100861, 33554167],[],174224572486595122253154272891082639449267,138,33554168⟩
private def point35 : ℕ × Node := (41,node35)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass35 : run true 41 node35 = true := by decide +kernel

private def node36 : Node := ⟨[37, 71, 127, 63487, 2096893, 4194271, 12050431],[2],5192297522385760612087932445085007,113,12050432⟩
private def point36 : ℕ × Node := (44,node36)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass36 : run true 44 node36 = true := by
  apply cut_sound (refs := [point35])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass35
  · decide +kernel

private def node37 : Node := ⟨[37, 71, 127, 1471, 63487, 2096893, 4194271],[2],633825433748340939870229423887,100,4194272⟩
private def point37 : ℕ × Node := (45,node37)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass37 : run true 45 node37 = true := by
  apply cut_sound (refs := [point36])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass36
  · decide +kernel

private def node38 : Node := ⟨[37, 71, 127, 1471, 63487, 131071, 2096893],[2],19807049527040287890250973487,95,2096894⟩
private def point38 : ℕ × Node := (46,node38)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass38 : run true 46 node38 = true := by
  apply cut_sound (refs := [point37])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass37
  · decide +kernel

private def node39 : Node := ⟨[127, 63487, 1048447, 5380093, 12050431, 33554167],[2],42535296602483330376477583833607220979,126,33554168⟩
private def point39 : ℕ × Node := (42,node39)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass39 : run true 42 node39 = true := by decide +kernel

private def node40 : Node := ⟨[127, 1471, 63487, 1048447, 4194271, 5380093],[2],649037191771208962940406527458107,110,5380094⟩
private def point40 : ℕ × Node := (44,node40)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass40 : run true 44 node40 = true := by
  apply cut_sound (refs := [point39])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass39
  · decide +kernel

private def node41 : Node := ⟨[127, 1471, 63487, 1048447, 2690047, 4194271],[2],324518656204003417251514380507753,109,4194272⟩
private def point41 : ℕ × Node := (45,node41)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass41 : run true 45 node41 = true := by
  apply cut_sound (refs := [point40])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass40
  · decide +kernel

private def node42 : Node := ⟨[127, 1471, 63487, 131071, 1048447, 2690047],[2],10141210424246533402961621070153,104,2690048⟩
private def point42 : ℕ × Node := (46,node42)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass42 : run true 46 node42 = true := by
  apply cut_sound (refs := [point41])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass41
  · decide +kernel

private def node43 : Node := ⟨[37, 71, 127, 1471, 63487, 131071, 1048447],[2],9903529486472036826709785573,94,1048448⟩
private def point43 : ℕ × Node := (47,node43)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass43 : run true 47 node43 = true := by
  apply cut_sound (refs := [point34, point38, point42])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass34
    · exact pass38
    · exact pass42
  · decide +kernel

private def node44 : Node := ⟨[37, 127, 1471, 8191, 63487, 131071, 1163263],[2],1267651893606106570573250188557,101,1163264⟩
private def point44 : ℕ × Node := (47,node44)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass44 : run true 47 node44 = true := by decide +kernel

private def node45 : Node := ⟨[37, 71, 127, 1471, 8191, 63487, 131071],[2],77371397909186113983424869,87,131072⟩
private def point45 : ℕ × Node := (48,node45)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass45 : run true 48 node45 = true := by
  apply cut_sound (refs := [point29, point30, point43, point44])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass29
    · exact pass30
    · exact pass43
    · exact pass44
  · decide +kernel

private def node46 : Node := ⟨[127, 63487, 168127, 2096893, 12050431, 16777183],[2],1329228103286147114670436735121978811,121,16777184⟩
private def point46 : ℕ × Node := (43,node46)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass46 : run true 43 node46 = true := by decide +kernel

private def node47 : Node := ⟨[127, 63487, 168127, 524287, 2096893, 12050431],[2],41538380703577246091266886970649179,116,12050432⟩
private def point47 : ℕ × Node := (44,node47)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass47 : run true 44 node47 = true := by
  apply cut_sound (refs := [point46])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass46
  · decide +kernel

private def node48 : Node := ⟨[127, 1471, 63487, 168127, 524287, 2096893],[2],5070603534011532782541436960539,103,2096894⟩
private def point48 : ℕ × Node := (45,node48)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass48 : run true 45 node48 = true := by
  apply cut_sound (refs := [point47])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass47
  · decide +kernel

private def node49 : Node := ⟨[127, 1471, 8191, 63487, 168127, 524287],[2],19807073392437508743553872393,95,524288⟩
private def point49 : ℕ × Node := (47,node49)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass49 : run true 47 node49 = true := by
  apply cut_sound (refs := [point48])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass48
  · decide +kernel

private def node50 : Node := ⟨[127, 1471, 8191, 63487, 168127],[2],37779066412933200219639,76,168128⟩
private def point50 : ℕ × Node := (48,node50)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass50 : run true 48 node50 = true := by
  apply cut_sound (refs := [point49])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass49
  · decide +kernel

private def node51 : Node := ⟨[37, 71, 127, 1471, 63487, 262111, 294911, 524287],[],324518682167909466359851634127587,109,524288⟩
private def point51 : ℕ × Node := (46,node51)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass51 : run true 46 node51 = true := by decide +kernel

private def node52 : Node := ⟨[37, 127, 63487, 262111, 1048573, 3342103],[2],633825389014412069735125140321,100,3342104⟩
private def point52 : ℕ × Node := (44,node52)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass52 : run true 44 node52 = true := by decide +kernel

private def node53 : Node := ⟨[37, 127, 63487, 262111, 417763],[2],75558113105034423939417,77,417764⟩
private def point53 : ℕ × Node := (47,node53)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass53 : run true 47 node53 = true := by
  apply cut_sound (refs := [point52])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass52
  · decide +kernel

private def node54 : Node := ⟨[127, 1471, 63487, 524221, 86081461, 1207956031, 2147483647],[],356811923190047597774479014146526036867881951,149,2147483648⟩
private def point54 : ℕ × Node := (40,node54)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass54 : run true 40 node54 = true := by decide +kernel

private def node55 : Node := ⟨[37, 127, 1471, 63487, 524221, 1163263, 18874313],[],1298074231441698561818382059936089,111,18874314⟩
private def point55 : ℕ × Node := (43,node55)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass55 : run true 43 node55 = true := by
  apply cut_sound (refs := [point54])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass54
  · decide +kernel

private def node56 : Node := ⟨[127, 1471, 63487, 524221, 1048573, 18874367, 86081461],[],2722258938992615082733951323152815650013,132,86081462⟩
private def point56 : ℕ × Node := (42,node56)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass56 : run true 42 node56 = true := by decide +kernel

private def node57 : Node := ⟨[37, 127, 1471, 63487, 524221, 1048573, 1163263, 18874367],[],1361129485308416835101053215940589231923,131,18874368⟩
private def point57 : ℕ × Node := (43,node57)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass57 : run true 43 node57 = true := by
  apply cut_sound (refs := [point56])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass56
  · decide +kernel

private def node58 : Node := ⟨[37, 127, 1471, 63487, 524221, 1048573, 1163263],[2],649037150108173244480701204096821,110,1163264⟩
private def point58 : ℕ × Node := (44,node58)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass58 : run true 44 node58 = true := by
  apply cut_sound (refs := [point55, point57])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass55
    · exact pass57
  · decide +kernel

private def node59 : Node := ⟨[127, 1471, 63487, 524221, 1048573, 2690047],[2],40564841673740186052964036135377,106,2690048⟩
private def point59 : ℕ × Node := (44,node59)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass59 : run true 44 node59 = true := by decide +kernel

private def node60 : Node := ⟨[37, 71, 127, 1471, 63487, 524221, 1048573],[2],39614117923187018204937134157,96,1048574⟩
private def point60 : ℕ × Node := (45,node60)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass60 : run true 45 node60 = true := by
  apply cut_sound (refs := [point58, point59])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass58
    · exact pass59
  · decide +kernel

private def node61 : Node := ⟨[37, 71, 127, 1471, 63487, 524221, 524287],[2],19807077851130967718615561583,95,524288⟩
private def point61 : ℕ × Node := (46,node61)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass61 : run true 46 node61 = true := by
  apply cut_sound (refs := [point60])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass60
  · decide +kernel

private def node62 : Node := ⟨[37, 71, 127, 1471, 63487, 262111, 524287],[2],9903557817481156000415938053,94,524288⟩
private def point62 : ℕ × Node := (47,node62)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass62 : run true 47 node62 = true := by decide +kernel

private def node63 : Node := ⟨[37, 71, 127, 1471, 63487, 262111],[2],18889573492154403981819,75,262112⟩
private def point63 : ℕ × Node := (48,node63)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass63 : run true 48 node63 = true := by
  apply cut_sound (refs := [point51, point53, point61, point62])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass51
    · exact pass53
    · exact pass61
    · exact pass62
  · decide +kernel

private def node64 : Node := ⟨[37, 71, 127, 1471, 8191, 63487, 294911, 524287],[],10141247508259273509900556386947,104,524288⟩
private def point64 : ℕ × Node := (47,node64)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass64 : run true 47 node64 = true := by decide +kernel

private def node65 : Node := ⟨[37, 71, 127, 1471, 8191, 63487, 294911],[],19342931463605379324493181,85,294912⟩
private def point65 : ℕ × Node := (48,node65)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass65 : run true 48 node65 = true := by
  apply cut_sound (refs := [point64])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass64
  · decide +kernel

private def node66 : Node := ⟨[37, 127, 8191, 63487, 417763],[2],2361200042895326661177,72,417764⟩
private def point66 : ℕ × Node := (48,node66)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass66 : run true 48 node66 = true := by decide +kernel

private def node67 : Node := ⟨[37, 71, 127, 1471, 8191, 63487, 524287],[2],309487362541015633832257893,89,524288⟩
private def point67 : ℕ × Node := (48,node67)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass67 : run true 48 node67 = true := by decide +kernel

private def node68 : Node := ⟨[37, 71, 127, 1471, 8191, 63487],[2],590301423725966186139,70,63488⟩
private def point68 : ℕ × Node := (49,node68)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass68 : run true 49 node68 = true := by
  apply cut_sound (refs := [point45, point50, point63, point65, point66, point67])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass45
    · exact pass50
    · exact pass63
    · exact pass65
    · exact pass66
    · exact pass67
  · decide +kernel

private def node69 : Node := ⟨[127, 1471, 8191, 131071, 260045791, 387361657],[],5192296860482972031200753614857383,113,387361658⟩
private def point69 : ℕ × Node := (44,node69)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass69 : run true 44 node69 = true := by decide +kernel

private def node70 : Node := ⟨[71, 8191, 73727, 131071, 260045791, 445865983, 2147483647, 4261412863],[],1532495540886752454520049979448861272591349711356302297,181,4261412864⟩
private def point70 : ℕ × Node := (42,node70)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass70 : run true 42 node70 = true := by decide +kernel

private def node71 : Node := ⟨[71, 127, 8191, 73727, 131071, 445865983, 2147483647, 8321465311],[],1461501637518131427079799429286021911141211350873,161,8321465312⟩
private def point71 : ℕ × Node := (42,node71)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass71 : run true 42 node71 = true := by decide +kernel

private def node72 : Node := ⟨[71, 127, 8191, 73727, 131071, 260045791, 445865983],[],21267647947742465244092936314026842279,125,445865984⟩
private def point72 : ℕ × Node := (44,node72)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass72 : run true 44 node72 = true := by
  apply cut_sound (refs := [point70, point71])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass70
    · exact pass71
  · decide +kernel

private def node73 : Node := ⟨[37, 8191, 73727, 260045791, 590938111, 1542443527, 2147483647],[],2923003275101887227556706926082237907735850947997,162,2147483648⟩
private def point73 : ℕ × Node := (42,node73)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass73 : run true 42 node73 = true := by decide +kernel

private def node74 : Node := ⟨[37, 260045791, 590938111, 2147205121, 2147483647, 6940954687],[],46768052403432068708780282823854371064195156466821,166,6940954688⟩
private def point74 : ℕ × Node := (41,node74)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass74 : run true 41 node74 = true := by decide +kernel

private def node75 : Node := ⟨[37, 1471, 73727, 260045791, 590938111, 2147205121],[],340282367192762654754088369034212299013,129,2147205122⟩
private def point75 : ℕ × Node := (43,node75)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass75 : run true 43 node75 = true := by
  apply cut_sound (refs := [point74])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass74
  · decide +kernel

private def node76 : Node := ⟨[37, 1471, 8191, 73727, 131071, 260045791, 590938111],[],170141183675619767120119539904657027333,128,590938112⟩
private def point76 : ℕ × Node := (44,node76)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass76 : run true 44 node76 = true := by
  apply cut_sound (refs := [point73, point75])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass73
    · exact pass75
  · decide +kernel

private def node77 : Node := ⟨[37, 71, 127, 1471, 8191, 73727, 131071, 260045791],[],2596148436943616655860122535438051,112,260045792⟩
private def point77 : ℕ × Node := (45,node77)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass77 : run true 45 node77 = true := by
  apply cut_sound (refs := [point69, point72, point76])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass69
    · exact pass72
    · exact pass76
  · decide +kernel

private def node78 : Node := ⟨[37, 71, 127, 1471, 8191, 73727, 131071, 8126431],[],81129638966470146191668341349091,107,8126432⟩
private def point78 : ℕ × Node := (46,node78)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass78 : run true 46 node78 = true := by
  apply cut_sound (refs := [point77])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass77
  · decide +kernel

private def node79 : Node := ⟨[37, 127, 1471, 8191, 131071, 253951, 10469233],[],5070602575034914516743972565739,103,10469234⟩
private def point79 : ℕ × Node := (46,node79)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass79 : run true 46 node79 = true := by decide +kernel

private def node80 : Node := ⟨[37, 71, 127, 8191, 73727, 131071, 253951, 24100861],[],41538375091780500559311843090473801,116,24100862⟩
private def point80 : ℕ × Node := (45,node80)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass80 : run true 45 node80 = true := by decide +kernel

private def node81 : Node := ⟨[37, 71, 127, 8191, 73727, 12050431, 32505727, 67108351],[],1361129469327753924918756654997056828227,131,67108352⟩
private def point81 : ℕ × Node := (44,node81)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass81 : run true 44 node81 = true := by decide +kernel

private def node82 : Node := ⟨[71, 127, 1471, 8191, 18792373, 18874111, 67108351],[],664614003714813852603847953540564877,120,67108352⟩
private def point82 : ℕ × Node := (44,node82)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass82 : run true 44 node82 = true := by decide +kernel

private def node83 : Node := ⟨[71, 127, 1471, 8191, 73727, 131071, 18792373],[],5070602789546256548699798601869,103,18792374⟩
private def point83 : ℕ × Node := (46,node83)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass83 : run true 46 node83 = true := by
  apply cut_sound (refs := [point82])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass82
  · decide +kernel

private def node84 : Node := ⟨[37, 71, 127, 131071, 253951, 18874111, 24097921],[],1298074260556332962298989101403203,111,24097922⟩
private def point84 : ℕ × Node := (45,node84)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass84 : run true 45 node84 = true := by decide +kernel

private def node85 : Node := ⟨[37, 71, 127, 1471, 8191, 131071, 18874111, 32505727],[],83076753567313429656968211896397571,117,32505728⟩
private def point85 : ℕ × Node := (45,node85)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass85 : run true 45 node85 = true := by decide +kernel

private def node86 : Node := ⟨[37, 71, 127, 1471, 8191, 73727, 131071, 253951],[],2535301529684317764529147783811,102,253952⟩
private def point86 : ℕ × Node := (47,node86)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass86 : run true 47 node86 = true := by
  apply cut_sound (refs := [point78, point79, point80, point81, point83, point84, point85])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass78
    · exact pass79
    · exact pass80
    · exact pass81
    · exact pass83
    · exact pass84
    · exact pass85
  · decide +kernel

private def node87 : Node := ⟨[37, 31, 127, 73727, 262111, 4194271, 106947583],[],324518555175937517853256892333893,109,106947584⟩
private def point87 : ℕ × Node := (45,node87)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass87 : run true 45 node87 = true := by decide +kernel

private def node88 : Node := ⟨[37, 71, 127, 1471, 262111, 4194271, 146274367],[],20282409749484189073686173778301,105,146274368⟩
private def point88 : ℕ × Node := (45,node88)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass88 : run true 45 node88 = true := by decide +kernel

private def node89 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 262111, 4194271],[],316912654502253597466639363811,99,4194272⟩
private def point89 : ℕ × Node := (46,node89)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass89 : run true 46 node89 = true := by
  apply cut_sound (refs := [point87, point88])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass87
    · exact pass88
  · decide +kernel

private def node90 : Node := ⟨[37, 71, 127, 262111, 5836927, 18874111, 67108351],[],166153501672999975371478856527787101,118,67108352⟩
private def point90 : ℕ × Node := (44,node90)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass90 : run true 44 node90 = true := by decide +kernel

private def node91 : Node := ⟨[37, 31, 262111, 5978143, 18874111, 37224163],[],324518555386190819221046598293231,109,37224164⟩
private def point91 : ℕ × Node := (44,node91)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass91 : run true 44 node91 = true := by decide +kernel

private def node92 : Node := ⟨[37, 31, 71, 262111, 5978143, 18874111, 67108351],[],41538375586355825314264593702184477,116,67108352⟩
private def point92 : ℕ × Node := (44,node92)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass92 : run true 44 node92 = true := by decide +kernel

private def node93 : Node := ⟨[37, 31, 71, 73727, 131071, 262111, 5978143],[],316912677048819864018181943069,99,5978144⟩
private def point93 : ℕ × Node := (46,node93)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass93 : run true 46 node93 = true := by
  apply cut_sound (refs := [point91, point92])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass91
    · exact pass92
  · decide +kernel

private def node94 : Node := ⟨[37, 71, 127, 73727, 262111, 8126401, 24100861],[],324518555253248070659608187957801,109,24100862⟩
private def point94 : ℕ × Node := (44,node94)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass94 : run true 44 node94 = true := by decide +kernel

private def node95 : Node := ⟨[37, 71, 127, 1471, 262111, 16252801, 18874111],[],10141204952735229115846237441123,104,18874112⟩
private def point95 : ℕ × Node := (44,node95)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass95 : run true 44 node95 = true := by decide +kernel

private def node96 : Node := ⟨[37, 31, 73727, 131071, 262111, 9233407, 12050431],[],83076754817534165213919879493557541,117,12050432⟩
private def point96 : ℕ × Node := (45,node96)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass96 : run true 45 node96 = true := by decide +kernel

private def node97 : Node := ⟨[37, 31, 127, 131071, 262111, 10469233, 24100861],[],324518564189749420212181812984449,109,24100862⟩
private def point97 : ℕ × Node := (44,node97)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass97 : run true 44 node97 = true := by decide +kernel

private def node98 : Node := ⟨[37, 31, 127, 1471, 131071, 262111, 10469233],[],19807043736865724304709256939,95,10469234⟩
private def point98 : ℕ × Node := (46,node98)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass98 : run true 46 node98 = true := by
  apply cut_sound (refs := [point97])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass97
  · decide +kernel

private def node99 : Node := ⟨[37, 131071, 262111, 12050431, 17889727, 18874111],[],1329228076311923145151183662679556603,121,18874112⟩
private def point99 : ℕ × Node := (44,node99)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass99 : run true 44 node99 = true := by decide +kernel

private def node100 : Node := ⟨[71, 127, 18874111, 19396213, 24100861, 67108351, 260046847],[],356811924847904988560748153764514622159878439,149,260046848⟩
private def point100 : ℕ × Node := (41,node100)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass100 : run true 41 node100 = true := by decide +kernel

private def node101 : Node := ⟨[31, 71, 127, 18874111, 19396213, 24100861, 67108351],[],42535296227933325587997584014929253447,126,67108352⟩
private def point101 : ℕ × Node := (42,node101)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass101 : run true 42 node101 = true := by
  apply cut_sound (refs := [point100])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass100
  · decide +kernel

private def node102 : Node := ⟨[37, 31, 71, 127, 131071, 262111, 18874111, 24100861],[],41538377983137336705391481823160393,116,24100862⟩
private def point102 : ℕ × Node := (44,node102)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass102 : run true 44 node102 = true := by decide +kernel

private def node103 : Node := ⟨[37, 31, 71, 127, 73727, 131071, 262111, 12050431],[],81129652163032082061791010987971,107,12050432⟩
private def point103 : ℕ × Node := (46,node103)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass103 : run true 46 node103 = true := by
  apply cut_sound (refs := [point99, point101, point102])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass99
    · exact pass101
    · exact pass102
  · decide +kernel

private def node104 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 131071, 262111],[],9903522814397276969835732611,94,262112⟩
private def point104 : ℕ × Node := (47,node104)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass104 : run true 47 node104 = true := by
  apply cut_sound (refs := [point89, point90, point93, point94, point95, point96, point98, point103])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass89
    · exact pass90
    · exact pass93
    · exact pass94
    · exact pass95
    · exact pass96
    · exact pass98
    · exact pass103
  · decide +kernel

private def node105 : Node := ⟨[37, 31, 127, 73727, 417763, 2096893, 4194271],[],10141204850613731648817916558099,104,4194272⟩
private def point105 : ℕ × Node := (44,node105)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass105 : run true 44 node105 = true := by decide +kernel

private def node106 : Node := ⟨[37, 127, 417763, 2096893, 16252801, 18874111],[],324518555496859058108638894223507,109,18874112⟩
private def point106 : ℕ × Node := (42,node106)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass106 : run true 42 node106 = true := by decide +kernel

private def node107 : Node := ⟨[37, 31, 127, 73727, 1048447, 3342103, 4194271],[],40564826610141888122667318000301,106,4194272⟩
private def point107 : ℕ × Node := (44,node107)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass107 : run true 44 node107 = true := by decide +kernel

private def node108 : Node := ⟨[37, 31, 127, 73727, 131071, 417763, 1048447],[],158456439137283558870337474321,98,1048448⟩
private def point108 : ℕ × Node := (46,node108)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass108 : run true 46 node108 = true := by
  apply cut_sound (refs := [point105, point106, point107])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass105
    · exact pass106
    · exact pass107
  · decide +kernel

private def node109 : Node := ⟨[71, 127, 8191, 73727, 587263, 16777183, 24100861, 33554167],[],11150372656679168882319942784080667301077859,144,33554168⟩
private def point109 : ℕ × Node := (41,node109)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass109 : run true 41 node109 = true := by decide +kernel

private def node110 : Node := ⟨[71, 127, 8191, 524287, 587263, 18874111, 24100861, 33554167],[],89202981844147425360512047803498656843261443,147,33554168⟩
private def point110 : ℕ × Node := (41,node110)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass110 : run true 41 node110 = true := by decide +kernel

private def node111 : Node := ⟨[71, 127, 1471, 8191, 73727, 524287, 587263, 4194271],[],2658456573860133569307476173670800793,122,4194272⟩
private def point111 : ℕ × Node := (45,node111)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass111 : run true 45 node111 = true := by
  apply cut_sound (refs := [point109, point110])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass109
    · exact pass110
  · decide +kernel

private def node112 : Node := ⟨[71, 127, 1471, 8191, 73727, 131071, 524287, 587263],[],83076787740329980361950911030595193,117,587264⟩
private def point112 : ℕ × Node := (46,node112)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass112 : run true 46 node112 = true := by
  apply cut_sound (refs := [point111])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass111
  · decide +kernel

private def node113 : Node := ⟨[31, 127, 1471, 73727, 4194271, 77585077, 1191178927],[],42535295892765414199718450823745398277,126,1191178928⟩
private def point113 : ℕ × Node := (42,node113)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass113 : run true 42 node113 = true := by decide +kernel

private def node114 : Node := ⟨[31, 71, 127, 1471, 73727, 4194271, 77585077, 2147477503, 2147483647],[],11692013105173522529486274039946519645302893438861,164,2147483648⟩
private def point114 : ℕ × Node := (41,node114)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass114 : run true 41 node114 = true := by decide +kernel

private def node115 : Node := ⟨[31, 71, 127, 1471, 73727, 1048573, 4194271, 77585077, 2147483647],[],5708990776668972647817773590380118614930230951,153,2147483648⟩
private def point115 : ℕ × Node := (42,node115)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass115 : run true 42 node115 = true := by decide +kernel

private def node116 : Node := ⟨[31, 71, 127, 1471, 73727, 1048573, 4194271, 77585077],[],2658455995529624001750442009479999833,122,77585078⟩
private def point116 : ℕ × Node := (43,node116)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass116 : run true 43 node116 = true := by
  apply cut_sound (refs := [point113, point114, point115])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass113
    · exact pass114
    · exact pass115
  · decide +kernel

private def node117 : Node := ⟨[37, 73727, 1048447, 4194271, 106947583, 260046847, 2147477503, 2147483647, 4261412863],[],1684996666725157361907800123602488413892974800971537775597955190853,221,4261412864⟩
private def point117 : ℕ × Node := (39,node117)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass117 : run true 39 node117 = true := by decide +kernel

private def node118 : Node := ⟨[37, 127, 73727, 1048447, 4194271, 106947583, 260046847, 2147477503],[],23384026214062812215952582105608544165093154099771,165,2147477504⟩
private def point118 : ℕ × Node := (41,node118)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass118 : run true 41 node118 = true := by
  apply cut_sound (refs := [point117])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass117
  · decide +kernel

private def node119 : Node := ⟨[37, 127, 73727, 1048447, 1048573, 4194271, 106947583, 260046847],[],11417981555152284728599574473038969936452099761,154,260046848⟩
private def point119 : ℕ × Node := (42,node119)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass119 : run true 42 node119 = true := by
  apply cut_sound (refs := [point118])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass118
  · decide +kernel

private def node120 : Node := ⟨[37, 31, 127, 73727, 1048447, 1048573, 4194271, 106947583],[],1361129474527798549261344470999135275153,131,106947584⟩
private def point120 : ℕ × Node := (43,node120)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass120 : run true 43 node120 = true := by
  apply cut_sound (refs := [point119])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass119
  · decide +kernel

private def node121 : Node := ⟨[71, 1471, 1048447, 1048573, 4194271, 146274367, 153976831],[],2787593152736703792049163077708801616405749,142,153976832⟩
private def point121 : ℕ × Node := (42,node121)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass121 : run true 42 node121 = true := by decide +kernel

private def node122 : Node := ⟨[37, 127, 1471, 1048573, 4194271, 146274367, 297758947],[],340282368344576342130914606906331656051,129,297758948⟩
private def point122 : ℕ × Node := (42,node122)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass122 : run true 42 node122 = true := by decide +kernel

private def node123 : Node := ⟨[37, 71, 127, 1471, 1048447, 1048573, 4194271, 146274367],[],85070592371846976892510648580328678121,127,146274368⟩
private def point123 : ℕ × Node := (43,node123)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass123 : run true 43 node123 = true := by
  apply cut_sound (refs := [point121, point122])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass121
    · exact pass122
  · decide +kernel

private def node124 : Node := ⟨[31, 71, 1471, 73727, 1048447, 1048573, 4194271, 153976831],[],43556143309281165952806126538475065285739,136,153976832⟩
private def point124 : ℕ × Node := (43,node124)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass124 : run true 43 node124 = true := by decide +kernel

private def node125 : Node := ⟨[37, 71, 127, 1471, 73727, 1048447, 1048573, 4194271, 260046847],[],11150372716713567704841615331677603776543447,144,260046848⟩
private def point125 : ℕ × Node := (43,node125)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass125 : run true 43 node125 = true := by decide +kernel

private def node126 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 1048447, 1048573, 4194271],[],1329228014897333474879970666523811831,121,4194272⟩
private def point126 : ℕ × Node := (44,node126)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass126 : run true 44 node126 = true := by
  apply cut_sound (refs := [point116, point120, point123, point124, point125])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass116
    · exact pass120
    · exact pass123
    · exact pass124
    · exact pass125
  · decide +kernel

private def node127 : Node := ⟨[37, 1471, 73727, 1048447, 1048573, 4472431, 67108351],[],340282371788921012856512060990055217183,129,67108352⟩
private def point127 : ℕ × Node := (43,node127)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass127 : run true 43 node127 = true := by decide +kernel

private def node128 : Node := ⟨[37, 127, 1048447, 5836927, 18874111, 37224163, 2147477503],[],11150372612238097418449764905233988887394993,144,2147477504⟩
private def point128 : ℕ × Node := (41,node128)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass128 : run true 41 node128 = true := by decide +kernel

private def node129 : Node := ⟨[37, 127, 1048447, 1048573, 5836927, 18874111, 37224163],[],5444517879604691963264830223451202054163,133,37224164⟩
private def point129 : ℕ × Node := (42,node129)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass129 : run true 42 node129 = true := by
  apply cut_sound (refs := [point128])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass128
  · decide +kernel

private def node130 : Node := ⟨[71, 1048447, 1048573, 5836927, 18874111, 67108351, 153976831],[],22835963245376217130280348260717133042370036949,155,153976832⟩
private def point130 : ℕ × Node := (41,node130)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass130 : run true 41 node130 = true := by decide +kernel

private def node131 : Node := ⟨[37, 71, 127, 1048447, 1048573, 5836927, 18874111, 67108351],[],696898296926391765363630301477693148302921,140,67108352⟩
private def point131 : ℕ × Node := (42,node131)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass131 : run true 42 node131 = true := by
  apply cut_sound (refs := [point130])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass130
  · decide +kernel

private def node132 : Node := ⟨[37, 31, 1048447, 1048573, 5978143, 297793303, 603971551],[],348449143957840429845349075912836540117671,139,603971552⟩
private def point132 : ℕ × Node := (40,node132)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass132 : run true 40 node132 = true := by decide +kernel

private def node133 : Node := ⟨[37, 31, 1048447, 18874111, 297793303, 765202303, 2147477503],[],2854495386969225323128163041771492447422178061,152,2147477504⟩
private def point133 : ℕ × Node := (39,node133)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass133 : run true 39 node133 = true := by decide +kernel

private def node134 : Node := ⟨[37, 31, 1048447, 1048573, 18874111, 297793303, 765202303],[],1393796576317606017197222906227325050618151,141,765202304⟩
private def point134 : ℕ × Node := (40,node134)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass134 : run true 40 node134 = true := by
  apply cut_sound (refs := [point133])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass133
  · decide +kernel

private def node135 : Node := ⟨[37, 31, 1048447, 1048573, 5978143, 18874111, 37224163],[],1361129475409664812511903777290714925651,131,37224164⟩
private def point135 : ℕ × Node := (42,node135)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass135 : run true 42 node135 = true := by
  apply cut_sound (refs := [point132, point134])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass132
    · exact pass134
  · decide +kernel

private def node136 : Node := ⟨[37, 71, 1048573, 18874111, 65003713, 67108351, 765202303],[],44601490439366564628957004522943195167419913,146,765202304⟩
private def point136 : ℕ × Node := (40,node136)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass136 : run true 40 node136 = true := by decide +kernel

private def node137 : Node := ⟨[37, 71, 1048573, 5978143, 18874111, 65003713, 67108351],[],348449144512919941866205954021810101096553,139,67108352⟩
private def point137 : ℕ × Node := (41,node137)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass137 : run true 41 node137 = true := by
  apply cut_sound (refs := [point136])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass136
  · decide +kernel

private def node138 : Node := ⟨[31, 71, 1048573, 5978143, 18874111, 67108351, 77585077],[],348449145382182081980737586756529018232231,139,77585078⟩
private def point138 : ℕ × Node := (41,node138)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass138 : run true 41 node138 = true := by decide +kernel

private def node139 : Node := ⟨[71, 1048447, 1048573, 5978143, 18874111, 67108351, 150339583],[],22835963334205283097066943623036029579095391413,155,150339584⟩
private def point139 : ℕ × Node := (41,node139)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass139 : run true 41 node139 = true := by decide +kernel

private def node140 : Node := ⟨[37, 71, 1048447, 1048573, 5978143, 18874111, 67108351, 260046847],[],1461501657490326891787255952230486193375780914729,161,260046848⟩
private def point140 : ℕ × Node := (41,node140)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass140 : run true 41 node140 = true := by decide +kernel

private def node141 : Node := ⟨[37, 31, 71, 131071, 1048447, 1048573, 5978143, 18874111],[],340282377993853952914752966763074350857,129,18874112⟩
private def point141 : ℕ × Node := (43,node141)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass141 : run true 43 node141 = true := by
  apply cut_sound (refs := [point135, point137, point138, point139, point140])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass135
    · exact pass137
    · exact pass138
    · exact pass139
    · exact pass140
  · decide +kernel

private def node142 : Node := ⟨[37, 127, 73727, 1048573, 8126401, 24100861, 297758947],[],5444517881123265035598173968725064460551,133,297758948⟩
private def point142 : ℕ × Node := (41,node142)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass142 : run true 41 node142 = true := by decide +kernel

private def node143 : Node := ⟨[37, 71, 127, 73727, 1048447, 1048573, 8126401, 24100861],[],1361129474852062510253381934186313547621,131,24100862⟩
private def point143 : ℕ × Node := (42,node143)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass143 : run true 42 node143 = true := by
  apply cut_sound (refs := [point142])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass142
  · decide +kernel

private def node144 : Node := ⟨[71, 127, 1471, 1048573, 16252801, 18874111, 77585077],[],85070591929619434524350658641697284569,127,77585078⟩
private def point144 : ℕ × Node := (41,node144)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass144 : run true 41 node144 = true := by decide +kernel

private def node145 : Node := ⟨[37, 71, 127, 1471, 1048447, 1048573, 16252801, 18874111],[],42535296513050404898661367250221700983,126,18874112⟩
private def point145 : ℕ × Node := (42,node145)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass145 : run true 42 node145 = true := by
  apply cut_sound (refs := [point144])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass144
  · decide +kernel

private def node146 : Node := ⟨[37, 31, 131071, 1048447, 1048573, 9233407, 12050431, 18874111],[],89202981554972667625124031638188751688639473,147,18874112⟩
private def point146 : ℕ × Node := (42,node146)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass146 : run true 42 node146 = true := by decide +kernel

private def node147 : Node := ⟨[37, 31, 73727, 1048447, 1048573, 9233407, 24100861, 67108351],[],356811925002826168353435736493295833453084371,149,67108352⟩
private def point147 : ℕ × Node := (41,node147)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass147 : run true 41 node147 = true := by decide +kernel

private def node148 : Node := ⟨[37, 31, 73727, 131071, 1048447, 1048573, 9233407, 12050431],[],348449165160863463502864822644560164754161,139,12050432⟩
private def point148 : ℕ × Node := (43,node148)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass148 : run true 43 node148 = true := by
  apply cut_sound (refs := [point146, point147])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass146
    · exact pass147
  · decide +kernel

private def node149 : Node := ⟨[37, 31, 1048447, 1048573, 10469233, 24100861, 33292033],[],2722258942899850763722871001716131968221,132,33292034⟩
private def point149 : ℕ × Node := (41,node149)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass149 : run true 41 node149 = true := by decide +kernel

private def node150 : Node := ⟨[37, 127, 1048573, 10469233, 24100861, 65003713, 536866807],[],11150372606585429956035859221988423820108837,144,536866808⟩
private def point150 : ℕ × Node := (39,node150)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass150 : run true 39 node150 = true := by decide +kernel

private def node151 : Node := ⟨[37, 127, 1048573, 10469233, 24100861, 65003713, 67108351],[],1393796578419347026189996896671218609454141,141,67108352⟩
private def point151 : ℕ × Node := (40,node151)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass151 : run true 40 node151 = true := by
  apply cut_sound (refs := [point150])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass150
  · decide +kernel

private def node152 : Node := ⟨[31, 127, 1048573, 10469233, 24100861, 67108351, 77585077],[],1393796581896395587565328228374462125765907,141,77585078⟩
private def point152 : ℕ × Node := (40,node152)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass152 : run true 40 node152 = true := by decide +kernel

private def node153 : Node := ⟨[37, 31, 127, 131071, 1048447, 1048573, 10469233, 24100861],[],1361129512334465879881648981405664289629,131,24100862⟩
private def point153 : ℕ × Node := (42,node153)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass153 : run true 42 node153 = true := by
  apply cut_sound (refs := [point149, point151, point152])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass149
    · exact pass151
    · exact pass152
  · decide +kernel

private def node154 : Node := ⟨[37, 31, 127, 1471, 131071, 1048447, 1048573, 10469233],[],83076762802955434218964444948573919,117,10469234⟩
private def point154 : ℕ × Node := (44,node154)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass154 : run true 44 node154 = true := by
  apply cut_sound (refs := [point153])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass153
  · decide +kernel

private def node155 : Node := ⟨[37, 1048447, 1048573, 17889727, 18874111, 24100861, 536866807],[],45671926288880806298966308961912697005281520501,156,536866808⟩
private def point155 : ℕ × Node := (39,node155)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass155 : run true 39 node155 = true := by decide +kernel

private def node156 : Node := ⟨[37, 131071, 1048447, 1048573, 17889727, 18874111, 24100861],[],11150372816045407259480307341755362255389453,144,24100862⟩
private def point156 : ℕ × Node := (41,node156)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass156 : run true 41 node156 = true := by
  apply cut_sound (refs := [point155])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass155
  · decide +kernel

private def node157 : Node := ⟨[37, 1048447, 1048573, 12050431, 18874111, 35779453, 67108351],[],5708990874062531435118289249473954332746295117,153,67108352⟩
private def point157 : ℕ × Node := (40,node157)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass157 : run true 40 node157 = true := by decide +kernel

private def node158 : Node := ⟨[37, 73727, 131071, 1048447, 1048573, 12050431, 17889727],[],21778073963820367073119050013313330543791,135,17889728⟩
private def point158 : ℕ × Node := (43,node158)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass158 : run true 43 node158 = true := by
  apply cut_sound (refs := [point156, point157])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass156
    · exact pass157
  · decide +kernel

private def node159 : Node := ⟨[37, 71, 131071, 1048447, 1048573, 18874111, 24100861, 32251903],[],1427247755980975317035641958010326670526521307,151,32251904⟩
private def point159 : ℕ × Node := (41,node159)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass159 : run true 41 node159 = true := by decide +kernel

private def node160 : Node := ⟨[37, 31, 71, 127, 131071, 1048447, 1048573, 18874111, 24100861],[],174224584989515186845542800643008758331653,138,24100862⟩
private def point160 : ℕ × Node := (42,node160)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass160 : run true 42 node160 = true := by
  apply cut_sound (refs := [point159])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass159
  · decide +kernel

private def node161 : Node := ⟨[37, 31, 71, 127, 73727, 131071, 1048447, 1048573, 12050431],[],340282424705799912253985133091826127191,129,12050432⟩
private def point161 : ℕ × Node := (44,node161)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass161 : run true 44 node161 = true := by
  apply cut_sound (refs := [point158, point160])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass158
    · exact pass160
  · decide +kernel

private def node162 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 131071, 1048447, 1048573],[],41538385369140047432794074400996631,116,1048574⟩
private def point162 : ℕ × Node := (45,node162)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass162 : run true 45 node162 = true := by
  apply cut_sound (refs := [point126, point127, point129, point131, point141, point143, point145, point148, point154, point161])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass126
    · exact pass127
    · exact pass129
    · exact pass131
    · exact pass141
    · exact pass143
    · exact pass145
    · exact pass148
    · exact pass154
    · exact pass161
  · decide +kernel

private def node163 : Node := ⟨[37, 31, 127, 73727, 524287, 1048447, 1163263, 4194271, 12050431],[],89202983061674528769205188364345835859513637,147,12050432⟩
private def point163 : ℕ × Node := (43,node163)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass163 : run true 43 node163 = true := by decide +kernel

private def node164 : Node := ⟨[37, 127, 1471, 73727, 1163263, 16777183, 33554167, 65003713],[],5575186319779502367253967768503115622462829,143,65003714⟩
private def point164 : ℕ × Node := (41,node164)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass164 : run true 41 node164 = true := by decide +kernel

private def node165 : Node := ⟨[31, 127, 1471, 73727, 1163263, 16777183, 33554167, 77585077],[],5575186333687696627977993413474705962989283,143,77585078⟩
private def point165 : ℕ × Node := (41,node165)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass165 : run true 41 node165 = true := by decide +kernel

private def node166 : Node := ⟨[127, 1471, 1048447, 16777183, 33554167, 86081461, 146274367],[],356811923370605991092655105067853789030376701,149,146274368⟩
private def point166 : ℕ × Node := (40,node166)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass166 : run true 40 node166 = true := by decide +kernel

private def node167 : Node := ⟨[37, 31, 127, 1471, 73727, 1048447, 16777183, 33554167, 148897663],[],356811927558632017557497395208787777788160781,149,148897664⟩
private def point167 : ℕ × Node := (41,node167)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass167 : run true 41 node167 = true := by decide +kernel

private def node168 : Node := ⟨[37, 31, 127, 1471, 73727, 1048447, 1163263, 16777183, 33554167],[],2787593202773350154192729622913961361187981,142,33554168⟩
private def point168 : ℕ × Node := (42,node168)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass168 : run true 42 node168 = true := by
  apply cut_sound (refs := [point164, point165, point166, point167])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass164
    · exact pass165
    · exact pass166
    · exact pass167
  · decide +kernel

private def node169 : Node := ⟨[37, 31, 127, 1471, 73727, 1048447, 1163263, 4194271, 16777183],[],348449160731344697800904855370987562658053,139,16777184⟩
private def point169 : ℕ × Node := (43,node169)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass169 : run true 43 node169 = true := by
  apply cut_sound (refs := [point168])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass168
  · decide +kernel

private def node170 : Node := ⟨[37, 127, 1471, 524287, 33554167, 65003713, 148897663, 603971551],[],182687705006905149174550512719642781052819663853,158,603971552⟩
private def point170 : ℕ × Node := (39,node170)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass170 : run true 39 node170 = true := by decide +kernel

private def node171 : Node := ⟨[37, 127, 1471, 524287, 1163263, 18874111, 33554167, 65003713],[],44601490853593055635519926493854923614333133,146,65003714⟩
private def point171 : ℕ × Node := (41,node171)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass171 : run true 41 node171 = true := by
  apply cut_sound (refs := [point170])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass170
  · decide +kernel

private def node172 : Node := ⟨[31, 127, 1471, 524287, 1163263, 18874111, 33554167, 77585077],[],44601490964858610458127514502200613603477891,146,77585078⟩
private def point172 : ℕ × Node := (41,node172)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass172 : run true 41 node172 = true := by decide +kernel

private def node173 : Node := ⟨[37, 31, 127, 1471, 524287, 1048447, 1163263, 18874111, 33554167],[],22300745769865321854133359605993339273696237,145,33554168⟩
private def point173 : ℕ × Node := (42,node173)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass173 : run true 42 node173 = true := by
  apply cut_sound (refs := [point171, point172])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass171
    · exact pass172
  · decide +kernel

private def node174 : Node := ⟨[37, 31, 127, 1471, 524287, 1048447, 1163263, 4194271, 18874111],[],2787593304310573210130884200701191274062181,142,18874112⟩
private def point174 : ℕ × Node := (43,node174)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass174 : run true 43 node174 = true := by
  apply cut_sound (refs := [point173])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass173
  · decide +kernel

private def node175 : Node := ⟨[37, 31, 127, 1471, 73727, 524287, 1048447, 1163263, 4194271],[],10889036921892937424354434466613909871717,134,4194272⟩
private def point175 : ℕ × Node := (44,node175)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass175 : run true 44 node175 = true := by
  apply cut_sound (refs := [point163, point169, point174])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass163
    · exact pass169
    · exact pass174
  · decide +kernel

private def node176 : Node := ⟨[37, 127, 73727, 131071, 1048447, 1163263, 5836927, 16777183],[],1393796736445533075375795509574756546054331,141,16777184⟩
private def point176 : ℕ × Node := (43,node176)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass176 : run true 43 node176 = true := by decide +kernel

private def node177 : Node := ⟨[37, 31, 73727, 131071, 1048447, 1163263, 5978143, 16777183],[],348449185521557336336188212780253803432187,139,16777184⟩
private def point177 : ℕ × Node := (43,node177)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass177 : run true 43 node177 = true := by decide +kernel

private def node178 : Node := ⟨[37, 31, 73727, 131071, 524287, 1048447, 1163263, 5978143],[],10889037696587128554042183930038846559643,134,5978144⟩
private def point178 : ℕ × Node := (44,node178)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass178 : run true 44 node178 = true := by
  apply cut_sound (refs := [point177])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass177
  · decide +kernel

private def node179 : Node := ⟨[37, 127, 73727, 524287, 1048447, 1163263, 12050431, 16252801],[],11150373483010568639281371635747815219958437,144,16252802⟩
private def point179 : ℕ × Node := (42,node179)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass179 : run true 42 node179 = true := by decide +kernel

private def node180 : Node := ⟨[37, 127, 73727, 524287, 1048447, 1163263, 8126401, 12050431],[],5575187084534571487143956155133670888561637,143,12050432⟩
private def point180 : ℕ × Node := (43,node180)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass180 : run true 43 node180 = true := by
  apply cut_sound (refs := [point179])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass179
  · decide +kernel

private def node181 : Node := ⟨[37, 127, 1471, 73727, 524287, 1048447, 1163263, 8126401],[],680564886131488131635188774924451239717,130,8126402⟩
private def point181 : ℕ × Node := (44,node181)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass181 : run true 44 node181 = true := by
  apply cut_sound (refs := [point180])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass180
  · decide +kernel

private def node182 : Node := ⟨[37, 31, 127, 131071, 1048447, 1163263, 16777183, 18874111, 24100861],[],45671931179581992628966891557353270653649904239,156,24100862⟩
private def point182 : ℕ × Node := (41,node182)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass182 : run true 41 node182 = true := by decide +kernel

private def node183 : Node := ⟨[37, 31, 127, 73727, 131071, 1048447, 1163263, 12050431, 16777183],[],89202999012566805970684318752907777688637733,147,16777184⟩
private def point183 : ℕ × Node := (43,node183)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass183 : run true 43 node183 = true := by
  apply cut_sound (refs := [point182])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass182
  · decide +kernel

private def node184 : Node := ⟨[37, 31, 127, 131071, 524287, 1048447, 1163263, 18874111, 24100861],[],1427247934432705667540442556651499492566192271,151,24100862⟩
private def point184 : ℕ × Node := (42,node184)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass184 : run true 42 node184 = true := by decide +kernel

private def node185 : Node := ⟨[37, 31, 127, 73727, 131071, 524287, 1048447, 1163263, 12050431],[],2787593885296572911075248414826598722863237,142,12050432⟩
private def point185 : ℕ × Node := (44,node185)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass185 : run true 44 node185 = true := by
  apply cut_sound (refs := [point183, point184])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass183
    · exact pass184
  · decide +kernel

private def node186 : Node := ⟨[37, 31, 127, 1471, 73727, 131071, 524287, 1048447, 1163263],[],340282484939439821877880585201469285317,129,1163264⟩
private def point186 : ℕ × Node := (45,node186)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass186 : run true 45 node186 = true := by
  apply cut_sound (refs := [point175, point176, point178, point181, point185])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass175
    · exact pass176
    · exact pass178
    · exact pass181
    · exact pass185
  · decide +kernel

private def node187 : Node := ⟨[127, 1471, 73727, 524287, 1048447, 1302991, 4194271],[],10633826099323182984206292587009391727,124,4194272⟩
private def point187 : ℕ × Node := (44,node187)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass187 : run true 44 node187 = true := by decide +kernel

private def node188 : Node := ⟨[31, 127, 73727, 524287, 2096893, 2690047, 4194271, 12050431],[],11150373005518054988694224162319246067028611,144,12050432⟩
private def point188 : ℕ × Node := (42,node188)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass188 : run true 42 node188 = true := by decide +kernel

private def node189 : Node := ⟨[31, 127, 1471, 73727, 2096893, 2690047, 4194271, 16777183],[],43556145571139734739917098048859704535459,136,16777184⟩
private def point189 : ℕ × Node := (42,node189)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass189 : run true 42 node189 = true := by decide +kernel

private def node190 : Node := ⟨[31, 127, 1471, 524287, 2096893, 2690047, 4194271, 18874111],[],348449166876594856799039821397899825816643,139,18874112⟩
private def point190 : ℕ × Node := (42,node190)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass190 : run true 42 node190 = true := by decide +kernel

private def node191 : Node := ⟨[31, 127, 131071, 524287, 2096893, 5380093, 12050431, 18874111],[],178405968011114804137575973973203321884530537,148,18874112⟩
private def point191 : ℕ × Node := (41,node191)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass191 : run true 41 node191 = true := by decide +kernel

private def node192 : Node := ⟨[31, 127, 73727, 131071, 524287, 2096893, 5380093, 12050431],[],696898349466921179209503633475630259490409,140,12050432⟩
private def point192 : ℕ × Node := (42,node192)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass192 : run true 42 node192 = true := by
  apply cut_sound (refs := [point191])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass191
  · decide +kernel

private def node193 : Node := ⟨[31, 127, 1471, 73727, 131071, 524287, 2096893, 5380093],[],85070606359709545211883279929377804969,127,5380094⟩
private def point193 : ℕ × Node := (43,node193)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass193 : run true 43 node193 = true := by
  apply cut_sound (refs := [point192])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass192
  · decide +kernel

private def node194 : Node := ⟨[31, 127, 73727, 131071, 524287, 2096893, 2690047, 12050431],[],348449239499845619279998992716337571237411,139,12050432⟩
private def point194 : ℕ × Node := (43,node194)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass194 : run true 43 node194 = true := by decide +kernel

private def node195 : Node := ⟨[31, 127, 1471, 73727, 131071, 524287, 2096893, 2690047],[],42535311085908288754226178157920871651,126,2690048⟩
private def point195 : ℕ × Node := (44,node195)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass195 : run true 44 node195 = true := by
  apply cut_sound (refs := [point188, point189, point190, point193, point194])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass188
    · exact pass189
    · exact pass190
    · exact pass193
    · exact pass194
  · decide +kernel

private def node196 : Node := ⟨[71, 127, 73727, 131071, 524287, 2096893, 3374473],[],83076785728498013732242171638820739,117,3374474⟩
private def point196 : ℕ × Node := (44,node196)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass196 : run true 44 node196 = true := by decide +kernel

private def node197 : Node := ⟨[37, 1471, 73727, 524287, 2096893, 4194271, 4472431],[],21267653623084676985341036636970161023,125,4472432⟩
private def point197 : ℕ × Node := (43,node197)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass197 : run true 43 node197 = true := by decide +kernel

private def node198 : Node := ⟨[37, 31, 71, 127, 73727, 524287, 2096893, 4194271, 12050431],[],10889040186099324827893240108597604212151,134,12050432⟩
private def point198 : ℕ × Node := (43,node198)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass198 : run true 43 node198 = true := by decide +kernel

private def node199 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 524287, 2096893, 4194271],[],1329228648647679640822054928968687991,121,4194272⟩
private def point199 : ℕ × Node := (44,node199)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass199 : run true 44 node199 = true := by
  apply cut_sound (refs := [point197, point198])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass197
    · exact pass198
  · decide +kernel

private def node200 : Node := ⟨[37, 71, 127, 1471, 73727, 524287, 2096893, 8126401],[],83076800124612008055873295224151991,117,8126402⟩
private def point200 : ℕ × Node := (44,node200)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass200 : run true 44 node200 = true := by decide +kernel

private def node201 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 131071, 524287, 2096893],[],41538405173843086963667240766000791,116,2096894⟩
private def point201 : ℕ × Node := (45,node201)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass201 : run true 45 node201 = true := by
  apply cut_sound (refs := [point195, point196, point199, point200])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass195
    · exact pass196
    · exact pass199
    · exact pass200
  · decide +kernel

private def node202 : Node := ⟨[31, 127, 73727, 524287, 1048447, 4194271, 5380093, 12050431],[],11150376250562140789604606145808687150014211,144,12050432⟩
private def point202 : ℕ × Node := (42,node202)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass202 : run true 42 node202 = true := by decide +kernel

private def node203 : Node := ⟨[31, 127, 1471, 73727, 524287, 1048447, 4194271, 5380093],[],1361130026351498058576359272169151360451,131,5380094⟩
private def point203 : ℕ × Node := (43,node203)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass203 : run true 43 node203 = true := by
  apply cut_sound (refs := [point202])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass202
  · decide +kernel

private def node204 : Node := ⟨[31, 127, 1471, 73727, 524287, 1048447, 2690047, 4194271],[],680565139672635454067273471113010334529,130,4194272⟩
private def point204 : ℕ × Node := (44,node204)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass204 : run true 44 node204 = true := by
  apply cut_sound (refs := [point203])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass203
  · decide +kernel

private def node205 : Node := ⟨[31, 127, 1471, 73727, 131071, 524287, 1048447, 5380093],[],42535323464773068320016037629061841251,126,5380094⟩
private def point205 : ℕ × Node := (44,node205)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass205 : run true 44 node205 = true := by decide +kernel

private def node206 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 131071, 524287, 1048447],[],20769212491672328057652931064861789,115,1048448⟩
private def point206 : ℕ × Node := (46,node206)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass206 : run true 46 node206 = true := by
  apply cut_sound (refs := [point162, point186, point187, point201, point204, point205])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass162
    · exact pass186
    · exact pass187
    · exact pass201
    · exact pass204
    · exact pass205
  · decide +kernel

private def node207 : Node := ⟨[37, 31, 127, 8191, 73727, 1048573, 1163263, 4194271, 12050431],[],1393796610498408448693648237749938531982319,141,12050432⟩
private def point207 : ℕ × Node := (43,node207)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass207 : run true 43 node207 = true := by decide +kernel

private def node208 : Node := ⟨[31, 127, 1048573, 4194271, 24097921, 86081461, 603971551],[],5575186303907354400391486690443319622381057,143,603971552⟩
private def point208 : ℕ × Node := (40,node208)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass208 : run true 40 node208 = true := by decide +kernel

private def node209 : Node := ⟨[37, 31, 127, 1048573, 4194271, 18874111, 24097921, 148897663],[],11150372680923109947382577789188623922537967,144,148897664⟩
private def point209 : ℕ × Node := (41,node209)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass209 : run true 41 node209 = true := by decide +kernel

private def node210 : Node := ⟨[37, 31, 127, 1048573, 1163263, 4194271, 18874111, 24097921],[],87112287154759840970251491366825053728367,137,24097922⟩
private def point210 : ℕ × Node := (42,node210)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass210 : run true 42 node210 = true := by
  apply cut_sound (refs := [point208, point209])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass208
    · exact pass209
  · decide +kernel

private def node211 : Node := ⟨[37, 31, 127, 1471, 8191, 1048573, 18874111, 33554167, 148897663],[],44601491245297847392528230963867588339915719,146,148897664⟩
private def point211 : ℕ × Node := (41,node211)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass211 : run true 41 node211 = true := by decide +kernel

private def node212 : Node := ⟨[37, 31, 127, 1471, 8191, 1048573, 1163263, 18874111, 33554167],[],348449152694081638147501129925199043688519,139,33554168⟩
private def point212 : ℕ × Node := (42,node212)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass212 : run true 42 node212 = true := by
  apply cut_sound (refs := [point211])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass211
  · decide +kernel

private def node213 : Node := ⟨[37, 31, 127, 1471, 8191, 1048573, 1163263, 4194271, 18874111],[],43556145384844704579152798271299493686447,136,18874112⟩
private def point213 : ℕ × Node := (43,node213)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass213 : run true 43 node213 = true := by
  apply cut_sound (refs := [point210, point212])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass210
    · exact pass212
  · decide +kernel

private def node214 : Node := ⟨[37, 31, 127, 73727, 1048573, 1163263, 4194271, 24097921],[],340282389727334908394558647239168548719,129,24097922⟩
private def point214 : ℕ × Node := (43,node214)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass214 : run true 43 node214 = true := by decide +kernel

private def node215 : Node := ⟨[37, 31, 127, 1471, 8191, 73727, 1048573, 1163263, 4194271],[],170141201924077141143611922074003791279,128,4194272⟩
private def point215 : ℕ × Node := (44,node215)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass215 : run true 44 node215 = true := by
  apply cut_sound (refs := [point207, point213, point214])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass207
    · exact pass213
    · exact pass214
  · decide +kernel

private def node216 : Node := ⟨[37, 8191, 1048573, 1163263, 5978143, 8126401, 18874111],[],87112286247578856862233545243569271044913,137,18874112⟩
private def point216 : ℕ × Node := (42,node216)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass216 : run true 42 node216 = true := by decide +kernel

private def node217 : Node := ⟨[37, 127, 8191, 73727, 1048573, 1163263, 8126401, 12050431],[],87112298205836676680601458304860392758319,137,12050432⟩
private def point217 : ℕ × Node := (43,node217)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass217 : run true 43 node217 = true := by decide +kernel

private def node218 : Node := ⟨[37, 31, 127, 1471, 8191, 73727, 131071, 1048573, 1163263],[],5316913827788122171131612201062294479,123,1163264⟩
private def point218 : ℕ × Node := (45,node218)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass218 : run true 45 node218 = true := by
  apply cut_sound (refs := [point215, point216, point217])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass215
    · exact pass216
    · exact pass217
  · decide +kernel

private def node219 : Node := ⟨[127, 1471, 8191, 73727, 1048573, 1302991, 4194271],[],166153532820967698665035221243539149,118,4194272⟩
private def point219 : ℕ × Node := (44,node219)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass219 : run true 44 node219 = true := by decide +kernel

private def node220 : Node := ⟨[31, 127, 1471, 8191, 73727, 1048573, 2690047, 4194271],[],10633830308603679182445805117469024323,124,4194272⟩
private def point220 : ℕ × Node := (44,node220)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass220 : run true 44 node220 = true := by decide +kernel

private def node221 : Node := ⟨[31, 127, 1471, 8191, 73727, 131071, 1048573, 2690047],[],332307276372698100366512827271242723,119,2690048⟩
private def point221 : ℕ × Node := (45,node221)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass221 : run true 45 node221 = true := by
  apply cut_sound (refs := [point220])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass220
  · decide +kernel

private def node222 : Node := ⟨[37, 31, 71, 127, 1471, 8191, 73727, 131071, 1048573],[],324518945219573453423984486977943,109,1048574⟩
private def point222 : ℕ × Node := (46,node222)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass222 : run true 46 node222 = true := by
  apply cut_sound (refs := [point218, point219, point221])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass218
    · exact pass219
    · exact pass221
  · decide +kernel

private def node223 : Node := ⟨[37, 31, 71, 127, 1471, 8191, 73727, 131071, 524287],[],162259627352921071947590253348317,108,524288⟩
private def point223 : ℕ × Node := (47,node223)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass223 : run true 47 node223 = true := by
  apply cut_sound (refs := [point112, point206, point222])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass112
    · exact pass206
    · exact pass222
  · decide +kernel

private def node224 : Node := ⟨[127, 1471, 587263, 1163263, 2096893, 18874111, 67108351],[],87112286505187349661681693514128843294653,137,67108352⟩
private def point224 : ℕ × Node := (42,node224)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass224 : run true 42 node224 = true := by decide +kernel

private def node225 : Node := ⟨[71, 127, 1471, 73727, 131071, 587263, 1048447],[],20282438222413877872708749235463,105,1048448⟩
private def point225 : ℕ × Node := (46,node225)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass225 : run true 46 node225 = true := by
  apply cut_sound (refs := [point224])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass224
  · decide +kernel

private def node226 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 131071, 1048447],[],39614204608682511787728726947,96,1048448⟩
private def point226 : ℕ × Node := (47,node226)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass226 : run true 47 node226 = true := by decide +kernel

private def node227 : Node := ⟨[37, 31, 71, 127, 1471, 8191, 73727, 131071],[],309486268690471196019718691,89,131072⟩
private def point227 : ℕ × Node := (48,node227)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass227 : run true 48 node227 = true := by
  apply cut_sound (refs := [point86, point104, point108, point223, point225, point226])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass86
    · exact pass104
    · exact pass108
    · exact pass223
    · exact pass225
    · exact pass226
  · decide +kernel

private def node228 : Node := ⟨[37, 127, 1471, 8191, 73727, 140863],[],151116422278977584716123,78,140864⟩
private def point228 : ℕ × Node := (48,node228)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass228 : run true 48 node228 = true := by decide +kernel

private def node229 : Node := ⟨[37, 31, 1471, 8191, 73727, 144271, 524287],[],19807097243398915941789722101,95,524288⟩
private def point229 : ℕ × Node := (47,node229)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass229 : run true 47 node229 = true := by decide +kernel

private def node230 : Node := ⟨[127, 1471, 73727, 168127, 2096893, 8126431],[],10141207414928555831546605629283,104,8126432⟩
private def point230 : ℕ × Node := (44,node230)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass230 : run true 44 node230 = true := by decide +kernel

private def node231 : Node := ⟨[31, 127, 1471, 8191, 73727, 168127],[],151116596244928721418721,78,168128⟩
private def point231 : ℕ × Node := (48,node231)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass231 : run true 48 node231 = true := by
  apply cut_sound (refs := [point230])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass230
  · decide +kernel

private def node232 : Node := ⟨[37, 71, 127, 1471, 507901, 524221, 18874111],[],633825309400887459283940975653,100,18874112⟩
private def point232 : ℕ × Node := (44,node232)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass232 : run true 44 node232 = true := by decide +kernel

private def node233 : Node := ⟨[37, 71, 1471, 73727, 262111, 16777183, 129006853, 2147483647],[],89202980798828834379877422306295435700481329,147,2147483648⟩
private def point233 : ℕ × Node := (42,node233)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass233 : run true 42 node233 = true := by decide +kernel

private def node234 : Node := ⟨[37, 71, 127, 1471, 73727, 262111, 507901, 16777183],[],20769187605899398139253928655635913,115,16777184⟩
private def point234 : ℕ × Node := (44,node234)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass234 : run true 44 node234 = true := by
  apply cut_sound (refs := [point233])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass233
  · decide +kernel

private def node235 : Node := ⟨[37, 71, 127, 1471, 262111, 507901, 524287, 18874111],[],166153501947485893628909690520959401,118,18874112⟩
private def point235 : ℕ × Node := (44,node235)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass235 : run true 44 node235 = true := by decide +kernel

private def node236 : Node := ⟨[37, 1471, 73727, 524221, 524287, 260045791, 2147483647, 18910019551],[],2993155353428282034650174437398284819318127482601937,172,18910019552⟩
private def point236 : ℕ × Node := (40,node236)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass236 : run true 40 node236 = true := by decide +kernel

private def node237 : Node := ⟨[37, 1471, 73727, 524221, 524287, 260045791, 590938111],[],43556142991006530159868117879097967178831,136,590938112⟩
private def point237 : ℕ × Node := (42,node237)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass237 : run true 42 node237 = true := by
  apply cut_sound (refs := [point236])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass236
  · decide +kernel

private def node238 : Node := ⟨[71, 127, 1471, 73727, 524287, 260045791, 620677663],[],21267647946551838092250420470398600583,125,620677664⟩
private def point238 : ℕ × Node := (42,node238)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass238 : run true 42 node238 = true := by decide +kernel

private def node239 : Node := ⟨[37, 71, 127, 1471, 73727, 524221, 524287, 260045791],[],664613999400532626083293549695978857,120,260045792⟩
private def point239 : ℕ × Node := (43,node239)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass239 : run true 43 node239 = true := by
  apply cut_sound (refs := [point237, point238])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass237
    · exact pass238
  · decide +kernel

private def node240 : Node := ⟨[37, 71, 127, 1471, 73727, 524221, 524287, 8126431],[],20769187561134068688366831841356137,115,8126432⟩
private def point240 : ℕ × Node := (44,node240)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass240 : run true 44 node240 = true := by
  apply cut_sound (refs := [point239])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass239
  · decide +kernel

private def node241 : Node := ⟨[37, 71, 127, 73727, 253951, 524221, 524287, 24100861],[],10633824016183276320389013995671854107,124,24100862⟩
private def point241 : ℕ × Node := (43,node241)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass241 : run true 43 node241 = true := by decide +kernel

private def node242 : Node := ⟨[37, 71, 127, 1471, 73727, 253951, 524221, 16777183],[],20769188878949080254881931843193193,115,16777184⟩
private def point242 : ℕ × Node := (44,node242)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass242 : run true 44 node242 = true := by decide +kernel

private def node243 : Node := ⟨[37, 71, 127, 1471, 73727, 253951, 524221, 524287],[],649037191152863769775371908399177,110,524288⟩
private def point243 : ℕ × Node := (45,node243)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass243 : run true 45 node243 = true := by
  apply cut_sound (refs := [point240, point241, point242])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass240
    · exact pass241
    · exact pass242
  · decide +kernel

private def node244 : Node := ⟨[37, 73727, 253951, 262111, 1048573, 1163263, 5978143],[],340282386030294252025843389532598905711,129,5978144⟩
private def point244 : ℕ × Node := (43,node244)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass244 : run true 43 node244 = true := by decide +kernel

private def node245 : Node := ⟨[37, 127, 73727, 262111, 1048573, 1163263, 12050431, 2080366303],[],713623847445499052414144585269992398419599697,150,2080366304⟩
private def point245 : ℕ × Node := (40,node245)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass245 : run true 40 node245 = true := by decide +kernel

private def node246 : Node := ⟨[37, 127, 73727, 262111, 1048573, 1163263, 12050431, 65011447],[],22300745243391469715885117735257362270522553,145,65011448⟩
private def point246 : ℕ × Node := (41,node246)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass246 : run true 41 node246 = true := by
  apply cut_sound (refs := [point245])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass245
  · decide +kernel

private def node247 : Node := ⟨[37, 127, 73727, 262111, 1048573, 8126431, 12050431, 148897663],[],356811926986354373025286129272050694166722769,149,148897664⟩
private def point247 : ℕ × Node := (41,node247)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass247 : run true 41 node247 = true := by decide +kernel

private def node248 : Node := ⟨[37, 127, 73727, 262111, 1048573, 1163263, 8126431, 12050431],[],2787593198302431026258037499187569563455569,142,12050432⟩
private def point248 : ℕ × Node := (42,node248)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass248 : run true 42 node248 = true := by
  apply cut_sound (refs := [point246, point247])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass246
    · exact pass247
  · decide +kernel

private def node249 : Node := ⟨[37, 127, 1471, 73727, 262111, 1048573, 1163263, 8126431],[],340282401077843277109804052760014544529,129,8126432⟩
private def point249 : ℕ × Node := (43,node249)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass249 : run true 43 node249 = true := by
  apply cut_sound (refs := [point248])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass248
  · decide +kernel

private def node250 : Node := ⟨[37, 127, 262111, 1048573, 1163263, 18874111, 24100861, 32505727],[],5708990857657878201939598415793180757206711059,153,32505728⟩
private def point250 : ℕ × Node := (40,node250)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass250 : run true 40 node250 = true := by decide +kernel

private def node251 : Node := ⟨[37, 127, 253951, 262111, 1048573, 1163263, 12050431, 18874111],[],22300747149091088137736537425714676605451057,145,18874112⟩
private def point251 : ℕ × Node := (42,node251)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass251 : run true 42 node251 = true := by
  apply cut_sound (refs := [point250])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass250
  · decide +kernel

private def node252 : Node := ⟨[37, 127, 73727, 253951, 262111, 1048573, 1163263, 12050431],[],87112298166575297513663117419711368768049,137,12050432⟩
private def point252 : ℕ × Node := (43,node252)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass252 : run true 43 node252 = true := by
  apply cut_sound (refs := [point251])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass251
  · decide +kernel

private def node253 : Node := ⟨[127, 1471, 73727, 253951, 262111, 1048573, 2690047],[],664614470661253541792913184029264733,120,2690048⟩
private def point253 : ℕ × Node := (44,node253)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass253 : run true 44 node253 = true := by decide +kernel

private def node254 : Node := ⟨[37, 71, 127, 1471, 73727, 253951, 262111, 1048573],[],649037810278821542631033188061353,110,1048574⟩
private def point254 : ℕ × Node := (45,node254)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass254 : run true 45 node254 = true := by
  apply cut_sound (refs := [point244, point249, point252, point253])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass244
    · exact pass249
    · exact pass252
    · exact pass253
  · decide +kernel

private def node255 : Node := ⟨[37, 71, 127, 1471, 73727, 253951, 262111],[],618972460933880180617880861,90,262112⟩
private def point255 : ℕ × Node := (47,node255)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass255 : run true 47 node255 = true := by
  apply cut_sound (refs := [point232, point234, point235, point243, point254])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass232
    · exact pass234
    · exact pass235
    · exact pass243
    · exact pass254
  · decide +kernel

private def node256 : Node := ⟨[37, 127, 417763, 507901, 524287, 2096893, 18874111],[],5316912013320439600936229383189540409,123,18874112⟩
private def point256 : ℕ × Node := (42,node256)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass256 : run true 42 node256 = true := by decide +kernel

private def node257 : Node := ⟨[37, 127, 8191, 73727, 417763, 507901],[],154743030524904543070341613,88,507902⟩
private def point257 : ℕ × Node := (46,node257)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass257 : run true 46 node257 = true := by
  apply cut_sound (refs := [point256])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass256
  · decide +kernel

private def node258 : Node := ⟨[37, 71, 127, 1471, 73727, 507901, 524287, 1048447],[],2596156034056121538858151821870089,112,1048448⟩
private def point258 : ℕ × Node := (45,node258)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass258 : run true 45 node258 = true := by decide +kernel

private def node259 : Node := ⟨[37, 71, 127, 1471, 8191, 73727, 253951],[],19342963200740955394626941,85,253952⟩
private def point259 : ℕ × Node := (48,node259)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass259 : run true 48 node259 = true := by
  apply cut_sound (refs := [point255, point257, point258])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass255
    · exact pass257
    · exact pass258
  · decide +kernel

private def node260 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 524221, 524287],[],79228484730277797146049943337,97,524288⟩
private def point260 : ℕ × Node := (46,node260)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass260 : run true 46 node260 = true := by decide +kernel

private def node261 : Node := ⟨[37, 31, 71, 127, 1471, 73727, 262111],[],75558459265568104079741,77,262112⟩
private def point261 : ℕ × Node := (48,node261)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass261 : run true 48 node261 = true := by
  apply cut_sound (refs := [point260])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass260
  · decide +kernel

private def node262 : Node := ⟨[37, 31, 71, 127, 1471, 8191, 73727],[],2361210860453274912221,72,73728⟩
private def point262 : ℕ × Node := (49,node262)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass262 : run true 49 node262 = true := by
  apply cut_sound (refs := [point227, point228, point229, point231, point259, point261])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass227
    · exact pass228
    · exact pass229
    · exact pass231
    · exact pass259
    · exact pass261
  · decide +kernel

private def node263 : Node := ⟨[71, 127, 1471, 8191, 85247, 131071, 253951, 524287],[],41538377170243576406319815761964921,116,524288⟩
private def point263 : ℕ × Node := (46,node263)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass263 : run true 46 node263 = true := by decide +kernel

private def node264 : Node := ⟨[127, 1471, 85247, 131071, 1048447, 65011447, 148897663],[],5444517893457227778629661811317826730551,133,148897664⟩
private def point264 : ℕ × Node := (42,node264)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass264 : run true 42 node264 = true := by decide +kernel

private def node265 : Node := ⟨[127, 1471, 85247, 1048447, 67108351, 148897663, 260045791, 2147483647],[],23945242834240452631182462668605412293456155568516321,175,2147483648⟩
private def point265 : ℕ × Node := (40,node265)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass265 : run true 40 node265 = true := by decide +kernel

private def node266 : Node := ⟨[127, 1471, 85247, 1048447, 67108351, 148897663, 260045791],[],11150372608281124960381345650640669252768543,144,260045792⟩
private def point266 : ℕ × Node := (41,node266)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass266 : run true 41 node266 = true := by
  apply cut_sound (refs := [point265])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass265
  · decide +kernel

private def node267 : Node := ⟨[127, 1471, 85247, 1048447, 8126431, 67108351, 148897663],[],348449145348738178934481347237346765887263,139,148897664⟩
private def point267 : ℕ × Node := (42,node267)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass267 : run true 42 node267 = true := by
  apply cut_sound (refs := [point266])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass266
  · decide +kernel

private def node268 : Node := ⟨[127, 85247, 253951, 1048447, 24100861, 67108351, 148897663],[],178405962164926619023830777475688456743943293,148,148897664⟩
private def point268 : ℕ × Node := (41,node268)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass268 : run true 41 node268 = true := by decide +kernel

private def node269 : Node := ⟨[127, 1471, 85247, 131071, 253951, 1048447, 1163263],[],166153524284250570526302565459112383,118,1163264⟩
private def point269 : ℕ × Node := (45,node269)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass269 : run true 45 node269 = true := by
  apply cut_sound (refs := [point264, point267, point268])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass264
    · exact pass267
    · exact pass268
  · decide +kernel

private def node270 : Node := ⟨[71, 85247, 2096893, 4194271, 5978143, 8126431],[],664614000105235672064401411515934091,120,8126432⟩
private def point270 : ℕ × Node := (42,node270)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass270 : run true 42 node270 = true := by decide +kernel

private def node271 : Node := ⟨[127, 2096893, 4194271, 8126431, 12050431, 12105073],[],340282368626045444285191889314590549101,129,12105074⟩
private def point271 : ℕ × Node := (41,node271)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass271 : run true 41 node271 = true := by decide +kernel

private def node272 : Node := ⟨[71, 127, 85247, 2096893, 24100861, 33554167, 65011447, 2147483647],[],46768052416964192265164126031540955223610640641617,166,2147483648⟩
private def point272 : ℕ × Node := (38,node272)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass272 : run true 38 node272 = true := by decide +kernel

private def node273 : Node := ⟨[71, 127, 85247, 2096893, 24100861, 33554167, 65011447],[],21778071503500576954644500737164847534511,135,65011448⟩
private def point273 : ℕ × Node := (39,node273)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass273 : run true 39 node273 = true := by
  apply cut_sound (refs := [point272])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass272
  · decide +kernel

private def node274 : Node := ⟨[71, 127, 1471, 85247, 2096893, 4194271, 8126431],[],20769190977475750002643844166185429,115,8126432⟩
private def point274 : ℕ × Node := (43,node274)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass274 : run true 43 node274 = true := by
  apply cut_sound (refs := [point271, point273])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass271
    · exact pass273
  · decide +kernel

private def node275 : Node := ⟨[71, 127, 1471, 85247, 253951, 2096893, 4194271],[],649037297913554448308415695629109,110,4194272⟩
private def point275 : ℕ × Node := (44,node275)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass275 : run true 44 node275 = true := by
  apply cut_sound (refs := [point270, point274])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass270
    · exact pass274
  · decide +kernel

private def node276 : Node := ⟨[71, 127, 1471, 85247, 131071, 2096893, 8126431],[],649037372789865993064475638008629,110,8126432⟩
private def point276 : ℕ × Node := (44,node276)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass276 : run true 44 node276 = true := by decide +kernel

private def node277 : Node := ⟨[71, 127, 1471, 85247, 131071, 253951, 1048447],[],10141215034073799740357496239111,104,1048448⟩
private def point277 : ℕ × Node := (46,node277)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass277 : run true 46 node277 = true := by
  apply cut_sound (refs := [point269, point275, point276])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass269
    · exact pass275
    · exact pass276
  · decide +kernel

private def node278 : Node := ⟨[31, 71, 127, 85247, 131071, 524221, 24100861],[],10141205342253556532911684082783,104,24100862⟩
private def point278 : ℕ × Node := (44,node278)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass278 : run true 44 node278 = true := by decide +kernel

private def node279 : Node := ⟨[31, 71, 127, 1471, 85247, 131071, 524221],[],618970129675241961683986613,90,524222⟩
private def point279 : ℕ × Node := (46,node279)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass279 : run true 46 node279 = true := by
  apply cut_sound (refs := [point278])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass278
  · decide +kernel

private def node280 : Node := ⟨[31, 71, 85247, 131071, 262111, 524287, 5978143],[],5192296914254846193024020658470759,113,5978144⟩
private def point280 : ℕ × Node := (45,node280)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass280 : run true 45 node280 = true := by decide +kernel

private def node281 : Node := ⟨[127, 85247, 262111, 12050431, 16777183, 37224163, 260046847],[],1427247699425762442636470681358711605259759139,151,260046848⟩
private def point281 : ℕ × Node := (42,node281)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass281 : run true 42 node281 = true := by decide +kernel

private def node282 : Node := ⟨[31, 71, 127, 85247, 131071, 262111, 12050431, 16777183],[],42535297371630573049633358728821987929,126,16777184⟩
private def point282 : ℕ × Node := (44,node282)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass282 : run true 44 node282 = true := by
  apply cut_sound (refs := [point281])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass281
  · decide +kernel

private def node283 : Node := ⟨[31, 71, 127, 85247, 131071, 262111, 524287, 24100861],[],2658456133878110772468187634014173611,122,24100862⟩
private def point283 : ℕ × Node := (44,node283)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass283 : run true 44 node283 = true := by decide +kernel

private def node284 : Node := ⟨[31, 71, 127, 1471, 85247, 131071, 262111, 524287],[],162259305712551138579684103801721,108,524288⟩
private def point284 : ℕ × Node := (46,node284)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass284 : run true 46 node284 = true := by
  apply cut_sound (refs := [point280, point282, point283])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass280
    · exact pass282
    · exact pass283
  · decide +kernel

private def node285 : Node := ⟨[127, 85247, 16777183, 33554167, 65003713, 427789183],[],43556143006199747212882088793015452251927,136,427789184⟩
private def point285 : ℕ × Node := (39,node285)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass285 : run true 39 node285 = true := by decide +kernel

private def node286 : Node := ⟨[127, 85247, 3342103, 16777183, 33554167, 65003713],[],340282368031379591380212312664771895407,129,65003714⟩
private def point286 : ℕ × Node := (40,node286)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass286 : run true 40 node286 = true := by
  apply cut_sound (refs := [point285])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass285
  · decide +kernel

private def node287 : Node := ⟨[31, 127, 85247, 1048447, 3342103, 4194271, 16777183],[],21267648962967437494155664872598532599,125,16777184⟩
private def point287 : ℕ × Node := (42,node287)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass287 : run true 42 node287 = true := by
  apply cut_sound (refs := [point286])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass286
  · decide +kernel

private def node288 : Node := ⟨[31, 127, 85247, 131071, 524287, 1048447, 3342103],[],20769194630140074451060458039085111,115,3342104⟩
private def point288 : ℕ × Node := (44,node288)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass288 : run true 44 node288 = true := by
  apply cut_sound (refs := [point287])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass287
  · decide +kernel

private def node289 : Node := ⟨[31, 127, 85247, 131071, 417763, 524287, 1048447],[],2596150105568621889540319413190531,112,1048448⟩
private def point289 : ℕ × Node := (45,node289)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass289 : run true 45 node289 = true := by
  apply cut_sound (refs := [point288])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass288
  · decide +kernel

private def node290 : Node := ⟨[31, 127, 8191, 85247, 131071, 1048573, 3342103],[],324518666133131958834698394232357,109,3342104⟩
private def point290 : ℕ × Node := (44,node290)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass290 : run true 44 node290 = true := by decide +kernel

private def node291 : Node := ⟨[31, 127, 1471, 85247, 131071, 1048447, 1048573, 1163263],[],21267674007972379231201202039393006179,125,1163264⟩
private def point291 : ℕ × Node := (44,node291)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass291 : run true 44 node291 = true := by decide +kernel

private def node292 : Node := ⟨[31, 71, 127, 1471, 85247, 131071, 524287, 1048447],[],649039079994380638700604169907417,110,1048448⟩
private def point292 : ℕ × Node := (46,node292)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass292 : run true 46 node292 = true := by
  apply cut_sound (refs := [point291])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass291
  · decide +kernel

private def node293 : Node := ⟨[31, 71, 127, 1471, 8191, 85247, 131071],[],9671463623490678374490023,84,131072⟩
private def point293 : ℕ × Node := (48,node293)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass293 : run true 48 node293 = true := by
  apply cut_sound (refs := [point263, point277, point279, point284, point289, point290, point292])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass263
    · exact pass277
    · exact pass279
    · exact pass284
    · exact pass289
    · exact pass290
    · exact pass292
  · decide +kernel

private def node294 : Node := ⟨[127, 85247, 253951, 262111, 417763],[],77371514227700607687898819,87,417764⟩
private def point294 : ℕ × Node := (46,node294)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass294 : run true 46 node294 = true := by decide +kernel

private def node295 : Node := ⟨[71, 127, 1471, 85247, 262111, 507901, 524287],[],20282448156197647085576159290421,105,524288⟩
private def point295 : ℕ × Node := (45,node295)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass295 : run true 45 node295 = true := by decide +kernel

private def node296 : Node := ⟨[127, 1471, 85247, 524221, 1048573, 65011447, 148897663],[],21778071561348844915309772631588526742959,135,148897664⟩
private def point296 : ℕ × Node := (40,node296)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass296 : run true 40 node296 = true := by decide +kernel

private def node297 : Node := ⟨[71, 127, 1471, 85247, 253951, 524221, 524287],[],20282449399412580077943182308181,105,524288⟩
private def point297 : ℕ × Node := (45,node297)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass297 : run true 45 node297 = true := by
  apply cut_sound (refs := [point296])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass296
  · decide +kernel

private def node298 : Node := ⟨[71, 127, 1471, 8191, 85247, 253951],[],604468707959335820177273,80,253952⟩
private def point298 : ℕ × Node := (48,node298)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass298 : run true 48 node298 = true := by
  apply cut_sound (refs := [point294, point295, point297])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass294
    · exact pass295
    · exact pass297
  · decide +kernel

private def node299 : Node := ⟨[31, 71, 127, 1471, 8191, 85247],[],73787974635813249113,67,85248⟩
private def point299 : ℕ × Node := (49,node299)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass299 : run true 49 node299 = true := by
  apply cut_sound (refs := [point293, point298])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass293
    · exact pass298
  · decide +kernel

private def node300 : Node := ⟨[37, 127, 1471, 140863, 262111, 294911, 1048573, 4194271],[],85070611002189353142918892908446749777,127,4194272⟩
private def point300 : ℕ × Node := (43,node300)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass300 : run true 43 node300 = true := by decide +kernel

private def node301 : Node := ⟨[37, 127, 1471, 131071, 140863, 524221, 524287],[2],81129873844632553458279271974567,107,524288⟩
private def point301 : ℕ × Node := (45,node301)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass301 : run true 45 node301 = true := by decide +kernel

private def node302 : Node := ⟨[37, 127, 1471, 131071, 140863, 262111],[2],77371772147091197868010131,87,262112⟩
private def point302 : ℕ × Node := (47,node302)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass302 : run true 47 node302 = true := by
  apply cut_sound (refs := [point300, point301])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass300
    · exact pass301
  · decide +kernel

private def node303 : Node := ⟨[37, 127, 1471, 8191, 131071, 140863],[2],2417877104191827133301811,82,140864⟩
private def point303 : ℕ × Node := (48,node303)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass303 : run true 48 node303 = true := by
  apply cut_sound (refs := [point302])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass302
  · decide +kernel

private def node304 : Node := ⟨[1471, 8191, 131071, 141731, 168127],[],9671451312574277533862179,84,168128⟩
private def point304 : ℕ × Node := (47,node304)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass304 : run true 47 node304 = true := by decide +kernel

private def node305 : Node := ⟨[37, 131071, 141731, 417763, 524221, 524287],[],20282420792904518516734379102809,105,524288⟩
private def point305 : ℕ × Node := (44,node305)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass305 : run true 44 node305 = true := by decide +kernel

private def node306 : Node := ⟨[37, 71, 1471, 131071, 141731, 262111],[],4835735969434211541959159,83,262112⟩
private def point306 : ℕ × Node := (47,node306)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass306 : run true 47 node306 = true := by
  apply cut_sound (refs := [point305])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass305
  · decide +kernel

private def node307 : Node := ⟨[37, 1471, 131071, 144271, 253951, 524221],[2],316912979386757147043253508361,99,524222⟩
private def point307 : ℕ × Node := (45,node307)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass307 : run true 45 node307 = true := by decide +kernel

private def node308 : Node := ⟨[37, 131071, 144271, 253951, 262111, 1048573, 12050431],[2],1361129471440100038810043303019319526103,131,12050432⟩
private def point308 : ℕ × Node := (43,node308)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass308 : run true 43 node308 = true := by decide +kernel

private def node309 : Node := ⟨[1471, 131071, 144271, 262111, 1048573, 18792373],[2],332307009756585070628748099612034617,119,18792374⟩
private def point309 : ℕ × Node := (43,node309)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass309 : run true 43 node309 = true := by decide +kernel

private def node310 : Node := ⟨[37, 1471, 131071, 144271, 253951, 262111, 18874313],[],332307009833353501231453431383492707,119,18874314⟩
private def point310 : ℕ × Node := (43,node310)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass310 : run true 43 node310 = true := by decide +kernel

private def node311 : Node := ⟨[37, 1471, 144271, 253951, 262111, 1048573, 67108351, 75497467],[],713623849646815937484266531841803330951184869,150,75497468⟩
private def point311 : ℕ × Node := (41,node311)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass311 : run true 41 node311 = true := by decide +kernel

private def node312 : Node := ⟨[37, 1471, 131071, 144271, 253951, 262111, 1048573, 18874367],[],348449155143071299837927105065490379914849,139,18874368⟩
private def point312 : ℕ × Node := (43,node312)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass312 : run true 43 node312 = true := by
  apply cut_sound (refs := [point311])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass311
  · decide +kernel

private def node313 : Node := ⟨[37, 1471, 131071, 144271, 253951, 262111, 1048573],[2],166153513719831859714359901213609623,118,1048574⟩
private def point313 : ℕ × Node := (44,node313)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass313 : run true 44 node313 = true := by
  apply cut_sound (refs := [point308, point309, point310, point312])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass308
    · exact pass309
    · exact pass310
    · exact pass312
  · decide +kernel

private def node314 : Node := ⟨[144271, 253951, 262111, 524287, 1959371, 4194271],[],10633827056817101759803929045900001189,124,4194272⟩
private def point314 : ℕ × Node := (43,node314)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass314 : run true 43 node314 = true := by decide +kernel

private def node315 : Node := ⟨[37, 144271, 262111, 524287, 4194271, 8126431, 12050431],[2],696898702081262223933248332647205715601117,140,12050432⟩
private def point315 : ℕ × Node := (42,node315)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass315 : run true 42 node315 = true := by decide +kernel

private def node316 : Node := ⟨[37, 1471, 144271, 253951, 262111, 524287, 4194271],[2],2658458120995186504917974194591424637,122,4194272⟩
private def point316 : ℕ × Node := (44,node316)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass316 : run true 44 node316 = true := by
  apply cut_sound (refs := [point315])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass315
  · decide +kernel

private def node317 : Node := ⟨[37, 1471, 131071, 144271, 253951, 262111, 524287],[2],83076836088311911744878620303574237,117,524288⟩
private def point317 : ℕ × Node := (45,node317)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass317 : run true 45 node317 = true := by
  apply cut_sound (refs := [point313, point314, point316])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass313
    · exact pass314
    · exact pass316
  · decide +kernel

private def node318 : Node := ⟨[144271, 1048447, 4194271, 12050431, 16777183, 260045791, 698349247],[],5986310710157597912059210113288028171818537192862319,173,698349248⟩
private def point318 : ℕ × Node := (38,node318)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass318 : run true 38 node318 = true := by decide +kernel

private def node319 : Node := ⟨[37, 144271, 294911, 524287, 1048447, 4194271, 8126431, 12050431],[],91343858315468292443259304322593419896167205611,157,12050432⟩
private def point319 : ℕ × Node := (41,node319)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass319 : run true 41 node319 = true := by
  apply cut_sound (refs := [point318])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass318
  · decide +kernel

private def node320 : Node := ⟨[37, 144271, 253951, 294911, 524287, 1048447, 4194271, 12050431],[],2854495923619051011970463244199934950047758731,152,12050432⟩
private def point320 : ℕ × Node := (42,node320)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass320 : run true 42 node320 = true := by decide +kernel

private def node321 : Node := ⟨[37, 1471, 144271, 253951, 294911, 524287, 1048447, 4194271],[],348449238342066274526492158846277308381771,139,4194272⟩
private def point321 : ℕ × Node := (43,node321)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass321 : run true 43 node321 = true := by
  apply cut_sound (refs := [point319, point320])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass319
    · exact pass320
  · decide +kernel

private def node322 : Node := ⟨[37, 1471, 131071, 144271, 253951, 294911, 524287, 1048447],[],10889041294359131460142144785623154318571,134,1048448⟩
private def point322 : ℕ × Node := (44,node322)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass322 : run true 44 node322 = true := by
  apply cut_sound (refs := [point321])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass321
  · decide +kernel

private def node323 : Node := ⟨[37, 8191, 144271, 294911, 1048573, 4194271, 8126431, 12050431],[],1427247786342769867135797555008219411100065857,151,12050432⟩
private def point323 : ℕ × Node := (41,node323)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass323 : run true 41 node323 = true := by decide +kernel

private def node324 : Node := ⟨[37, 1471, 8191, 144271, 253951, 294911, 1048573, 4194271],[],5444519349718785445686060905193885703777,133,4194272⟩
private def point324 : ℕ × Node := (43,node324)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass324 : run true 43 node324 = true := by
  apply cut_sound (refs := [point323])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass323
  · decide +kernel

private def node325 : Node := ⟨[37, 1471, 8191, 131071, 144271, 253951, 294911],[],162259823821385283411808084736149,108,294912⟩
private def point325 : ℕ × Node := (46,node325)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass325 : run true 46 node325 = true := by
  apply cut_sound (refs := [point322, point324])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass322
    · exact pass324
  · decide +kernel

private def node326 : Node := ⟨[37, 1471, 144271, 507901, 1048573, 2096893, 4194271],[2],85070614097108205118966244701345310799,127,4194272⟩
private def point326 : ℕ × Node := (41,node326)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass326 : run true 41 node326 = true := by decide +kernel

private def node327 : Node := ⟨[37, 1471, 131071, 144271, 507901, 524287, 1048447],[2],664615281870957565310568957501772599,120,1048448⟩
private def point327 : ℕ × Node := (44,node327)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass327 : run true 44 node327 = true := by
  apply cut_sound (refs := [point326])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass326
  · decide +kernel

private def node328 : Node := ⟨[37, 1471, 8191, 131071, 144271, 507901, 524287],[2],5192311841995840912758461162936247,113,524288⟩
private def point328 : ℕ × Node := (45,node328)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass328 : run true 45 node328 = true := by
  apply cut_sound (refs := [point327])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass327
  · decide +kernel

private def node329 : Node := ⟨[37, 1471, 8191, 131071, 144271, 253951, 524287],[2],2596161032537218465086550274145597,112,524288⟩
private def point329 : ℕ × Node := (46,node329)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass329 : run true 46 node329 = true := by decide +kernel

private def node330 : Node := ⟨[37, 1471, 8191, 131071, 144271, 253951],[2],4951793640767782655466472131,93,253952⟩
private def point330 : ℕ × Node := (47,node330)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass330 : run true 47 node330 = true := by
  apply cut_sound (refs := [point307, point317, point325, point328, point329])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass307
    · exact pass317
    · exact pass325
    · exact pass328
    · exact pass329
  · decide +kernel

private def node331 : Node := ⟨[37, 31, 1471, 131071, 144271, 262111, 294911, 1048573],[],664614418364832997523524607166566977,120,1048574⟩
private def point331 : ℕ × Node := (44,node331)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass331 : run true 44 node331 = true := by decide +kernel

private def node332 : Node := ⟨[1471, 144271, 524221, 587263, 1048573, 4194271],[2],664614113987193789093558408976304097,120,4194272⟩
private def point332 : ℕ × Node := (42,node332)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass332 : run true 42 node332 = true := by decide +kernel

private def node333 : Node := ⟨[37, 31, 1471, 131071, 144271, 524221, 524287],[2],20282471862430496729321222662167,105,524288⟩
private def point333 : ℕ × Node := (45,node333)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass333 : run true 45 node333 = true := by
  apply cut_sound (refs := [point332])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass332
  · decide +kernel

private def node334 : Node := ⟨[37, 31, 1471, 131071, 144271, 262111],[2],19342946280491265313076931,85,262112⟩
private def point334 : ℕ × Node := (47,node334)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass334 : run true 47 node334 = true := by
  apply cut_sound (refs := [point331, point333])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass331
    · exact pass333
  · decide +kernel

private def node335 : Node := ⟨[37, 31, 1471, 8191, 131071, 144271],[2],604469377414545571072611,80,144272⟩
private def point335 : ℕ × Node := (48,node335)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass335 : run true 48 node335 = true := by
  apply cut_sound (refs := [point330, point334])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass330
    · exact pass334
  · decide +kernel

private def node336 : Node := ⟨[127, 168127, 262111, 294911, 4194271, 8126431, 24100861],[],348449162362105580141473528136676947080093,139,24100862⟩
private def point336 : ℕ × Node := (41,node336)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass336 : run true 41 node336 = true := by decide +kernel

private def node337 : Node := ⟨[127, 168127, 262111, 294911, 4194271, 8126431, 12050431],[],174224588410030260255423944776810426817503,138,12050432⟩
private def point337 : ℕ × Node := (42,node337)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass337 : run true 42 node337 = true := by
  apply cut_sound (refs := [point336])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass336
  · decide +kernel

private def node338 : Node := ⟨[127, 1471, 168127, 253951, 262111, 294911, 4194271],[],664614197949361033892869064867701183,120,4194272⟩
private def point338 : ℕ × Node := (44,node338)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass338 : run true 44 node338 = true := by
  apply cut_sound (refs := [point337])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass337
  · decide +kernel

private def node339 : Node := ⟨[127, 1471, 253951, 262111, 336253, 4194271],[2],40564848329330930201010872059803,106,4194272⟩
private def point339 : ℕ × Node := (44,node339)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass339 : run true 44 node339 = true := by decide +kernel

private def node340 : Node := ⟨[127, 1471, 131071, 168127, 507901, 524221, 18874367],[],5316911987510802357724616273785779511,123,18874368⟩
private def point340 : ℕ × Node := (43,node340)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass340 : run true 43 node340 = true := by decide +kernel

private def node341 : Node := ⟨[127, 1471, 131071, 168127, 507901, 524221],[2],2535301336865878533543485006097,102,524222⟩
private def point341 : ℕ × Node := (44,node341)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass341 : run true 44 node341 = true := by
  apply cut_sound (refs := [point340])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass340
  · decide +kernel

private def node342 : Node := ⟨[127, 1471, 131071, 262111, 507901, 524287, 18874367, 1377296383],[],11417981545486370181065341323541358296661391523,154,1377296384⟩
private def point342 : ℕ × Node := (42,node342)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass342 : run true 42 node342 = true := by decide +kernel

private def node343 : Node := ⟨[127, 1471, 131071, 168127, 262111, 507901, 524287, 18874367],[],1393796576388734304424563816416439355698787,141,18874368⟩
private def point343 : ℕ × Node := (43,node343)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass343 : run true 43 node343 = true := by
  apply cut_sound (refs := [point342])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass342
  · decide +kernel

private def node344 : Node := ⟨[1471, 131071, 262111, 507901, 524287, 42704257],[2],1329228036495575895595851941631080517,121,42704258⟩
private def point344 : ℕ × Node := (43,node344)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass344 : run true 43 node344 = true := by decide +kernel

private def node345 : Node := ⟨[127, 1471, 131071, 168127, 262111, 507901, 524287],[2],664614033810967474555362537336905349,120,524288⟩
private def point345 : ℕ × Node := (44,node345)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass345 : run true 44 node345 = true := by
  apply cut_sound (refs := [point343, point344])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass343
    · exact pass344
  · decide +kernel

private def node346 : Node := ⟨[127, 131071, 168127, 524221, 524287, 12050431, 32505727],[2],696898288562767498464639090852197592610533,140,32505728⟩
private def point346 : ℕ × Node := (42,node346)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass346 : run true 42 node346 = true := by decide +kernel

private def node347 : Node := ⟨[127, 168127, 253951, 524221, 12050431, 67108351, 75497327],[],44601490584740660283935060696937918939365581,146,75497328⟩
private def point347 : ℕ × Node := (41,node347)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass347 : run true 41 node347 = true := by decide +kernel

private def node348 : Node := ⟨[127, 168127, 253951, 524221, 524287, 12050431, 67108351],[2],2787593198469362220261800136427868715970149,142,67108352⟩
private def point348 : ℕ × Node := (42,node348)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass348 : run true 42 node348 = true := by
  apply cut_sound (refs := [point347])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass347
  · decide +kernel

private def node349 : Node := ⟨[127, 131071, 168127, 253951, 524221, 524287, 12050431],[2],5444518046890733100742326475608634467429,133,12050432⟩
private def point349 : ℕ × Node := (43,node349)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass349 : run true 43 node349 = true := by
  apply cut_sound (refs := [point346, point348])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass346
    · exact pass348
  · decide +kernel

private def node350 : Node := ⟨[127, 1471, 131071, 168127, 253951, 524221, 16777183, 18874367],[],44601490519831625515184771482336490559936163,146,18874368⟩
private def point350 : ℕ × Node := (42,node350)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass350 : run true 42 node350 = true := by decide +kernel

private def node351 : Node := ⟨[127, 1471, 168127, 16777183, 32505727, 67108351, 150975647],[],44601490550751112177137795684201018588695551,146,150975648⟩
private def point351 : ℕ × Node := (40,node351)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass351 : run true 40 node351 = true := by decide +kernel

private def node352 : Node := ⟨[127, 1471, 168127, 524221, 16777183, 32505727, 67108351],[2],1393796588942902089298561982796522670244037,141,67108352⟩
private def point352 : ℕ × Node := (41,node352)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass352 : run true 41 node352 = true := by
  apply cut_sound (refs := [point351])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass351
  · decide +kernel

private def node353 : Node := ⟨[1471, 131071, 253951, 524221, 16777183, 42704257],[2],42535297239757966701679296794095164933,126,42704258⟩
private def point353 : ℕ × Node := (42,node353)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass353 : run true 42 node353 = true := by decide +kernel

private def node354 : Node := ⟨[127, 1471, 131071, 168127, 253951, 524221, 16777183],[2],21267649117900729048908657087203423301,125,16777184⟩
private def point354 : ℕ × Node := (43,node354)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass354 : run true 43 node354 = true := by
  apply cut_sound (refs := [point350, point352, point353])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass350
    · exact pass352
    · exact pass353
  · decide +kernel

private def node355 : Node := ⟨[127, 1471, 131071, 168127, 524221, 524287, 18874367, 32505727],[],178405967224724186580649545766460315317145539,148,32505728⟩
private def point355 : ℕ × Node := (42,node355)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass355 : run true 42 node355 = true := by decide +kernel

private def node356 : Node := ⟨[127, 1471, 131071, 168127, 524221, 524287, 32505727],[2],85070598925119855899053245700803785253,127,32505728⟩
private def point356 : ℕ × Node := (43,node356)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass356 : run true 43 node356 = true := by decide +kernel

private def node357 : Node := ⟨[127, 1471, 131071, 168127, 253951, 524221, 524287],[2],664614074548559166986804226804858789,120,524288⟩
private def point357 : ℕ × Node := (44,node357)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass357 : run true 44 node357 = true := by
  apply cut_sound (refs := [point349, point354, point355, point356])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass349
    · exact pass354
    · exact pass355
    · exact pass356
  · decide +kernel

private def node358 : Node := ⟨[127, 1471, 168127, 253951, 262111, 1048573, 4194271],[2],21267665602426488420334699436778147621,125,4194272⟩
private def point358 : ℕ × Node := (43,node358)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass358 : run true 43 node358 = true := by decide +kernel

private def node359 : Node := ⟨[127, 1471, 131071, 168127, 253951, 262111, 524287],[2],332307671180661194072878123333571799,119,524288⟩
private def point359 : ℕ × Node := (45,node359)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass359 : run true 45 node359 = true := by
  apply cut_sound (refs := [point358])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass358
  · decide +kernel

private def node360 : Node := ⟨[127, 1471, 131071, 168127, 253951, 262111],[2],633827791230110977523528379177,100,262112⟩
private def point360 : ℕ × Node := (46,node360)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass360 : run true 46 node360 = true := by
  apply cut_sound (refs := [point338, point339, point341, point345, point357, point359])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass338
    · exact pass339
    · exact pass341
    · exact pass345
    · exact pass357
    · exact pass359
  · decide +kernel

private def node361 : Node := ⟨[127, 1471, 253951, 294911, 336253, 1048447, 4194271],[],5316912985082301079297351390050854749,123,4194272⟩
private def point361 : ℕ × Node := (43,node361)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass361 : run true 43 node361 = true := by decide +kernel

private def node362 : Node := ⟨[127, 1471, 131071, 253951, 294911, 336253, 1048447],[],166153570398222309613418671336533949,118,1048448⟩
private def point362 : ℕ × Node := (44,node362)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass362 : run true 44 node362 = true := by
  apply cut_sound (refs := [point361])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass361
  · decide +kernel

private def node363 : Node := ⟨[127, 8191, 168127, 294911, 507901, 524287, 4194271, 12050431],[],178405989591142519239082597139503680282056611,148,12050432⟩
private def point363 : ℕ × Node := (42,node363)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass363 : run true 42 node363 = true := by decide +kernel

private def node364 : Node := ⟨[127, 1471, 8191, 131071, 168127, 294911, 507901, 524287],[],680565059401435965350767043795689819651,130,524288⟩
private def point364 : ℕ × Node := (44,node364)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass364 : run true 44 node364 = true := by
  apply cut_sound (refs := [point363])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass363
  · decide +kernel

private def node365 : Node := ⟨[127, 1471, 131071, 168127, 253951, 294911, 1048573, 2096893],[],174224582820265564869201294757587053079817,138,2096894⟩
private def point365 : ℕ × Node := (42,node365)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass365 : run true 42 node365 = true := by decide +kernel

private def node366 : Node := ⟨[127, 168127, 294911, 1048447, 1048573, 12050431, 16252861, 1073733343],[],374144420302643817529040410305816310305480373783849,169,1073733344⟩
private def point366 : ℕ × Node := (37,node366)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass366 : run true 37 node366 = true := by decide +kernel

private def node367 : Node := ⟨[127, 168127, 294911, 1048447, 1048573, 12050431, 16252861, 33554167],[],11692013145346741080841101604078510531374929536081,164,33554168⟩
private def point367 : ℕ × Node := (38,node367)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass367 : run true 38 node367 = true := by
  apply cut_sound (refs := [point366])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass366
  · decide +kernel

private def node368 : Node := ⟨[168127, 1048447, 1048573, 24100861, 33554167, 65011447, 149814787],[],374144419894770019610536420664218329135884534928587,169,149814788⟩
private def point368 : ℕ × Node := (36,node368)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass368 : run true 36 node368 = true := by decide +kernel

private def node369 : Node := ⟨[127, 168127, 294911, 1048447, 1048573, 4194271, 8126431, 24100861],[],1461501716006504909908829917878372350074618505353,161,24100862⟩
private def point369 : ℕ × Node := (39,node369)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass369 : run true 39 node369 = true := by
  apply cut_sound (refs := [point368])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass368
  · decide +kernel

private def node370 : Node := ⟨[127, 1471, 168127, 294911, 1048447, 1048573, 4194271, 8126431],[],89202996699809551305071167756167952960674883,147,8126432⟩
private def point370 : ℕ × Node := (41,node370)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass370 : run true 41 node370 = true := by
  apply cut_sound (refs := [point367, point369])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass367
    · exact pass369
  · decide +kernel

private def node371 : Node := ⟨[127, 1471, 168127, 253951, 294911, 1048447, 1048573, 4194271],[],2787593989897082170940001597607437732790243,142,4194272⟩
private def point371 : ℕ × Node := (42,node371)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass371 : run true 42 node371 = true := by
  apply cut_sound (refs := [point370])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass370
  · decide +kernel

private def node372 : Node := ⟨[127, 1471, 131071, 168127, 253951, 294911, 524287, 1048447],[],43556208015336592951836593145614088575617,136,1048448⟩
private def point372 : ℕ × Node := (44,node372)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass372 : run true 44 node372 = true := by
  apply cut_sound (refs := [point365, point371])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass365
    · exact pass371
  · decide +kernel

private def node373 : Node := ⟨[127, 1471, 8191, 131071, 168127, 253951, 294911],[],649039933621821607517250540045823,110,294912⟩
private def point373 : ℕ × Node := (46,node373)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass373 : run true 46 node373 = true := by
  apply cut_sound (refs := [point362, point364, point372])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass362
    · exact pass364
    · exact pass372
  · decide +kernel

private def node374 : Node := ⟨[127, 1471, 8191, 131071, 336253, 507901],[2],79228384560860854544897781393,97,507902⟩
private def point374 : ℕ × Node := (45,node374)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass374 : run true 45 node374 = true := by decide +kernel

private def node375 : Node := ⟨[127, 1471, 131071, 336253, 589751, 1048573, 8126431],[],10633824942380650098755115880744535311,124,8126432⟩
private def point375 : ℕ × Node := (42,node375)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass375 : run true 42 node375 = true := by decide +kernel

private def node376 : Node := ⟨[127, 1471, 131071, 253951, 336253, 589751, 1048573],[],332307070341519970234037603104112431,119,1048574⟩
private def point376 : ℕ × Node := (43,node376)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass376 : run true 43 node376 = true := by
  apply cut_sound (refs := [point375])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass375
  · decide +kernel

private def node377 : Node := ⟨[127, 336253, 1048573, 2096893, 12050431, 260045791, 1073733343],[2],730750819213544161375612409673399504800503719501,160,1073733344⟩
private def point377 : ℕ × Node := (36,node377)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass377 : run true 36 node377 = true := by decide +kernel

private def node378 : Node := ⟨[127, 336253, 2096893, 12050431, 33554167, 260045791, 2147477503, 2147483647],[2],100433627841516784562464006609935726533646739547000328609273,197,2147483648⟩
private def point378 : ℕ × Node := (35,node378)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass378 : run true 35 node378 = true := by decide +kernel

private def node379 : Node := ⟨[127, 336253, 1048573, 2096893, 12050431, 33554167, 260045791],[2],22835963121691070976336671815037099431672770069,155,260045792⟩
private def point379 : ℕ × Node := (37,node379)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass379 : run true 37 node379 = true := by
  apply cut_sound (refs := [point377, point378])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass377
    · exact pass378
  · decide +kernel

private def node380 : Node := ⟨[127, 336253, 1048573, 2096893, 8126431, 12050431, 33554167],[2],713623850297069763399103030567965435639863829,150,33554168⟩
private def point380 : ℕ × Node := (38,node380)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass380 : run true 38 node380 = true := by
  apply cut_sound (refs := [point379])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass379
  · decide +kernel

private def node381 : Node := ⟨[127, 1471, 336253, 1048573, 2096893, 4194271, 16252861],[2],21778072719637451288400344110808186831367,135,16252862⟩
private def point381 : ℕ × Node := (39,node381)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass381 : run true 39 node381 = true := by decide +kernel

private def node382 : Node := ⟨[127, 1471, 336253, 1048573, 2096893, 8126431, 18874367, 33554167],[],182687711157169324944715161369241474241604914707,158,33554168⟩
private def point382 : ℕ × Node := (38,node382)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass382 : run true 38 node382 = true := by decide +kernel

private def node383 : Node := ⟨[127, 1471, 336253, 1048573, 2096893, 4194271, 8126431],[2],10889037029795313754978061818946158742157,134,8126432⟩
private def point383 : ℕ × Node := (40,node383)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass383 : run true 40 node383 = true := by
  apply cut_sound (refs := [point380, point381, point382])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass380
    · exact pass381
    · exact pass382
  · decide +kernel

private def node384 : Node := ⟨[127, 253951, 336253, 2096893, 4194271, 18874313, 24100861],[],11150373311888934057750226433222350362685843,144,24100862⟩
private def point384 : ℕ × Node := (38,node384)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass384 : run true 38 node384 = true := by decide +kernel

private def node385 : Node := ⟨[127, 336253, 1048573, 2096893, 4194271, 18874367, 24100861, 32505727],[],1496577726233362583096364554790402546108039153966577,171,32505728⟩
private def point385 : ℕ × Node := (37,node385)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass385 : run true 37 node385 = true := by decide +kernel

private def node386 : Node := ⟨[127, 253951, 336253, 1048573, 2096893, 4194271, 12050431],[2],2787593591328319719077427649245520187494317,142,12050432⟩
private def point386 : ℕ × Node := (40,node386)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass386 : run true 40 node386 = true := by
  apply cut_sound (refs := [point384, point385])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass384
    · exact pass385
  · decide +kernel

private def node387 : Node := ⟨[127, 1471, 253951, 336253, 1048573, 2096893, 4194271],[2],340282449054640311766682542063446543597,129,4194272⟩
private def point387 : ℕ × Node := (41,node387)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass387 : run true 41 node387 = true := by
  apply cut_sound (refs := [point383, point386])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass383
    · exact pass386
  · decide +kernel

private def node388 : Node := ⟨[131071, 336253, 1048573, 2096893, 8126431, 24100861, 74907631],[],365375411273378247164863184543651580002272346879,159,74907632⟩
private def point388 : ℕ × Node := (37,node388)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass388 : run true 37 node388 = true := by decide +kernel

private def node389 : Node := ⟨[1471, 131071, 336253, 1048573, 2096893, 4681727, 8126431],[],1393796774413489446651458774157594999810373,141,8126432⟩
private def point389 : ℕ × Node := (40,node389)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass389 : run true 40 node389 = true := by
  apply cut_sound (refs := [point388])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass388
  · decide +kernel

private def node390 : Node := ⟨[127, 131071, 336253, 1048573, 2096893, 8126431, 12050431],[2],2787593912919585545320908527384208274780077,142,12050432⟩
private def point390 : ℕ × Node := (40,node390)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass390 : run true 40 node390 = true := by decide +kernel

private def node391 : Node := ⟨[127, 1471, 131071, 253951, 336253, 1048573, 2096893],[2],10633829068279269580713989980809061197,124,2096894⟩
private def point391 : ℕ × Node := (42,node391)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass391 : run true 42 node391 = true := by
  apply cut_sound (refs := [point387, point389, point390])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass387
    · exact pass389
    · exact pass390
  · decide +kernel

private def node392 : Node := ⟨[127, 1471, 253951, 336253, 1048447, 1048573, 4194271],[2],170141305666998969881077866719376877263,128,4194272⟩
private def point392 : ℕ × Node := (42,node392)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass392 : run true 42 node392 = true := by decide +kernel

private def node393 : Node := ⟨[127, 1471, 131071, 253951, 336253, 524287, 1048447],[2],2658461070188480661496566470735768997,122,1048448⟩
private def point393 : ℕ × Node := (44,node393)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass393 : run true 44 node393 = true := by
  apply cut_sound (refs := [point391, point392])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass391
    · exact pass392
  · decide +kernel

private def node394 : Node := ⟨[127, 1471, 8191, 131071, 168127, 507901, 524287],[2],20769267794734423904692952769348069,115,524288⟩
private def point394 : ℕ × Node := (45,node394)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass394 : run true 45 node394 = true := by decide +kernel

private def node395 : Node := ⟨[127, 1471, 8191, 131071, 168127, 253951],[2],19807194043614495450001033737,95,253952⟩
private def point395 : ℕ × Node := (47,node395)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass395 : run true 47 node395 = true := by
  apply cut_sound (refs := [point360, point373, point374, point376, point393, point394])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass360
    · exact pass373
    · exact pass374
    · exact pass376
    · exact pass393
    · exact pass394
  · decide +kernel

private def node396 : Node := ⟨[1471, 131071, 168127, 283463, 524221],[],1237943050774328155298093077,91,524222⟩
private def point396 : ℕ × Node := (45,node396)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass396 : run true 45 node396 = true := by decide +kernel

private def node397 : Node := ⟨[1471, 131071, 168127, 262111, 283463],[],618972706132547011877316007,90,283464⟩
private def point397 : ℕ × Node := (46,node397)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass397 : run true 46 node397 = true := by
  apply cut_sound (refs := [point396])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass396
  · decide +kernel

private def node398 : Node := ⟨[31, 127, 1471, 168127, 294911, 524221, 524287, 4194271],[],85070627785783882327476132862501446211,127,4194272⟩
private def point398 : ℕ × Node := (43,node398)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass398 : run true 43 node398 = true := by decide +kernel

private def node399 : Node := ⟨[31, 127, 1471, 131071, 168127, 262111, 294911],[],2535312551512938853587100404223,102,294912⟩
private def point399 : ℕ × Node := (46,node399)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass399 : run true 46 node399 = true := by
  apply cut_sound (refs := [point398])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass398
  · decide +kernel

private def node400 : Node := ⟨[31, 127, 1471, 336253, 1048573, 9435977, 67108351],[],332307000473870141099546427917966257,119,67108352⟩
private def point400 : ℕ × Node := (41,node400)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass400 : run true 41 node400 = true := by decide +kernel

private def node401 : Node := ⟨[31, 127, 131071, 336253, 524221, 24100861, 2147477503],[2],10889035747275835686246823377382775318829,134,2147477504⟩
private def point401 : ℕ × Node := (40,node401)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass401 : run true 40 node401 = true := by decide +kernel

private def node402 : Node := ⟨[31, 127, 131071, 336253, 524221, 1048573, 24100861],[2],5316911988450416308288976906358952839,123,24100862⟩
private def point402 : ℕ × Node := (41,node402)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass402 : run true 41 node402 = true := by
  apply cut_sound (refs := [point401])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass401
  · decide +kernel

private def node403 : Node := ⟨[31, 127, 336253, 524221, 1048573, 12050431, 67108351],[2],1361129505237124887626742826955428326189,131,67108352⟩
private def point403 : ℕ × Node := (41,node403)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass403 : run true 41 node403 = true := by decide +kernel

private def node404 : Node := ⟨[31, 127, 131071, 336253, 524221, 1048573, 12050431],[2],2658456104530644720299040116063572269,122,12050432⟩
private def point404 : ℕ × Node := (42,node404)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass404 : run true 42 node404 = true := by
  apply cut_sound (refs := [point402, point403])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass402
    · exact pass403
  · decide +kernel

private def node405 : Node := ⟨[31, 127, 1471, 131071, 336253, 524221, 1048573],[2],324518594377626690992205009989229,109,1048574⟩
private def point405 : ℕ × Node := (43,node405)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass405 : run true 43 node405 = true := by
  apply cut_sound (refs := [point400, point404])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass400
    · exact pass404
  · decide +kernel

private def node406 : Node := ⟨[127, 131071, 336253, 524221, 524287, 1142783, 12050431],[],5444518530127899461427665452073373134647,133,12050432⟩
private def point406 : ℕ × Node := (42,node406)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass406 : run true 42 node406 = true := by decide +kernel

private def node407 : Node := ⟨[31, 127, 1471, 131071, 336253, 524221, 524287],[2],162259451931780395776193157817551,108,524288⟩
private def point407 : ℕ × Node := (44,node407)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass407 : run true 44 node407 = true := by
  apply cut_sound (refs := [point405, point406])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass405
    · exact pass406
  · decide +kernel

private def node408 : Node := ⟨[31, 127, 1471, 131071, 262111, 336253, 524287],[2],81129880728339557776765457295141,107,524288⟩
private def point408 : ℕ × Node := (45,node408)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass408 : run true 45 node408 = true := by decide +kernel

private def node409 : Node := ⟨[31, 127, 1471, 131071, 168127, 262111],[2],77371861217846908668323337,87,262112⟩
private def point409 : ℕ × Node := (47,node409)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass409 : run true 47 node409 = true := by
  apply cut_sound (refs := [point397, point399, point407, point408])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass397
    · exact pass399
    · exact pass407
    · exact pass408
  · decide +kernel

private def node410 : Node := ⟨[1471, 131071, 283463, 336253, 524287, 1048447],[],2596154453197820158525429541083627,112,1048448⟩
private def point410 : ℕ × Node := (44,node410)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass410 : run true 44 node410 = true := by decide +kernel

private def node411 : Node := ⟨[1471, 8191, 131071, 168127, 283463],[],19342970863228527510432967,85,283464⟩
private def point411 : ℕ × Node := (47,node411)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass411 : run true 47 node411 = true := by
  apply cut_sound (refs := [point410])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass410
  · decide +kernel

private def node412 : Node := ⟨[31, 127, 1471, 131071, 294911, 336253, 524287, 1048447],[],10633850096532623148753119629808658403,124,1048448⟩
private def point412 : ℕ × Node := (44,node412)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass412 : run true 44 node412 = true := by decide +kernel

private def node413 : Node := ⟨[31, 127, 1471, 8191, 131071, 168127],[2],2417879887663562494142697,82,168128⟩
private def point413 : ℕ × Node := (48,node413)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass413 : run true 48 node413 = true := by
  apply cut_sound (refs := [point395, point409, point411, point412])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass395
    · exact pass409
    · exact pass411
    · exact pass412
  · decide +kernel

private def node414 : Node := ⟨[37, 127, 253951, 294911, 417763, 524221, 524287, 33554167],[],348449147363681920580561519147335910840341,139,33554168⟩
private def point414 : ℕ × Node := (41,node414)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass414 : run true 41 node414 = true := by decide +kernel

private def node415 : Node := ⟨[37, 127, 131071, 294911, 417763, 524221, 16252861, 16777183],[],2787593245910244943588726160230901237763367,142,16777184⟩
private def point415 : ℕ × Node := (40,node415)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass415 : run true 40 node415 = true := by decide +kernel

private def node416 : Node := ⟨[37, 127, 131071, 253951, 294911, 417763, 524221, 524287],[],1361129846975642489125561629235512393133,131,524288⟩
private def point416 : ℕ × Node := (43,node416)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass416 : run true 43 node416 = true := by
  apply cut_sound (refs := [point414, point415])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass414
    · exact pass415
  · decide +kernel

private def node417 : Node := ⟨[37, 127, 131071, 253951, 262111, 294911, 417763],[],1298079528442060955373947343925969,111,417764⟩
private def point417 : ℕ × Node := (45,node417)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass417 : run true 45 node417 = true := by
  apply cut_sound (refs := [point416])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass416
  · decide +kernel

private def node418 : Node := ⟨[127, 1471, 131071, 294911, 507901, 524221, 524287, 5380093],[],1393796778209766771657285086801418080513179,141,5380094⟩
private def point418 : ℕ × Node := (41,node418)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass418 : run true 41 node418 = true := by decide +kernel

private def node419 : Node := ⟨[127, 1471, 131071, 294911, 507901, 524221, 524287, 2690047],[],696898518637660812702747847647781237839241,140,2690048⟩
private def point419 : ℕ × Node := (42,node419)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass419 : run true 42 node419 = true := by
  apply cut_sound (refs := [point418])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass418
  · decide +kernel

private def node420 : Node := ⟨[37, 71, 127, 1471, 131071, 294911, 507901, 524221],[],1298077603680420359971759966060763,111,524222⟩
private def point420 : ℕ × Node := (44,node420)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass420 : run true 44 node420 = true := by
  apply cut_sound (refs := [point419])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass419
  · decide +kernel

private def node421 : Node := ⟨[37, 71, 127, 1471, 131071, 262111, 294911, 507901, 1048573],[],680565861801789684831355544808288751109,130,1048574⟩
private def point421 : ℕ × Node := (43,node421)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass421 : run true 43 node421 = true := by decide +kernel

private def node422 : Node := ⟨[37, 127, 1471, 131071, 253951, 294911, 524221, 1048573, 1163263],[],11150382177789732361887516063402386778888397,144,1163264⟩
private def point422 : ℕ × Node := (42,node422)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass422 : run true 42 node422 = true := by decide +kernel

private def node423 : Node := ⟨[37, 71, 127, 1471, 131071, 253951, 294911, 524221, 524287],[],340283276278615093262837499058045231031,129,524288⟩
private def point423 : ℕ × Node := (44,node423)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass423 : run true 44 node423 = true := by
  apply cut_sound (refs := [point422])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass422
  · decide +kernel

private def node424 : Node := ⟨[37, 71, 127, 1471, 131071, 253951, 262111, 294911],[],324520658914306169383622854458083,109,294912⟩
private def point424 : ℕ × Node := (46,node424)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass424 : run true 46 node424 = true := by
  apply cut_sound (refs := [point417, point420, point421, point423])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass417
    · exact pass420
    · exact pass421
    · exact pass423
  · decide +kernel

private def node425 : Node := ⟨[37, 127, 507901, 1048573, 26736823, 33554167, 37743907],[],21778071692794866837957949155521649449993,135,37743908⟩
private def point425 : ℕ × Node := (36,node425)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass425 : run true 36 node425 = true := by decide +kernel

private def node426 : Node := ⟨[37, 127, 507901, 524221, 1048573, 3342103, 4194271],[2],42535304768262769448119245652194500823,126,4194272⟩
private def point426 : ℕ × Node := (40,node426)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass426 : run true 40 node426 = true := by
  apply cut_sound (refs := [point425])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass425
  · decide +kernel

private def node427 : Node := ⟨[37, 127, 131071, 417763, 507901, 524221, 524287],[2],83076891018800322815960648747523777,117,524288⟩
private def point427 : ℕ × Node := (43,node427)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass427 : run true 43 node427 = true := by
  apply cut_sound (refs := [point426])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass426
  · decide +kernel

private def node428 : Node := ⟨[37, 127, 131071, 262111, 417763, 507901],[2],79228599503370249329656988661,97,507902⟩
private def point428 : ℕ × Node := (45,node428)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass428 : run true 45 node428 = true := by
  apply cut_sound (refs := [point427])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass427
  · decide +kernel

private def node429 : Node := ⟨[37, 127, 131071, 253951, 262111, 417763],[2],39614377747790176013663532711,96,417764⟩
private def point429 : ℕ × Node := (46,node429)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass429 : run true 46 node429 = true := by
  apply cut_sound (refs := [point428])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass428
  · decide +kernel

private def node430 : Node := ⟨[37, 71, 127, 1471, 131071, 507901, 524221, 524287],[2],20769272470023732391862721485244339,115,524288⟩
private def point430 : ℕ × Node := (44,node430)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass430 : run true 44 node430 = true := by decide +kernel

private def node431 : Node := ⟨[37, 71, 127, 1471, 131071, 262111, 507901, 524287],[2],10384656044665113608503913027556849,114,524288⟩
private def point431 : ℕ × Node := (45,node431)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass431 : run true 45 node431 = true := by decide +kernel

private def node432 : Node := ⟨[37, 71, 127, 1471, 131071, 253951, 524221],[2],19807198502335113743503662447,95,524222⟩
private def point432 : ℕ × Node := (46,node432)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass432 : run true 46 node432 = true := by decide +kernel

private def node433 : Node := ⟨[37, 71, 127, 1471, 131071, 253951, 262111],[2],9903618143198305673415388677,94,262112⟩
private def point433 : ℕ × Node := (47,node433)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass433 : run true 47 node433 = true := by
  apply cut_sound (refs := [point424, point429, point430, point431, point432])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass424
    · exact pass429
    · exact pass430
    · exact pass431
    · exact pass432
  · decide +kernel

private def node434 : Node := ⟨[37, 71, 127, 1471, 8191, 131071, 253951, 294911],[],10141309281819846681067390536323,104,294912⟩
private def point434 : ℕ × Node := (47,node434)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass434 : run true 47 node434 = true := by decide +kernel

private def node435 : Node := ⟨[37, 127, 8191, 131071, 253951, 417763],[2],1237954027614824756412046791,91,417764⟩
private def point435 : ℕ × Node := (47,node435)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass435 : run true 47 node435 = true := by decide +kernel

private def node436 : Node := ⟨[37, 71, 127, 1471, 8191, 131071, 507901, 524287],[2],324521739499112763551531799919569,109,524288⟩
private def point436 : ℕ × Node := (46,node436)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass436 : run true 46 node436 = true := by decide +kernel

private def node437 : Node := ⟨[37, 71, 127, 1471, 8191, 131071, 253951],[2],309489247726868852398203237,89,253952⟩
private def point437 : ℕ × Node := (48,node437)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass437 : run true 48 node437 = true := by
  apply cut_sound (refs := [point433, point434, point435, point436])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass433
    · exact pass434
    · exact pass435
    · exact pass436
  · decide +kernel

private def node438 : Node := ⟨[37, 71, 1471, 131071, 262111, 283463],[],9671506057981174946330507,84,283464⟩
private def point438 : ℕ × Node := (47,node438)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass438 : run true 47 node438 = true := by decide +kernel

private def node439 : Node := ⟨[71, 1471, 131071, 262111, 291337, 294911],[],79228716528166106077023317279,97,294912⟩
private def point439 : ℕ × Node := (46,node439)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass439 : run true 46 node439 = true := by decide +kernel

private def node440 : Node := ⟨[37, 31, 71, 127, 1471, 131071, 262111, 294911],[],39614494238429820126293294723,96,294912⟩
private def point440 : ℕ × Node := (47,node440)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass440 : run true 47 node440 = true := by decide +kernel

private def node441 : Node := ⟨[37, 31, 71, 127, 1471, 131071, 524221],[2],2417880431943124957368207,82,524222⟩
private def point441 : ℕ × Node := (47,node441)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass441 : run true 47 node441 = true := by decide +kernel

private def node442 : Node := ⟨[37, 31, 71, 127, 1471, 131071, 262111],[2],1208942522136740851092837,81,262112⟩
private def point442 : ℕ × Node := (48,node442)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass442 : run true 48 node442 = true := by
  apply cut_sound (refs := [point438, point439, point440, point441])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass438
    · exact pass439
    · exact pass440
    · exact pass441
  · decide +kernel

private def node443 : Node := ⟨[71, 1471, 8191, 131071, 291337],[2],75558936551840304967881,77,291338⟩
private def point443 : ℕ × Node := (48,node443)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass443 : run true 48 node443 = true := by decide +kernel

private def node444 : Node := ⟨[37, 31, 71, 127, 1471, 8191, 131071, 294911],[],1237957667961202149678832163,91,294912⟩
private def point444 : ℕ × Node := (48,node444)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass444 : run true 48 node444 = true := by decide +kernel

private def node445 : Node := ⟨[37, 31, 71, 127, 1471, 8191, 131071],[2],37779597952096799872197,76,131072⟩
private def point445 : ℕ × Node := (49,node445)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass445 : run true 49 node445 = true := by
  apply cut_sound (refs := [point303, point304, point306, point335, point413, point437, point442, point443, point444])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass303
    · exact pass304
    · exact pass306
    · exact pass335
    · exact pass413
    · exact pass437
    · exact pass442
    · exact pass443
    · exact pass444
  · decide +kernel

private def node446 : Node := ⟨[37, 1471, 144271, 253951, 262111],[2],1208938605517432516265181,81,262112⟩
private def point446 : ℕ × Node := (47,node446)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass446 : run true 47 node446 = true := by decide +kernel

private def node447 : Node := ⟨[37, 31, 1471, 8191, 144271],[2],4611770547371619741,63,144272⟩
private def point447 : ℕ × Node := (49,node447)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass447 : run true 49 node447 = true := by
  apply cut_sound (refs := [point446])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass446
  · decide +kernel

private def node448 : Node := ⟨[127, 1471, 253951, 262111, 294911, 336253],[],316914296393853900992046778147,99,336254⟩
private def point448 : ℕ × Node := (45,node448)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass448 : run true 45 node448 = true := by decide +kernel

private def node449 : Node := ⟨[127, 1471, 168127, 253951, 262111],[2],4835759178079903087056087,83,262112⟩
private def point449 : ℕ × Node := (47,node449)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass449 : run true 47 node449 = true := by
  apply cut_sound (refs := [point448])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass448
  · decide +kernel

private def node450 : Node := ⟨[127, 1471, 8191, 168127, 253951],[2],151118050854990771795447,78,253952⟩
private def point450 : ℕ × Node := (48,node450)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass450 : run true 48 node450 = true := by
  apply cut_sound (refs := [point449])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass449
  · decide +kernel

private def node451 : Node := ⟨[31, 127, 1471, 168127, 262111],[2],590304958517497453047,70,262112⟩
private def point451 : ℕ × Node := (48,node451)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass451 : run true 48 node451 = true := by decide +kernel

private def node452 : Node := ⟨[37, 71, 127, 1471, 253951, 262111],[2],75559186572150251950587,77,262112⟩
private def point452 : ℕ × Node := (48,node452)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass452 : run true 48 node452 = true := by decide +kernel

private def node453 : Node := ⟨[37, 31, 71, 127, 1471, 262111],[2],9223569837238907547,64,262112⟩
private def point453 : ℕ × Node := (49,node453)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass453 : run true 49 node453 = true := by decide +kernel

private def node454 : Node := ⟨[37, 31, 71, 127, 1471, 8191],[2],288237657087355707,59,8192⟩
private def point454 : ℕ × Node := (50,node454)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass454 : run true 50 node454 = true := by
  apply cut_sound (refs := [point68, point262, point299, point445, point447, point450, point451, point452, point453])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass68
    · exact pass262
    · exact pass299
    · exact pass445
    · exact pass447
    · exact pass450
    · exact pass451
    · exact pass452
    · exact pass453
  · decide +kernel

private def node455 : Node := ⟨[127, 1471, 70423, 85247],[],288232629177938089,59,85248⟩
private def point455 : ℕ × Node := (48,node455)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass455 : run true 48 node455 = true := by decide +kernel

private def node456 : Node := ⟨[37, 127, 1471, 8803],[2],140742237914631,48,8804⟩
private def point456 : ℕ × Node := (50,node456)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass456 : run true 50 node456 = true := by
  apply cut_sound (refs := [point455])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass455
  · decide +kernel

private def node457 : Node := ⟨[71, 1471, 9397, 63487, 73727, 131071, 1048573],[],162259458874827672914845733479463,108,1048574⟩
private def point457 : ℕ × Node := (45,node457)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass457 : run true 45 node457 = true := by decide +kernel

private def node458 : Node := ⟨[71, 1471, 9397, 63487],[2],144118816344290187,58,63488⟩
private def point458 : ℕ × Node := (49,node458)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass458 : run true 49 node458 = true := by
  apply cut_sound (refs := [point457])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass457
  · decide +kernel

private def node459 : Node := ⟨[31, 71, 1471, 9397],[2],70371624217131,47,9398⟩
private def point459 : ℕ × Node := (50,node459)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass459 : run true 50 node459 = true := by
  apply cut_sound (refs := [point458])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass458
  · decide +kernel

private def node460 : Node := ⟨[31, 1471, 10223, 75181, 131071, 524287],[],618970072086341411809095907,90,524288⟩
private def point460 : ℕ × Node := (46,node460)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass460 : run true 46 node460 = true := by decide +kernel

private def node461 : Node := ⟨[31, 1471, 75181, 163567, 524287],[],75557984653876066673693,77,524288⟩
private def point461 : ℕ × Node := (46,node461)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass461 : run true 46 node461 = true := by decide +kernel

private def node462 : Node := ⟨[1471, 10223, 75181, 507901],[],147574500806663637961,68,507902⟩
private def point462 : ℕ × Node := (46,node462)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass462 : run true 46 node462 = true := by decide +kernel

private def node463 : Node := ⟨[1471, 37591, 131071, 327133, 524287, 8126431],[],2596148830416227234094596472859067,112,8126432⟩
private def point463 : ℕ × Node := (43,node463)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass463 : run true 43 node463 = true := by decide +kernel

private def node464 : Node := ⟨[1471, 37591, 131071, 253951, 327133],[],154742843011435717531402661,88,327134⟩
private def point464 : ℕ × Node := (45,node464)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass464 : run true 45 node464 = true := by
  apply cut_sound (refs := [point463])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass463
  · decide +kernel

private def node465 : Node := ⟨[1471, 37591, 131071, 163567, 507901, 524287],[],81129749200645651963314303102443,107,524288⟩
private def point465 : ℕ × Node := (44,node465)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass465 : run true 44 node465 = true := by decide +kernel

private def node466 : Node := ⟨[31, 1471, 10223, 37591],[],4503702862973401,53,37592⟩
private def point466 : ℕ × Node := (49,node466)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass466 : run true 49 node466 = true := by
  apply cut_sound (refs := [point460, point461, point462, point464, point465])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass460
    · exact pass461
    · exact pass462
    · exact pass464
    · exact pass465
  · decide +kernel

private def node467 : Node := ⟨[37, 31, 71, 127, 1471],[2],35189556475077,46,1472⟩
private def point467 : ℕ × Node := (51,node467)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass467 : run true 51 node467 = true := by
  apply cut_sound (refs := [point27, point454, point456, point459, point466])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass27
    · exact pass454
    · exact pass456
    · exact pass459
    · exact pass466
  · decide +kernel

private def node468 : Node := ⟨[23, 71, 127, 2663, 7933],[],1125982523277973,51,7934⟩
private def point468 : ℕ × Node := (49,node468)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass468 : run true 49 node468 = true := by decide +kernel

private def node469 : Node := ⟨[71, 127, 2663, 3967, 16381, 94207, 524287],[],19807115474840432869328627021,95,524288⟩
private def point469 : ℕ × Node := (46,node469)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass469 : run true 46 node469 = true := by decide +kernel

private def node470 : Node := ⟨[71, 127, 3967, 16381, 122497, 131071],[],2417852867800612032554581,82,131072⟩
private def point470 : ℕ × Node := (46,node470)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass470 : run true 46 node470 = true := by decide +kernel

private def node471 : Node := ⟨[23, 71, 16381, 126943, 131071, 1352803],[],154742513395360444310381399,88,1352804⟩
private def point471 : ℕ × Node := (45,node471)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass471 : run true 45 node471 = true := by decide +kernel

private def node472 : Node := ⟨[71, 127, 16381, 126943, 131071, 1959967],[],1237940390642677586499002539,91,1959968⟩
private def point472 : ℕ × Node := (45,node472)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass472 : run true 45 node472 = true := by decide +kernel

private def node473 : Node := ⟨[71, 2663, 16381, 126943, 2991103, 4194271],[],1267650880748520144590402754419,101,4194272⟩
private def point473 : ℕ × Node := (44,node473)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass473 : run true 44 node473 = true := by decide +kernel

private def node474 : Node := ⟨[23, 71, 127, 2663, 16381, 126943],[],295150391356486181323,69,126944⟩
private def point474 : ℕ × Node := (47,node474)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass474 : run true 47 node474 = true := by
  apply cut_sound (refs := [point471, point472, point473])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass471
    · exact pass472
    · exact pass473
  · decide +kernel

private def node475 : Node := ⟨[23, 3967, 16381, 144271, 681727, 4194271],[],158456330558477292000678083179,98,4194272⟩
private def point475 : ℕ × Node := (44,node475)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass475 : run true 44 node475 = true := by decide +kernel

private def node476 : Node := ⟨[23, 71, 127, 2663, 3967, 16381, 131071, 524287],[],633829587453847789040758827499,100,524288⟩
private def point476 : ℕ × Node := (46,node476)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass476 : run true 46 node476 = true := by decide +kernel

private def node477 : Node := ⟨[23, 71, 127, 2663, 3967, 16381],[],9223522388088990187,64,16382⟩
private def point477 : ℕ × Node := (48,node477)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass477 : run true 48 node477 = true := by
  apply cut_sound (refs := [point469, point470, point474, point475, point476])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass469
    · exact pass470
    · exact pass474
    · exact pass475
    · exact pass476
  · decide +kernel

private def node478 : Node := ⟨[23, 71, 127, 2663, 3967, 8191],[],4612042725159448057,63,8192⟩
private def point478 : ℕ × Node := (49,node478)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass478 : run true 49 node478 = true := by
  apply cut_sound (refs := [point477])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass477
  · decide +kernel

private def node479 : Node := ⟨[8191, 10651, 13063, 62983, 131071],[],2417872059935632498099883,82,131072⟩
private def point479 : ℕ × Node := (45,node479)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass479 : run true 45 node479 = true := by decide +kernel

private def node480 : Node := ⟨[23, 71, 2663, 7873, 8191],[],72072178891564729,57,8192⟩
private def point480 : ℕ × Node := (49,node480)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass480 : run true 49 node480 = true := by
  apply cut_sound (refs := [point479])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass479
  · decide +kernel

private def node481 : Node := ⟨[23, 31, 71, 127, 2663, 8191],[],36040666619597401,56,8192⟩
private def point481 : ℕ × Node := (50,node481)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass481 : run true 50 node481 = true := by decide +kernel

private def node482 : Node := ⟨[23, 31, 71, 127, 2663],[],4400032550311,43,2664⟩
private def point482 : ℕ × Node := (51,node482)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass482 : run true 51 node482 = true := by
  apply cut_sound (refs := [point468, point478, point480, point481])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass468
    · exact pass478
    · exact pass480
    · exact pass481
  · decide +kernel

private def node483 : Node := ⟨[71, 5701, 9397, 16381, 131071, 1048573],[2],19807056631165409833233690513,95,1048574⟩
private def point483 : ℕ × Node := (44,node483)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass483 : run true 44 node483 = true := by decide +kernel

private def node484 : Node := ⟨[71, 5701, 9397, 16381, 131071],[2],18889535236140363935781,75,131072⟩
private def point484 : ℕ × Node := (46,node484)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass484 : run true 46 node484 = true := by
  apply cut_sound (refs := [point483])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass483
  · decide +kernel

private def node485 : Node := ⟨[71, 5701, 8191, 18793, 73727],[],1180598196040302336347,71,73728⟩
private def point485 : ℕ × Node := (46,node485)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass485 : run true 46 node485 = true := by decide +kernel

private def node486 : Node := ⟨[71, 5701, 131071, 262111, 1202743],[2],38685634177503564584511309,86,1202744⟩
private def point486 : ℕ × Node := (43,node486)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass486 : run true 43 node486 = true := by decide +kernel

private def node487 : Node := ⟨[71, 5701, 150343, 589751, 1048573, 33554167],[],324518562492368533974358267554161,109,33554168⟩
private def point487 : ℕ × Node := (40,node487)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass487 : run true 40 node487 = true := by decide +kernel

private def node488 : Node := ⟨[71, 5701, 131071, 150343, 524287, 589751],[],633826091839265730733416186467,100,589752⟩
private def point488 : ℕ × Node := (43,node488)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass488 : run true 43 node488 = true := by
  apply cut_sound (refs := [point487])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass487
  · decide +kernel

private def node489 : Node := ⟨[71, 5701, 131071, 1048447, 1048573, 9621943],[2],1298074346935150555378681589303289,111,9621944⟩
private def point489 : ℕ × Node := (40,node489)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass489 : run true 40 node489 = true := by decide +kernel

private def node490 : Node := ⟨[71, 5701, 131071, 150343, 1048447, 1048573],[2],20282430642259192342679345136489,105,1048574⟩
private def point490 : ℕ × Node := (42,node490)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass490 : run true 42 node490 = true := by
  apply cut_sound (refs := [point489])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass489
  · decide +kernel

private def node491 : Node := ⟨[5701, 524287, 1048447, 1163263, 1202743, 4194271],[2],42535298479172195141768631553193672523,126,4194272⟩
private def point491 : ℕ × Node := (40,node491)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass491 : run true 40 node491 = true := by decide +kernel

private def node492 : Node := ⟨[5701, 131071, 150343, 524287, 1048447, 1163263],[2],166153687444175220286938634985774523,118,1163264⟩
private def point492 : ℕ × Node := (42,node492)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass492 : run true 42 node492 = true := by
  apply cut_sound (refs := [point491])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass491
  · decide +kernel

private def node493 : Node := ⟨[71, 5701, 524287, 1202743, 2096893, 4194271],[2],5192299165008898008295559066549529,113,4194272⟩
private def point493 : ℕ × Node := (40,node493)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass493 : run true 40 node493 = true := by decide +kernel

private def node494 : Node := ⟨[5701, 8191, 131071, 150343, 1048573, 1163263],[2],2596151366612784414803117389799601,112,1163264⟩
private def point494 : ℕ × Node := (42,node494)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass494 : run true 42 node494 = true := by decide +kernel

private def node495 : Node := ⟨[71, 5701, 8191, 131071, 150343, 524287],[2],79228395821793995099519471523,97,524288⟩
private def point495 : ℕ × Node := (44,node495)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass495 : run true 44 node495 = true := by
  apply cut_sound (refs := [point488, point490, point492, point493, point494])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass488
    · exact pass490
    · exact pass492
    · exact pass493
    · exact pass494
  · decide +kernel

private def node496 : Node := ⟨[71, 5701, 8191, 131071, 150343],[2],151116460682401041985629,78,150344⟩
private def point496 : ℕ × Node := (45,node496)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass496 : run true 45 node496 = true := by
  apply cut_sound (refs := [point486, point495])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass486
    · exact pass495
  · decide +kernel

private def node497 : Node := ⟨[71, 18793, 33554167, 93404671, 150975647],[],162259279054275089046953018849609,108,150975648⟩
private def point497 : ℕ × Node := (39,node497)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass497 : run true 39 node497 = true := by decide +kernel

private def node498 : Node := ⟨[71, 18793, 182431, 524221, 33554167],[2],9903520621714947459832581363,94,33554168⟩
private def point498 : ℕ × Node := (41,node498)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass498 : run true 41 node498 = true := by
  apply cut_sound (refs := [point497])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass497
  · decide +kernel

private def node499 : Node := ⟨[71, 18793, 182431, 524221, 4194271],[2],1237940114608149098062826619,91,4194272⟩
private def point499 : ℕ × Node := (42,node499)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass499 : run true 42 node499 = true := by
  apply cut_sound (refs := [point498])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass498
  · decide +kernel

private def node500 : Node := ⟨[71, 18793, 182431, 262111, 4194271, 16777183],[2],10384593732445326676637943933765207,114,16777184⟩
private def point500 : ℕ × Node := (41,node500)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass500 : run true 41 node500 = true := by decide +kernel

private def node501 : Node := ⟨[71, 18793, 262111, 33554167, 75497327, 93404671],[],21267648088476494830487078579769917159,125,93404672⟩
private def point501 : ℕ × Node := (39,node501)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass501 : run true 39 node501 = true := by decide +kernel

private def node502 : Node := ⟨[71, 18793, 182431, 262111, 524287, 33554167],[2],2596148510482275251853559875387471,112,33554168⟩
private def point502 : ℕ × Node := (41,node502)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass502 : run true 41 node502 = true := by
  apply cut_sound (refs := [point501])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass501
  · decide +kernel

private def node503 : Node := ⟨[71, 18793, 182431, 262111, 524287, 4194271],[2],324518573481767647602966344898423,109,4194272⟩
private def point503 : ℕ × Node := (42,node503)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass503 : run true 42 node503 = true := by
  apply cut_sound (refs := [point500, point502])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass500
    · exact pass502
  · decide +kernel

private def node504 : Node := ⟨[71, 18793, 131071, 182431, 4717997, 16777183],[],649037125455311771766792741025421,110,16777184⟩
private def point504 : ℕ × Node := (41,node504)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass504 : run true 41 node504 = true := by decide +kernel

private def node505 : Node := ⟨[71, 18793, 131071, 182431, 262111, 524287],[2],10141207839176049267910538396823,104,524288⟩
private def point505 : ℕ × Node := (43,node505)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass505 : run true 43 node505 = true := by
  apply cut_sound (refs := [point503, point504])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass503
    · exact pass504
  · decide +kernel

private def node506 : Node := ⟨[71, 8191, 18793, 131071, 182431, 524287],[2],316913954052638079109443022263,99,524288⟩
private def point506 : ℕ × Node := (44,node506)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass506 : run true 44 node506 = true := by decide +kernel

private def node507 : Node := ⟨[71, 8191, 18793, 131071, 182431],[2],604466549909950235480649,80,182432⟩
private def point507 : ℕ × Node := (45,node507)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass507 : run true 45 node507 = true := by
  apply cut_sound (refs := [point499, point505, point506])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass499
    · exact pass505
    · exact pass506
  · decide +kernel

private def node508 : Node := ⟨[71, 5701, 18793, 131071, 262111],[2],604467557157118760397459,80,262112⟩
private def point508 : ℕ × Node := (45,node508)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass508 : run true 45 node508 = true := by decide +kernel

private def node509 : Node := ⟨[71, 150343, 182431, 262111, 524287],[2],618970810374030883902683463,90,524288⟩
private def point509 : ℕ × Node := (43,node509)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass509 : run true 43 node509 = true := by decide +kernel

private def node510 : Node := ⟨[71, 150343, 182431, 262111],[2],1180595380724738328249,71,262112⟩
private def point510 : ℕ × Node := (44,node510)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass510 : run true 44 node510 = true := by
  apply cut_sound (refs := [point509])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass509
  · decide +kernel

private def node511 : Node := ⟨[71, 8191, 150343, 182431, 524287],[2],19342911620548878032768103,85,524288⟩
private def point511 : ℕ × Node := (44,node511)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass511 : run true 44 node511 = true := by decide +kernel

private def node512 : Node := ⟨[71, 8191, 150343, 182431],[2],36893746403303682969,66,182432⟩
private def point512 : ℕ × Node := (45,node512)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass512 : run true 45 node512 = true := by
  apply cut_sound (refs := [point510, point511])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass510
    · exact pass511
  · decide +kernel

private def node513 : Node := ⟨[71, 5701, 150343, 262111],[2],36893807880852120579,66,262112⟩
private def point513 : ℕ × Node := (45,node513)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass513 : run true 45 node513 = true := by decide +kernel

private def node514 : Node := ⟨[71, 5701, 8191, 18793],[2],144117945452313549,58,18794⟩
private def point514 : ℕ × Node := (47,node514)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass514 : run true 47 node514 = true := by
  apply cut_sound (refs := [point485, point496, point507, point508, point512, point513])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass485
    · exact pass496
    · exact pass507
    · exact pass508
    · exact pass512
    · exact pass513
  · decide +kernel

private def node515 : Node := ⟨[37, 127, 5701, 16381, 131071, 163567],[],2417866515559264909762331,82,163568⟩
private def point515 : ℕ × Node := (45,node515)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass515 : run true 45 node515 = true := by decide +kernel

private def node516 : Node := ⟨[37, 127, 5701, 8191, 10223],[],576507413078084599,60,10224⟩
private def point516 : ℕ × Node := (48,node516)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass516 : run true 48 node516 = true := by
  apply cut_sound (refs := [point515])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass515
  · decide +kernel

private def node517 : Node := ⟨[37, 71, 127, 5701, 8191],[2],36035237890726407,56,8192⟩
private def point517 : ℕ × Node := (49,node517)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass517 : run true 49 node517 = true := by
  apply cut_sound (refs := [point484, point514, point516])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass484
    · exact pass514
    · exact pass516
  · decide +kernel

private def node518 : Node := ⟨[45613, 131071, 150343, 163567, 262111],[],9903586997556036297773859701,94,262112⟩
private def point518 : ℕ × Node := (41,node518)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass518 : run true 41 node518 = true := by decide +kernel

private def node519 : Node := ⟨[8191, 10223, 18793, 45613, 131071],[],2417908008606646236193339,82,131072⟩
private def point519 : ℕ × Node := (44,node519)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass519 : run true 44 node519 = true := by
  apply cut_sound (refs := [point518])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass518
  · decide +kernel

private def node520 : Node := ⟨[2851, 8191, 9397, 10223],[],576547182600617647,60,10224⟩
private def point520 : ℕ × Node := (48,node520)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass520 : run true 48 node520 = true := by
  apply cut_sound (refs := [point519])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass519
  · decide +kernel

private def node521 : Node := ⟨[37, 71, 127, 2851, 8191],[2],18020779376681457,55,8192⟩
private def point521 : ℕ × Node := (50,node521)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass521 : run true 50 node521 = true := by
  apply cut_sound (refs := [point520])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass520
  · decide +kernel

private def node522 : Node := ⟨[37, 71, 127, 2851],[2],2200070733327,42,2852⟩
private def point522 : ℕ × Node := (51,node522)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass522 : run true 51 node522 = true := by
  apply cut_sound (refs := [point517, point521])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass517
    · exact pass521
  · decide +kernel

private def node523 : Node := ⟨[23, 7933, 10223, 16381, 18793],[],147575172150033672617,68,18794⟩
private def point523 : ℕ × Node := (45,node523)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass523 : run true 45 node523 = true := by decide +kernel

private def node524 : Node := ⟨[23, 8191, 10223, 18793, 63463],[],590327422378376374457,70,63464⟩
private def point524 : ℕ × Node := (45,node524)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass524 : run true 45 node524 = true := by decide +kernel

private def node525 : Node := ⟨[23, 7933, 8191, 9397, 10223],[],36898008554937248423,66,10224⟩
private def point525 : ℕ × Node := (47,node525)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass525 : run true 47 node525 = true := by
  apply cut_sound (refs := [point523, point524])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass523
    · exact pass524
  · decide +kernel

private def node526 : Node := ⟨[13063, 16381, 63463, 150343],[2],4722400107189065121651,73,150344⟩
private def point526 : ℕ × Node := (43,node526)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass526 : run true 43 node526 = true := by decide +kernel

private def node527 : Node := ⟨[13063, 16381, 18793, 63463],[2],590303939753790338301,70,63464⟩
private def point527 : ℕ × Node := (44,node527)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass527 : run true 44 node527 = true := by
  apply cut_sound (refs := [point526])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass526
  · decide +kernel

private def node528 : Node := ⟨[7933, 13063, 16381, 73727, 131071, 150343],[],633826367734337549823731949433,100,150344⟩
private def point528 : ℕ × Node := (42,node528)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass528 : run true 42 node528 = true := by decide +kernel

private def node529 : Node := ⟨[7933, 13063, 16381, 18793],[2],73789155162327950991,67,18794⟩
private def point529 : ℕ × Node := (45,node529)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass529 : run true 45 node529 = true := by
  apply cut_sound (refs := [point527, point528])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass527
    · exact pass528
  · decide +kernel

private def node530 : Node := ⟨[23, 71, 7933, 9397, 16381],[2],4612420662140563749,63,16382⟩
private def point530 : ℕ × Node := (47,node530)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass530 : run true 47 node530 = true := by decide +kernel

private def node531 : Node := ⟨[37, 23, 71, 127, 7933, 8191],[2],1153298275794430713,61,8192⟩
private def point531 : ℕ × Node := (49,node531)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass531 : run true 49 node531 = true := by
  apply cut_sound (refs := [point525, point529, point530])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass525
    · exact pass529
    · exact pass530
  · decide +kernel

private def node532 : Node := ⟨[37, 23, 71, 127, 3967],[2],70409208621357,47,3968⟩
private def point532 : ℕ × Node := (51,node532)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass532 : run true 51 node532 = true := by
  apply cut_sound (refs := [point531])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass531
  · decide +kernel

private def node533 : Node := ⟨[37, 23, 31, 71, 127],[2],550210604301,40,128⟩
private def point533 : ℕ × Node := (52,node533)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass533 : run true 52 node533 = true := by
  apply cut_sound (refs := [point21, point467, point482, point522, point532])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass21
    · exact pass467
    · exact pass482
    · exact pass522
    · exact pass532
  · decide +kernel

private def node534 : Node := ⟨[37, 991, 26387, 131071, 524287, 579583],[],9903526308049037700941093023,94,579584⟩
private def point534 : ℕ × Node := (45,node534)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass534 : run true 45 node534 = true := by decide +kernel

private def node535 : Node := ⟨[37, 283, 991, 26387, 131071, 524287],[],4835714548525194267889723,83,524288⟩
private def point535 : ℕ × Node := (46,node535)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass535 : run true 46 node535 = true := by
  apply cut_sound (refs := [point534])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass534
  · decide +kernel

private def node536 : Node := ⟨[37, 283, 733, 991],[2],17593061525469,45,992⟩
private def point536 : ℕ × Node := (49,node536)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass536 : run true 49 node536 = true := by
  apply cut_sound (refs := [point535])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass535
  · decide +kernel

private def node537 : Node := ⟨[31, 283, 1151, 16381, 216967],[],9223392082022320297,64,216968⟩
private def point537 : ℕ × Node := (46,node537)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass537 : run true 46 node537 = true := by decide +kernel

private def node538 : Node := ⟨[37, 283, 733, 1151, 16381, 253951, 524287],[],4951764797804837201534997697,93,524288⟩
private def point538 : ℕ × Node := (45,node538)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass538 : run true 45 node538 = true := by decide +kernel

private def node539 : Node := ⟨[37, 283, 733, 1151, 16381, 253951],[],9444759831551873690431,74,253952⟩
private def point539 : ℕ × Node := (46,node539)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass539 : run true 46 node539 = true := by
  apply cut_sound (refs := [point538])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass538
  · decide +kernel

private def node540 : Node := ⟨[37, 31, 733, 1151, 16381, 524287, 579583],[],1237943938254104218250598157,91,579584⟩
private def point540 : ℕ × Node := (45,node540)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass540 : run true 45 node540 = true := by decide +kernel

private def node541 : Node := ⟨[37, 31, 283, 733, 1151, 16381],[],1152929324074754911,61,16382⟩
private def point541 : ℕ × Node := (47,node541)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass541 : run true 47 node541 = true := by
  apply cut_sound (refs := [point537, point539, point540])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass537
    · exact pass539
    · exact pass540
  · decide +kernel

private def node542 : Node := ⟨[283, 733, 10651, 16381, 63463],[],590302913271426140519,70,63464⟩
private def point542 : ℕ × Node := (43,node542)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass542 : run true 43 node542 = true := by decide +kernel

private def node543 : Node := ⟨[37, 31, 283, 733],[2],550337948829,40,734⟩
private def point543 : ℕ × Node := (50,node543)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass543 : run true 50 node543 = true := by
  apply cut_sound (refs := [point536, point541, point542])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass536
    · exact pass541
    · exact pass542
  · decide +kernel

private def node544 : Node := ⟨[37, 283, 367, 991, 4603],[],4505074492653677,53,4604⟩
private def point544 : ℕ × Node := (48,node544)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass544 : run true 48 node544 = true := by decide +kernel

private def node545 : Node := ⟨[37, 31, 283, 367],[2],275544375471,39,368⟩
private def point545 : ℕ × Node := (51,node545)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass545 : run true 51 node545 = true := by
  apply cut_sound (refs := [point543, point544])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass543
    · exact pass544
  · decide +kernel

private def node546 : Node := ⟨[37, 23, 31, 71],[2],4332366963,33,72⟩
private def point546 : ℕ × Node := (53,node546)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass546 : run true 53 node546 = true := by
  apply cut_sound (refs := [point533, point545])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass533
    · exact pass545
  · decide +kernel

private def node547 : Node := ⟨[73, 7927, 18287, 94207],[2],2305860288614152407,62,94208⟩
private def point547 : ℕ × Node := (48,node547)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass547 : run true 48 node547 = true := by decide +kernel

private def node548 : Node := ⟨[73, 7927, 18287, 105983],[],288232876028549087,59,105984⟩
private def point548 : ℕ × Node := (48,node548)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass548 : run true 48 node548 = true := by decide +kernel

private def node549 : Node := ⟨[23, 7927, 18287, 131071, 149503, 1048573],[2],158456472286204355372783710299,98,1048574⟩
private def point549 : ℕ × Node := (45,node549)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass549 : run true 45 node549 = true := by decide +kernel

private def node550 : Node := ⟨[23, 7927, 18287, 131071, 149503, 524287],[2],79228311701252295133796743881,97,524288⟩
private def point550 : ℕ × Node := (46,node550)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass550 : run true 46 node550 = true := by
  apply cut_sound (refs := [point549])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass549
  · decide +kernel

private def node551 : Node := ⟨[23, 73, 7927, 18287, 131071],[2],73787749524406340433,67,131072⟩
private def point551 : ℕ × Node := (48,node551)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass551 : run true 48 node551 = true := by
  apply cut_sound (refs := [point550])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass550
  · decide +kernel

private def node552 : Node := ⟨[23, 73, 7927, 18287],[2],562960147739823,50,18288⟩
private def point552 : ℕ × Node := (49,node552)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass552 : run true 49 node552 = true := by
  apply cut_sound (refs := [point547, point548, point551])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass547
    · exact pass548
    · exact pass551
  · decide +kernel

private def node553 : Node := ⟨[23, 18541, 73727, 524287, 570743],[],2417855591847596909304157,82,570744⟩
private def point553 : ℕ × Node := (46,node553)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass553 : run true 46 node553 = true := by decide +kernel

private def node554 : Node := ⟨[23, 7927, 18541, 73727],[2],576463804218257211,60,73728⟩
private def point554 : ℕ × Node := (48,node554)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass554 : run true 48 node554 = true := by
  apply cut_sound (refs := [point553])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass553
  · decide +kernel

private def node555 : Node := ⟨[7927, 18541, 94207, 131071],[2, 2],37778955035978442911643,76,131072⟩
private def point555 : ℕ × Node := (47,node555)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass555 : run true 47 node555 = true := by decide +kernel

private def node556 : Node := ⟨[7927, 18541, 94207, 294911],[2],9444778791321275896707,74,294912⟩
private def point556 : ℕ × Node := (47,node556)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass556 : run true 47 node556 = true := by decide +kernel

private def node557 : Node := ⟨[7927, 18541, 105983],[2],36029136492656253,56,105984⟩
private def point557 : ℕ × Node := (48,node557)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass557 : run true 48 node557 = true := by decide +kernel

private def node558 : Node := ⟨[23, 7927, 18541, 131071],[2, 2],9223475599769700627,64,131072⟩
private def point558 : ℕ × Node := (48,node558)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass558 : run true 48 node558 = true := by decide +kernel

private def node559 : Node := ⟨[23, 7927, 18541],[2, 2],70370071181037,47,18542⟩
private def point559 : ℕ × Node := (49,node559)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass559 : run true 49 node559 = true := by
  apply cut_sound (refs := [point554, point555, point556, point557, point558])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass554
    · exact pass555
    · exact pass556
    · exact pass557
    · exact pass558
  · decide +kernel

private def node560 : Node := ⟨[23, 127, 7927, 21023, 73727, 131071, 1048573],[],1267652084665039677964752688717,101,1048574⟩
private def point560 : ℕ × Node := (45,node560)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass560 : run true 45 node560 = true := by decide +kernel

private def node561 : Node := ⟨[23, 127, 7927, 21023, 73727, 131071],[],1208930694062349190723729,81,131072⟩
private def point561 : ℕ × Node := (47,node561)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass561 : run true 47 node561 = true := by
  apply cut_sound (refs := [point560])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass560
  · decide +kernel

private def node562 : Node := ⟨[127, 7927, 21023, 94207, 131071],[2],604467129356648630225487,80,131072⟩
private def point562 : ℕ × Node := (47,node562)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass562 : run true 47 node562 = true := by decide +kernel

private def node563 : Node := ⟨[23, 127, 7927, 21023],[2],1125928307940633,51,21024⟩
private def point563 : ℕ × Node := (49,node563)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass563 : run true 49 node563 = true := by
  apply cut_sound (refs := [point561, point562])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass561
    · exact pass562
  · decide +kernel

private def node564 : Node := ⟨[23, 73, 127, 7927],[2, 2],35186933278647,46,7928⟩
private def point564 : ℕ × Node := (50,node564)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass564 : run true 50 node564 = true := by
  apply cut_sound (refs := [point552, point559, point563])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass552
    · exact pass559
    · exact pass563
  · decide +kernel

private def node565 : Node := ⟨[991, 73727, 524287, 2991103, 153064063],[2],40564819207830537178619205375063,106,153064064⟩
private def point565 : ℕ × Node := (45,node565)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass565 : run true 45 node565 = true := by decide +kernel

private def node566 : Node := ⟨[73, 991, 16381, 73727, 524287, 2991103],[2],316912652131633655609783256813,99,2991104⟩
private def point566 : ℕ × Node := (46,node566)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass566 : run true 46 node566 = true := by
  apply cut_sound (refs := [point565])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass565
  · decide +kernel

private def node567 : Node := ⟨[73, 127, 991, 524287, 3391441, 33548287],[2],1267650620768392010965491255297,101,33548288⟩
private def point567 : ℕ × Node := (45,node567)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass567 : run true 45 node567 = true := by decide +kernel

private def node568 : Node := ⟨[73, 127, 991, 16381, 524287, 3391441],[2],618970048122189652533547011,90,3391442⟩
private def point568 : ℕ × Node := (46,node568)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass568 : run true 46 node568 = true := by
  apply cut_sound (refs := [point567])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass567
  · decide +kernel

private def node569 : Node := ⟨[23, 73, 991, 16381, 16777183, 18874111, 74907631],[],166153499695336560496083951294339139,118,74907632⟩
private def point569 : ℕ × Node := (43,node569)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass569 : run true 43 node569 = true := by decide +kernel

private def node570 : Node := ⟨[23, 73, 991, 16381, 73727, 4681727, 16777183],[],40564821952318730226984319951891,106,16777184⟩
private def point570 : ℕ × Node := (45,node570)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass570 : run true 45 node570 = true := by
  apply cut_sound (refs := [point569])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass569
  · decide +kernel

private def node571 : Node := ⟨[23, 73, 991, 16381, 524287, 4681727, 18874111],[],324518577767555259534708413104307,109,18874112⟩
private def point571 : ℕ × Node := (45,node571)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass571 : run true 45 node571 = true := by decide +kernel

private def node572 : Node := ⟨[23, 73, 991, 16381, 73727, 524287, 4681727],[],1267650761567977777587270053299,101,4681728⟩
private def point572 : ℕ × Node := (46,node572)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass572 : run true 46 node572 = true := by
  apply cut_sound (refs := [point570, point571])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass570
    · exact pass571
  · decide +kernel

private def node573 : Node := ⟨[73, 127, 5835007, 16777183, 18874111, 33548287],[2],1329228031802248266146984726745629391,121,33548288⟩
private def point573 : ℕ × Node := (43,node573)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass573 : run true 43 node573 = true := by decide +kernel

private def node574 : Node := ⟨[73, 127, 16381, 73727, 5835007, 16777183],[2],2535301479052701873268678345581,102,16777184⟩
private def point574 : ℕ × Node := (45,node574)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass574 : run true 45 node574 = true := by
  apply cut_sound (refs := [point573])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass573
  · decide +kernel

private def node575 : Node := ⟨[73, 127, 16381, 524287, 5835007, 18874111],[2],20282411966734459263859701151437,105,18874112⟩
private def point575 : ℕ × Node := (45,node575)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass575 : run true 45 node575 = true := by decide +kernel

private def node576 : Node := ⟨[73, 127, 16381, 73727, 524287, 5835007],[2],79228175942773224028754741709,97,5835008⟩
private def point576 : ℕ × Node := (46,node576)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass576 : run true 46 node576 = true := by
  apply cut_sound (refs := [point574, point575])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass574
    · exact pass575
  · decide +kernel

private def node577 : Node := ⟨[73, 127, 991, 16381, 524287, 13565767],[2],2475880740017123209892508357,92,13565768⟩
private def point577 : ℕ × Node := (46,node577)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass577 : run true 46 node577 = true := by decide +kernel

private def node578 : Node := ⟨[23, 73, 127, 991, 16381, 16777183, 18874111],[2],2535301779224197981204664666667,102,18874112⟩
private def point578 : ℕ × Node := (45,node578)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass578 : run true 45 node578 = true := by decide +kernel

private def node579 : Node := ⟨[23, 73, 127, 991, 16381, 73727, 16777183],[2],9903523099809174830023851819,94,16777184⟩
private def point579 : ℕ × Node := (46,node579)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass579 : run true 46 node579 = true := by
  apply cut_sound (refs := [point578])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass578
  · decide +kernel

private def node580 : Node := ⟨[23, 73, 127, 991, 16381, 73727, 524287],[2],309485115315822259559826891,89,524288⟩
private def point580 : ℕ × Node := (47,node580)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass580 : run true 47 node580 = true := by
  apply cut_sound (refs := [point566, point568, point572, point576, point577, point579])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass566
    · exact pass568
    · exact pass572
    · exact pass576
    · exact pass577
    · exact pass579
  · decide +kernel

private def node581 : Node := ⟨[23, 127, 991, 16381, 73727, 672767],[],604463370301738960637083,80,672768⟩
private def point581 : ℕ × Node := (47,node581)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass581 : run true 47 node581 = true := by decide +kernel

private def node582 : Node := ⟨[23, 73, 127, 991, 16381, 73727],[2],590297137475890608693,70,73728⟩
private def point582 : ℕ × Node := (48,node582)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass582 : run true 48 node582 = true := by
  apply cut_sound (refs := [point580, point581])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass580
    · exact pass581
  · decide +kernel

private def node583 : Node := ⟨[23, 991, 16381, 74167, 524287],[2, 2],302231582244811670655069,79,524288⟩
private def point583 : ℕ × Node := (47,node583)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass583 : run true 47 node583 = true := by decide +kernel

private def node584 : Node := ⟨[127, 991, 16381, 94207, 524287, 672767],[2],158456610736203885266333735163,98,672768⟩
private def point584 : ℕ × Node := (46,node584)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass584 : run true 46 node584 = true := by decide +kernel

private def node585 : Node := ⟨[73, 127, 991, 16381, 94207],[2, 2],295149439012503259179,69,94208⟩
private def point585 : ℕ × Node := (48,node585)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass585 : run true 48 node585 = true := by
  apply cut_sound (refs := [point584])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass584
  · decide +kernel

private def node586 : Node := ⟨[73, 127, 991, 16381, 105983, 294911],[],1208929428750450181594181,81,294912⟩
private def point586 : ℕ × Node := (47,node586)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass586 : run true 47 node586 = true := by decide +kernel

private def node587 : Node := ⟨[73, 127, 991, 16381, 423931, 524287],[2],77371415711046714829536801,87,524288⟩
private def point587 : ℕ × Node := (46,node587)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass587 : run true 46 node587 = true := by decide +kernel

private def node588 : Node := ⟨[73, 127, 991, 16381, 105983],[2],36893723390290805139,66,105984⟩
private def point588 : ℕ × Node := (48,node588)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass588 : run true 48 node588 = true := by
  apply cut_sound (refs := [point586, point587])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass586
    · exact pass587
  · decide +kernel

private def node589 : Node := ⟨[127, 991, 16381, 149503, 847871, 4194271],[2],2535301392142450528256124603483,102,4194272⟩
private def point589 : ℕ × Node := (45,node589)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass589 : run true 45 node589 = true := by decide +kernel

private def node590 : Node := ⟨[16381, 131071, 149503, 1141631, 2991103],[2],2535301918421046393455431442277,102,2991104⟩
private def point590 : ℕ × Node := (45,node590)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass590 : run true 45 node590 = true := by decide +kernel

private def node591 : Node := ⟨[23, 127, 16381, 131071, 149503, 1141631],[2],2475881607456472249629422739,92,1141632⟩
private def point591 : ℕ × Node := (46,node591)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass591 : run true 46 node591 = true := by
  apply cut_sound (refs := [point590])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass590
  · decide +kernel

private def node592 : Node := ⟨[16381, 131071, 2029567, 2991103, 10764211],[2],324518619181492257274726753287393,109,10764212⟩
private def point592 : ℕ × Node := (43,node592)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass592 : run true 43 node592 = true := by decide +kernel

private def node593 : Node := ⟨[23, 16381, 2029567, 2691053, 4194271, 4681727],[],10384595556357198940681993351888897,114,4681728⟩
private def point593 : ℕ × Node := (43,node593)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass593 : run true 43 node593 = true := by decide +kernel

private def node594 : Node := ⟨[23, 127, 16381, 131071, 2029567, 2691053],[2],79228212359389327452664340073,97,2691054⟩
private def point594 : ℕ × Node := (45,node594)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass594 : run true 45 node594 = true := by
  apply cut_sound (refs := [point592, point593])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass592
    · exact pass593
  · decide +kernel

private def node595 : Node := ⟨[16381, 149503, 2029567, 2991103, 4194271],[2, 2],1298074770196879255085223673117101,111,4194272⟩
private def point595 : ℕ × Node := (44,node595)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass595 : run true 44 node595 = true := by decide +kernel

private def node596 : Node := ⟨[23, 127, 991, 16381, 131071, 149503],[2, 2],19342842001403497272275211,85,149504⟩
private def point596 : ℕ × Node := (47,node596)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass596 : run true 47 node596 = true := by
  apply cut_sound (refs := [point589, point591, point594, point595])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass589
    · exact pass591
    · exact pass594
    · exact pass595
  · decide +kernel

private def node597 : Node := ⟨[73, 127, 16381, 294911, 364687, 16777183, 18874367, 67108351],[],89202982087386112401637676589872812996335989,147,67108352⟩
private def point597 : ℕ × Node := (42,node597)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass597 : run true 42 node597 = true := by decide +kernel

private def node598 : Node := ⟨[73, 127, 131071, 294911, 364687, 16777183, 33548287],[2],170141192405368013974206871209872247201,128,33548288⟩
private def point598 : ℕ × Node := (43,node598)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass598 : run true 43 node598 = true := by decide +kernel

private def node599 : Node := ⟨[73, 127, 16381, 131071, 294911, 364687, 16777183],[2],83076756580517313355268564302222563,117,16777184⟩
private def point599 : ℕ × Node := (44,node599)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass599 : run true 44 node599 = true := by
  apply cut_sound (refs := [point597, point598])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass597
    · exact pass598
  · decide +kernel

private def node600 : Node := ⟨[73, 127, 16381, 131071, 294911, 364687, 524287, 18874367],[],5444518355319023812172170077969069053141,133,18874368⟩
private def point600 : ℕ × Node := (44,node600)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass600 : run true 44 node600 = true := by decide +kernel

private def node601 : Node := ⟨[73, 127, 16381, 131071, 294911, 364687, 524287],[2],2596148797883988072794681310463107,112,524288⟩
private def point601 : ℕ × Node := (45,node601)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass601 : run true 45 node601 = true := by
  apply cut_sound (refs := [point599, point600])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass599
    · exact pass600
  · decide +kernel

private def node602 : Node := ⟨[127, 131071, 294911, 429823, 524287, 33548287, 64946143],[2],5575186408919125669241903981402322641942871,143,64946144⟩
private def point602 : ℕ × Node := (42,node602)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass602 : run true 42 node602 = true := by decide +kernel

private def node603 : Node := ⟨[127, 16381, 131071, 294911, 429823, 524287, 64946143],[2],2722259069874542255700019172941719712773,132,64946144⟩
private def point603 : ℕ × Node := (43,node603)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass603 : run true 43 node603 = true := by decide +kernel

private def node604 : Node := ⟨[127, 16381, 131071, 294911, 429823, 524287, 2029567],[2],85070597243443157236824992251961864037,127,2029568⟩
private def point604 : ℕ × Node := (44,node604)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass604 : run true 44 node604 = true := by
  apply cut_sound (refs := [point602, point603])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass602
    · exact pass603
  · decide +kernel

private def node605 : Node := ⟨[127, 991, 16381, 131071, 294911, 524287, 3438583],[2],332307087574458145890642820776389421,119,3438584⟩
private def point605 : ℕ × Node := (44,node605)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass605 : run true 44 node605 = true := by decide +kernel

private def node606 : Node := ⟨[991, 16381, 294911, 429823, 4194271, 4681727, 16777183],[],174224579860726196621389632222006912737501,138,16777184⟩
private def point606 : ℕ × Node := (42,node606)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass606 : run true 42 node606 = true := by decide +kernel

private def node607 : Node := ⟨[127, 991, 16381, 131071, 294911, 429823, 524287],[2],41538398026895475153908970396983301,116,524288⟩
private def point607 : ℕ × Node := (45,node607)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass607 : run true 45 node607 = true := by
  apply cut_sound (refs := [point604, point605, point606])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass604
    · exact pass605
    · exact pass606
  · decide +kernel

private def node608 : Node := ⟨[127, 16381, 294911, 483551, 524287, 2029567, 4194271],[],340282395807963526457644641654601137341,129,4194272⟩
private def point608 : ℕ × Node := (43,node608)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass608 : run true 43 node608 = true := by decide +kernel

private def node609 : Node := ⟨[23, 127, 991, 16381, 131071, 294911, 1048573, 2691067],[],1329228092001995096591455512397619477,121,2691068⟩
private def point609 : ℕ × Node := (43,node609)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass609 : run true 43 node609 = true := by decide +kernel

private def node610 : Node := ⟨[23, 127, 991, 16381, 131071, 294911, 672767, 1048573],[],332307146485727124277672666904692177,119,1048574⟩
private def point610 : ℕ × Node := (44,node610)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass610 : run true 44 node610 = true := by
  apply cut_sound (refs := [point609])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass609
  · decide +kernel

private def node611 : Node := ⟨[16381, 131071, 294911, 524287, 2029567, 2691067, 2991103],[],1393796852303936729164349804347767617160433,141,2991104⟩
private def point611 : ℕ × Node := (42,node611)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass611 : run true 42 node611 = true := by decide +kernel

private def node612 : Node := ⟨[23, 127, 16381, 131071, 294911, 524287, 672767, 2029567],[],340282674858314809943519880388655958331,129,2029568⟩
private def point612 : ℕ × Node := (44,node612)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass612 : run true 44 node612 = true := by
  apply cut_sound (refs := [point611])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass611
  · decide +kernel

private def node613 : Node := ⟨[73, 127, 16381, 294911, 847871, 1048573, 2029567, 4194271],[],87112287658568713570777546177928322644687,137,4194272⟩
private def point613 : ℕ × Node := (42,node613)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass613 : run true 42 node613 = true := by decide +kernel

private def node614 : Node := ⟨[23, 73, 127, 991, 16381, 131071, 294911, 1048573],[2],324519180104141137496980295044767,109,1048574⟩
private def point614 : ℕ × Node := (45,node614)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass614 : run true 45 node614 = true := by decide +kernel

private def node615 : Node := ⟨[23, 73, 127, 991, 16381, 131071, 294911, 524287],[2],162259744795316915994288721861173,108,524288⟩
private def point615 : ℕ × Node := (46,node615)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass615 : run true 46 node615 = true := by
  apply cut_sound (refs := [point610, point612, point613, point614])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass610
    · exact pass612
    · exact pass613
    · exact pass614
  · decide +kernel

private def node616 : Node := ⟨[23, 73, 127, 991, 16381, 131071, 294911],[2],309486492694491597148677579,89,294912⟩
private def point616 : ℕ × Node := (47,node616)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass616 : run true 47 node616 = true := by
  apply cut_sound (refs := [point601, point607, point608, point615])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass601
    · exact pass607
    · exact pass608
    · exact pass615
  · decide +kernel

private def node617 : Node := ⟨[127, 16381, 524287, 729373, 2691067, 4194271, 18874367],[],43556143505729843216384504706683081089171,136,18874368⟩
private def point617 : ℕ × Node := (41,node617)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass617 : run true 41 node617 = true := by decide +kernel

private def node618 : Node := ⟨[127, 524287, 729373, 2691067, 4194271, 33548287],[2],42535297378032675036299244648792114759,126,33548288⟩
private def point618 : ℕ × Node := (41,node618)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass618 : run true 41 node618 = true := by decide +kernel

private def node619 : Node := ⟨[127, 16381, 524287, 729373, 2691067, 33554167],[2],166153505383808037503084175641471709,118,33554168⟩
private def point619 : ℕ × Node := (41,node619)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass619 : run true 41 node619 = true := by decide +kernel

private def node620 : Node := ⟨[127, 16381, 524287, 729373, 2691067, 4194271],[2],20769188791950934775585350351624917,115,4194272⟩
private def point620 : ℕ × Node := (42,node620)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass620 : run true 42 node620 = true := by
  apply cut_sound (refs := [point617, point618, point619])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass617
    · exact pass618
    · exact pass619
  · decide +kernel

private def node621 : Node := ⟨[16381, 131071, 524287, 729373, 2691067, 4681727],[],2658456231363386213136212585781288013,122,4681728⟩
private def point621 : ℕ × Node := (42,node621)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass621 : run true 42 node621 = true := by decide +kernel

private def node622 : Node := ⟨[127, 16381, 131071, 524287, 672767, 729373],[2],162259386418585416800504142575217,108,729374⟩
private def point622 : ℕ × Node := (44,node622)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass622 : run true 44 node622 = true := by
  apply cut_sound (refs := [point620, point621])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass620
    · exact pass621
  · decide +kernel

private def node623 : Node := ⟨[73, 127, 16381, 131071, 364687, 524287],[2, 2],79228442414680675373764056933,97,524288⟩
private def point623 : ℕ × Node := (46,node623)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass623 : run true 46 node623 = true := by
  apply cut_sound (refs := [point622])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass622
  · decide +kernel

private def node624 : Node := ⟨[23, 127, 991, 16381, 131071, 524287, 672767],[2],5070626681600247616972236320397,103,672768⟩
private def point624 : ℕ × Node := (46,node624)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass624 : run true 46 node624 = true := by decide +kernel

private def node625 : Node := ⟨[23, 73, 127, 991, 16381, 131071, 524287],[2, 2],4951791229075389673320420387,93,524288⟩
private def point625 : ℕ × Node := (47,node625)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass625 : run true 47 node625 = true := by
  apply cut_sound (refs := [point624])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass624
  · decide +kernel

private def node626 : Node := ⟨[23, 73, 127, 991, 16381, 131071],[2, 2],9444810245295782030301,74,131072⟩
private def point626 : ℕ × Node := (48,node626)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass626 : run true 48 node626 = true := by
  apply cut_sound (refs := [point596, point616, point623, point625])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass596
    · exact pass616
    · exact pass623
    · exact pass625
  · decide +kernel

private def node627 : Node := ⟨[127, 16381, 149503, 294911, 364687, 1048573],[2],81129648874356169101491784817473,107,1048574⟩
private def point627 : ℕ × Node := (44,node627)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass627 : run true 44 node627 = true := by decide +kernel

private def node628 : Node := ⟨[23, 127, 991, 16381, 149503, 294911, 524287],[2],2535310897182282664524094782093,102,524288⟩
private def point628 : ℕ × Node := (46,node628)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass628 : run true 46 node628 = true := by decide +kernel

private def node629 : Node := ⟨[23, 127, 991, 16381, 149503],[2, 2],147575298894518980341,68,149504⟩
private def point629 : ℕ × Node := (48,node629)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass629 : run true 48 node629 = true := by
  apply cut_sound (refs := [point627, point628])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass627
    · exact pass628
  · decide +kernel

private def node630 : Node := ⟨[23, 73, 127, 991, 16381, 294911],[2],2361212569481361988149,72,294912⟩
private def point630 : ℕ × Node := (48,node630)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass630 : run true 48 node630 = true := by decide +kernel

private def node631 : Node := ⟨[23, 73, 127, 991, 16381],[2, 2],72058733398660131,57,16382⟩
private def point631 : ℕ × Node := (49,node631)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass631 : run true 49 node631 = true := by
  apply cut_sound (refs := [point582, point583, point585, point588, point626, point629, point630])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass582
    · exact pass583
    · exact pass585
    · exact pass588
    · exact pass626
    · exact pass629
    · exact pass630
  · decide +kernel

private def node632 : Node := ⟨[23, 127, 8191, 71347, 149503],[2],590295863349484359363,70,149504⟩
private def point632 : ℕ × Node := (47,node632)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass632 : run true 47 node632 = true := by decide +kernel

private def node633 : Node := ⟨[23, 73, 127, 71347, 262111, 1048573],[2],9671407547067757088219889,84,1048574⟩
private def point633 : ℕ × Node := (45,node633)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass633 : run true 45 node633 = true := by decide +kernel

private def node634 : Node := ⟨[23, 73, 127, 71347, 262111],[2],9223399369493356293,64,262112⟩
private def point634 : ℕ × Node := (47,node634)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass634 : run true 47 node634 = true := by
  apply cut_sound (refs := [point633])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass633
  · decide +kernel

private def node635 : Node := ⟨[23, 73, 127, 71347, 294911, 524287, 1048447],[],633825633878409043895855488253,100,1048448⟩
private def point635 : ℕ × Node := (45,node635)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass635 : run true 45 node635 = true := by decide +kernel

private def node636 : Node := ⟨[127, 71347, 429823, 524287, 1048447],[2],4951768034895462711174787659,93,1048448⟩
private def point636 : ℕ × Node := (45,node636)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass636 : run true 45 node636 = true := by decide +kernel

private def node637 : Node := ⟨[23, 73, 127, 8191, 71347, 524287],[2],151116463572486911708571,78,524288⟩
private def point637 : ℕ × Node := (47,node637)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass637 : run true 47 node637 = true := by decide +kernel

private def node638 : Node := ⟨[23, 73, 127, 8191, 71347],[2],288232329949983333,59,71348⟩
private def point638 : ℕ × Node := (48,node638)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass638 : run true 48 node638 = true := by
  apply cut_sound (refs := [point632, point634, point635, point636, point637])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass632
    · exact pass634
    · exact pass635
    · exact pass636
    · exact pass637
  · decide +kernel

private def node639 : Node := ⟨[23, 127, 8191, 17837, 73727, 149503],[],1208926475116006604484619,81,149504⟩
private def point639 : ℕ × Node := (47,node639)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass639 : run true 47 node639 = true := by decide +kernel

private def node640 : Node := ⟨[73, 127, 262111, 1048573, 3391441, 4566271],[],10141205217313786688124913883051,104,4566272⟩
private def point640 : ℕ × Node := (43,node640)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass640 : run true 43 node640 = true := by decide +kernel

private def node641 : Node := ⟨[23, 73, 127, 17837, 73727, 262111, 1048573],[],19807051618053966553607237257,95,1048574⟩
private def point641 : ℕ × Node := (45,node641)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass641 : run true 45 node641 = true := by
  apply cut_sound (refs := [point640])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass640
  · decide +kernel

private def node642 : Node := ⟨[23, 73, 127, 8191, 17837, 73727],[],590300078817605547229,70,73728⟩
private def point642 : ℕ × Node := (48,node642)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass642 : run true 48 node642 = true := by
  apply cut_sound (refs := [point639, point641])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass639
    · exact pass641
  · decide +kernel

private def node643 : Node := ⟨[23, 17837, 74167, 262111],[2],18446808569537090331,65,262112⟩
private def point643 : ℕ × Node := (47,node643)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass643 : run true 47 node643 = true := by decide +kernel

private def node644 : Node := ⟨[23, 8191, 17837, 74167],[2],576464967105838011,60,74168⟩
private def point644 : ℕ × Node := (48,node644)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass644 : run true 48 node644 = true := by
  apply cut_sound (refs := [point643])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass643
  · decide +kernel

private def node645 : Node := ⟨[73, 127, 8191, 524287, 6782903, 33554167, 146120671],[],340282367380710183536392426083184219129,129,146120672⟩
private def point645 : ℕ × Node := (41,node645)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass645 : run true 41 node645 = true := by decide +kernel

private def node646 : Node := ⟨[73, 127, 8191, 4566271, 13565807, 16777183, 33554167],[],680564749021732960965628376372589167809,130,33554168⟩
private def point646 : ℕ × Node := (41,node646)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass646 : run true 41 node646 = true := by decide +kernel

private def node647 : Node := ⟨[73, 127, 8191, 524287, 4194271, 4566271, 13565807],[],2658456288551579340804143616254520313,122,13565808⟩
private def point647 : ℕ × Node := (43,node647)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass647 : run true 43 node647 = true := by
  apply cut_sound (refs := [point646])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass646
  · decide +kernel

private def node648 : Node := ⟨[73, 127, 8191, 94207, 16777183, 33554167, 36530167, 75497467],[],2854495392312706038993929088652533062703640931,152,75497468⟩
private def point648 : ℕ × Node := (39,node648)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass648 : run true 39 node648 = true := by decide +kernel

private def node649 : Node := ⟨[127, 8191, 94207, 4566271, 16777183, 33554167, 38273023, 75497467],[],187072210263804322390434344900854205110209948235853,168,75497468⟩
private def point649 : ℕ × Node := (39,node649)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass649 : run true 39 node649 = true := by decide +kernel

private def node650 : Node := ⟨[73, 127, 8191, 94207, 4194271, 4566271, 16777183, 18874367],[],11150373411460543764295581625157637959592439,144,18874368⟩
private def point650 : ℕ × Node := (42,node650)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass650 : run true 42 node650 = true := by
  apply cut_sound (refs := [point648, point649])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass648
    · exact pass649
  · decide +kernel

private def node651 : Node := ⟨[73, 8191, 16777183, 23928577, 33554167, 36530167],[2],680564752117671614559138969133549149441,130,36530168⟩
private def point651 : ℕ × Node := (40,node651)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass651 : run true 40 node651 = true := by decide +kernel

private def node652 : Node := ⟨[8191, 4566271, 16777183, 33554167, 38273023, 47857153],[2],89202981436822818278535781435418492663724687,147,47857154⟩
private def point652 : ℕ × Node := (39,node652)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass652 : run true 39 node652 = true := by decide +kernel

private def node653 : Node := ⟨[73, 8191, 4194271, 4566271, 16777183, 23928577],[2],10633824859850850102577661418547621329,124,23928578⟩
private def point653 : ℕ × Node := (42,node653)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass653 : run true 42 node653 = true := by
  apply cut_sound (refs := [point651, point652])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass651
    · exact pass652
  · decide +kernel

private def node654 : Node := ⟨[73, 8191, 524287, 4194271, 4566271, 18874367, 23928577],[],696898350630640188945044343851471966890903,140,23928578⟩
private def point654 : ℕ × Node := (42,node654)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass654 : run true 42 node654 = true := by decide +kernel

private def node655 : Node := ⟨[73, 8191, 524287, 4566271, 23928577, 33554167],[2],2658456294190565294616616496232710937,122,33554168⟩
private def point655 : ℕ × Node := (42,node655)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass655 : run true 42 node655 = true := by decide +kernel

private def node656 : Node := ⟨[73, 127, 8191, 94207, 524287, 4194271, 4566271],[2],166153530282437875950337758668423217,118,4566272⟩
private def point656 : ℕ × Node := (44,node656)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass656 : run true 44 node656 = true := by
  apply cut_sound (refs := [point645, point647, point650, point653, point654, point655])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass645
    · exact pass647
    · exact pass650
    · exact pass653
    · exact pass654
    · exact pass655
  · decide +kernel

private def node657 : Node := ⟨[73, 127, 8191, 17837, 94207, 524287, 4194271],[2],649037369803028421512033473564899,110,4194272⟩
private def point657 : ℕ × Node := (45,node657)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass657 : run true 45 node657 = true := by
  apply cut_sound (refs := [point656])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass656
  · decide +kernel

private def node658 : Node := ⟨[73, 127, 8191, 94207, 131071, 524287, 4566271],[2],5192299059276192415484531249036817,113,4566272⟩
private def point658 : ℕ × Node := (45,node658)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass658 : run true 45 node658 = true := by decide +kernel

private def node659 : Node := ⟨[73, 127, 94207, 131071, 1284263, 2096893],[],79228189519286112949577970781,97,2096894⟩
private def point659 : ℕ × Node := (44,node659)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass659 : run true 44 node659 = true := by decide +kernel

private def node660 : Node := ⟨[73, 127, 17837, 94207, 131071, 1048447],[2],4951768062155489096291507709,93,1048448⟩
private def point660 : ℕ × Node := (46,node660)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass660 : run true 46 node660 = true := by
  apply cut_sound (refs := [point659])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass659
  · decide +kernel

private def node661 : Node := ⟨[73, 127, 8191, 17837, 94207, 131071],[2],38685724883676152621662077,86,131072⟩
private def point661 : ℕ × Node := (47,node661)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass661 : run true 47 node661 = true := by
  apply cut_sound (refs := [point657, point658, point660])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass657
    · exact pass658
    · exact pass660
  · decide +kernel

private def node662 : Node := ⟨[127, 17837, 94207, 149503, 524287, 2096893],[2],81129650809123925355352083937857,107,2096894⟩
private def point662 : ℕ × Node := (44,node662)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass662 : run true 44 node662 = true := by decide +kernel

private def node663 : Node := ⟨[127, 94207, 149503, 524287, 1048447, 4566271],[2],10384597981743798425613083160099849,114,4566272⟩
private def point663 : ℕ × Node := (44,node663)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass663 : run true 44 node663 = true := by decide +kernel

private def node664 : Node := ⟨[127, 8191, 17837, 94207, 149503, 524287],[2],316913151876387623300611390059,99,524288⟩
private def point664 : ℕ × Node := (46,node664)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass664 : run true 46 node664 = true := by
  apply cut_sound (refs := [point662, point663])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass662
    · exact pass663
  · decide +kernel

private def node665 : Node := ⟨[73, 127, 17837, 94207, 262111],[2],9444793076443900211427,74,262112⟩
private def point665 : ℕ × Node := (47,node665)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass665 : run true 47 node665 = true := by decide +kernel

private def node666 : Node := ⟨[73, 127, 8191, 17837, 94207],[2],295150909687697145987,69,94208⟩
private def point666 : ℕ × Node := (48,node666)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass666 : run true 48 node666 = true := by
  apply cut_sound (refs := [point661, point664, point665])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass661
    · exact pass664
    · exact pass665
  · decide +kernel

private def node667 : Node := ⟨[73, 127, 17837, 105983, 524287, 2096893, 4194271],[],20769190615395382118584064375210657,115,4194272⟩
private def point667 : ℕ × Node := (43,node667)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass667 : run true 43 node667 = true := by decide +kernel

private def node668 : Node := ⟨[73, 127, 524287, 2096893, 6782911, 67108351, 146120671],[],174224572459546442498941142301773936977787,138,146120672⟩
private def point668 : ℕ × Node := (40,node668)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass668 : run true 40 node668 = true := by decide +kernel

private def node669 : Node := ⟨[73, 127, 131071, 524287, 2096893, 4566271, 6782911],[],10633824233889663925975909019697401627,124,6782912⟩
private def point669 : ℕ × Node := (42,node669)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass669 : run true 42 node669 = true := by
  apply cut_sound (refs := [point668])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass668
  · decide +kernel

private def node670 : Node := ⟨[73, 127, 105983, 131071, 524287, 2096893, 4566271],[],166153528150425127480915607713943131,118,4566272⟩
private def point670 : ℕ × Node := (43,node670)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass670 : run true 43 node670 = true := by
  apply cut_sound (refs := [point669])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass669
  · decide +kernel

private def node671 : Node := ⟨[73, 127, 17837, 105983, 131071, 524287, 1048447],[],324518835499104600979405657375403,109,1048448⟩
private def point671 : ℕ × Node := (45,node671)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass671 : run true 45 node671 = true := by
  apply cut_sound (refs := [point667, point670])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass667
    · exact pass670
  · decide +kernel

private def node672 : Node := ⟨[73, 127, 8191, 17837, 105983, 131071],[],4835721313875767291769557,83,131072⟩
private def point672 : ℕ × Node := (47,node672)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass672 : run true 47 node672 = true := by
  apply cut_sound (refs := [point671])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass671
  · decide +kernel

private def node673 : Node := ⟨[127, 8191, 17837, 105983, 149503, 524287],[],39614190706889190211471307219,96,524288⟩
private def point673 : ℕ × Node := (46,node673)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass673 : run true 46 node673 = true := by decide +kernel

private def node674 : Node := ⟨[73, 127, 8191, 17837, 105983],[],36893907224906861867,66,105984⟩
private def point674 : ℕ × Node := (48,node674)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass674 : run true 48 node674 = true := by
  apply cut_sound (refs := [point672, point673])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass672
    · exact pass673
  · decide +kernel

private def node675 : Node := ⟨[23, 127, 131071, 524221, 2691053, 4566271],[],633825403360908326012404621601,100,4566272⟩
private def point675 : ℕ × Node := (43,node675)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass675 : run true 43 node675 = true := by decide +kernel

private def node676 : Node := ⟨[131071, 149503, 524221, 2991103, 4566271],[2],324518618617834868411821386761637,109,4566272⟩
private def point676 : ℕ × Node := (43,node676)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass676 : run true 43 node676 = true := by decide +kernel

private def node677 : Node := ⟨[17837, 131071, 149503, 524221, 2991103],[2],1267651131587748635125172832639,101,2991104⟩
private def point677 : ℕ × Node := (44,node677)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass677 : run true 44 node677 = true := by
  apply cut_sound (refs := [point676])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass676
  · decide +kernel

private def node678 : Node := ⟨[23, 127, 149503, 524221, 4194271, 4566271],[2],10141207804393204480962212155059,104,4566272⟩
private def point678 : ℕ × Node := (43,node678)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass678 : run true 43 node678 = true := by decide +kernel

private def node679 : Node := ⟨[23, 127, 17837, 131071, 149503, 524221],[2],1237940972065426621283396073,91,524222⟩
private def point679 : ℕ × Node := (45,node679)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass679 : run true 45 node679 = true := by
  apply cut_sound (refs := [point675, point677, point678])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass675
    · exact pass677
    · exact pass678
  · decide +kernel

private def node680 : Node := ⟨[23, 127, 131071, 262111, 10764211, 16777183, 146120671],[],680564736418482659009102488137611446411,130,146120672⟩
private def point680 : ℕ × Node := (40,node680)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass680 : run true 40 node680 = true := by decide +kernel

private def node681 : Node := ⟨[23, 127, 131071, 262111, 524287, 2691053, 4566271],[],166153526578541609631411007424463317,118,4566272⟩
private def point681 : ℕ × Node := (43,node681)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass681 : run true 43 node681 = true := by
  apply cut_sound (refs := [point680])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass680
  · decide +kernel

private def node682 : Node := ⟨[17837, 149503, 262111, 524287, 2991103, 4194271],[2],10633825890878012878598120243788872363,124,4194272⟩
private def point682 : ℕ × Node := (43,node682)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass682 : run true 43 node682 = true := by decide +kernel

private def node683 : Node := ⟨[131071, 149503, 262111, 2991103, 4566271, 16777183],[2],2722259318680615697786428328267974757961,132,16777184⟩
private def point683 : ℕ × Node := (42,node683)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass683 : run true 42 node683 = true := by decide +kernel

private def node684 : Node := ⟨[131071, 149503, 262111, 524287, 2991103, 4566271],[2],85070608779382329104078625651435743529,127,4566272⟩
private def point684 : ℕ × Node := (43,node684)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass684 : run true 43 node684 = true := by
  apply cut_sound (refs := [point683])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass683
  · decide +kernel

private def node685 : Node := ⟨[23, 149503, 262111, 524287, 4194271, 4566271, 4681727],[],10889036642208109358939185658897860945367,134,4681728⟩
private def point685 : ℕ × Node := (42,node685)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass685 : run true 42 node685 = true := by decide +kernel

private def node686 : Node := ⟨[23, 127, 149503, 262111, 524287, 4194271, 4566271],[2],2658456779313246799154989004724165903,122,4566272⟩
private def point686 : ℕ × Node := (43,node686)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass686 : run true 43 node686 = true := by
  apply cut_sound (refs := [point685])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass685
  · decide +kernel

private def node687 : Node := ⟨[23, 127, 131071, 149503, 262111, 524287, 4566271],[2],83076794160741299551708405069248303,117,4566272⟩
private def point687 : ℕ × Node := (44,node687)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass687 : run true 44 node687 = true := by decide +kernel

private def node688 : Node := ⟨[23, 127, 17837, 131071, 149503, 262111, 524287],[2],324518798259048260627506081268541,109,524288⟩
private def point688 : ℕ × Node := (45,node688)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass688 : run true 45 node688 = true := by
  apply cut_sound (refs := [point681, point682, point684, point686, point687])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass681
    · exact pass682
    · exact pass684
    · exact pass686
    · exact pass687
  · decide +kernel

private def node689 : Node := ⟨[23, 127, 17837, 131071, 149503, 294911, 524287, 1048447],[],42535305404291066068872951994936030603,126,1048448⟩
private def point689 : ℕ × Node := (44,node689)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass689 : run true 44 node689 = true := by decide +kernel

private def node690 : Node := ⟨[23, 127, 8191, 131071, 149503, 294911, 1048573, 584482687],[],21778071562898588750036832459211944231611,135,584482688⟩
private def point690 : ℕ × Node := (42,node690)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass690 : run true 42 node690 = true := by decide +kernel

private def node691 : Node := ⟨[23, 127, 8191, 17837, 131071, 149503, 294911, 1048573],[],664614147018219767276711449581334561,120,1048574⟩
private def point691 : ℕ × Node := (44,node691)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass691 : run true 44 node691 = true := by
  apply cut_sound (refs := [point690])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass690
  · decide +kernel

private def node692 : Node := ⟨[23, 127, 8191, 17837, 131071, 149503, 294911],[],633827255725848145314357178357,100,294912⟩
private def point692 : ℕ × Node := (46,node692)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass692 : run true 46 node692 = true := by
  apply cut_sound (refs := [point689, point691])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass689
    · exact pass691
  · decide +kernel

private def node693 : Node := ⟨[23, 127, 17837, 131071, 149503, 1048447, 1048573],[2],2596155338759615685737336115042903,112,1048574⟩
private def point693 : ℕ × Node := (44,node693)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass693 : run true 44 node693 = true := by decide +kernel

private def node694 : Node := ⟨[23, 127, 8191, 17837, 131071, 149503, 524287],[2],10141251136121201715303448965021,104,524288⟩
private def point694 : ℕ × Node := (46,node694)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass694 : run true 46 node694 = true := by
  apply cut_sound (refs := [point693])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass693
  · decide +kernel

private def node695 : Node := ⟨[23, 127, 8191, 17837, 131071, 149503],[2],19342938383216066229571683,85,149504⟩
private def point695 : ℕ × Node := (47,node695)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass695 : run true 47 node695 = true := by
  apply cut_sound (refs := [point679, point688, point692, point694])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass679
    · exact pass688
    · exact pass692
    · exact pass694
  · decide +kernel

private def node696 : Node := ⟨[127, 17837, 131071, 262111, 294911, 429823],[],2535310409971332639841920213299,102,429824⟩
private def point696 : ℕ × Node := (45,node696)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass696 : run true 45 node696 = true := by decide +kernel

private def node697 : Node := ⟨[127, 17837, 131071, 262111, 429823],[2],77371795862962025012892981,87,429824⟩
private def point697 : ℕ × Node := (46,node697)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass697 : run true 46 node697 = true := by decide +kernel

private def node698 : Node := ⟨[23, 73, 127, 17837, 131071, 262111],[2],302234280747920050803813,79,262112⟩
private def point698 : ℕ × Node := (47,node698)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass698 : run true 47 node698 = true := by
  apply cut_sound (refs := [point696, point697])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass696
    · exact pass697
  · decide +kernel

private def node699 : Node := ⟨[23, 73, 127, 8191, 17837, 131071],[2],9444857307042486336453,74,131072⟩
private def point699 : ℕ × Node := (48,node699)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass699 : run true 48 node699 = true := by
  apply cut_sound (refs := [point695, point698])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass695
    · exact pass698
  · decide +kernel

private def node700 : Node := ⟨[23, 127, 8191, 17837, 149503],[2],147576034235002908573,68,149504⟩
private def point700 : ℕ × Node := (48,node700)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass700 : run true 48 node700 = true := by decide +kernel

private def node701 : Node := ⟨[23, 73, 127, 8191, 17837],[2],72059092454032443,57,17838⟩
private def point701 : ℕ × Node := (49,node701)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass701 : run true 49 node701 = true := by
  apply cut_sound (refs := [point638, point642, point644, point666, point674, point699, point700])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass638
    · exact pass642
    · exact pass644
    · exact pass666
    · exact pass674
    · exact pass699
    · exact pass700
  · decide +kernel

private def node702 : Node := ⟨[991, 8191, 18287, 60443],[],2305855990261568597,62,60444⟩
private def point702 : ℕ × Node := (48,node702)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass702 : run true 48 node702 = true := by decide +kernel

private def node703 : Node := ⟨[23, 991, 18287, 73727, 131071, 1048447, 38273023, 2147483647],[],89202980858690263158534027627456184746208153,147,2147483648⟩
private def point703 : ℕ × Node := (44,node703)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass703 : run true 44 node703 = true := by decide +kernel

private def node704 : Node := ⟨[23, 991, 18287, 73727, 131071, 1048447, 38273023],[],41538374917688145337729795354039399,116,38273024⟩
private def point704 : ℕ × Node := (45,node704)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass704 : run true 45 node704 = true := by
  apply cut_sound (refs := [point703])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass703
  · decide +kernel

private def node705 : Node := ⟨[23, 73, 991, 18287, 73727, 131071, 1048447],[],79228164678584041026868326049,97,1048448⟩
private def point705 : ℕ × Node := (46,node705)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass705 : run true 46 node705 = true := by
  apply cut_sound (refs := [point704])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass704
  · decide +kernel

private def node706 : Node := ⟨[23, 73, 8191, 18287, 73727, 2029567, 4194271],[],40564829347394546871033947654689,106,4194272⟩
private def point706 : ℕ × Node := (45,node706)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass706 : run true 45 node706 = true := by decide +kernel

private def node707 : Node := ⟨[23, 73, 991, 8191, 18287, 73727, 131071],[],618970626919893785809944097,90,131072⟩
private def point707 : ℕ × Node := (47,node707)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass707 : run true 47 node707 = true := by
  apply cut_sound (refs := [point705, point706])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass705
    · exact pass706
  · decide +kernel

private def node708 : Node := ⟨[23, 991, 8191, 18287, 73727, 149503],[],9671425142726145670493977,84,149504⟩
private def point708 : ℕ × Node := (47,node708)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass708 : run true 47 node708 = true := by decide +kernel

private def node709 : Node := ⟨[991, 18287, 73727, 262111, 429823, 524287],[],20282420991727293630199259549393,105,524288⟩
private def point709 : ℕ × Node := (45,node709)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass709 : run true 45 node709 = true := by decide +kernel

private def node710 : Node := ⟨[23, 991, 18287, 73727, 524221, 1048573, 38273023],[],166153499575537232825152027771786591,118,38273024⟩
private def point710 : ℕ × Node := (43,node710)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass710 : run true 43 node710 = true := by decide +kernel

private def node711 : Node := ⟨[23, 73, 991, 18287, 73727, 524221, 1048573],[],316912658532727294528997566441,99,1048574⟩
private def point711 : ℕ × Node := (44,node711)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass711 : run true 44 node711 = true := by
  apply cut_sound (refs := [point710])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass710
  · decide +kernel

private def node712 : Node := ⟨[23, 73, 18287, 73727, 524221, 524287, 2029567],[],324518711927876049506635042438723,109,2029568⟩
private def point712 : ℕ × Node := (44,node712)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass712 : run true 44 node712 = true := by decide +kernel

private def node713 : Node := ⟨[23, 73, 991, 18287, 73727, 262111],[],151116452108202711424447,78,262112⟩
private def point713 : ℕ × Node := (47,node713)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass713 : run true 47 node713 = true := by
  apply cut_sound (refs := [point709, point711, point712])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass709
    · exact pass711
    · exact pass712
  · decide +kernel

private def node714 : Node := ⟨[23, 73, 991, 8191, 18287, 73727],[],4722407145134269104607,73,73728⟩
private def point714 : ℕ × Node := (48,node714)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass714 : run true 48 node714 = true := by
  apply cut_sound (refs := [point707, point708, point713])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass707
    · exact pass708
    · exact pass713
  · decide +kernel

private def node715 : Node := ⟨[73, 991, 18287, 131071, 262111, 13565807],[],158456331496346929834602305879,98,13565808⟩
private def point715 : ℕ × Node := (45,node715)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass715 : run true 45 node715 = true := by decide +kernel

private def node716 : Node := ⟨[73, 991, 18287, 94207, 131071, 262111, 18874367],[],20769188712493325080064870455255193,115,18874368⟩
private def point716 : ℕ × Node := (45,node716)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass716 : run true 45 node716 = true := by decide +kernel

private def node717 : Node := ⟨[73, 991, 18287, 94207, 131071, 262111],[2],9903521448557184763896126111,94,262112⟩
private def point717 : ℕ × Node := (46,node717)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass717 : run true 46 node717 = true := by
  apply cut_sound (refs := [point715, point716])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass715
    · exact pass716
  · decide +kernel

private def node718 : Node := ⟨[73, 991, 8191, 18287, 94207, 131071, 294911],[],10141210266465324435992083648889,104,294912⟩
private def point718 : ℕ × Node := (46,node718)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass718 : run true 46 node718 = true := by decide +kernel

private def node719 : Node := ⟨[73, 991, 18287, 94207, 524287, 589751, 4194271],[],41538378536215551295519737157208993,116,4194272⟩
private def point719 : ℕ × Node := (44,node719)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass719 : run true 44 node719 = true := by decide +kernel

private def node720 : Node := ⟨[73, 991, 18287, 1048447, 1048573, 54263227, 67108351],[],1361129478354639092483223557838064402519,131,67108352⟩
private def point720 : ℕ × Node := (41,node720)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass720 : run true 41 node720 = true := by decide +kernel

private def node721 : Node := ⟨[73, 991, 1048447, 1048573, 13565807, 67108351, 74903551],[],1393796592913106722102082637777393351129067,141,74903552⟩
private def point721 : ℕ × Node := (41,node721)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass721 : run true 41 node721 = true := by decide +kernel

private def node722 : Node := ⟨[73, 991, 18287, 131071, 1048447, 1048573, 13565807],[],664614025254410520466575355111173659,120,13565808⟩
private def point722 : ℕ × Node := (43,node722)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass722 : run true 43 node722 = true := by
  apply cut_sound (refs := [point720, point721])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass720
    · exact pass721
  · decide +kernel

private def node723 : Node := ⟨[73, 991, 18287, 94207, 131071, 1048447, 18874313],[],83076754879205283821017081765322879,117,18874314⟩
private def point723 : ℕ × Node := (43,node723)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass723 : run true 43 node723 = true := by decide +kernel

private def node724 : Node := ⟨[73, 991, 18287, 94207, 131071, 1048447, 1048573, 18874367],[],87112291324230764420955243032554084562453,137,18874368⟩
private def point724 : ℕ × Node := (43,node724)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass724 : run true 43 node724 = true := by decide +kernel

private def node725 : Node := ⟨[73, 991, 18287, 94207, 131071, 1048447, 1048573],[2],41538379640391483316425774029560131,116,1048574⟩
private def point725 : ℕ × Node := (44,node725)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass725 : run true 44 node725 = true := by
  apply cut_sound (refs := [point722, point723, point724])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass722
    · exact pass723
    · exact pass724
  · decide +kernel

private def node726 : Node := ⟨[73, 18287, 524287, 2029567, 2096893, 67108351, 217052911],[],11150372663113227098084942409778979998693819,144,217052912⟩
private def point726 : ℕ × Node := (40,node726)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass726 : run true 40 node726 = true := by decide +kernel

private def node727 : Node := ⟨[73, 18287, 131071, 524287, 2029567, 2096893, 13565807],[],1361129502031210731743107062553719842363,131,13565808⟩
private def point727 : ℕ × Node := (42,node727)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass727 : run true 42 node727 = true := by
  apply cut_sound (refs := [point726])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass726
  · decide +kernel

private def node728 : Node := ⟨[73, 18287, 94207, 131071, 2096893, 16777183, 64946143],[2],87112288017849886262295507589617630698787,137,64946144⟩
private def point728 : ℕ × Node := (41,node728)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass728 : run true 41 node728 = true := by decide +kernel

private def node729 : Node := ⟨[73, 18287, 94207, 131071, 2029567, 2096893, 16777183],[2],2722259042473446654279505196361506577603,132,16777184⟩
private def point729 : ℕ × Node := (42,node729)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass729 : run true 42 node729 = true := by
  apply cut_sound (refs := [point728])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass728
  · decide +kernel

private def node730 : Node := ⟨[73, 18287, 94207, 524287, 2096893, 64946143, 67108351, 75497467],[],11692013126979710769650404843514770427147517457129,164,75497468⟩
private def point730 : ℕ × Node := (39,node730)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass730 : run true 39 node730 = true := by decide +kernel

private def node731 : Node := ⟨[73, 18287, 94207, 131071, 524287, 2096893, 18874367, 64946143],[],5708990945347614223615964047306087672561436309,153,64946144⟩
private def point731 : ℕ × Node := (41,node731)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass731 : run true 41 node731 = true := by
  apply cut_sound (refs := [point730])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass730
  · decide +kernel

private def node732 : Node := ⟨[73, 18287, 94207, 131071, 524287, 2029567, 2096893, 18874367],[],178405969789096195550543799092101195899154421,148,18874368⟩
private def point732 : ℕ × Node := (42,node732)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass732 : run true 42 node732 = true := by
  apply cut_sound (refs := [point731])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass731
  · decide +kernel

private def node733 : Node := ⟨[73, 18287, 94207, 131071, 524287, 2029567, 2096893],[2],85070600147907782017531723942260461667,127,2096894⟩
private def point733 : ℕ × Node := (43,node733)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass733 : run true 43 node733 = true := by
  apply cut_sound (refs := [point727, point729, point732])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass727
    · exact pass729
    · exact pass732
  · decide +kernel

private def node734 : Node := ⟨[73, 524287, 1048447, 2029567, 4681471, 33554167, 54263227],[],178405961921997333846871183369638011823664277,148,54263228⟩
private def point734 : ℕ × Node := (39,node734)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass734 : run true 39 node734 = true := by decide +kernel

private def node735 : Node := ⟨[73, 524287, 1048447, 4681471, 13565807, 33554167, 64946143],[],1427247699702413592230429354857963202569839553,151,64946144⟩
private def point735 : ℕ × Node := (39,node735)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass735 : run true 39 node735 = true := by decide +kernel

private def node736 : Node := ⟨[73, 94207, 1048447, 2029567, 4681471, 16777183, 33554167],[2],89202983863544907031340213007766408469324217,147,33554168⟩
private def point736 : ℕ × Node := (40,node736)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass736 : run true 40 node736 = true := by decide +kernel

private def node737 : Node := ⟨[73, 94207, 524287, 1048447, 2029567, 4194271, 4681471, 18874367],[],730750870428059223701009449840284439279793997847,160,18874368⟩
private def point737 : ℕ × Node := (41,node737)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass737 : run true 41 node737 = true := by decide +kernel

private def node738 : Node := ⟨[73, 94207, 524287, 1048447, 2029567, 4194271, 4681471],[2],348449186870878001540877373453772513457969,139,4681472⟩
private def point738 : ℕ × Node := (42,node738)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass738 : run true 42 node738 = true := by
  apply cut_sound (refs := [point734, point735, point736, point737])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass734
    · exact pass735
    · exact pass736
    · exact pass737
  · decide +kernel

private def node739 : Node := ⟨[73, 18287, 94207, 524287, 1048447, 2029567, 4194271],[2],1361129926962646145661913643884398291393,131,4194272⟩
private def point739 : ℕ × Node := (43,node739)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass739 : run true 43 node739 = true := by
  apply cut_sound (refs := [point738])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass738
  · decide +kernel

private def node740 : Node := ⟨[73, 18287, 94207, 131071, 524287, 1048447, 2029567],[2],42535320358870705530961800803422565793,126,2029568⟩
private def point740 : ℕ × Node := (44,node740)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass740 : run true 44 node740 = true := by
  apply cut_sound (refs := [point733, point739])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass733
    · exact pass739
  · decide +kernel

private def node741 : Node := ⟨[73, 991, 524287, 2096893, 4194271, 4681471, 13565807],[],5444518229647779374722546542384271941067,133,13565808⟩
private def point741 : ℕ × Node := (41,node741)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass741 : run true 41 node741 = true := by decide +kernel

private def node742 : Node := ⟨[73, 991, 94207, 2096893, 4194271, 4681471, 16777183],[2],10889036612939665763987491182719439862227,134,16777184⟩
private def point742 : ℕ × Node := (41,node742)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass742 : run true 41 node742 = true := by decide +kernel

private def node743 : Node := ⟨[73, 991, 94207, 524287, 2096893, 4194271, 4681471],[2],340282414436815676648678731686626233203,129,4681472⟩
private def point743 : ℕ × Node := (42,node743)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass743 : run true 42 node743 = true := by
  apply cut_sound (refs := [point741, point742])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass741
    · exact pass742
  · decide +kernel

private def node744 : Node := ⟨[73, 991, 18287, 94207, 524287, 2096893, 4194271],[2],1329228465327681892908102595605811491,121,4194272⟩
private def point744 : ℕ × Node := (43,node744)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass744 : run true 43 node744 = true := by
  apply cut_sound (refs := [point743])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass743
  · decide +kernel

private def node745 : Node := ⟨[73, 991, 18287, 94207, 131071, 524287, 2096893],[2],41538399445091791490191719921924291,116,2096894⟩
private def point745 : ℕ × Node := (44,node745)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass745 : run true 44 node745 = true := by
  apply cut_sound (refs := [point744])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass744
  · decide +kernel

private def node746 : Node := ⟨[73, 991, 18287, 94207, 131071, 524287, 1048447],[2],20769209627295314311467985336868289,115,1048448⟩
private def point746 : ℕ × Node := (45,node746)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass746 : run true 45 node746 = true := by
  apply cut_sound (refs := [point725, point740, point745])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass725
    · exact pass740
    · exact pass745
  · decide +kernel

private def node747 : Node := ⟨[73, 8191, 1048573, 2029567, 4681471, 33554167, 54263227],[],2787593155350696207183251961509091538535999,142,54263228⟩
private def point747 : ℕ × Node := (39,node747)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass747 : run true 39 node747 = true := by decide +kernel

private def node748 : Node := ⟨[73, 8191, 1048573, 2029567, 4194271, 4681471, 13565807],[],87112290306243255033991784791380996258667,137,13565808⟩
private def point748 : ℕ × Node := (41,node748)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass748 : run true 41 node748 = true := by
  apply cut_sound (refs := [point747])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass747
  · decide +kernel

private def node749 : Node := ⟨[73, 8191, 94207, 2029567, 4194271, 4681471, 18874313],[],10889036514039341915334002874476689136527,134,18874314⟩
private def point749 : ℕ × Node := (41,node749)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass749 : run true 41 node749 = true := by decide +kernel

private def node750 : Node := ⟨[73, 8191, 94207, 1048573, 2029567, 4194271, 4681471, 18874367],[],11417982351747047758999050066104032538238555589,154,18874368⟩
private def point750 : ℕ × Node := (41,node750)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass750 : run true 41 node750 = true := by decide +kernel

private def node751 : Node := ⟨[73, 8191, 18287, 94207, 1048573, 2029567, 4194271],[2],21267655111228845820212934086863076291,125,4194272⟩
private def point751 : ℕ × Node := (43,node751)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass751 : run true 43 node751 = true := by
  apply cut_sound (refs := [point748, point749, point750])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass748
    · exact pass749
    · exact pass750
  · decide +kernel

private def node752 : Node := ⟨[73, 991, 8191, 18287, 94207, 131071, 1048573],[2],324518900463682608510342931093443,109,1048574⟩
private def point752 : ℕ × Node := (45,node752)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass752 : run true 45 node752 = true := by
  apply cut_sound (refs := [point751])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass751
  · decide +kernel

private def node753 : Node := ⟨[73, 991, 8191, 18287, 94207, 131071, 524287],[2],162259604974954308157908094442817,108,524288⟩
private def point753 : ℕ × Node := (46,node753)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass753 : run true 46 node753 = true := by
  apply cut_sound (refs := [point719, point746, point752])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass719
    · exact pass746
    · exact pass752
  · decide +kernel

private def node754 : Node := ⟨[991, 18287, 94207, 131071, 672767, 1048447],[],40564879629209170388836701150257,106,1048448⟩
private def point754 : ℕ × Node := (45,node754)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass754 : run true 45 node754 = true := by decide +kernel

private def node755 : Node := ⟨[73, 991, 8191, 18287, 94207, 131071],[2],309486226007805473257792191,89,131072⟩
private def point755 : ℕ × Node := (47,node755)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass755 : run true 47 node755 = true := by
  apply cut_sound (refs := [point717, point718, point753, point754])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass717
    · exact pass718
    · exact pass753
    · exact pass754
  · decide +kernel

private def node756 : Node := ⟨[991, 18287, 94207, 149503, 262111],[2],154742668187224762920688551,88,262112⟩
private def point756 : ℕ × Node := (46,node756)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass756 : run true 46 node756 = true := by decide +kernel

private def node757 : Node := ⟨[18287, 94207, 149503, 1048573, 2029567, 2096893],[2],2658456219903818844783539950630265313,122,2096894⟩
private def point757 : ℕ × Node := (42,node757)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass757 : run true 42 node757 = true := by decide +kernel

private def node758 : Node := ⟨[991, 18287, 94207, 149503, 1048447, 1048573],[2],649037792376823053055695370243371,110,1048574⟩
private def point758 : ℕ × Node := (44,node758)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass758 : run true 44 node758 = true := by
  apply cut_sound (refs := [point757])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass757
  · decide +kernel

private def node759 : Node := ⟨[991, 18287, 94207, 149503, 524287, 1048447],[2],324519205674633457105429339281849,109,1048448⟩
private def point759 : ℕ × Node := (45,node759)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass759 : run true 45 node759 = true := by
  apply cut_sound (refs := [point758])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass758
  · decide +kernel

private def node760 : Node := ⟨[991, 8191, 18287, 94207, 149503, 524287],[2],2535308712487061956541982301497,102,524288⟩
private def point760 : ℕ × Node := (46,node760)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass760 : run true 46 node760 = true := by
  apply cut_sound (refs := [point759])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass759
  · decide +kernel

private def node761 : Node := ⟨[73, 991, 18287, 94207, 262111],[2],75558448844955671078241,77,262112⟩
private def point761 : ℕ × Node := (47,node761)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass761 : run true 47 node761 = true := by decide +kernel

private def node762 : Node := ⟨[73, 991, 8191, 18287, 94207],[2],2361210534807893990721,72,94208⟩
private def point762 : ℕ × Node := (48,node762)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass762 : run true 48 node762 = true := by
  apply cut_sound (refs := [point755, point756, point760, point761])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass755
    · exact pass756
    · exact pass760
    · exact pass761
  · decide +kernel

private def node763 : Node := ⟨[73, 8191, 18287, 131071, 423931, 524287, 2029567],[],166153557660061211068889706630640573,118,2029568⟩
private def point763 : ℕ × Node := (44,node763)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass763 : run true 44 node763 = true := by decide +kernel

private def node764 : Node := ⟨[73, 18287, 105983, 1048573, 2029567, 2096893, 33554167],[],5444518178267672967610152113587895055401,133,33554168⟩
private def point764 : ℕ × Node := (40,node764)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass764 : run true 40 node764 = true := by decide +kernel

private def node765 : Node := ⟨[73, 18287, 105983, 131071, 1048573, 2029567, 2096893],[],21267654838331172504971744572889530913,125,2096894⟩
private def point765 : ℕ × Node := (42,node765)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass765 : run true 42 node765 = true := by
  apply cut_sound (refs := [point764])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass764
  · decide +kernel

private def node766 : Node := ⟨[73, 991, 18287, 105983, 131071, 1048447, 1048573],[],5192303579030586989082850423918571,113,1048574⟩
private def point766 : ℕ × Node := (44,node766)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass766 : run true 44 node766 = true := by
  apply cut_sound (refs := [point765])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass765
  · decide +kernel

private def node767 : Node := ⟨[73, 991, 8191, 18287, 105983, 131071, 524287],[],20282474543718245095610462507897,105,524288⟩
private def point767 : ℕ × Node := (46,node767)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass767 : run true 46 node767 = true := by
  apply cut_sound (refs := [point766])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass766
  · decide +kernel

private def node768 : Node := ⟨[73, 991, 8191, 18287, 105983, 131071],[],38685823878368613174865031,86,131072⟩
private def point768 : ℕ × Node := (47,node768)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass768 : run true 47 node768 = true := by
  apply cut_sound (refs := [point763, point767])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass763
    · exact pass767
  · decide +kernel

private def node769 : Node := ⟨[991, 8191, 18287, 105983, 149503],[],604466566670781983944271,80,149504⟩
private def point769 : ℕ × Node := (47,node769)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass769 : run true 47 node769 = true := by decide +kernel

private def node770 : Node := ⟨[23, 991, 131071, 149503, 524287, 4681471, 603902587],[],170141184100769059166784320872460789587,128,603902588⟩
private def point770 : ℕ × Node := (41,node770)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass770 : run true 41 node770 = true := by decide +kernel

private def node771 : Node := ⟨[18287, 131071, 149503, 524221, 524287, 5835007],[2],1329228067924101640716374461573123467,121,5835008⟩
private def point771 : ℕ × Node := (43,node771)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass771 : run true 43 node771 = true := by decide +kernel

private def node772 : Node := ⟨[23, 991, 18287, 131071, 149503, 9435977, 16777183],[],332307018907496809343257963266841921,119,16777184⟩
private def point772 : ℕ × Node := (42,node772)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass772 : run true 42 node772 = true := by decide +kernel

private def node773 : Node := ⟨[23, 991, 18287, 131071, 149503, 524221, 16777183],[2],166153527062259897837456396391742397,118,16777184⟩
private def point773 : ℕ × Node := (43,node773)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass773 : run true 43 node773 = true := by decide +kernel

private def node774 : Node := ⟨[23, 991, 18287, 131071, 149503, 524221, 524287],[2],5192298030181291761406339890018333,113,524288⟩
private def point774 : ℕ × Node := (44,node774)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass774 : run true 44 node774 = true := by
  apply cut_sound (refs := [point770, point771, point772, point773])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass770
    · exact pass771
    · exact pass772
    · exact pass773
  · decide +kernel

private def node775 : Node := ⟨[23, 991, 18287, 131071, 149503, 524221],[2],9903541438527546480088844259,94,524222⟩
private def point775 : ℕ × Node := (45,node775)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass775 : run true 45 node775 = true := by
  apply cut_sound (refs := [point774])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass774
  · decide +kernel

private def node776 : Node := ⟨[23, 18287, 131071, 262111, 1048573, 2029567, 2691053],[],21267654637130051615023887364547188591,125,2691054⟩
private def point776 : ℕ × Node := (42,node776)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass776 : run true 42 node776 = true := by decide +kernel

private def node777 : Node := ⟨[23, 262111, 1048573, 2029567, 4194271, 4681471, 5382107],[],348449160807935667759270291463099795904057,139,5382108⟩
private def point777 : ℕ × Node := (40,node777)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass777 : run true 40 node777 = true := by decide +kernel

private def node778 : Node := ⟨[23, 18287, 149503, 262111, 1048573, 2029567, 4194271],[2],340282519513330093232694212637658601469,129,4194272⟩
private def point778 : ℕ × Node := (42,node778)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass778 : run true 42 node778 = true := by
  apply cut_sound (refs := [point777])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass777
  · decide +kernel

private def node779 : Node := ⟨[23, 991, 18287, 131071, 149503, 262111, 1048573],[2],5192302983189431815692654180695037,113,1048574⟩
private def point779 : ℕ × Node := (44,node779)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass779 : run true 44 node779 = true := by
  apply cut_sound (refs := [point776, point778])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass776
    · exact pass778
  · decide +kernel

private def node780 : Node := ⟨[23, 991, 18287, 131071, 149503, 262111, 524287],[2],2596153967484798519849409228002303,112,524288⟩
private def point780 : ℕ × Node := (45,node780)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass780 : run true 45 node780 = true := by
  apply cut_sound (refs := [point779])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass779
  · decide +kernel

private def node781 : Node := ⟨[23, 991, 18287, 131071, 149503, 262111],[2],4951780165224006164275309569,93,262112⟩
private def point781 : ℕ × Node := (46,node781)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass781 : run true 46 node781 = true := by
  apply cut_sound (refs := [point775, point780])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass775
    · exact pass780
  · decide +kernel

private def node782 : Node := ⟨[23, 991, 18287, 131071, 149503, 294911, 1048447, 1048573],[],680565176274549242986723635493534304971,130,1048574⟩
private def point782 : ℕ × Node := (43,node782)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass782 : run true 43 node782 = true := by decide +kernel

private def node783 : Node := ⟨[23, 991, 18287, 131071, 149503, 294911, 524287, 1048447],[],340282912656967706547641770942031332249,129,1048448⟩
private def point783 : ℕ × Node := (44,node783)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass783 : run true 44 node783 = true := by
  apply cut_sound (refs := [point782])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass782
  · decide +kernel

private def node784 : Node := ⟨[23, 991, 8191, 18287, 131071, 149503, 294911],[],5070625040769213144959396915431,103,294912⟩
private def point784 : ℕ × Node := (46,node784)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass784 : run true 46 node784 = true := by
  apply cut_sound (refs := [point783])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass783
  · decide +kernel

private def node785 : Node := ⟨[18287, 131071, 149503, 524287, 729373, 2096893],[2],664614266802795706368845044548384129,120,2096894⟩
private def point785 : ℕ × Node := (42,node785)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass785 : run true 42 node785 = true := by decide +kernel

private def node786 : Node := ⟨[18287, 131071, 149503, 524287, 729373, 1048447],[2],332307291877358906704012307934462891,119,1048448⟩
private def point786 : ℕ × Node := (43,node786)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass786 : run true 43 node786 = true := by
  apply cut_sound (refs := [point785])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass785
  · decide +kernel

private def node787 : Node := ⟨[8191, 18287, 131071, 149503, 524287, 729373],[2],2596153193978757919868686556679723,112,729374⟩
private def point787 : ℕ × Node := (44,node787)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass787 : run true 44 node787 = true := by
  apply cut_sound (refs := [point786])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass786
  · decide +kernel

private def node788 : Node := ⟨[18287, 131071, 149503, 364687, 1048447, 1048573],[2],332307430570181393016677754205486491,119,1048574⟩
private def point788 : ℕ × Node := (43,node788)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass788 : run true 43 node788 = true := by decide +kernel

private def node789 : Node := ⟨[8191, 18287, 131071, 149503, 364687, 524287],[2],1298078376705103272979876817891337,111,524288⟩
private def point789 : ℕ × Node := (45,node789)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass789 : run true 45 node789 = true := by
  apply cut_sound (refs := [point787, point788])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass787
    · exact pass788
  · decide +kernel

private def node790 : Node := ⟨[23, 991, 8191, 18287, 131071, 149503, 524287],[2],81130121008534493691933993562143,107,524288⟩
private def point790 : ℕ × Node := (46,node790)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass790 : run true 46 node790 = true := by decide +kernel

private def node791 : Node := ⟨[73, 18287, 131071, 262111, 294911, 364687],[],1267656426968546152058631904919,101,364688⟩
private def point791 : ℕ × Node := (45,node791)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass791 : run true 45 node791 = true := by decide +kernel

private def node792 : Node := ⟨[991, 18287, 131071, 294911, 429823, 524221, 524287],[],21267673391508915326735966160404695469,125,524288⟩
private def point792 : ℕ × Node := (43,node792)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass792 : run true 43 node792 = true := by decide +kernel

private def node793 : Node := ⟨[23, 73, 991, 18287, 131071, 262111, 294911],[],79228743936290771110218891841,97,294912⟩
private def point793 : ℕ × Node := (46,node793)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass793 : run true 46 node793 = true := by
  apply cut_sound (refs := [point791, point792])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass791
    · exact pass792
  · decide +kernel

private def node794 : Node := ⟨[73, 18287, 131071, 364687, 524221, 524287],[2],40564988459650897389726365502477,106,524288⟩
private def point794 : ℕ × Node := (44,node794)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass794 : run true 44 node794 = true := by decide +kernel

private def node795 : Node := ⟨[23, 73, 991, 18287, 131071, 262111],[2],2417877581462261292362679,82,262112⟩
private def point795 : ℕ × Node := (47,node795)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass795 : run true 47 node795 = true := by
  apply cut_sound (refs := [point793, point794])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass793
    · exact pass794
  · decide +kernel

private def node796 : Node := ⟨[23, 73, 991, 8191, 18287, 131071, 294911],[],2475907694000471960977612321,92,294912⟩
private def point796 : ℕ × Node := (47,node796)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass796 : run true 47 node796 = true := by decide +kernel

private def node797 : Node := ⟨[23, 73, 991, 8191, 18287, 131071],[2],75558962690453213507799,77,131072⟩
private def point797 : ℕ × Node := (48,node797)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass797 : run true 48 node797 = true := by
  apply cut_sound (refs := [point781, point784, point789, point790, point795, point796])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass781
    · exact pass784
    · exact pass789
    · exact pass790
    · exact pass795
    · exact pass796
  · decide +kernel

private def node798 : Node := ⟨[23, 991, 18287, 149503, 262111],[2],37779372746252078371839,76,262112⟩
private def point798 : ℕ × Node := (47,node798)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass798 : run true 47 node798 = true := by decide +kernel

private def node799 : Node := ⟨[23, 991, 8191, 18287, 149503],[2],1180609902539575881759,71,149504⟩
private def point799 : ℕ × Node := (48,node799)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass799 : run true 48 node799 = true := by
  apply cut_sound (refs := [point798])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass798
  · decide +kernel

private def node800 : Node := ⟨[23, 73, 991, 18287, 262111],[2],18447082737312306249,65,262112⟩
private def point800 : ℕ × Node := (48,node800)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass800 : run true 48 node800 = true := by decide +kernel

private def node801 : Node := ⟨[23, 73, 991, 8191, 18287],[2],576473534881500969,60,18288⟩
private def point801 : ℕ × Node := (49,node801)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass801 : run true 49 node801 = true := by
  apply cut_sound (refs := [point702, point714, point762, point768, point769, point797, point799, point800])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass702
    · exact pass714
    · exact pass762
    · exact pass768
    · exact pass769
    · exact pass797
    · exact pass799
    · exact pass800
  · decide +kernel

private def node802 : Node := ⟨[23, 991, 73727, 589751, 67108351, 151887871],[],2596148463238355537810276138768017,112,151887872⟩
private def point802 : ℕ × Node := (44,node802)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass802 : run true 44 node802 = true := by decide +kernel

private def node803 : Node := ⟨[23, 991, 18541, 73727, 131071, 589751],[],618970041040613974930798147,90,589752⟩
private def point803 : ℕ × Node := (46,node803)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass803 : run true 46 node803 = true := by
  apply cut_sound (refs := [point802])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass802
  · decide +kernel

private def node804 : Node := ⟨[991, 8191, 18541, 73727, 131071, 847871],[],316912824604871654891660558579,99,847872⟩
private def point804 : ℕ × Node := (46,node804)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass804 : run true 46 node804 = true := by decide +kernel

private def node805 : Node := ⟨[23, 73727, 1048447, 2029567, 33554167, 303775741],[2],85070592206114123223146539625444898219,127,303775742⟩
private def point805 : ℕ × Node := (41,node805)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass805 : run true 41 node805 = true := by decide +kernel

private def node806 : Node := ⟨[23, 18541, 73727, 1048447, 2029567, 33554167],[2],5192296938857806814403787401823419,113,33554168⟩
private def point806 : ℕ × Node := (43,node806)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass806 : run true 43 node806 = true := by
  apply cut_sound (refs := [point805])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass805
  · decide +kernel

private def node807 : Node := ⟨[1048447, 4194271, 54263071, 64946143, 303775741],[2],10889035758569972601804037954049778212613,134,303775742⟩
private def point807 : ℕ × Node := (40,node807)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass807 : run true 40 node807 = true := by decide +kernel

private def node808 : Node := ⟨[23, 18541, 73727, 1048447, 2029567, 4194271],[2],649037136700192028169144767910147,110,4194272⟩
private def point808 : ℕ × Node := (44,node808)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass808 : run true 44 node808 = true := by
  apply cut_sound (refs := [point806, point807])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass806
    · exact pass807
  · decide +kernel

private def node809 : Node := ⟨[23, 73727, 131071, 1048447, 2029567, 9492991],[2],10384595569180335516994626206430897,114,9492992⟩
private def point809 : ℕ × Node := (44,node809)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass809 : run true 44 node809 = true := by decide +kernel

private def node810 : Node := ⟨[23, 991, 18541, 2096893, 4194271, 18874111],[2],162259278145046024712031045975977,108,18874112⟩
private def point810 : ℕ × Node := (43,node810)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass810 : run true 43 node810 = true := by decide +kernel

private def node811 : Node := ⟨[23, 991, 18541, 73727, 33554167, 37744073],[],10141204850455836896799025843237,104,37744074⟩
private def point811 : ℕ × Node := (42,node811)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass811 : run true 42 node811 = true := by decide +kernel

private def node812 : Node := ⟨[23, 991, 18541, 73727, 2096893, 33554167],[2],5070602559569605028645329222353,103,33554168⟩
private def point812 : ℕ × Node := (43,node812)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass812 : run true 43 node812 = true := by
  apply cut_sound (refs := [point811])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass811
  · decide +kernel

private def node813 : Node := ⟨[23, 991, 18541, 73727, 2096893, 4194271],[2],633825338835816334021979256489,100,4194272⟩
private def point813 : ℕ × Node := (44,node813)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass813 : run true 44 node813 = true := by
  apply cut_sound (refs := [point810, point812])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass810
    · exact pass812
  · decide +kernel

private def node814 : Node := ⟨[18541, 131071, 2096893, 5835007, 18874111, 18874367],[],2722258995716117802289973560460656945849,132,18874368⟩
private def point814 : ℕ × Node := (42,node814)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass814 : run true 42 node814 = true := by decide +kernel

private def node815 : Node := ⟨[18541, 73727, 131071, 2096893, 5835007],[2],5070603050625026198027611971711,103,5835008⟩
private def point815 : ℕ × Node := (44,node815)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass815 : run true 44 node815 = true := by
  apply cut_sound (refs := [point814])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass814
  · decide +kernel

private def node816 : Node := ⟨[23, 991, 73727, 131071, 2096893, 9492991],[2],10141206770960253657819045386739,104,9492992⟩
private def point816 : ℕ × Node := (44,node816)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass816 : run true 44 node816 = true := by decide +kernel

private def node817 : Node := ⟨[23, 991, 73727, 1048447, 2373247, 4194271],[2],40564823938153725588737042712177,106,4194272⟩
private def point817 : ℕ × Node := (44,node817)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass817 : run true 44 node817 = true := by decide +kernel

private def node818 : Node := ⟨[23, 991, 73727, 131071, 1048447, 4746493],[2],2535301566460280269322012488563,102,4746494⟩
private def point818 : ℕ × Node := (44,node818)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass818 : run true 44 node818 = true := by decide +kernel

private def node819 : Node := ⟨[23, 991, 73727, 131071, 1048447, 2373247],[2],1267651050301171995477009693777,101,2373248⟩
private def point819 : ℕ × Node := (45,node819)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass819 : run true 45 node819 = true := by
  apply cut_sound (refs := [point817, point818])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass817
    · exact pass818
  · decide +kernel

private def node820 : Node := ⟨[23, 991, 18541, 73727, 1048447, 4194271],[2],316912820552310073979140607331,99,4194272⟩
private def point820 : ℕ × Node := (45,node820)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass820 : run true 45 node820 = true := by decide +kernel

private def node821 : Node := ⟨[23, 991, 18541, 73727, 131071, 1048447],[2],9903528003462779039914192131,94,1048448⟩
private def point821 : ℕ × Node := (46,node821)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass821 : run true 46 node821 = true := by
  apply cut_sound (refs := [point808, point809, point813, point815, point816, point819, point820])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass808
    · exact pass809
    · exact pass813
    · exact pass815
    · exact pass816
    · exact pass819
    · exact pass820
  · decide +kernel

private def node822 : Node := ⟨[23, 8191, 18541, 73727, 131071, 1141631],[],9903528774470394948961848907,94,1141632⟩
private def point822 : ℕ × Node := (46,node822)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass822 : run true 46 node822 = true := by decide +kernel

private def node823 : Node := ⟨[23, 8191, 73727, 131071, 2029567, 2373247],[2],20282426156544109645853206514097,105,2373248⟩
private def point823 : ℕ × Node := (45,node823)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass823 : run true 45 node823 = true := by decide +kernel

private def node824 : Node := ⟨[23, 991, 8191, 18541, 73727, 131071],[2],77371386323165236884589443,87,131072⟩
private def point824 : ℕ × Node := (47,node824)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass824 : run true 47 node824 = true := by
  apply cut_sound (refs := [point803, point804, point821, point822, point823])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass803
    · exact pass804
    · exact pass821
    · exact pass822
    · exact pass823
  · decide +kernel

private def node825 : Node := ⟨[23, 991, 18541, 73727, 262111, 294911],[],618971352661210119920164747,90,294912⟩
private def point825 : ℕ × Node := (46,node825)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass825 : run true 46 node825 = true := by decide +kernel

private def node826 : Node := ⟨[23, 991, 73727, 262111, 333737],[],37779028127051291247889,76,333738⟩
private def point826 : ℕ × Node := (46,node826)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass826 : run true 46 node826 = true := by decide +kernel

private def node827 : Node := ⟨[73727, 262111, 364687, 524287, 2373247],[2],20282419210727886819899314507623,105,2373248⟩
private def point827 : ℕ × Node := (44,node827)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass827 : run true 44 node827 = true := by decide +kernel

private def node828 : Node := ⟨[18541, 73727, 262111, 364687],[2],302232301872023340279387,79,364688⟩
private def point828 : ℕ × Node := (46,node828)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass828 : run true 46 node828 = true := by
  apply cut_sound (refs := [point827])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass827
  · decide +kernel

private def node829 : Node := ⟨[23, 1048573, 2029567, 9435977, 9492991, 18874111],[],21267648332788364938413011636835592877,125,18874112⟩
private def point829 : ℕ × Node := (40,node829)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass829 : run true 40 node829 = true := by decide +kernel

private def node830 : Node := ⟨[23, 73727, 524221, 1048573, 2029567, 9492991],[2],41538382252917500719394663867774073,116,9492992⟩
private def point830 : ℕ × Node := (42,node830)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass830 : run true 42 node830 = true := by decide +kernel

private def node831 : Node := ⟨[23, 18541, 73727, 524221, 1048573, 2029567],[2],81129661383998297358366447705723,107,2029568⟩
private def point831 : ℕ × Node := (43,node831)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass831 : run true 43 node831 = true := by
  apply cut_sound (refs := [point829, point830])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass829
    · exact pass830
  · decide +kernel

private def node832 : Node := ⟨[23, 991, 524221, 1048573, 4746493, 18874111],[2],2596148665016808278142002098006731,112,18874112⟩
private def point832 : ℕ × Node := (41,node832)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass832 : run true 41 node832 = true := by decide +kernel

private def node833 : Node := ⟨[23, 991, 73727, 524221, 1048573, 4746493],[2],10141206260029636570568827781067,104,4746494⟩
private def point833 : ℕ × Node := (42,node833)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass833 : run true 42 node833 = true := by
  apply cut_sound (refs := [point832])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass832
  · decide +kernel

private def node834 : Node := ⟨[23, 991, 73727, 524221, 1048573, 2373247],[2],5070604198298945116361228979993,103,2373248⟩
private def point834 : ℕ × Node := (43,node834)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass834 : run true 43 node834 = true := by
  apply cut_sound (refs := [point833])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass833
  · decide +kernel

private def node835 : Node := ⟨[23, 991, 18541, 73727, 524221, 1048573],[2],39614111991149990457147337179,96,1048574⟩
private def point835 : ℕ × Node := (44,node835)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass835 : run true 44 node835 = true := by
  apply cut_sound (refs := [point831, point834])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass831
    · exact pass834
  · decide +kernel

private def node836 : Node := ⟨[23, 18541, 73727, 524221, 524287, 2029567],[2],40564869377747009819178893380137,106,2029568⟩
private def point836 : ℕ × Node := (44,node836)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass836 : run true 44 node836 = true := by decide +kernel

private def node837 : Node := ⟨[23, 991, 18541, 73727, 524221, 524287],[2],19807074885109625220949238601,95,524288⟩
private def point837 : ℕ × Node := (45,node837)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass837 : run true 45 node837 = true := by
  apply cut_sound (refs := [point835, point836])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass835
    · exact pass836
  · decide +kernel

private def node838 : Node := ⟨[23, 991, 18541, 73727, 262111, 524287],[2],9903556334467655771684510691,94,524288⟩
private def point838 : ℕ × Node := (46,node838)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass838 : run true 46 node838 = true := by decide +kernel

private def node839 : Node := ⟨[8191, 18541, 73727, 294911, 364687],[],309486008438800455203395613,89,364688⟩
private def point839 : ℕ × Node := (46,node839)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass839 : run true 46 node839 = true := by decide +kernel

private def node840 : Node := ⟨[23, 991, 18541, 73727, 294911, 1048447, 1048573],[],2596154021266219178847876307628287,112,1048574⟩
private def point840 : ℕ × Node := (44,node840)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass840 : run true 44 node840 = true := by decide +kernel

private def node841 : Node := ⟨[23, 991, 8191, 18541, 73727, 294911, 524287],[],10141245989652804896924969764309,104,524288⟩
private def point841 : ℕ × Node := (46,node841)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass841 : run true 46 node841 = true := by
  apply cut_sound (refs := [point840])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass840
  · decide +kernel

private def node842 : Node := ⟨[8191, 73727, 333737, 364687],[],18889534333809239715431,75,364688⟩
private def point842 : ℕ × Node := (46,node842)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass842 : run true 46 node842 = true := by decide +kernel

private def node843 : Node := ⟨[23, 991, 73727, 333737, 524287, 1048447],[],79228439980864195061125357711,97,1048448⟩
private def point843 : ℕ × Node := (45,node843)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass843 : run true 45 node843 = true := by decide +kernel

private def node844 : Node := ⟨[18541, 73727, 589751, 729373, 1048573],[],158456434340207869632429446621,98,1048574⟩
private def point844 : ℕ × Node := (43,node844)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass844 : run true 43 node844 = true := by decide +kernel

private def node845 : Node := ⟨[8191, 18541, 73727, 364687, 524287],[2],4951783480972837121419696389,93,524288⟩
private def point845 : ℕ × Node := (46,node845)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass845 : run true 46 node845 = true := by
  apply cut_sound (refs := [point844])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass844
  · decide +kernel

private def node846 : Node := ⟨[23, 991, 8191, 18541, 73727, 524287],[2],309487316196666940440759171,89,524288⟩
private def point846 : ℕ × Node := (47,node846)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass846 : run true 47 node846 = true := by decide +kernel

private def node847 : Node := ⟨[23, 991, 8191, 18541, 73727],[2],590301335330967467133,70,73728⟩
private def point847 : ℕ × Node := (48,node847)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass847 : run true 48 node847 = true := by
  apply cut_sound (refs := [point824, point825, point826, point828, point837, point838, point839, point841, point842, point843, point845, point846])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass824
    · exact pass825
    · exact pass826
    · exact pass828
    · exact pass837
    · exact pass838
    · exact pass839
    · exact pass841
    · exact pass842
    · exact pass843
    · exact pass845
    · exact pass846
  · decide +kernel

private def node848 : Node := ⟨[94207, 262111, 2029567, 4194271, 9492991],[2, 2],41538375995887111023299376610179183,116,9492992⟩
private def point848 : ℕ × Node := (43,node848)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass848 : run true 43 node848 = true := by decide +kernel

private def node849 : Node := ⟨[262111, 13565807, 33554167, 64946143, 151887871],[2],2722258954392236992717521212303427369951,132,151887872⟩
private def point849 : ℕ × Node := (40,node849)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass849 : run true 40 node849 = true := by decide +kernel

private def node850 : Node := ⟨[18541, 262111, 2029567, 13565807, 33554167],[2],10384594017908836935977421950551149,114,33554168⟩
private def point850 : ℕ × Node := (42,node850)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass850 : run true 42 node850 = true := by
  apply cut_sound (refs := [point849])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass849
  · decide +kernel

private def node851 : Node := ⟨[18541, 262111, 2029567, 4194271, 13565807],[2],1298074290924537491999099770289637,111,13565808⟩
private def point851 : ℕ × Node := (43,node851)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass851 : run true 43 node851 = true := by
  apply cut_sound (refs := [point850])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass850
  · decide +kernel

private def node852 : Node := ⟨[18541, 94207, 262111, 33554167, 64946143, 75497467],[2],174224575532645183630702313247871942582607,138,75497468⟩
private def point852 : ℕ × Node := (40,node852)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass852 : run true 40 node852 = true := by decide +kernel

private def node853 : Node := ⟨[18541, 94207, 262111, 2029567, 18874367, 33554167],[2],1361129535335419678751381660809817357283,131,33554168⟩
private def point853 : ℕ × Node := (42,node853)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass853 : run true 42 node853 = true := by
  apply cut_sound (refs := [point852])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass852
  · decide +kernel

private def node854 : Node := ⟨[18541, 94207, 262111, 2029567, 4194271],[2, 2],81129649163234530137339616326333,107,4194272⟩
private def point854 : ℕ × Node := (44,node854)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass854 : run true 44 node854 = true := by
  apply cut_sound (refs := [point848, point851, point853])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass848
    · exact pass851
    · exact pass853
  · decide +kernel

private def node855 : Node := ⟨[94207, 131071, 2029567, 4717997, 9492991],[2],2596148568452861620342601311753749,112,9492992⟩
private def point855 : ℕ × Node := (43,node855)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass855 : run true 43 node855 = true := by decide +kernel

private def node856 : Node := ⟨[18541, 94207, 131071, 2029567, 4717997],[2],5070603206901229265125414205199,103,4717998⟩
private def point856 : ℕ × Node := (44,node856)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass856 : run true 44 node856 = true := by
  apply cut_sound (refs := [point855])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass855
  · decide +kernel

private def node857 : Node := ⟨[18541, 94207, 131071, 262111, 2029567],[2, 2],2535302140818824796879181352733,102,2029568⟩
private def point857 : ℕ × Node := (45,node857)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass857 : run true 45 node857 = true := by
  apply cut_sound (refs := [point854, point856])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass854
    · exact pass856
  · decide +kernel

private def node858 : Node := ⟨[991, 94207, 262111, 2373247, 4194271],[2, 2],5070603434501155166351204599503,103,4194272⟩
private def point858 : ℕ × Node := (44,node858)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass858 : run true 44 node858 = true := by decide +kernel

private def node859 : Node := ⟨[991, 94207, 131071, 2373247, 4717997],[2],316912723043764742081257862709,99,4717998⟩
private def point859 : ℕ × Node := (44,node859)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass859 : run true 44 node859 = true := by decide +kernel

private def node860 : Node := ⟨[991, 94207, 131071, 262111, 4746493],[2, 2],316912723447032017080669281357,99,4746494⟩
private def point860 : ℕ × Node := (44,node860)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass860 : run true 44 node860 = true := by decide +kernel

private def node861 : Node := ⟨[991, 18541, 94207, 131071, 262111],[2, 2],1237941108399700711386846909,91,262112⟩
private def point861 : ℕ × Node := (46,node861)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass861 : run true 46 node861 = true := by
  apply cut_sound (refs := [point857, point858, point859, point860])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass857
    · exact pass858
    · exact pass859
    · exact pass860
  · decide +kernel

private def node862 : Node := ⟨[991, 18541, 294911, 1048447, 4194271, 13565807],[],83076751565859674294690969130078083,117,13565808⟩
private def point862 : ℕ × Node := (43,node862)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass862 : run true 43 node862 = true := by decide +kernel

private def node863 : Node := ⟨[991, 18541, 94207, 294911, 1048447, 18874367, 33554167],[],87112287059838541497732313209724286910197,137,33554168⟩
private def point863 : ℕ × Node := (42,node863)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass863 : run true 42 node863 = true := by decide +kernel

private def node864 : Node := ⟨[8191, 94207, 131071, 294911, 2029567, 2373247],[2],332307123184683563216828846969738889,119,2373248⟩
private def point864 : ℕ × Node := (44,node864)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass864 : run true 44 node864 = true := by decide +kernel

private def node865 : Node := ⟨[991, 8191, 18541, 94207, 131071, 294911],[2],1267652232894542363959098878091,101,294912⟩
private def point865 : ℕ × Node := (46,node865)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass865 : run true 46 node865 = true := by
  apply cut_sound (refs := [point862, point863, point864])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass862
    · exact pass863
    · exact pass864
  · decide +kernel

private def node866 : Node := ⟨[991, 94207, 131071, 333737, 1048447],[2],9903527530341682049376671889,94,1048448⟩
private def point866 : ℕ × Node := (45,node866)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass866 : run true 45 node866 = true := by decide +kernel

private def node867 : Node := ⟨[8191, 94207, 1334947, 2029567, 4194271],[2],20282413704700251889938639785499,105,4194272⟩
private def point867 : ℕ × Node := (43,node867)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass867 : run true 43 node867 = true := by decide +kernel

private def node868 : Node := ⟨[991, 8191, 94207, 131071, 333737],[2],77371382626903141185433617,87,333738⟩
private def point868 : ℕ × Node := (46,node868)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass868 : run true 46 node868 = true := by
  apply cut_sound (refs := [point866, point867])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass866
    · exact pass867
  · decide +kernel

private def node869 : Node := ⟨[991, 94207, 131071, 589751, 1048573, 9492991],[2],166153502263864394386421920602900243,118,9492992⟩
private def point869 : ℕ × Node := (43,node869)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass869 : run true 43 node869 = true := by decide +kernel

private def node870 : Node := ⟨[991, 18541, 589751, 1048573, 54263227, 67108351],[],10633824126769075484496154406393627557,124,67108352⟩
private def point870 : ℕ × Node := (41,node870)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass870 : run true 41 node870 = true := by decide +kernel

private def node871 : Node := ⟨[991, 18541, 94207, 131071, 589751, 1048573],[2],324518593294179857151307615260393,109,1048574⟩
private def point871 : ℕ × Node := (44,node871)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass871 : run true 44 node871 = true := by
  apply cut_sound (refs := [point869, point870])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass869
    · exact pass870
  · decide +kernel

private def node872 : Node := ⟨[131071, 524287, 589751, 2029567, 2373247, 13565807],[],680564793744893883806190552862299477977,130,13565808⟩
private def point872 : ℕ × Node := (42,node872)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass872 : run true 42 node872 = true := by decide +kernel

private def node873 : Node := ⟨[94207, 131071, 524287, 589751, 2029567, 2373247],[2],42535302744534620240842888353157893393,126,2373248⟩
private def point873 : ℕ × Node := (43,node873)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass873 : run true 43 node873 = true := by
  apply cut_sound (refs := [point872])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass872
  · decide +kernel

private def node874 : Node := ⟨[18541, 94207, 524287, 589751, 2029567, 4194271],[2],10633827631519156006197817282754614179,124,4194272⟩
private def point874 : ℕ × Node := (43,node874)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass874 : run true 43 node874 = true := by decide +kernel

private def node875 : Node := ⟨[991, 94207, 524287, 589751, 2373247, 4194271],[2],664614274391675451899691424510871889,120,4194272⟩
private def point875 : ℕ × Node := (43,node875)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass875 : run true 43 node875 = true := by decide +kernel

private def node876 : Node := ⟨[991, 18541, 94207, 131071, 524287, 589751],[2],162259451390056462226557059624867,108,589752⟩
private def point876 : ℕ × Node := (45,node876)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass876 : run true 45 node876 = true := by
  apply cut_sound (refs := [point871, point873, point874, point875])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass871
    · exact pass873
    · exact pass874
    · exact pass875
  · decide +kernel

private def node877 : Node := ⟨[1048447, 1048573, 4194271, 9492991, 64946143, 108526463],[2],713623848412847926053094183421783616535254747,150,108526464⟩
private def point877 : ℕ × Node := (39,node877)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass877 : run true 39 node877 = true := by decide +kernel

private def node878 : Node := ⟨[18541, 1048447, 2029567, 4194271, 18874313, 217052911],[],174224572130973342710766471698656996131589,138,217052912⟩
private def point878 : ℕ × Node := (39,node878)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass878 : run true 39 node878 = true := by decide +kernel

private def node879 : Node := ⟨[18541, 1048447, 1048573, 2029567, 4194271, 18874367, 217052911],[],182687704946835196136934946040977723409990950423,158,217052912⟩
private def point879 : ℕ × Node := (39,node879)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass879 : run true 39 node879 = true := by decide +kernel

private def node880 : Node := ⟨[1048447, 1048573, 2029567, 33554167, 54263227, 303775741],[2],2854495388316041009991337096690700372324527869,152,303775742⟩
private def point880 : ℕ × Node := (37,node880)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass880 : run true 37 node880 = true := by decide +kernel

private def node881 : Node := ⟨[18541, 1048447, 1048573, 2029567, 33554167, 54263227],[2],174224573761364691613901391519417857673069,138,54263228⟩
private def point881 : ℕ × Node := (39,node881)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass881 : run true 39 node881 = true := by
  apply cut_sound (refs := [point880])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass880
  · decide +kernel

private def node882 : Node := ⟨[18541, 1048573, 13565807, 33554167, 64946143, 150976367],[],22300745361345053301620691376904616739050689,145,150976368⟩
private def point882 : ℕ × Node := (38,node882)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass882 : run true 38 node882 = true := by decide +kernel

private def node883 : Node := ⟨[1048447, 1048573, 33554167, 64946143, 151887871, 217052911],[2],182687705165726734546517534859025459922041409283,158,217052912⟩
private def point883 : ℕ × Node := (37,node883)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass883 : run true 37 node883 = true := by decide +kernel

private def node884 : Node := ⟨[1048447, 1048573, 13565807, 33554167, 64946143, 303775741],[2],22835963175751286764145850390685762106353813641,155,303775742⟩
private def point884 : ℕ × Node := (37,node884)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass884 : run true 37 node884 = true := by decide +kernel

private def node885 : Node := ⟨[18541, 1048447, 1048573, 13565807, 33554167, 64946143],[2],1393796594315951674014773326135034315376441,141,64946144⟩
private def point885 : ℕ × Node := (39,node885)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass885 : run true 39 node885 = true := by
  apply cut_sound (refs := [point882, point883, point884])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass882
    · exact pass883
    · exact pass884
  · decide +kernel

private def node886 : Node := ⟨[18541, 1048447, 1048573, 2029567, 4194271, 13565807],[2],5444518192638523862038369221513257932977,133,13565808⟩
private def point886 : ℕ × Node := (41,node886)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass886 : run true 41 node886 = true := by
  apply cut_sound (refs := [point878, point879, point881, point885])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass878
    · exact pass879
    · exact pass881
    · exact pass885
  · decide +kernel

private def node887 : Node := ⟨[18541, 94207, 1048447, 2029567, 4194271, 18874313, 18874367],[],1427247731063398797064786526180417013468083531,151,18874368⟩
private def point887 : ℕ × Node := (40,node887)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass887 : run true 40 node887 = true := by decide +kernel

private def node888 : Node := ⟨[1048447, 33554167, 64946143, 75497251, 108526463, 303775741],[],1461501640723812960964604323209548031680585208367,161,303775742⟩
private def point888 : ℕ × Node := (35,node888)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass888 : run true 35 node888 = true := by decide +kernel

private def node889 : Node := ⟨[18541, 94207, 1048447, 18874313, 33554167, 64946143],[2],174224577901636788736608428945103265585221,138,64946144⟩
private def point889 : ℕ × Node := (39,node889)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass889 : run true 39 node889 = true := by
  apply cut_sound (refs := [point888])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass888
  · decide +kernel

private def node890 : Node := ⟨[1048447, 1048573, 64946143, 75497467, 108526463, 303775741, 1073733343],[],49039857375892617809006849617130835334814502460679439763,186,1073733344⟩
private def point890 : ℕ × Node := (34,node890)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass890 : run true 34 node890 = true := by decide +kernel

private def node891 : Node := ⟨[1048447, 1048573, 33554167, 64946143, 75497467, 108526463, 151887871],[],766247774734364288400342112883818762954328978037224857,180,151887872⟩
private def point891 : ℕ × Node := (36,node891)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass891 : run true 36 node891 = true := by
  apply cut_sound (refs := [point890])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass890
  · decide +kernel

private def node892 : Node := ⟨[18541, 94207, 1048447, 1048573, 18874367, 33554167, 64946143],[2],182687710997814389717845427128275125570826764247,158,64946144⟩
private def point892 : ℕ × Node := (39,node892)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass892 : run true 39 node892 = true := by
  apply cut_sound (refs := [point891])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass891
  · decide +kernel

private def node893 : Node := ⟨[18541, 94207, 1048447, 1048573, 2029567, 4194271],[2, 2],340282412123737036597928736805697988393,129,4194272⟩
private def point893 : ℕ × Node := (42,node893)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass893 : run true 42 node893 = true := by
  apply cut_sound (refs := [point877, point886, point887, point889, point892])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass877
    · exact pass886
    · exact pass887
    · exact pass889
    · exact pass892
  · decide +kernel

private def node894 : Node := ⟨[94207, 131071, 1048447, 1048573, 2029567, 9492991],[2, 2],5444519318533951331007008585117956982643,133,9492992⟩
private def point894 : ℕ × Node := (42,node894)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass894 : run true 42 node894 = true := by decide +kernel

private def node895 : Node := ⟨[18541, 94207, 131071, 1048447, 1048573, 2029567],[2, 2],10633827914188267072854166424119862793,124,2029568⟩
private def point895 : ℕ × Node := (43,node895)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass895 : run true 43 node895 = true := by
  apply cut_sound (refs := [point893, point894])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass893
    · exact pass894
  · decide +kernel

private def node896 : Node := ⟨[991, 18541, 2096893, 4194271, 6782903, 2147477503],[2],5444517874893516812437832225585737135881,133,2147477504⟩
private def point896 : ℕ × Node := (40,node896)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass896 : run true 40 node896 = true := by decide +kernel

private def node897 : Node := ⟨[991, 18541, 1048573, 2096893, 4194271, 6782903],[2],2658455994838293588665536325424831771,122,6782904⟩
private def point897 : ℕ × Node := (41,node897)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass897 : run true 41 node897 = true := by
  apply cut_sound (refs := [point896])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass896
  · decide +kernel

private def node898 : Node := ⟨[991, 94207, 1048573, 2096893, 9492991, 33554167],[2, 2],1361129486080125294781558100504520664257,131,33554168⟩
private def point898 : ℕ × Node := (40,node898)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass898 : run true 40 node898 = true := by decide +kernel

private def node899 : Node := ⟨[991, 18541, 2096893, 4194271, 13565807, 18874313],[],10633824199820931333506271184174820591,124,18874314⟩
private def point899 : ℕ × Node := (40,node899)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass899 : run true 40 node899 = true := by decide +kernel

private def node900 : Node := ⟨[991, 18541, 1048573, 2096893, 4194271, 13565807, 75497467],[],44601490785844449997631889037926517312674937,146,75497468⟩
private def point900 : ℕ × Node := (39,node900)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass900 : run true 39 node900 = true := by decide +kernel

private def node901 : Node := ⟨[991, 18541, 1048573, 2096893, 4194271, 13565807, 18874367],[],11150372844153123099725364356993619491780837,144,18874368⟩
private def point901 : ℕ × Node := (40,node901)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass901 : run true 40 node901 = true := by
  apply cut_sound (refs := [point900])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass900
  · decide +kernel

private def node902 : Node := ⟨[991, 1048573, 33554167, 37744073, 151887871, 217052911],[],11150372682407479434283759920203311137673021,144,217052912⟩
private def point902 : ℕ × Node := (37,node902)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass902 : run true 37 node902 = true := by decide +kernel

private def node903 : Node := ⟨[991, 18541, 1048573, 13565807, 33554167, 37744073],[],85070593316581955168975747732876556167,127,37744074⟩
private def point903 : ℕ × Node := (39,node903)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass903 : run true 39 node903 = true := by
  apply cut_sound (refs := [point902])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass902
  · decide +kernel

private def node904 : Node := ⟨[991, 18541, 94207, 2096893, 18874313, 18874367, 33554167],[],11150372743020638360811769989332906015588969,144,33554168⟩
private def point904 : ℕ × Node := (39,node904)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass904 : run true 39 node904 = true := by decide +kernel

private def node905 : Node := ⟨[991, 18541, 94207, 2096893, 4194271, 18874313],[2],664614061480660479927263273392288119,120,18874314⟩
private def point905 : ℕ × Node := (41,node905)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass905 : run true 41 node905 = true := by
  apply cut_sound (refs := [point904])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass904
  · decide +kernel

private def node906 : Node := ⟨[991, 18541, 94207, 1048573, 2096893, 4194271, 18874367],[2],696898354131250681268165366042262078707133,140,18874368⟩
private def point906 : ℕ × Node := (41,node906)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass906 : run true 41 node906 = true := by decide +kernel

private def node907 : Node := ⟨[991, 18541, 94207, 1048573, 2096893, 4194271],[2, 2],332307048346641565855611915058150491,119,4194272⟩
private def point907 : ℕ × Node := (42,node907)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass907 : run true 42 node907 = true := by
  apply cut_sound (refs := [point897, point898, point899, point901, point903, point905, point906])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass897
    · exact pass898
    · exact pass899
    · exact pass901
    · exact pass903
    · exact pass905
    · exact pass906
  · decide +kernel

private def node908 : Node := ⟨[991, 18541, 94207, 131071, 1048573, 2096893],[2, 2],10384597736732475483406033925463291,114,2096894⟩
private def point908 : ℕ × Node := (43,node908)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass908 : run true 43 node908 = true := by
  apply cut_sound (refs := [point907])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass907
  · decide +kernel

private def node909 : Node := ⟨[991, 94207, 1048447, 1048573, 2373247, 4194271],[2, 2],21267652275228545772082019117174070963,125,4194272⟩
private def point909 : ℕ × Node := (42,node909)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass909 : run true 42 node909 = true := by decide +kernel

private def node910 : Node := ⟨[991, 1048447, 1048573, 4746493, 6782903, 18874367, 67108351],[],11417981731383100532955587048744658448343704271,154,67108352⟩
private def point910 : ℕ × Node := (39,node910)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass910 : run true 39 node910 = true := by decide +kernel

private def node911 : Node := ⟨[991, 94207, 131071, 1048447, 1048573, 4746493],[2, 2],1329228304072693481175927425844095097,121,4746494⟩
private def point911 : ℕ × Node := (42,node911)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass911 : run true 42 node911 = true := by
  apply cut_sound (refs := [point910])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass910
  · decide +kernel

private def node912 : Node := ⟨[991, 18541, 94207, 131071, 1048447, 1048573],[2, 2],5192301344553085790810788176149289,113,1048574⟩
private def point912 : ℕ × Node := (44,node912)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass912 : run true 44 node912 = true := by
  apply cut_sound (refs := [point895, point908, point909, point911])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass895
    · exact pass908
    · exact pass909
    · exact pass911
  · decide +kernel

private def node913 : Node := ⟨[94207, 524287, 1141631, 2096893, 4194271, 9492991],[2],10889037059645341053141020833386821317371,134,9492992⟩
private def point913 : ℕ × Node := (41,node913)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass913 : run true 41 node913 = true := by decide +kernel

private def node914 : Node := ⟨[18541, 94207, 524287, 1141631, 2096893, 4194271],[2],21267652747472768958306993788556741921,125,4194272⟩
private def point914 : ℕ × Node := (42,node914)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass914 : run true 42 node914 = true := by
  apply cut_sound (refs := [point913])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass913
  · decide +kernel

private def node915 : Node := ⟨[18541, 94207, 131071, 524287, 1141631, 2096893],[2],664614306816131647224095911508798721,120,2096894⟩
private def point915 : ℕ × Node := (43,node915)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass915 : run true 43 node915 = true := by
  apply cut_sound (refs := [point914])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass914
  · decide +kernel

private def node916 : Node := ⟨[94207, 524287, 1048447, 1141631, 4194271, 4746493],[2],2722259129319460488689271666135621341307,132,4746494⟩
private def point916 : ℕ × Node := (41,node916)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass916 : run true 41 node916 = true := by decide +kernel

private def node917 : Node := ⟨[94207, 131071, 524287, 1048447, 1141631, 2373247],[2],42535317998320143328916101865474665353,126,2373248⟩
private def point917 : ℕ × Node := (43,node917)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass917 : run true 43 node917 = true := by
  apply cut_sound (refs := [point916])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass916
  · decide +kernel

private def node918 : Node := ⟨[2096893, 2373247, 13565807, 16777183, 33554167, 64946143],[2],5708990826410796014356719064143831617681848803,153,64946144⟩
private def point918 : ℕ × Node := (37,node918)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass918 : run true 37 node918 = true := by decide +kernel

private def node919 : Node := ⟨[2029567, 2096893, 2373247, 4194271, 13565807, 16777183],[2],22300746423659334664620048951272531678884491,145,16777184⟩
private def point919 : ℕ × Node := (39,node919)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass919 : run true 39 node919 = true := by
  apply cut_sound (refs := [point918])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass918
  · decide +kernel

private def node920 : Node := ⟨[524287, 2029567, 2096893, 2373247, 4194271, 13565807],[2],696898367277813062735839002561742446054699,140,13565808⟩
private def point920 : ℕ × Node := (40,node920)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass920 : run true 40 node920 = true := by
  apply cut_sound (refs := [point919])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass919
  · decide +kernel

private def node921 : Node := ⟨[94207, 2029567, 2096893, 2373247, 16777183, 18874367, 33554167],[2],23384027269848355495045935211546118763672345249069,165,33554168⟩
private def point921 : ℕ × Node := (38,node921)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass921 : run true 38 node921 = true := by decide +kernel

private def node922 : Node := ⟨[94207, 2029567, 2096893, 2373247, 4194271, 16777183],[2, 2],1393796754222072779507238202929820726983219,141,16777184⟩
private def point922 : ℕ × Node := (40,node922)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass922 : run true 40 node922 = true := by
  apply cut_sound (refs := [point921])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass921
  · decide +kernel

private def node923 : Node := ⟨[94207, 524287, 2029567, 2096893, 2373247, 4194271, 18874367],[2],91343864689654690259843869518857581373551280133,157,18874368⟩
private def point923 : ℕ × Node := (40,node923)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass923 : run true 40 node923 = true := by decide +kernel

private def node924 : Node := ⟨[94207, 524287, 2029567, 2096893, 2373247, 4194271],[2, 2],43556151165593644138560770047001747521491,136,4194272⟩
private def point924 : ℕ × Node := (41,node924)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass924 : run true 41 node924 = true := by
  apply cut_sound (refs := [point920, point922, point923])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass920
    · exact pass922
    · exact pass923
  · decide +kernel

private def node925 : Node := ⟨[131071, 524287, 2029567, 2096893, 4746493, 6782903],[2],21778072976159374789251833571513395508249,135,6782904⟩
private def point925 : ℕ × Node := (40,node925)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass925 : run true 40 node925 = true := by decide +kernel

private def node926 : Node := ⟨[131071, 2029567, 2096893, 4746493, 13565807, 16777183, 18874367],[],2923003361455552465984017911509703455572004592327,162,18874368⟩
private def point926 : ℕ × Node := (38,node926)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass926 : run true 38 node926 = true := by decide +kernel

private def node927 : Node := ⟨[131071, 524287, 2029567, 2096893, 4746493, 13565807],[2],43556149163049166357186008502151869395681,136,13565808⟩
private def point927 : ℕ × Node := (40,node927)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass927 : run true 40 node927 = true := by
  apply cut_sound (refs := [point926])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass926
  · decide +kernel

private def node928 : Node := ⟨[94207, 131071, 524287, 2029567, 2096893, 4746493],[2, 2],2722259523361223945991771866329809235929,132,4746494⟩
private def point928 : ℕ × Node := (41,node928)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass928 : run true 41 node928 = true := by
  apply cut_sound (refs := [point925, point927])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass925
    · exact pass927
  · decide +kernel

private def node929 : Node := ⟨[94207, 524287, 2029567, 2096893, 2669903, 4194271],[2],5444519150601684680499651866118917655051,133,4194272⟩
private def point929 : ℕ × Node := (41,node929)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass929 : run true 41 node929 = true := by decide +kernel

private def node930 : Node := ⟨[18541, 94207, 524287, 2029567, 2096893, 4194271],[2, 2],340282574363844874121006046754281960873,129,4194272⟩
private def point930 : ℕ × Node := (42,node930)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass930 : run true 42 node930 = true := by decide +kernel

private def node931 : Node := ⟨[18541, 94207, 131071, 524287, 2029567, 2096893],[2, 2],10633832984192845787960382997219419273,124,2096894⟩
private def point931 : ℕ × Node := (43,node931)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass931 : run true 43 node931 = true := by
  apply cut_sound (refs := [point924, point928, point929, point930])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass924
    · exact pass928
    · exact pass929
    · exact pass930
  · decide +kernel

private def node932 : Node := ⟨[94207, 131071, 524287, 1048447, 2029567, 2373247],[2, 2],680565348781760100260718564083536958289,130,2373248⟩
private def point932 : ℕ × Node := (43,node932)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass932 : run true 43 node932 = true := by decide +kernel

private def node933 : Node := ⟨[991, 94207, 524287, 2096893, 2373247, 4194271],[2, 2],21267662415236009129688117276531758643,125,4194272⟩
private def point933 : ℕ × Node := (42,node933)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass933 : run true 42 node933 = true := by decide +kernel

private def node934 : Node := ⟨[991, 18541, 94207, 131071, 524287, 1048447],[2, 2],2596153148165844142474406360366691,112,1048448⟩
private def point934 : ℕ × Node := (45,node934)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass934 : run true 45 node934 = true := by
  apply cut_sound (refs := [point912, point915, point917, point931, point932, point933])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass912
    · exact pass915
    · exact pass917
    · exact pass931
    · exact pass932
    · exact pass933
  · decide +kernel

private def node935 : Node := ⟨[8191, 94207, 131071, 1048573, 1141631, 2373247],[2],664614343799924122018164876799382811,120,2373248⟩
private def point935 : ℕ × Node := (43,node935)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass935 : run true 43 node935 = true := by decide +kernel

private def node936 : Node := ⟨[8191, 18541, 94207, 131071, 1048573, 2029567],[2, 2],83076859817535932282460131203547529,117,2029568⟩
private def point936 : ℕ × Node := (44,node936)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass936 : run true 44 node936 = true := by decide +kernel

private def node937 : Node := ⟨[991, 8191, 18541, 94207, 131071, 1048573],[2, 2],40564892944740483508018207835817,106,1048574⟩
private def point937 : ℕ × Node := (45,node937)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass937 : run true 45 node937 = true := by
  apply cut_sound (refs := [point935, point936])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass935
    · exact pass936
  · decide +kernel

private def node938 : Node := ⟨[991, 8191, 18541, 94207, 131071],[2, 2],38685807230150388678726429,86,131072⟩
private def point938 : ℕ × Node := (47,node938)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass938 : run true 47 node938 = true := by
  apply cut_sound (refs := [point861, point865, point868, point876, point934, point937])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass861
    · exact pass865
    · exact pass868
    · exact pass876
    · exact pass934
    · exact pass937
  · decide +kernel

private def node939 : Node := ⟨[94207, 294911, 524221, 524287, 2029567, 4746493],[2],170141211107889671094003756652865777937,128,4746494⟩
private def point939 : ℕ × Node := (41,node939)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass939 : run true 41 node939 = true := by decide +kernel

private def node940 : Node := ⟨[991, 18541, 94207, 294911, 524221, 524287],[2],324518971397841797761433481559137,109,524288⟩
private def point940 : ℕ × Node := (44,node940)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass940 : run true 44 node940 = true := by
  apply cut_sound (refs := [point939])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass939
  · decide +kernel

private def node941 : Node := ⟨[991, 18541, 94207, 262111, 294911],[2],309486588879533600106309141,89,294912⟩
private def point941 : ℕ × Node := (46,node941)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass941 : run true 46 node941 = true := by
  apply cut_sound (refs := [point940])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass940
  · decide +kernel

private def node942 : Node := ⟨[991, 94207, 333737, 524221, 524287],[2],19807073938866529372665672819,95,524288⟩
private def point942 : ℕ × Node := (44,node942)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass942 : run true 44 node942 = true := by decide +kernel

private def node943 : Node := ⟨[991, 18541, 94207, 262111],[2, 2],9444813180640269101379,74,262112⟩
private def point943 : ℕ × Node := (47,node943)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass943 : run true 47 node943 = true := by
  apply cut_sound (refs := [point941, point942])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass941
    · exact pass942
  · decide +kernel

private def node944 : Node := ⟨[991, 8191, 18541, 94207, 294911],[2],9671492800806756368373621,84,294912⟩
private def point944 : ℕ × Node := (47,node944)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass944 : run true 47 node944 = true := by decide +kernel

private def node945 : Node := ⟨[991, 8191, 18541, 94207],[2, 2],295151537946230582499,69,94208⟩
private def point945 : ℕ × Node := (48,node945)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass945 : run true 48 node945 = true := by
  apply cut_sound (refs := [point938, point943, point944])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass938
    · exact pass943
    · exact pass944
  · decide +kernel

private def node946 : Node := ⟨[991, 18541, 105983, 9435977, 67108351],[],316912654680560957323678556747,99,67108352⟩
private def point946 : ℕ × Node := (43,node946)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass946 : run true 43 node946 = true := by decide +kernel

private def node947 : Node := ⟨[991, 18541, 105983, 131071, 524221],[2],309485051746614163960377759,89,524222⟩
private def point947 : ℕ × Node := (45,node947)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass947 : run true 45 node947 = true := by
  apply cut_sound (refs := [point946])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass946
  · decide +kernel

private def node948 : Node := ⟨[991, 18541, 105983, 131071, 262111, 16777183, 75497467],[],21778071698016665589309048230114746147201,135,75497468⟩
private def point948 : ℕ × Node := (42,node948)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass948 : run true 42 node948 = true := by decide +kernel

private def node949 : Node := ⟨[991, 18541, 105983, 131071, 262111, 16777183],[2],2596148626842672619781819091639627,112,16777184⟩
private def point949 : ℕ × Node := (44,node949)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass949 : run true 44 node949 = true := by
  apply cut_sound (refs := [point948])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass948
  · decide +kernel

private def node950 : Node := ⟨[991, 18541, 105983, 131071, 262111, 524287],[2],81129649424546677461141753421803,107,524288⟩
private def point950 : ℕ × Node := (45,node950)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass950 : run true 45 node950 = true := by
  apply cut_sound (refs := [point949])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass949
  · decide +kernel

private def node951 : Node := ⟨[991, 18541, 105983, 131071, 262111],[2],154742821058974717017858069,88,262112⟩
private def point951 : ℕ × Node := (46,node951)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass951 : run true 46 node951 = true := by
  apply cut_sound (refs := [point947, point950])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass947
    · exact pass950
  · decide +kernel

private def node952 : Node := ⟨[991, 8191, 18541, 105983, 131071, 294911, 524287],[],83076796262082093399157895062653197,117,524288⟩
private def point952 : ℕ × Node := (45,node952)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass952 : run true 45 node952 = true := by decide +kernel

private def node953 : Node := ⟨[18541, 105983, 131071, 294911, 1048447, 2029567],[],41538417273743677908441826051617299,116,2029568⟩
private def point953 : ℕ × Node := (44,node953)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass953 : run true 44 node953 = true := by decide +kernel

private def node954 : Node := ⟨[991, 8191, 18541, 105983, 131071, 294911],[],158456716001125515984866866931,98,294912⟩
private def point954 : ℕ × Node := (46,node954)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass954 : run true 46 node954 = true := by
  apply cut_sound (refs := [point952, point953])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass952
    · exact pass953
  · decide +kernel

private def node955 : Node := ⟨[8191, 105983, 131071, 333737, 524287, 2029567],[],10384598512629644729772415564211543,114,2029568⟩
private def point955 : ℕ × Node := (44,node955)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass955 : run true 44 node955 = true := by decide +kernel

private def node956 : Node := ⟨[991, 105983, 131071, 333737, 1048447],[],1237942401364610188956338249,91,1048448⟩
private def point956 : ℕ × Node := (45,node956)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass956 : run true 45 node956 = true := by decide +kernel

private def node957 : Node := ⟨[991, 8191, 105983, 131071, 333737],[],9671434235185490594890697,84,333738⟩
private def point957 : ℕ × Node := (46,node957)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass957 : run true 46 node957 = true := by
  apply cut_sound (refs := [point955, point956])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass955
    · exact pass956
  · decide +kernel

private def node958 : Node := ⟨[131071, 423931, 524287, 1048447, 2029567, 9492991],[2],1361129522344941944932600005168360038829,131,9492992⟩
private def point958 : ℕ × Node := (42,node958)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass958 : run true 42 node958 = true := by decide +kernel

private def node959 : Node := ⟨[18541, 423931, 1048447, 16777183, 18874367, 64946143, 67108351],[],2923003282303277107694182288566940665927074329057,162,67108352⟩
private def point959 : ℕ × Node := (39,node959)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass959 : run true 39 node959 = true := by decide +kernel

private def node960 : Node := ⟨[18541, 131071, 423931, 1048447, 2029567, 16777183, 18874367],[],178405967460102914056125455018341892137516993,148,18874368⟩
private def point960 : ℕ × Node := (41,node960)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass960 : run true 41 node960 = true := by
  apply cut_sound (refs := [point959])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass959
  · decide +kernel

private def node961 : Node := ⟨[18541, 131071, 423931, 524287, 1048447, 2029567],[2],2658456378374062358322612619755624279,122,2029568⟩
private def point961 : ℕ × Node := (43,node961)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass961 : run true 43 node961 = true := by
  apply cut_sound (refs := [point958, point960])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass958
    · exact pass960
  · decide +kernel

private def node962 : Node := ⟨[991, 18541, 524287, 2096893, 7630757, 67108351],[],2658456032429176317760567770018220579,122,67108352⟩
private def point962 : ℕ × Node := (41,node962)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass962 : run true 41 node962 = true := by decide +kernel

private def node963 : Node := ⟨[991, 18541, 131071, 423931, 524287, 2096893],[2],2596148848076659979688863577403173,112,2096894⟩
private def point963 : ℕ × Node := (43,node963)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass963 : run true 43 node963 = true := by
  apply cut_sound (refs := [point962])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass962
  · decide +kernel

private def node964 : Node := ⟨[991, 131071, 423931, 524287, 1048447, 2373247],[2],166153535503808586433799085395830989,118,2373248⟩
private def point964 : ℕ × Node := (43,node964)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass964 : run true 43 node964 = true := by decide +kernel

private def node965 : Node := ⟨[991, 18541, 131071, 423931, 524287, 1048447],[2],1298075043084902246192271113088567,111,1048448⟩
private def point965 : ℕ × Node := (44,node965)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass965 : run true 44 node965 = true := by
  apply cut_sound (refs := [point961, point963, point964])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass961
    · exact pass963
    · exact pass964
  · decide +kernel

private def node966 : Node := ⟨[8191, 18541, 131071, 1048573, 2029567, 122092111],[],1329228004258816550252236202727470057,121,122092112⟩
private def point966 : ℕ × Node := (41,node966)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass966 : run true 41 node966 = true := by decide +kernel

private def node967 : Node := ⟨[8191, 18541, 131071, 423931, 1048573, 2029567],[2],41538380916855465220720335574557573,116,2029568⟩
private def point967 : ℕ × Node := (43,node967)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass967 : run true 43 node967 = true := by
  apply cut_sound (refs := [point966])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass966
  · decide +kernel

private def node968 : Node := ⟨[991, 8191, 131071, 423931, 1048573, 4746493],[2],5192296891166315522776979041329717,113,4746494⟩
private def point968 : ℕ × Node := (42,node968)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass968 : run true 42 node968 = true := by decide +kernel

private def node969 : Node := ⟨[991, 8191, 18541, 131071, 423931, 1048573],[2],20282422550526179245983922952229,105,1048574⟩
private def point969 : ℕ × Node := (44,node969)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass969 : run true 44 node969 = true := by
  apply cut_sound (refs := [point967, point968])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass967
    · exact pass968
  · decide +kernel

private def node970 : Node := ⟨[8191, 423931, 524287, 2029567, 4194271, 4746493],[2],170141222393020967647463971387604066151,128,4746494⟩
private def point970 : ℕ × Node := (41,node970)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass970 : run true 41 node970 = true := by decide +kernel

private def node971 : Node := ⟨[8191, 18541, 131071, 423931, 524287, 2029567],[2],20769210265527913930814356823395287,115,2029568⟩
private def point971 : ℕ × Node := (44,node971)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass971 : run true 44 node971 = true := by
  apply cut_sound (refs := [point970])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass970
  · decide +kernel

private def node972 : Node := ⟨[991, 8191, 18541, 131071, 423931, 524287],[2],10141220946703490303812107514551,104,524288⟩
private def point972 : ℕ × Node := (45,node972)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass972 : run true 45 node972 = true := by
  apply cut_sound (refs := [point965, point969, point971])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass965
    · exact pass969
    · exact pass971
  · decide +kernel

private def node973 : Node := ⟨[991, 18541, 131071, 423931, 1048447],[2],2475886381094519311354794441,92,1048448⟩
private def point973 : ℕ × Node := (45,node973)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass973 : run true 45 node973 = true := by decide +kernel

private def node974 : Node := ⟨[991, 18541, 105983, 131071, 589751, 1048573],[],40564872005379482063101037535713,106,1048574⟩
private def point974 : ℕ × Node := (44,node974)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass974 : run true 44 node974 = true := by decide +kernel

private def node975 : Node := ⟨[18541, 105983, 131071, 1048447, 1048573, 1141631],[],83076846726314860054962146299977401,117,1141632⟩
private def point975 : ℕ × Node := (43,node975)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass975 : run true 43 node975 = true := by decide +kernel

private def node976 : Node := ⟨[105983, 1048573, 2029567, 2096893, 4194271, 4746493],[2],21778075911138328830274160596228932379731,135,4746494⟩
private def point976 : ℕ × Node := (39,node976)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass976 : run true 39 node976 = true := by decide +kernel

private def node977 : Node := ⟨[18541, 105983, 131071, 1048573, 2029567, 2096893],[2],2658458846217939403567718998774863747,122,2096894⟩
private def point977 : ℕ × Node := (42,node977)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass977 : run true 42 node977 = true := by
  apply cut_sound (refs := [point976])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass976
  · decide +kernel

private def node978 : Node := ⟨[991, 18541, 105983, 131071, 1048447, 1048573],[2],649038433567415598236389326191649,110,1048574⟩
private def point978 : ℕ × Node := (44,node978)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass978 : run true 44 node978 = true := by
  apply cut_sound (refs := [point975, point977])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass975
    · exact pass977
  · decide +kernel

private def node979 : Node := ⟨[991, 18541, 105983, 131071, 524287, 1048447],[2],324519526270235474070533811819531,109,1048448⟩
private def point979 : ℕ × Node := (45,node979)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass979 : run true 45 node979 = true := by
  apply cut_sound (refs := [point978])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass978
  · decide +kernel

private def node980 : Node := ⟨[991, 8191, 18541, 105983, 131071, 524287],[2],2535311217142591631347833941643,102,524288⟩
private def point980 : ℕ × Node := (46,node980)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass980 : run true 46 node980 = true := by
  apply cut_sound (refs := [point974, point979])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass974
    · exact pass979
  · decide +kernel

private def node981 : Node := ⟨[991, 8191, 18541, 105983, 131071],[2],4835731607197187096662389,83,131072⟩
private def point981 : ℕ × Node := (47,node981)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass981 : run true 47 node981 = true := by
  apply cut_sound (refs := [point951, point954, point957, point972, point973, point980])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass951
    · exact pass954
    · exact pass957
    · exact pass972
    · exact pass973
    · exact pass980
  · decide +kernel

private def node982 : Node := ⟨[991, 18541, 105983, 262111, 294911],[],38685869237388127020599981,86,294912⟩
private def point982 : ℕ × Node := (46,node982)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass982 : run true 46 node982 = true := by decide +kernel

private def node983 : Node := ⟨[991, 105983, 262111, 333737],[],2361199005018677601047,72,333738⟩
private def point983 : ℕ × Node := (46,node983)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass983 : run true 46 node983 = true := by decide +kernel

private def node984 : Node := ⟨[991, 18541, 105983, 262111],[2],1180603040023916175339,71,262112⟩
private def point984 : ℕ × Node := (47,node984)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass984 : run true 47 node984 = true := by
  apply cut_sound (refs := [point982, point983])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass982
    · exact pass983
  · decide +kernel

private def node985 : Node := ⟨[991, 8191, 18541, 105983],[2],36893985757316165259,66,105984⟩
private def point985 : ℕ × Node := (48,node985)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass985 : run true 48 node985 = true := by
  apply cut_sound (refs := [point981, point984])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass981
    · exact pass984
  · decide +kernel

private def node986 : Node := ⟨[23, 991, 131071, 294911, 524221, 524287, 1334947],[],83076793538002470760013542583573489,117,1334948⟩
private def point986 : ℕ × Node := (42,node986)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass986 : run true 42 node986 = true := by decide +kernel

private def node987 : Node := ⟨[23, 991, 131071, 294911, 333737, 524221, 524287],[],20769213942570252290191775150035219,115,524288⟩
private def point987 : ℕ × Node := (43,node987)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass987 : run true 43 node987 = true := by
  apply cut_sound (refs := [point986])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass986
  · decide +kernel

private def node988 : Node := ⟨[23, 991, 131071, 262111, 294911, 333737],[],19807141471908611685381053167,95,333738⟩
private def point988 : ℕ × Node := (45,node988)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass988 : run true 45 node988 = true := by
  apply cut_sound (refs := [point987])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass987
  · decide +kernel

private def node989 : Node := ⟨[18541, 131071, 294911, 524221, 524287, 729373],[2],332307051978194774988524338343448483,119,729374⟩
private def point989 : ℕ × Node := (42,node989)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass989 : run true 42 node989 = true := by decide +kernel

private def node990 : Node := ⟨[18541, 131071, 294911, 364687, 524221, 1048573],[2],332307190670917136227203101676395283,119,1048574⟩
private def point990 : ℕ × Node := (42,node990)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass990 : run true 42 node990 = true := by decide +kernel

private def node991 : Node := ⟨[18541, 131071, 262111, 294911, 729373, 1048573],[2],332307368970694796789741978921448387,119,1048574⟩
private def point991 : ℕ × Node := (42,node991)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass991 : run true 42 node991 = true := by decide +kernel

private def node992 : Node := ⟨[18541, 131071, 262111, 294911, 364687],[2],158457172069847004008290826661,98,364688⟩
private def point992 : ℕ × Node := (45,node992)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass992 : run true 45 node992 = true := by
  apply cut_sound (refs := [point989, point990, point991])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass989
    · exact pass990
    · exact pass991
  · decide +kernel

private def node993 : Node := ⟨[23, 991, 18541, 131071, 294911, 524221, 524287],[2],10384638087424395345472666583301303,114,524288⟩
private def point993 : ℕ × Node := (44,node993)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass993 : run true 44 node993 = true := by decide +kernel

private def node994 : Node := ⟨[333737, 524221, 524287, 729373, 4194271],[2],649037312183946538092955191267321,110,4194272⟩
private def point994 : ℕ × Node := (41,node994)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass994 : run true 41 node994 = true := by decide +kernel

private def node995 : Node := ⟨[131071, 333737, 364687, 524221, 524287],[2],10141224324756872381199840326499,104,524288⟩
private def point995 : ℕ × Node := (43,node995)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass995 : run true 43 node995 = true := by
  apply cut_sound (refs := [point994])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass994
  · decide +kernel

private def node996 : Node := ⟨[131071, 262111, 333737, 364687],[2],9671462071422148214478207,84,364688⟩
private def point996 : ℕ × Node := (45,node996)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass996 : run true 45 node996 = true := by
  apply cut_sound (refs := [point995])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass995
  · decide +kernel

private def node997 : Node := ⟨[23, 991, 131071, 333737, 524221],[2],1208933767762150819813803,81,524222⟩
private def point997 : ℕ × Node := (45,node997)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass997 : run true 45 node997 = true := by decide +kernel

private def node998 : Node := ⟨[23, 991, 18541, 131071, 262111],[2, 2],302234924084124495652101,79,262112⟩
private def point998 : ℕ × Node := (47,node998)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass998 : run true 47 node998 = true := by
  apply cut_sound (refs := [point988, point992, point993, point996, point997])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass988
    · exact pass992
    · exact pass993
    · exact pass996
    · exact pass997
  · decide +kernel

private def node999 : Node := ⟨[8191, 131071, 294911, 333737, 364687, 524287],[],5192318962297945450644608512511591,113,524288⟩
private def point999 : ℕ × Node := (44,node999)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass999 : run true 44 node999 = true := by decide +kernel

private def node1000 : Node := ⟨[23, 991, 8191, 18541, 131071, 294911],[2],309488693585131406063872899,89,294912⟩
private def point1000 : ℕ × Node := (47,node1000)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1000 : run true 47 node1000 = true := by
  apply cut_sound (refs := [point999])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass999
  · decide +kernel

private def node1001 : Node := ⟨[23, 991, 8191, 131071, 333737],[2],18889698222199754235513,75,333738⟩
private def point1001 : ℕ × Node := (47,node1001)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1001 : run true 47 node1001 = true := by decide +kernel

private def node1002 : Node := ⟨[23, 991, 18541, 262111, 294911],[2],75559051283124107576349,77,294912⟩
private def point1002 : ℕ × Node := (47,node1002)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1002 : run true 47 node1002 = true := by decide +kernel

private def node1003 : Node := ⟨[23, 991, 8191, 18541],[2, 2],72059245839091611,57,18542⟩
private def point1003 : ℕ × Node := (49,node1003)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1003 : run true 49 node1003 = true := by
  apply cut_sound (refs := [point847, point945, point985, point998, point1000, point1001, point1002])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass847
    · exact pass945
    · exact pass985
    · exact pass998
    · exact pass1000
    · exact pass1001
    · exact pass1002
  · decide +kernel

private def node1004 : Node := ⟨[127, 991, 21023, 73727, 94207, 1048447, 1048573],[],5192303593928400967645329823152893,113,1048574⟩
private def point1004 : ℕ × Node := (44,node1004)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1004 : run true 44 node1004 = true := by decide +kernel

private def node1005 : Node := ⟨[127, 991, 8191, 21023, 73727, 94207],[],38685823989366400375699073,86,94208⟩
private def point1005 : ℕ × Node := (47,node1005)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1005 : run true 47 node1005 = true := by
  apply cut_sound (refs := [point1004])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1004
  · decide +kernel

private def node1006 : Node := ⟨[991, 21023, 73727, 131071, 524221, 524287, 2991103],[],42535301522883173786851318211955250877,126,2991104⟩
private def point1006 : ℕ × Node := (43,node1006)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1006 : run true 43 node1006 = true := by decide +kernel

private def node1007 : Node := ⟨[23, 127, 991, 21023, 73727, 524221, 524287, 4194271],[],1329228300068865096310329387286251739,121,4194272⟩
private def point1007 : ℕ × Node := (43,node1007)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1007 : run true 43 node1007 = true := by decide +kernel

private def node1008 : Node := ⟨[23, 127, 991, 21023, 73727, 131071, 524221],[],79228350656706222570252363397,97,524222⟩
private def point1008 : ℕ × Node := (45,node1008)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1008 : run true 45 node1008 = true := by
  apply cut_sound (refs := [point1006, point1007])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1006
    · exact pass1007
  · decide +kernel

private def node1009 : Node := ⟨[23, 127, 991, 73727, 131071, 262111, 1048573, 1345471],[],2658457794052314188310773572223726267,122,1345472⟩
private def point1009 : ℕ × Node := (43,node1009)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1009 : run true 43 node1009 = true := by decide +kernel

private def node1010 : Node := ⟨[23, 127, 991, 21023, 73727, 131071, 262111, 524287],[],20769236759539064217847935510509449,115,524288⟩
private def point1010 : ℕ × Node := (45,node1010)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1010 : run true 45 node1010 = true := by
  apply cut_sound (refs := [point1009])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1009
  · decide +kernel

private def node1011 : Node := ⟨[127, 21023, 73727, 131071, 524287, 729373, 1048447],[],2658458977534633529670350963749245053,122,1048448⟩
private def point1011 : ℕ × Node := (43,node1011)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1011 : run true 43 node1011 = true := by decide +kernel

private def node1012 : Node := ⟨[127, 8191, 21023, 73727, 131071, 364687, 524287],[],10384629523473857505133138877466671,114,524288⟩
private def point1012 : ℕ × Node := (45,node1012)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1012 : run true 45 node1012 = true := by
  apply cut_sound (refs := [point1011])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1011
  · decide +kernel

private def node1013 : Node := ⟨[23, 127, 991, 21023, 73727, 131071, 1048447, 1048573],[],166154211048809082067102694924590267,118,1048574⟩
private def point1013 : ℕ × Node := (44,node1013)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1013 : run true 44 node1013 = true := by decide +kernel

private def node1014 : Node := ⟨[23, 127, 991, 8191, 21023, 73727, 131071, 524287],[],649041124933270541901684552600169,110,524288⟩
private def point1014 : ℕ × Node := (46,node1014)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1014 : run true 46 node1014 = true := by
  apply cut_sound (refs := [point1013])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1013
  · decide +kernel

private def node1015 : Node := ⟨[23, 127, 991, 8191, 21023, 73727, 131071],[],1237950063482921647688545687,91,131072⟩
private def point1015 : ℕ × Node := (47,node1015)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1015 : run true 47 node1015 = true := by
  apply cut_sound (refs := [point1008, point1010, point1012, point1014])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1008
    · exact pass1010
    · exact pass1012
    · exact pass1014
  · decide +kernel

private def node1016 : Node := ⟨[127, 991, 21023, 94207, 131071, 262111, 294911, 524287],[],340283024576779068560193295151371863713,129,524288⟩
private def point1016 : ℕ × Node := (44,node1016)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1016 : run true 44 node1016 = true := by decide +kernel

private def node1017 : Node := ⟨[127, 991, 21023, 94207, 131071, 262111, 294911],[],649039599640614908552364058523999,110,294912⟩
private def point1017 : ℕ × Node := (45,node1017)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1017 : run true 45 node1017 = true := by
  apply cut_sound (refs := [point1016])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1016
  · decide +kernel

private def node1018 : Node := ⟨[127, 991, 21023, 94207, 131071, 524221, 1048573],[2],41538477146497743938264848830700143,116,1048574⟩
private def point1018 : ℕ × Node := (43,node1018)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1018 : run true 43 node1018 = true := by decide +kernel

private def node1019 : Node := ⟨[127, 991, 21023, 94207, 131071, 262111],[2],19807183851282367144566586281,95,262112⟩
private def point1019 : ℕ × Node := (46,node1019)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1019 : run true 46 node1019 = true := by
  apply cut_sound (refs := [point1017, point1018])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1017
    · exact pass1018
  · decide +kernel

private def node1020 : Node := ⟨[127, 991, 8191, 21023, 94207, 131071],[2],618976856850166033783949961,90,131072⟩
private def point1020 : ℕ × Node := (47,node1020)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1020 : run true 47 node1020 = true := by
  apply cut_sound (refs := [point1019])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1019
  · decide +kernel

private def node1021 : Node := ⟨[127, 991, 21023, 131071, 262111, 423931],[],9903580244990033986579503397,94,423932⟩
private def point1021 : ℕ × Node := (45,node1021)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1021 : run true 45 node1021 = true := by decide +kernel

private def node1022 : Node := ⟨[127, 991, 8191, 21023, 105983, 131071],[],77372198361706014719977601,87,131072⟩
private def point1022 : ℕ × Node := (47,node1022)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1022 : run true 47 node1022 = true := by
  apply cut_sound (refs := [point1021])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1021
  · decide +kernel

private def node1023 : Node := ⟨[23, 127, 991, 21023, 131071, 262111],[2],4835789575928481368953809,83,262112⟩
private def point1023 : ℕ × Node := (47,node1023)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1023 : run true 47 node1023 = true := by decide +kernel

private def node1024 : Node := ⟨[23, 127, 991, 8191, 21023],[2],1152955274556408399,61,21024⟩
private def point1024 : ℕ × Node := (49,node1024)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1024 : run true 49 node1024 = true := by
  apply cut_sound (refs := [point1005, point1015, point1020, point1022, point1023])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1005
    · exact pass1015
    · exact pass1020
    · exact pass1022
    · exact pass1023
  · decide +kernel

private def node1025 : Node := ⟨[127, 991, 8191, 26863],[2, 2],576483598426731777,60,26864⟩
private def point1025 : ℕ × Node := (49,node1025)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1025 : run true 49 node1025 = true := by decide +kernel

private def node1026 : Node := ⟨[23, 73, 127, 991, 8191, 73727],[2],295166586476101579623,69,73728⟩
private def point1026 : ℕ × Node := (49,node1026)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1026 : run true 49 node1026 = true := by decide +kernel

private def node1027 : Node := ⟨[23, 127, 9343, 71347, 73727, 131071],[],4835706359679894729963029,83,131072⟩
private def point1027 : ℕ × Node := (46,node1027)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1027 : run true 46 node1027 = true := by decide +kernel

private def node1028 : Node := ⟨[127, 9343, 71347, 94207, 131071, 1048573],[2],2535303037912411725672304766751,102,1048574⟩
private def point1028 : ℕ × Node := (44,node1028)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1028 : run true 44 node1028 = true := by decide +kernel

private def node1029 : Node := ⟨[23, 127, 9343, 71347],[2],4503697942316733,53,71348⟩
private def point1029 : ℕ × Node := (48,node1029)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1029 : run true 48 node1029 = true := by
  apply cut_sound (refs := [point1027, point1028])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1027
    · exact pass1028
  · decide +kernel

private def node1030 : Node := ⟨[23, 127, 9343, 17837],[2],1125940266543843,51,17838⟩
private def point1030 : ℕ × Node := (49,node1030)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1030 : run true 49 node1030 = true := by
  apply cut_sound (refs := [point1029])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1029
  · decide +kernel

private def node1031 : Node := ⟨[23, 991, 9343, 18287],[2],9007534558307169,54,18288⟩
private def point1031 : ℕ × Node := (49,node1031)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1031 : run true 49 node1031 = true := by decide +kernel

private def node1032 : Node := ⟨[23, 73, 127, 17837],[2],8797349829573,44,17838⟩
private def point1032 : ℕ × Node := (50,node1032)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1032 : run true 50 node1032 = true := by decide +kernel

private def node1033 : Node := ⟨[23, 73, 127, 991],[2, 2],4398921518751,43,992⟩
private def point1033 : ℕ × Node := (51,node1033)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1033 : run true 51 node1033 = true := by
  apply cut_sound (refs := [point564, point631, point701, point801, point1003, point1024, point1025, point1026, point1030, point1031, point1032])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass564
    · exact pass631
    · exact pass701
    · exact pass801
    · exact pass1003
    · exact pass1024
    · exact pass1025
    · exact pass1026
    · exact pass1030
    · exact pass1031
    · exact pass1032
  · decide +kernel

private def node1034 : Node := ⟨[23, 73, 1151, 3967, 18287],[],36029962363547137,56,18288⟩
private def point1034 : ℕ × Node := (49,node1034)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1034 : run true 49 node1034 = true := by decide +kernel

private def node1035 : Node := ⟨[1151, 3967, 18541, 73727, 94207, 131071],[],19807066093062633828377583251,95,131072⟩
private def point1035 : ℕ × Node := (46,node1035)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1035 : run true 46 node1035 = true := by decide +kernel

private def node1036 : Node := ⟨[18541, 126943, 1048573, 1178623, 3391441, 536866807],[],1361129470236282245428413651497882803343,131,536866808⟩
private def point1036 : ℕ × Node := (40,node1036)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1036 : run true 40 node1036 = true := by decide +kernel

private def node1037 : Node := ⟨[18541, 126943, 131071, 1048573, 1178623, 3391441],[],332307005140177627317063030338321879,119,3391442⟩
private def point1037 : ℕ × Node := (42,node1037)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1037 : run true 42 node1037 = true := by
  apply cut_sound (refs := [point1036])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1036
  · decide +kernel

private def node1038 : Node := ⟨[23, 73727, 1048573, 1178623, 4194271, 16248703, 151887871],[],5575186338388584059671461302864283165262949,143,151887872⟩
private def point1038 : ℕ × Node := (40,node1038)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1038 : run true 40 node1038 = true := by decide +kernel

private def node1039 : Node := ⟨[23, 18541, 126943, 1048573, 1178623, 4194271, 18874111],[],1361129497759343191832980296717575309407,131,18874112⟩
private def point1039 : ℕ × Node := (41,node1039)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1039 : run true 41 node1039 = true := by decide +kernel

private def node1040 : Node := ⟨[23, 18541, 73727, 126943, 1048573, 1178623, 4194271],[],5316912382326409731524315944528283999,123,4194272⟩
private def point1040 : ℕ × Node := (42,node1040)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1040 : run true 42 node1040 = true := by
  apply cut_sound (refs := [point1038, point1039])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1038
    · exact pass1039
  · decide +kernel

private def node1041 : Node := ⟨[23, 1151, 73727, 126943, 131071, 1048573, 2373247],[],20769202815450381134717796627912421,115,2373248⟩
private def point1041 : ℕ × Node := (43,node1041)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1041 : run true 43 node1041 = true := by decide +kernel

private def node1042 : Node := ⟨[23, 1151, 18541, 73727, 126943, 131071, 1048573],[],162259465365916618295020563505663,108,1048574⟩
private def point1042 : ℕ × Node := (44,node1042)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1042 : run true 44 node1042 = true := by
  apply cut_sound (refs := [point1037, point1040, point1041])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1037
    · exact pass1040
    · exact pass1041
  · decide +kernel

private def node1043 : Node := ⟨[126943, 1178623, 3391441, 4194271, 4746493, 16777183],[],43556144805919987730479754917378070011757,136,16777184⟩
private def point1043 : ℕ × Node := (39,node1043)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1043 : run true 39 node1043 = true := by decide +kernel

private def node1044 : Node := ⟨[23, 73727, 126943, 131071, 524287, 1178623, 2373247],[],10633832960500565240499892156125892727,124,2373248⟩
private def point1044 : ℕ × Node := (43,node1044)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1044 : run true 43 node1044 = true := by
  apply cut_sound (refs := [point1043])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1043
  · decide +kernel

private def node1045 : Node := ⟨[23, 1151, 3967, 18541, 73727],[],36894208681233395509,66,73728⟩
private def point1045 : ℕ × Node := (48,node1045)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1045 : run true 48 node1045 = true := by
  apply cut_sound (refs := [point1035, point1042, point1044])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1035
    · exact pass1042
    · exact pass1044
  · decide +kernel

private def node1046 : Node := ⟨[1151, 18541, 94207, 126943, 131071, 294911, 1048573],[],2658457904841690247927926035901176231,122,1048574⟩
private def point1046 : ℕ × Node := (43,node1046)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1046 : run true 43 node1046 = true := by decide +kernel

private def node1047 : Node := ⟨[1151, 18541, 94207, 126943, 131071, 294911, 524287],[],1329230220075984461754583188375554189,121,524288⟩
private def point1047 : ℕ × Node := (44,node1047)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1047 : run true 44 node1047 = true := by
  apply cut_sound (refs := [point1046])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1046
  · decide +kernel

private def node1048 : Node := ⟨[1151, 94207, 126943, 131071, 333737, 524287],[],81129806178708810520259822850743,107,524288⟩
private def point1048 : ℕ × Node := (44,node1048)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1048 : run true 44 node1048 = true := by decide +kernel

private def node1049 : Node := ⟨[1151, 3967, 18541, 94207],[2],18447158733716566827,65,94208⟩
private def point1049 : ℕ × Node := (48,node1049)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1049 : run true 48 node1049 = true := by
  apply cut_sound (refs := [point1047, point1048])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1047
    · exact pass1048
  · decide +kernel

private def node1050 : Node := ⟨[23, 1151, 3967, 18541],[2],4503748669159203,53,18542⟩
private def point1050 : ℕ × Node := (49,node1050)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1050 : run true 49 node1050 = true := by
  apply cut_sound (refs := [point1045, point1049])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1045
    · exact pass1049
  · decide +kernel

private def node1051 : Node := ⟨[23, 73, 127, 3967, 20717],[],4503774181602659,53,20718⟩
private def point1051 : ℕ × Node := (49,node1051)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1051 : run true 49 node1051 = true := by decide +kernel

private def node1052 : Node := ⟨[23, 73, 127, 1151, 3967],[2],2251995788348793,52,3968⟩
private def point1052 : ℕ × Node := (50,node1052)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1052 : run true 50 node1052 = true := by
  apply cut_sound (refs := [point1034, point1050, point1051])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1034
    · exact pass1050
    · exact pass1051
  · decide +kernel

private def node1053 : Node := ⟨[23, 127, 1151, 9343, 33554167, 36560893],[],9903520600777753618042738451,94,36560894⟩
private def point1053 : ℕ × Node := (44,node1053)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1053 : run true 44 node1053 = true := by decide +kernel

private def node1054 : Node := ⟨[23, 127, 1151, 4463, 9343, 131071],[],4722368273621775117433,73,131072⟩
private def point1054 : ℕ × Node := (48,node1054)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1054 : run true 48 node1054 = true := by
  apply cut_sound (refs := [point1053])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1053
  · decide +kernel

private def node1055 : Node := ⟨[23, 127, 1151, 9343, 285631, 524287],[],1208928963146461792960937,81,524288⟩
private def point1055 : ℕ × Node := (47,node1055)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1055 : run true 47 node1055 = true := by decide +kernel

private def node1056 : Node := ⟨[23, 127, 1151, 4463, 9343],[],36029085561426823,56,9344⟩
private def point1056 : ℕ × Node := (49,node1056)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1056 : run true 49 node1056 = true := by
  apply cut_sound (refs := [point1054, point1055])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1054
    · exact pass1055
  · decide +kernel

private def node1057 : Node := ⟨[23, 73, 127, 1151, 17851],[],1125966356267381,51,17852⟩
private def point1057 : ℕ × Node := (49,node1057)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1057 : run true 49 node1057 = true := by decide +kernel

private def node1058 : Node := ⟨[127, 4603, 9343, 8126431, 13565807],[],154742516151408074845145227,88,13565808⟩
private def point1058 : ℕ × Node := (45,node1058)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1058 : run true 45 node1058 = true := by decide +kernel

private def node1059 : Node := ⟨[4603, 9343, 8126431, 18874367, 23928577],[],40564821299772588086070245836837,106,23928578⟩
private def point1059 : ℕ × Node := (44,node1059)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1059 : run true 44 node1059 = true := by decide +kernel

private def node1060 : Node := ⟨[127, 4603, 9343, 94207, 8126431],[2],9671407972388321945198643,84,8126432⟩
private def point1060 : ℕ × Node := (46,node1060)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1060 : run true 46 node1060 = true := by
  apply cut_sound (refs := [point1058, point1059])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1058
    · exact pass1059
  · decide +kernel

private def node1061 : Node := ⟨[31, 127, 4603, 9343, 94207],[2],36893643364970179443,66,94208⟩
private def point1061 : ℕ × Node := (48,node1061)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1061 : run true 48 node1061 = true := by
  apply cut_sound (refs := [point1060])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1060
  · decide +kernel

private def node1062 : Node := ⟨[23, 127, 9343, 131071, 507901, 1325663],[],618970348705237372684201883,90,1325664⟩
private def point1062 : ℕ × Node := (45,node1062)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1062 : run true 45 node1062 = true := by decide +kernel

private def node1063 : Node := ⟨[127, 4603, 9343, 524287, 847871, 65011447, 67108351],[],2722258975496700494012430952237942998739,132,67108352⟩
private def point1063 : ℕ × Node := (42,node1063)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1063 : run true 42 node1063 = true := by decide +kernel

private def node1064 : Node := ⟨[127, 4603, 9343, 131071, 253951, 524287, 847871],[],20769190925015515009849204645074427,115,847872⟩
private def point1064 : ℕ × Node := (45,node1064)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1064 : run true 45 node1064 = true := by
  apply cut_sound (refs := [point1063])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1063
  · decide +kernel

private def node1065 : Node := ⟨[4603, 9343, 253951, 1048573, 23928823, 67108351],[2],42535295984655220004191130516289515583,126,67108352⟩
private def point1065 : ℕ × Node := (42,node1065)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1065 : run true 42 node1065 = true := by decide +kernel

private def node1066 : Node := ⟨[4603, 9343, 131071, 1048573, 2991103, 32505727],[2],1329228033984793079292575193972500871,121,32505728⟩
private def point1066 : ℕ × Node := (43,node1066)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1066 : run true 43 node1066 = true := by decide +kernel

private def node1067 : Node := ⟨[4603, 9343, 131071, 253951, 1048573, 2991103],[2],10384594334975870168337682866914823,114,2991104⟩
private def point1067 : ℕ × Node := (44,node1067)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1067 : run true 44 node1067 = true := by
  apply cut_sound (refs := [point1065, point1066])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1065
    · exact pass1066
  · decide +kernel

private def node1068 : Node := ⟨[127, 4603, 131071, 253951, 1048573, 3438223],[2],162259293538528586618373610184727,108,3438224⟩
private def point1068 : ℕ × Node := (44,node1068)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1068 : run true 44 node1068 = true := by decide +kernel

private def node1069 : Node := ⟨[23, 127, 9343, 1048573, 8126431, 33554167, 678739967],[],1361129469147554721262004075272265392397,131,678739968⟩
private def point1069 : ℕ × Node := (41,node1069)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1069 : run true 41 node1069 = true := by decide +kernel

private def node1070 : Node := ⟨[23, 127, 4603, 1048573, 8126431, 33554167, 688840703],[],680564734588480166955384212224481386433,130,688840704⟩
private def point1070 : ℕ × Node := (41,node1070)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1070 : run true 41 node1070 = true := by decide +kernel

private def node1071 : Node := ⟨[127, 4603, 1048573, 8126431, 880185343, 1073733343],[2],10889035746710869613937890986391676211911,134,1073733344⟩
private def point1071 : ℕ × Node := (40,node1071)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1071 : run true 40 node1071 = true := by decide +kernel

private def node1072 : Node := ⟨[127, 4603, 8126431, 33554167, 880185343, 2147477503],[2],696898288114018406837152327847594718810549,140,2147477504⟩
private def point1072 : ℕ × Node := (40,node1072)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1072 : run true 40 node1072 = true := by decide +kernel

private def node1073 : Node := ⟨[127, 4603, 1048573, 8126431, 33554167, 880185343],[2],340282367401629828814301356556812291359,129,880185344⟩
private def point1073 : ℕ × Node := (41,node1073)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1073 : run true 41 node1073 = true := by
  apply cut_sound (refs := [point1071, point1072])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1071
    · exact pass1072
  · decide +kernel

private def node1074 : Node := ⟨[23, 127, 4603, 9343, 8126431, 1073733343, 2147477503, 2147483647],[2],11692013106669060585461774923320818040298136654901,164,2147483648⟩
private def point1074 : ℕ × Node := (39,node1074)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1074 : run true 39 node1074 = true := by decide +kernel

private def node1075 : Node := ⟨[23, 127, 4603, 9343, 1048573, 8126431, 1073733343],[2],2658455995869669986619510722953177953,122,1073733344⟩
private def point1075 : ℕ × Node := (41,node1075)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1075 : run true 41 node1075 = true := by
  apply cut_sound (refs := [point1074])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1074
  · decide +kernel

private def node1076 : Node := ⟨[23, 4603, 9343, 1048573, 33554167, 2064113473],[2],166153499816101800383712126311384553,118,2064113474⟩
private def point1076 : ℕ × Node := (41,node1076)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1076 : run true 41 node1076 = true := by decide +kernel

private def node1077 : Node := ⟨[23, 127, 4603, 9343, 8126431, 33554167, 2147477503, 2147483647],[2],365375409923693198207501476363781806392852612669,159,2147483648⟩
private def point1077 : ℕ × Node := (40,node1077)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1077 : run true 40 node1077 = true := by decide +kernel

private def node1078 : Node := ⟨[23, 127, 4603, 9343, 1048573, 8126431, 33554167, 2147483647],[2],178405961959880307032038065348338031029316279,148,2147483648⟩
private def point1078 : ℕ × Node := (41,node1078)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1078 : run true 41 node1078 = true := by decide +kernel

private def node1079 : Node := ⟨[23, 127, 4603, 9343, 1048573, 8126431, 33554167],[2],83076749948299050787620766151677257,117,33554168⟩
private def point1079 : ℕ × Node := (42,node1079)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1079 : run true 42 node1079 = true := by
  apply cut_sound (refs := [point1069, point1070, point1073, point1075, point1076, point1077, point1078])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1069
    · exact pass1070
    · exact pass1073
    · exact pass1075
    · exact pass1076
    · exact pass1077
    · exact pass1078
  · decide +kernel

private def node1080 : Node := ⟨[23, 127, 1048573, 4194271, 65011447, 86011657],[2],166153500360884136421333972825608861,118,86011658⟩
private def point1080 : ℕ × Node := (41,node1080)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1080 : run true 41 node1080 = true := by decide +kernel

private def node1081 : Node := ⟨[23, 127, 4603, 9343, 1048573, 4194271, 65011447],[2],83076751146319869872389050558911817,117,65011448⟩
private def point1081 : ℕ × Node := (42,node1081)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1081 : run true 42 node1081 = true := by
  apply cut_sound (refs := [point1080])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1080
  · decide +kernel

private def node1082 : Node := ⟨[23, 127, 4603, 9343, 1048573, 4194271, 8126431],[2],10384594053024836171496820006521441,114,8126432⟩
private def point1082 : ℕ × Node := (43,node1082)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1082 : run true 43 node1082 = true := by
  apply cut_sound (refs := [point1079, point1081])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1079
    · exact pass1081
  · decide +kernel

private def node1083 : Node := ⟨[23, 127, 9343, 253951, 1048573, 4194271, 10605311],[],83076754813724427478412185100940773,117,10605312⟩
private def point1083 : ℕ × Node := (43,node1083)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1083 : run true 43 node1083 = true := by decide +kernel

private def node1084 : Node := ⟨[23, 127, 4603, 9343, 253951, 1048573, 4194271],[2],324518604090739239721322796868161,109,4194272⟩
private def point1084 : ℕ × Node := (44,node1084)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1084 : run true 44 node1084 = true := by
  apply cut_sound (refs := [point1082, point1083])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1082
    · exact pass1083
  · decide +kernel

private def node1085 : Node := ⟨[23, 4603, 9343, 1048573, 65011447, 67108351, 74907631],[],87112287111470282768808380961678983103409,137,74907632⟩
private def point1085 : ℕ × Node := (40,node1085)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1085 : run true 40 node1085 = true := by decide +kernel

private def node1086 : Node := ⟨[23, 4603, 9343, 131071, 1048573, 4681727, 8126431],[],1329228071784011221163720119615347449,121,8126432⟩
private def point1086 : ℕ × Node := (43,node1086)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1086 : run true 43 node1086 = true := by
  apply cut_sound (refs := [point1085])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1085
  · decide +kernel

private def node1087 : Node := ⟨[23, 127, 4603, 9343, 131071, 1048573, 8126431],[2],324518641528889836120331684594241,109,8126432⟩
private def point1087 : ℕ × Node := (44,node1087)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1087 : run true 44 node1087 = true := by decide +kernel

private def node1088 : Node := ⟨[23, 127, 4603, 9343, 131071, 253951, 1048573],[2],10141208795706639578013318716961,104,1048574⟩
private def point1088 : ℕ × Node := (45,node1088)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1088 : run true 45 node1088 = true := by
  apply cut_sound (refs := [point1067, point1068, point1084, point1086, point1087])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1067
    · exact pass1068
    · exact pass1084
    · exact pass1086
    · exact pass1087
  · decide +kernel

private def node1089 : Node := ⟨[9343, 131071, 253951, 524287, 2991103, 5302651],[],664614044584683932425911061379256581,120,5302652⟩
private def point1089 : ℕ × Node := (43,node1089)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1089 : run true 43 node1089 = true := by decide +kernel

private def node1090 : Node := ⟨[9343, 131071, 524287, 1325663, 2991103, 8126431],[],5316912705092924970881704569860592193,123,8126432⟩
private def point1090 : ℕ × Node := (43,node1090)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1090 : run true 43 node1090 = true := by decide +kernel

private def node1091 : Node := ⟨[127, 131071, 253951, 524287, 1325663, 3438223],[],2596149214125905033061312918097297,112,3438224⟩
private def point1091 : ℕ × Node := (44,node1091)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1091 : run true 44 node1091 = true := by decide +kernel

private def node1092 : Node := ⟨[23, 127, 9343, 524287, 33554167, 169684831, 260045791],[],5444517890130797528233403530073535917839,133,260045792⟩
private def point1092 : ℕ × Node := (39,node1092)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1092 : run true 39 node1092 = true := by decide +kernel

private def node1093 : Node := ⟨[23, 127, 9343, 524287, 5302651, 8126431, 33554167],[],5316912053860961927607220764914675179,123,33554168⟩
private def point1093 : ℕ × Node := (41,node1093)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1093 : run true 41 node1093 = true := by
  apply cut_sound (refs := [point1092])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1092
  · decide +kernel

private def node1094 : Node := ⟨[23, 127, 9343, 253951, 524287, 1325663, 4194271],[],5192298700470777393277435414467671,113,4194272⟩
private def point1094 : ℕ × Node := (44,node1094)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1094 : run true 44 node1094 = true := by
  apply cut_sound (refs := [point1093])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1093
  · decide +kernel

private def node1095 : Node := ⟨[23, 127, 9343, 131071, 253951, 524287, 1325663],[],162259373075656118480247637124471,108,1325664⟩
private def point1095 : ℕ × Node := (45,node1095)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1095 : run true 45 node1095 = true := by
  apply cut_sound (refs := [point1089, point1090, point1091, point1094])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1089
    · exact pass1090
    · exact pass1091
    · exact pass1094
  · decide +kernel

private def node1096 : Node := ⟨[23, 127, 4603, 131071, 253951, 524287, 2690783],[],162259435172374752011636251016531,108,2690784⟩
private def point1096 : ℕ × Node := (45,node1096)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1096 : run true 45 node1096 = true := by decide +kernel

private def node1097 : Node := ⟨[23, 127, 4603, 9343, 131071, 253951, 524287],[2],5070609233572337781382763842059,103,524288⟩
private def point1097 : ℕ × Node := (46,node1097)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1097 : run true 46 node1097 = true := by
  apply cut_sound (refs := [point1064, point1088, point1095, point1096])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1064
    · exact pass1088
    · exact pass1095
    · exact pass1096
  · decide +kernel

private def node1098 : Node := ⟨[23, 127, 4603, 9343, 131071, 253951],[2],9671438035984752208967157,84,253952⟩
private def point1098 : ℕ × Node := (47,node1098)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1098 : run true 47 node1098 = true := by
  apply cut_sound (refs := [point1062, point1097])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1062
    · exact pass1097
  · decide +kernel

private def node1099 : Node := ⟨[23, 4603, 9343, 131071, 283463],[],9444767579074775788187,74,283464⟩
private def point1099 : ℕ × Node := (47,node1099)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1099 : run true 47 node1099 = true := by decide +kernel

private def node1100 : Node := ⟨[23, 31, 127, 4603, 9343, 131071, 294911, 524287],[],20282448027000660639610064885741,105,524288⟩
private def point1100 : ℕ × Node := (46,node1100)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1100 : run true 46 node1100 = true := by decide +kernel

private def node1101 : Node := ⟨[23, 31, 127, 4603, 9343, 131071, 524287],[2],618973291070885608731076779,90,524288⟩
private def point1101 : ℕ × Node := (47,node1101)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1101 : run true 47 node1101 = true := by decide +kernel

private def node1102 : Node := ⟨[23, 31, 127, 4603, 9343, 131071],[2],1180600112287517349717,71,131072⟩
private def point1102 : ℕ × Node := (48,node1102)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1102 : run true 48 node1102 = true := by
  apply cut_sound (refs := [point1098, point1099, point1100, point1101])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1098
    · exact pass1099
    · exact pass1100
    · exact pass1101
  · decide +kernel

private def node1103 : Node := ⟨[23, 31, 127, 9343, 165707],[],36029113616475107,56,165708⟩
private def point1103 : ℕ × Node := (48,node1103)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1103 : run true 48 node1103 = true := by decide +kernel

private def node1104 : Node := ⟨[23, 31, 127, 4603, 9343],[2],9007332760774827,54,9344⟩
private def point1104 : ℕ × Node := (49,node1104)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1104 : run true 49 node1104 = true := by
  apply cut_sound (refs := [point1061, point1102, point1103])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1061
    · exact pass1102
    · exact pass1103
  · decide +kernel

private def node1105 : Node := ⟨[23, 31, 4603, 18541],[2],140747046900687,48,18542⟩
private def point1105 : ℕ × Node := (49,node1105)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1105 : run true 49 node1105 = true := by decide +kernel

private def node1106 : Node := ⟨[23, 31, 73, 127, 4603],[2],70377319012797,47,4604⟩
private def point1106 : ℕ × Node := (50,node1106)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1106 : run true 50 node1106 = true := by
  apply cut_sound (refs := [point1104, point1105])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1104
    · exact pass1105
  · decide +kernel

private def node1107 : Node := ⟨[1151, 7873, 16381, 60443],[],2305871600476980113,62,60444⟩
private def point1107 : ℕ × Node := (47,node1107)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1107 : run true 47 node1107 = true := by decide +kernel

private def node1108 : Node := ⟨[73, 1151, 16381, 62983, 94207, 524287],[2],9903525705686050217587451493,94,524288⟩
private def point1108 : ℕ × Node := (45,node1108)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1108 : run true 45 node1108 = true := by decide +kernel

private def node1109 : Node := ⟨[23, 73, 1151, 16381, 62983, 131071, 294911, 16777183],[],332307025325556125404792797423624037,119,16777184⟩
private def point1109 : ℕ × Node := (43,node1109)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1109 : run true 43 node1109 = true := by decide +kernel

private def node1110 : Node := ⟨[23, 73, 1151, 16381, 62983, 131071, 294911, 524287],[],10384595160394915184515934610884293,114,524288⟩
private def point1110 : ℕ × Node := (44,node1110)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1110 : run true 44 node1110 = true := by
  apply cut_sound (refs := [point1109])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1109
  · decide +kernel

private def node1111 : Node := ⟨[16381, 62983, 131071, 524287, 1178623, 3438583],[2],664614040450202413126522203339593307,120,3438584⟩
private def point1111 : ℕ × Node := (42,node1111)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1111 : run true 42 node1111 = true := by decide +kernel

private def node1112 : Node := ⟨[16381, 62983, 429823, 524287, 1178623, 4194271],[2],2658456301095937434564497135761397667,122,4194272⟩
private def point1112 : ℕ × Node := (42,node1112)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1112 : run true 42 node1112 = true := by decide +kernel

private def node1113 : Node := ⟨[1151, 16381, 62983, 131071, 429823, 524287],[2],81129736037842710124477531747779,107,524288⟩
private def point1113 : ℕ × Node := (44,node1113)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1113 : run true 44 node1113 = true := by
  apply cut_sound (refs := [point1111, point1112])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1111
    · exact pass1112
  · decide +kernel

private def node1114 : Node := ⟨[23, 16381, 62983, 131071, 672767, 1048573, 1178623],[],664614158272716490565890997034313559,120,1178624⟩
private def point1114 : ℕ × Node := (42,node1114)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1114 : run true 42 node1114 = true := by decide +kernel

private def node1115 : Node := ⟨[23, 73, 1151, 16381, 62983, 131071, 524287],[2],316913768708370446204595323667,99,524288⟩
private def point1115 : ℕ × Node := (45,node1115)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1115 : run true 45 node1115 = true := by
  apply cut_sound (refs := [point1114])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1114
  · decide +kernel

private def node1116 : Node := ⟨[23, 73, 1151, 16381, 62983, 131071],[2],604466196393140486421741,80,131072⟩
private def point1116 : ℕ × Node := (46,node1116)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1116 : run true 46 node1116 = true := by
  apply cut_sound (refs := [point1110, point1113, point1115])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1110
    · exact pass1113
    · exact pass1115
  · decide +kernel

private def node1117 : Node := ⟨[23, 73, 1151, 16381, 62983],[2],4611746277919146771,63,62984⟩
private def point1117 : ℕ × Node := (47,node1117)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1117 : run true 47 node1117 = true := by
  apply cut_sound (refs := [point1108, point1116])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1108
    · exact pass1116
  · decide +kernel

private def node1118 : Node := ⟨[23, 7873, 16381, 73727, 131071, 149503, 1178623],[],1298074491961496211065997066790139,111,1178624⟩
private def point1118 : ℕ × Node := (44,node1118)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1118 : run true 44 node1118 = true := by decide +kernel

private def node1119 : Node := ⟨[23, 73, 1151, 7873, 16381, 73727, 131071],[],618974817235707274488069613,90,131072⟩
private def point1119 : ℕ × Node := (46,node1119)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1119 : run true 46 node1119 = true := by
  apply cut_sound (refs := [point1118])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1118
  · decide +kernel

private def node1120 : Node := ⟨[7873, 94207, 149503, 1048573, 1178623, 33548287, 33554167],[2],356811924311739514668079752090031990434540339,149,33554168⟩
private def point1120 : ℕ × Node := (39,node1120)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1120 : run true 39 node1120 = true := by decide +kernel

private def node1121 : Node := ⟨[7873, 16381, 94207, 131071, 149503, 1048573, 1178623],[2],680564938836452476772254157963903309841,130,1178624⟩
private def point1121 : ℕ × Node := (42,node1121)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1121 : run true 42 node1121 = true := by
  apply cut_sound (refs := [point1120])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1120
  · decide +kernel

private def node1122 : Node := ⟨[1151, 7873, 16381, 94207, 131071, 149503, 524287],[2],332307697900358999853521326835292123,119,524288⟩
private def point1122 : ℕ × Node := (44,node1122)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1122 : run true 44 node1122 = true := by
  apply cut_sound (refs := [point1121])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1121
  · decide +kernel

private def node1123 : Node := ⟨[73, 1151, 7873, 16381, 94207, 131071],[2],309488321171889996567405939,89,131072⟩
private def point1123 : ℕ × Node := (46,node1123)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1123 : run true 46 node1123 = true := by
  apply cut_sound (refs := [point1122])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1122
  · decide +kernel

private def node1124 : Node := ⟨[73, 1151, 7873, 16381, 105983, 131071],[],38686085774188067537094299,86,131072⟩
private def point1124 : ℕ × Node := (46,node1124)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1124 : run true 46 node1124 = true := by decide +kernel

private def node1125 : Node := ⟨[23, 73, 1151, 7873, 16381],[2],576477437499919701,60,16382⟩
private def point1125 : ℕ × Node := (48,node1125)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1125 : run true 48 node1125 = true := by
  apply cut_sound (refs := [point1107, point1117, point1119, point1123, point1124])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1107
    · exact pass1117
    · exact pass1119
    · exact pass1123
    · exact pass1124
  · decide +kernel

private def node1126 : Node := ⟨[73, 8191, 20717, 62983, 94207],[],18889753579464656951827,75,94208⟩
private def point1126 : ℕ × Node := (46,node1126)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1126 : run true 46 node1126 = true := by decide +kernel

private def node1127 : Node := ⟨[23, 73, 8191, 20717, 62983, 131071],[],604473919162294491711413,80,131072⟩
private def point1127 : ℕ × Node := (46,node1127)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1127 : run true 46 node1127 = true := by decide +kernel

private def node1128 : Node := ⟨[23, 73, 7873, 8191, 20717],[],576484802679641693,60,20718⟩
private def point1128 : ℕ × Node := (48,node1128)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1128 : run true 48 node1128 = true := by
  apply cut_sound (refs := [point1126, point1127])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1126
    · exact pass1127
  · decide +kernel

private def node1129 : Node := ⟨[1151, 8191, 21023, 62983, 94207, 131071],[],39614410093834980625270931801,96,131072⟩
private def point1129 : ℕ × Node := (45,node1129)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1129 : run true 45 node1129 = true := by decide +kernel

private def node1130 : Node := ⟨[23, 73, 1151, 7873, 8191],[2],288256314667104711,59,8192⟩
private def point1130 : ℕ × Node := (49,node1130)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1130 : run true 49 node1130 = true := by
  apply cut_sound (refs := [point1125, point1128, point1129])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1125
    · exact pass1128
    · exact pass1129
  · decide +kernel

private def node1131 : Node := ⟨[127, 1151, 9343, 16381, 25667, 4194271, 16777183],[],10384595080089612022390250128873097,114,16777184⟩
private def point1131 : ℕ × Node := (43,node1131)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1131 : run true 43 node1131 = true := by decide +kernel

private def node1132 : Node := ⟨[127, 1151, 9343, 16381, 25667, 131071, 524287],[],10141209155235313894621464617033,104,524288⟩
private def point1132 : ℕ × Node := (45,node1132)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1132 : run true 45 node1132 = true := by
  apply cut_sound (refs := [point1131])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1131
  · decide +kernel

private def node1133 : Node := ⟨[127, 1151, 9343, 16381, 45631],[2],2361247020550180123173,72,45632⟩
private def point1133 : ℕ × Node := (47,node1133)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1133 : run true 47 node1133 = true := by decide +kernel

private def node1134 : Node := ⟨[127, 9343, 16381, 63487, 73727, 94207, 131071, 1178623],[],340282543356738526731694400781847398403,129,1178624⟩
private def point1134 : ℕ × Node := (43,node1134)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1134 : run true 43 node1134 = true := by decide +kernel

private def node1135 : Node := ⟨[23, 127, 1151, 9343, 16381, 63487],[2],75560370376594717758483,77,63488⟩
private def point1135 : ℕ × Node := (47,node1135)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1135 : run true 47 node1135 = true := by
  apply cut_sound (refs := [point1134])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1134
  · decide +kernel

private def node1136 : Node := ⟨[31, 127, 1151, 9343, 16381, 73727, 94207],[],1237970675587062426940307933,91,94208⟩
private def point1136 : ℕ × Node := (46,node1136)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1136 : run true 46 node1136 = true := by decide +kernel

private def node1137 : Node := ⟨[23, 31, 127, 1151, 9343, 16381],[2],36895293236007942579,66,16382⟩
private def point1137 : ℕ × Node := (48,node1137)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1137 : run true 48 node1137 = true := by
  apply cut_sound (refs := [point1132, point1133, point1135, point1136])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1132
    · exact pass1133
    · exact pass1135
    · exact pass1136
  · decide +kernel

private def node1138 : Node := ⟨[23, 31, 1151, 8191, 9343, 18287],[],295164223808664847321,69,18288⟩
private def point1138 : ℕ × Node := (48,node1138)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1138 : run true 48 node1138 = true := by decide +kernel

private def node1139 : Node := ⟨[23, 31, 127, 1151, 8191, 9343],[2],18448772779204020369,65,9344⟩
private def point1139 : ℕ × Node := (49,node1139)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1139 : run true 49 node1139 = true := by
  apply cut_sound (refs := [point1137, point1138])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1137
    · exact pass1138
  · decide +kernel

private def node1140 : Node := ⟨[23, 31, 1151, 16381, 18541],[2],576519565272095799,60,18542⟩
private def point1140 : ℕ × Node := (48,node1140)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1140 : run true 48 node1140 = true := by decide +kernel

private def node1141 : Node := ⟨[23, 31, 73, 127, 1151, 16381],[2],288275329790065269,59,16382⟩
private def point1141 : ℕ × Node := (49,node1141)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1141 : run true 49 node1141 = true := by
  apply cut_sound (refs := [point1140])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1140
  · decide +kernel

private def node1142 : Node := ⟨[23, 31, 73, 127, 1151, 8191],[2],144146463971089959,58,8192⟩
private def point1142 : ℕ × Node := (50,node1142)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1142 : run true 50 node1142 = true := by
  apply cut_sound (refs := [point1139, point1141])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1139
    · exact pass1141
  · decide +kernel

private def node1143 : Node := ⟨[23, 31, 73, 127, 1151],[2],17598152114649,45,1152⟩
private def point1143 : ℕ × Node := (51,node1143)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1143 : run true 51 node1143 = true := by
  apply cut_sound (refs := [point1052, point1056, point1057, point1106, point1130, point1142])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1052
    · exact pass1056
    · exact pass1057
    · exact pass1106
    · exact pass1130
    · exact pass1142
  · decide +kernel

private def node1144 : Node := ⟨[73, 262111, 4194271, 12050431, 74907631, 1169750011],[],21778071492718353775647037208021572059011,135,1169750012⟩
private def point1144 : ℕ × Node := (39,node1144)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1144 : run true 39 node1144 = true := by decide +kernel

private def node1145 : Node := ⟨[73, 63463, 262111, 4194271, 12050431, 74907631],[2],10633824016507287701983181516716444167,124,74907632⟩
private def point1145 : ℕ × Node := (41,node1145)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1145 : run true 41 node1145 = true := by
  apply cut_sound (refs := [point1144])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1144
  · decide +kernel

private def node1146 : Node := ⟨[73, 1471, 63463, 262111, 4681727, 18874367, 33554167],[],1361129492556087229493484497483519853449,131,33554168⟩
private def point1146 : ℕ × Node := (41,node1146)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1146 : run true 41 node1146 = true := by decide +kernel

private def node1147 : Node := ⟨[73, 1471, 63463, 262111, 4194271, 4681727],[2],81129646613387404683259424320599,107,4681728⟩
private def point1147 : ℕ × Node := (43,node1147)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1147 : run true 43 node1147 = true := by
  apply cut_sound (refs := [point1145, point1146])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1145
    · exact pass1146
  · decide +kernel

private def node1148 : Node := ⟨[73, 127, 1471, 63463, 4194271, 4717997],[2],39614085325490979042094186773,96,4717998⟩
private def point1148 : ℕ × Node := (43,node1148)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1148 : run true 43 node1148 = true := by decide +kernel

private def node1149 : Node := ⟨[73, 63463, 262111, 4194271, 5978143, 18874367],[2],1329228121259020834830034765259015607,121,18874368⟩
private def point1149 : ℕ × Node := (42,node1149)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1149 : run true 42 node1149 = true := by decide +kernel

private def node1150 : Node := ⟨[73, 127, 63463, 262111, 4194271, 18874367, 24100861],[2],680564827212206261930421130079984009403,130,24100862⟩
private def point1150 : ℕ × Node := (41,node1150)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1150 : run true 41 node1150 = true := by decide +kernel

private def node1151 : Node := ⟨[73, 127, 63463, 262111, 4194271, 12050431],[2, 2],162259314419752906661362398092751,108,12050432⟩
private def point1151 : ℕ × Node := (43,node1151)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1151 : run true 43 node1151 = true := by
  apply cut_sound (refs := [point1150])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1150
  · decide +kernel

private def node1152 : Node := ⟨[73, 127, 1471, 63463, 262111, 4194271],[2, 2],19807046860934395267593672591,95,4194272⟩
private def point1152 : ℕ × Node := (44,node1152)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1152 : run true 44 node1152 = true := by
  apply cut_sound (refs := [point1147, point1148, point1149, point1151])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1147
    · exact pass1148
    · exact pass1149
    · exact pass1151
  · decide +kernel

private def node1153 : Node := ⟨[73, 1471, 63463, 131071, 262111, 4681727],[2],2535302061136083128448184679799,102,4681728⟩
private def point1153 : ℕ × Node := (44,node1153)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1153 : run true 44 node1153 = true := by decide +kernel

private def node1154 : Node := ⟨[73, 127, 1471, 63463, 131071, 4717997],[2],1237940461571850773120365173,91,4717998⟩
private def point1154 : ℕ × Node := (44,node1154)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1154 : run true 44 node1154 = true := by decide +kernel

private def node1155 : Node := ⟨[73, 127, 1471, 294911, 1048447, 67108351, 292437503],[],21267648044959346821389044044384569737,125,292437504⟩
private def point1155 : ℕ × Node := (42,node1155)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1155 : run true 42 node1155 = true := by decide +kernel

private def node1156 : Node := ⟨[73, 127, 1471, 63463, 294911, 1048447, 67108351],[2],41538375229853112396231601388345193,116,67108352⟩
private def point1156 : ℕ × Node := (43,node1156)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1156 : run true 43 node1156 = true := by
  apply cut_sound (refs := [point1155])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1155
  · decide +kernel

private def node1157 : Node := ⟨[73, 127, 1471, 63463, 131071, 294911, 1048447],[2],81129640329741931743881953314153,107,1048448⟩
private def point1157 : ℕ × Node := (44,node1157)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1157 : run true 44 node1157 = true := by
  apply cut_sound (refs := [point1156])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1156
  · decide +kernel

private def node1158 : Node := ⟨[73, 127, 8191, 131071, 294911, 1142333, 12050431],[],10384593914495186113272920337473051,114,12050432⟩
private def point1158 : ℕ × Node := (43,node1158)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1158 : run true 43 node1158 = true := by decide +kernel

private def node1159 : Node := ⟨[73, 127, 1471, 8191, 131071, 294911, 1142333],[],1267650729523484991750458204891,101,1142334⟩
private def point1159 : ℕ × Node := (44,node1159)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1159 : run true 44 node1159 = true := by
  apply cut_sound (refs := [point1158])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1158
  · decide +kernel

private def node1160 : Node := ⟨[73, 127, 1471, 63463, 524287, 589751, 4194271],[2],2596149797034344890764386883903633,112,4194272⟩
private def point1160 : ℕ × Node := (43,node1160)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1160 : run true 43 node1160 = true := by decide +kernel

private def node1161 : Node := ⟨[127, 1471, 524287, 672767, 1048447, 67108351, 292437503],[],348449144558009348211800372339604519552191,139,292437504⟩
private def point1161 : ℕ × Node := (41,node1161)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1161 : run true 41 node1161 = true := by decide +kernel

private def node1162 : Node := ⟨[127, 1471, 63463, 131071, 524287, 672767, 1048447],[2],1329228023307341172542212036885850079,121,1048448⟩
private def point1162 : ℕ × Node := (43,node1162)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1162 : run true 43 node1162 = true := by
  apply cut_sound (refs := [point1161])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1161
  · decide +kernel

private def node1163 : Node := ⟨[127, 1471, 8191, 672767, 1048573, 67108351, 1169750011],[],21778071518753868906425032812804463793329,135,1169750012⟩
private def point1163 : ℕ × Node := (40,node1163)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1163 : run true 40 node1163 = true := by decide +kernel

private def node1164 : Node := ⟨[127, 1471, 8191, 63463, 672767, 1048573, 536866807],[2],85070592075301995767494074021270708741,127,536866808⟩
private def point1164 : ℕ × Node := (41,node1164)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1164 : run true 41 node1164 = true := by decide +kernel

private def node1165 : Node := ⟨[127, 1471, 8191, 63463, 672767, 1048573, 67108351],[2],10633824029219941628772565761994326813,124,67108352⟩
private def point1165 : ℕ × Node := (42,node1165)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1165 : run true 42 node1165 = true := by
  apply cut_sound (refs := [point1163, point1164])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1163
    · exact pass1164
  · decide +kernel

private def node1166 : Node := ⟨[127, 1471, 8191, 131071, 524287, 672767, 1142333],[],20769189492276044677414240058210813,115,1142334⟩
private def point1166 : ℕ × Node := (43,node1166)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1166 : run true 43 node1166 = true := by decide +kernel

private def node1167 : Node := ⟨[1471, 8191, 63463, 524287, 2691067, 4194271, 4681727],[],5444518692205181673369208635948567425443,133,4681728⟩
private def point1167 : ℕ × Node := (41,node1167)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1167 : run true 41 node1167 = true := by decide +kernel

private def node1168 : Node := ⟨[127, 1471, 8191, 63463, 524287, 2691067, 4194271],[2],1329228480257503834089643729950339387,121,4194272⟩
private def point1168 : ℕ × Node := (42,node1168)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1168 : run true 42 node1168 = true := by
  apply cut_sound (refs := [point1167])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1167
  · decide +kernel

private def node1169 : Node := ⟨[127, 1471, 8191, 63463, 131071, 524287, 672767],[2],10384603836827642736631664542062687,114,672768⟩
private def point1169 : ℕ × Node := (44,node1169)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1169 : run true 44 node1169 = true := by
  apply cut_sound (refs := [point1162, point1165, point1166, point1168])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1162
    · exact pass1165
    · exact pass1166
    · exact pass1168
  · decide +kernel

private def node1170 : Node := ⟨[127, 1471, 2096893, 18874313, 67108351, 166780763],[],21267647988947988099314282215547419673,125,166780764⟩
private def point1170 : ℕ × Node := (39,node1170)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1170 : run true 39 node1170 = true := by decide +kernel

private def node1171 : Node := ⟨[73, 1471, 18874313, 67108351, 292437503, 532610821],[],5444517888975410693240210180268891901739,133,532610822⟩
private def point1171 : ℕ × Node := (38,node1171)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1171 : run true 38 node1171 = true := by decide +kernel

private def node1172 : Node := ⟨[73, 127, 1471, 2096893, 18874313, 536866807, 1169750011],[],87112286150432304966003206541375806693641,137,1169750012⟩
private def point1172 : ℕ × Node := (37,node1172)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1172 : run true 37 node1172 = true := by decide +kernel

private def node1173 : Node := ⟨[73, 127, 1471, 2096893, 18874313, 67108351, 292437503],[],2722258949598865009836383128578777689549,132,292437504⟩
private def point1173 : ℕ × Node := (39,node1173)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1173 : run true 39 node1173 = true := by
  apply cut_sound (refs := [point1171, point1172])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1171
    · exact pass1172
  · decide +kernel

private def node1174 : Node := ⟨[73, 127, 1471, 63463, 2096893, 18874313, 67108351],[2],5316912029116644902665638758380982061,123,67108352⟩
private def point1174 : ℕ × Node := (40,node1174)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1174 : run true 40 node1174 = true := by
  apply cut_sound (refs := [point1170, point1173])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1170
    · exact pass1173
  · decide +kernel

private def node1175 : Node := ⟨[73, 127, 1471, 63463, 131071, 2096893, 75497251],[2],41538375296251355673923820621951087,116,75497252⟩
private def point1175 : ℕ × Node := (40,node1175)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1175 : run true 40 node1175 = true := by decide +kernel

private def node1176 : Node := ⟨[73, 127, 1471, 63463, 131071, 2096893, 18874313],[2],10384593961612136230814074655175981,114,18874314⟩
private def point1176 : ℕ × Node := (41,node1176)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1176 : run true 41 node1176 = true := by
  apply cut_sound (refs := [point1174, point1175])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1174
    · exact pass1175
  · decide +kernel

private def node1177 : Node := ⟨[73, 1471, 1048573, 2096893, 18874367, 67108351, 145076417],[],11150372618829104338217937829672092947440751,144,145076418⟩
private def point1177 : ℕ × Node := (39,node1177)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1177 : run true 39 node1177 = true := by decide +kernel

private def node1178 : Node := ⟨[127, 1471, 1048573, 2096893, 18874367, 166780763, 536866807],[],178405961728990507745744808607120629712694027,148,536866808⟩
private def point1178 : ℕ × Node := (38,node1178)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1178 : run true 38 node1178 = true := by decide +kernel

private def node1179 : Node := ⟨[73, 1471, 1048573, 18874367, 532610821, 536866807, 1169750011],[],182687704781974983765750250762844272772059881157,158,1169750012⟩
private def point1179 : ℕ × Node := (36,node1179)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1179 : run true 36 node1179 = true := by decide +kernel

private def node1180 : Node := ⟨[73, 1471, 1048573, 18874367, 67108351, 292437503, 532610821],[],5708990789951145628409438733797821123413396473,153,532610822⟩
private def point1180 : ℕ × Node := (38,node1180)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1180 : run true 38 node1180 = true := by
  apply cut_sound (refs := [point1179])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1179
  · decide +kernel

private def node1181 : Node := ⟨[127, 1471, 2096893, 18874367, 292437503, 536866807, 612366631],[],182687704982825208015081866539803312395314100189,158,612366632⟩
private def point1181 : ℕ × Node := (37,node1181)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1181 : run true 37 node1181 = true := by decide +kernel

private def node1182 : Node := ⟨[73, 127, 1471, 1048573, 2096893, 18874367, 536866807, 1169750011],[],91343852562489550777370421193061542378162677187,157,1169750012⟩
private def point1182 : ℕ × Node := (37,node1182)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1182 : run true 37 node1182 = true := by decide +kernel

private def node1183 : Node := ⟨[73, 127, 1471, 1048573, 2096893, 18874367, 67108351, 292437503],[],2854495400335012169222203726655693210512308143,152,292437504⟩
private def point1183 : ℕ × Node := (39,node1183)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1183 : run true 39 node1183 = true := by
  apply cut_sound (refs := [point1180, point1181, point1182])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1180
    · exact pass1181
    · exact pass1182
  · decide +kernel

private def node1184 : Node := ⟨[73, 127, 1471, 63463, 1048573, 2096893, 18874367, 67108351],[2],5575186347843860148327618691036191496850127,143,67108352⟩
private def point1184 : ℕ × Node := (40,node1184)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1184 : run true 40 node1184 = true := by
  apply cut_sound (refs := [point1177, point1178, point1183])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1177
    · exact pass1178
    · exact pass1183
  · decide +kernel

private def node1185 : Node := ⟨[73, 1471, 131071, 1048573, 2096893, 75497467, 145076417],[],87112286228842690800429961594734870601771,137,145076418⟩
private def point1185 : ℕ × Node := (39,node1185)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1185 : run true 39 node1185 = true := by decide +kernel

private def node1186 : Node := ⟨[1471, 131071, 1048573, 2096893, 75497467, 292437503, 303792127],[],730750821290308152146277396445473242666651659411,160,303792128⟩
private def point1186 : ℕ × Node := (38,node1186)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1186 : run true 38 node1186 = true := by decide +kernel

private def node1187 : Node := ⟨[73, 1471, 131071, 1048573, 75497467, 292437503, 532610821],[],44601490620344365676751681475325692174483933,146,532610822⟩
private def point1187 : ℕ × Node := (38,node1187)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1187 : run true 38 node1187 = true := by decide +kernel

private def node1188 : Node := ⟨[73, 127, 1471, 63463, 131071, 1048573, 2096893, 75497467],[2],43556143414650314484979084119652964294667,136,75497468⟩
private def point1188 : ℕ × Node := (40,node1188)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1188 : run true 40 node1188 = true := by
  apply cut_sound (refs := [point1185, point1186, point1187])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1185
    · exact pass1186
    · exact pass1187
  · decide +kernel

private def node1189 : Node := ⟨[73, 127, 1471, 63463, 131071, 1048573, 2096893, 18874367],[2],10889035997893057951929847143059805711567,134,18874368⟩
private def point1189 : ℕ × Node := (41,node1189)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1189 : run true 41 node1189 = true := by
  apply cut_sound (refs := [point1184, point1188])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1184
    · exact pass1188
  · decide +kernel

private def node1190 : Node := ⟨[127, 1471, 63463, 1048573, 37744073, 38273023, 67108351],[2],2787593174924399935234634530804064458162491,142,67108352⟩
private def point1190 : ℕ × Node := (39,node1190)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1190 : run true 39 node1190 = true := by decide +kernel

private def node1191 : Node := ⟨[73, 127, 1471, 63463, 131071, 1048573, 2096893],[2, 2],5192297255904662740073276326964409,113,2096894⟩
private def point1191 : ℕ × Node := (42,node1191)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1191 : run true 42 node1191 = true := by
  apply cut_sound (refs := [point1176, point1189, point1190])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1176
    · exact pass1189
    · exact pass1190
  · decide +kernel

private def node1192 : Node := ⟨[73, 1048447, 1048573, 4194271, 12050431, 74907631, 292437503],[],22835963121109416403236609559070015198612665963,155,292437504⟩
private def point1192 : ℕ × Node := (38,node1192)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1192 : run true 38 node1192 = true := by decide +kernel

private def node1193 : Node := ⟨[73, 63463, 1048447, 1048573, 4194271, 12050431, 74907631],[2],44601490623433144410303094989924542513092107,146,74907632⟩
private def point1193 : ℕ × Node := (39,node1193)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1193 : run true 39 node1193 = true := by
  apply cut_sound (refs := [point1192])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1192
  · decide +kernel

private def node1194 : Node := ⟨[73, 1471, 63463, 1048447, 1048573, 4681727, 18874367, 33554167],[],5708990877155638799552973855001307070120738629,153,33554168⟩
private def point1194 : ℕ × Node := (39,node1194)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1194 : run true 39 node1194 = true := by decide +kernel

private def node1195 : Node := ⟨[73, 1471, 63463, 1048447, 1048573, 4194271, 4681727],[2],340282401428903035152596131757738218779,129,4681728⟩
private def point1195 : ℕ × Node := (41,node1195)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1195 : run true 41 node1195 = true := by
  apply cut_sound (refs := [point1193, point1194])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1193
    · exact pass1194
  · decide +kernel

private def node1196 : Node := ⟨[63463, 1048447, 4194271, 5978143, 18874313, 18874367, 38273023],[],5846006640744141215971436655498203347100185917473,163,38273024⟩
private def point1196 : ℕ × Node := (38,node1196)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1196 : run true 38 node1196 = true := by decide +kernel

private def node1197 : Node := ⟨[73, 63463, 1048447, 4194271, 5978143, 18874313],[2],5316912486906930344817932992957369521,123,18874314⟩
private def point1197 : ℕ × Node := (40,node1197)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1197 : run true 40 node1197 = true := by
  apply cut_sound (refs := [point1196])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1196
  · decide +kernel

private def node1198 : Node := ⟨[73, 63463, 1048447, 1048573, 4194271, 5978143, 18874367],[2],5575186827871766496190666788640475276164347,143,18874368⟩
private def point1198 : ℕ × Node := (40,node1198)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1198 : run true 40 node1198 = true := by decide +kernel

private def node1199 : Node := ⟨[73, 127, 63463, 1048447, 4194271, 18874313, 18874367, 24100861],[],5708991253606481263374211558230692295073763867,153,24100862⟩
private def point1199 : ℕ × Node := (38,node1199)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1199 : run true 38 node1199 = true := by decide +kernel

private def node1200 : Node := ⟨[73, 127, 63463, 1048447, 4194271, 12050431, 18874313],[2],1361129711379740611396951872006164113839,131,18874314⟩
private def point1200 : ℕ × Node := (40,node1200)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1200 : run true 40 node1200 = true := by
  apply cut_sound (refs := [point1199])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1199
  · decide +kernel

private def node1201 : Node := ⟨[73, 127, 63463, 1048447, 1048573, 4194271, 18874367, 24100861],[2],2854495778040301647006743197817991330720298863,152,24100862⟩
private def point1201 : ℕ × Node := (39,node1201)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1201 : run true 39 node1201 = true := by decide +kernel

private def node1202 : Node := ⟨[73, 127, 63463, 1048447, 1048573, 4194271, 12050431],[2, 2],680564891747598906992218690956649691571,130,12050432⟩
private def point1202 : ℕ × Node := (41,node1202)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1202 : run true 41 node1202 = true := by
  apply cut_sound (refs := [point1200, point1201])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1200
    · exact pass1201
  · decide +kernel

private def node1203 : Node := ⟨[73, 127, 1471, 63463, 1048447, 1048573, 4194271],[2, 2],83076775906249161725879654793860211,117,4194272⟩
private def point1203 : ℕ × Node := (42,node1203)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1203 : run true 42 node1203 = true := by
  apply cut_sound (refs := [point1195, point1197, point1198, point1202])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1195
    · exact pass1197
    · exact pass1198
    · exact pass1202
  · decide +kernel

private def node1204 : Node := ⟨[73, 63463, 131071, 1048447, 1048573, 4681727, 12050431],[2],87112308306173486361372867457903526945019,137,12050432⟩
private def point1204 : ℕ × Node := (41,node1204)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1204 : run true 41 node1204 = true := by decide +kernel

private def node1205 : Node := ⟨[73, 127, 1471, 63463, 131071, 1048447, 1048573],[2, 2],2596149866045370906308336355349011,112,1048574⟩
private def point1205 : ℕ × Node := (43,node1205)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1205 : run true 43 node1205 = true := by
  apply cut_sound (refs := [point1191, point1203, point1204])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1191
    · exact pass1203
    · exact pass1204
  · decide +kernel

private def node1206 : Node := ⟨[73, 127, 524287, 2096893, 12050431, 18277327, 536866807],[2],2787593150778123128341747732846589171367387,142,536866808⟩
private def point1206 : ℕ × Node := (38,node1206)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1206 : run true 38 node1206 = true := by decide +kernel

private def node1207 : Node := ⟨[73, 127, 524287, 2096893, 12050431, 18277327, 67108351],[2],348449144496307461261943979355242827044291,139,67108352⟩
private def point1207 : ℕ × Node := (39,node1207)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1207 : run true 39 node1207 = true := by
  apply cut_sound (refs := [point1206])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1206
  · decide +kernel

private def node1208 : Node := ⟨[73, 127, 131071, 2096893, 12050431, 18277327, 75497327],[],10889035783539379860658553309722997909659,134,75497328⟩
private def point1208 : ℕ × Node := (39,node1208)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1208 : run true 39 node1208 = true := by decide +kernel

private def node1209 : Node := ⟨[73, 127, 524287, 1142333, 2096893, 12050431, 18874367, 536866807],[],365375410091140330154894508726075465995355484199,159,536866808⟩
private def point1209 : ℕ × Node := (38,node1209)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1209 : run true 38 node1209 = true := by decide +kernel

private def node1210 : Node := ⟨[73, 127, 524287, 1142333, 2096893, 12050431, 18874367, 67108351],[],45671926346463783644367764125082210985908242607,156,67108352⟩
private def point1210 : ℕ × Node := (39,node1210)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1210 : run true 39 node1210 = true := by
  apply cut_sound (refs := [point1209])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1209
  · decide +kernel

private def node1211 : Node := ⟨[127, 131071, 524287, 1142333, 2096893, 24100861, 38273023],[2],44601490584440985480609129498198180564022989,146,38273024⟩
private def point1211 : ℕ × Node := (39,node1211)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1211 : run true 39 node1211 = true := by decide +kernel

private def node1212 : Node := ⟨[73, 127, 524287, 1142333, 2096893, 24100861, 67108351],[2],43556143637863773223565913847249399051659,136,67108352⟩
private def point1212 : ℕ × Node := (39,node1212)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1212 : run true 39 node1212 = true := by decide +kernel

private def node1213 : Node := ⟨[73, 127, 131071, 524287, 1142333, 2096893, 24100861],[2],85070594310362992233053199204266336139,127,24100862⟩
private def point1213 : ℕ × Node := (40,node1213)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1213 : run true 40 node1213 = true := by
  apply cut_sound (refs := [point1211, point1212])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1211
    · exact pass1212
  · decide +kernel

private def node1214 : Node := ⟨[73, 127, 131071, 524287, 1142333, 2096893, 12050431],[2],42535298920068532939878931974267076569,126,12050432⟩
private def point1214 : ℕ × Node := (41,node1214)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1214 : run true 41 node1214 = true := by
  apply cut_sound (refs := [point1207, point1208, point1210, point1213])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1207
    · exact pass1208
    · exact pass1210
    · exact pass1213
  · decide +kernel

private def node1215 : Node := ⟨[73, 127, 1471, 131071, 2096893, 16777183, 18277327],[2],2658456099207477761104345559534444259,122,18277328⟩
private def point1215 : ℕ × Node := (40,node1215)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1215 : run true 40 node1215 = true := by decide +kernel

private def node1216 : Node := ⟨[127, 1471, 131071, 1142333, 2096893, 16777183, 38273023, 75497467],[],730750820745114584046255244904741376461395174093,160,75497468⟩
private def point1216 : ℕ × Node := (38,node1216)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1216 : run true 38 node1216 = true := by decide +kernel

private def node1217 : Node := ⟨[73, 127, 1471, 131071, 1142333, 2096893, 16777183, 18874367],[],348449158438378670639696581372575508785743,139,18874368⟩
private def point1217 : ℕ × Node := (40,node1217)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1217 : run true 40 node1217 = true := by
  apply cut_sound (refs := [point1216])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1216
  · decide +kernel

private def node1218 : Node := ⟨[73, 127, 1471, 524287, 2096893, 18874367, 36554653, 67108351],[],178405962454238362638664443071210840676525967,148,67108352⟩
private def point1218 : ℕ × Node := (38,node1218)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1218 : run true 38 node1218 = true := by decide +kernel

private def node1219 : Node := ⟨[73, 127, 1471, 131071, 524287, 2096893, 18277327, 18874367],[],174224580071524931465510320868127985523413,138,18874368⟩
private def point1219 : ℕ × Node := (40,node1219)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1219 : run true 40 node1219 = true := by
  apply cut_sound (refs := [point1218])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1218
  · decide +kernel

private def node1220 : Node := ⟨[73, 127, 1471, 131071, 524287, 2096893, 36554653],[2],166153511558662491712161893610973689,118,36554654⟩
private def point1220 : ℕ × Node := (40,node1220)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1220 : run true 40 node1220 = true := by decide +kernel

private def node1221 : Node := ⟨[73, 127, 1471, 131071, 524287, 2096893, 18277327],[2],83076758052003777567194326983954051,117,18277328⟩
private def point1221 : ℕ × Node := (41,node1221)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1221 : run true 41 node1221 = true := by
  apply cut_sound (refs := [point1219, point1220])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1219
    · exact pass1220
  · decide +kernel

private def node1222 : Node := ⟨[73, 127, 1471, 131071, 524287, 1142333, 2096893],[2],5192297662334302561838817958805529,113,2096894⟩
private def point1222 : ℕ × Node := (42,node1222)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1222 : run true 42 node1222 = true := by
  apply cut_sound (refs := [point1214, point1215, point1217, point1221])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1214
    · exact pass1215
    · exact pass1217
    · exact pass1221
  · decide +kernel

private def node1223 : Node := ⟨[73, 524287, 4194271, 18277327, 24100861, 2147483647, 76705415167, 137422045183],[],411376139334348889393161938954391849694876427632103196896188853,209,137422045184⟩
private def point1223 : ℕ × Node := (35,node1223)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1223 : run true 35 node1223 = true := by decide +kernel

private def node1224 : Node := ⟨[73, 524287, 1048447, 4194271, 18277327, 24100861, 2147483647, 76705415167],[],3138550867747058204816270955140695853029233881778181223477,192,76705415168⟩
private def point1224 : ℕ × Node := (36,node1224)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1224 : run true 36 node1224 = true := by
  apply cut_sound (refs := [point1223])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1223
  · decide +kernel

private def node1225 : Node := ⟨[73, 524287, 4194271, 4681727, 18277327, 24100861, 2147483647, 137422045183],[],25108406942121090975881659358767447883337583616376850835893,195,137422045184⟩
private def point1225 : ℕ × Node := (36,node1225)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1225 : run true 36 node1225 = true := by decide +kernel

private def node1226 : Node := ⟨[73, 524287, 1048447, 4194271, 12050431, 36554653, 74907631],[],1427247694535739343606532558580272195145049547,151,74907632⟩
private def point1226 : ℕ × Node := (37,node1226)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1226 : run true 37 node1226 = true := by decide +kernel

private def node1227 : Node := ⟨[73, 524287, 1048447, 4194271, 4681727, 12050431, 18277327],[],44601492269793408907396300876425769790054041,146,18277328⟩
private def point1227 : ℕ × Node := (39,node1227)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1227 : run true 39 node1227 = true := by
  apply cut_sound (refs := [point1224, point1225, point1226])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1224
    · exact pass1225
    · exact pass1226
  · decide +kernel

private def node1228 : Node := ⟨[73, 1471, 524287, 1048447, 1142333, 4194271, 4681727],[],340282428064676573187083101473901021499,129,4681728⟩
private def point1228 : ℕ × Node := (41,node1228)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1228 : run true 41 node1228 = true := by
  apply cut_sound (refs := [point1227])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1227
  · decide +kernel

private def node1229 : Node := ⟨[73, 1048447, 5978143, 16777183, 18874367, 33554167, 36554653],[],45671926237269019890556560265437515502527551891,156,36554654⟩
private def point1229 : ℕ × Node := (36,node1229)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1229 : run true 36 node1229 = true := by decide +kernel

private def node1230 : Node := ⟨[73, 1048447, 5978143, 16777183, 18277327, 18874367, 33554167],[],22835963743341934158401297475498078696226863169,155,33554168⟩
private def point1230 : ℕ × Node := (37,node1230)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1230 : run true 37 node1230 = true := by
  apply cut_sound (refs := [point1229])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1229
  · decide +kernel

private def node1231 : Node := ⟨[73, 1048447, 4194271, 5978143, 16777183, 18277327],[2],1361129619705978503617719100725757532319,131,18277328⟩
private def point1231 : ℕ × Node := (39,node1231)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1231 : run true 39 node1231 = true := by
  apply cut_sound (refs := [point1230])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1230
  · decide +kernel

private def node1232 : Node := ⟨[73, 524287, 1048447, 4194271, 5978143, 18277327],[2],42535303151118298687343584090499891391,126,18277328⟩
private def point1232 : ℕ × Node := (40,node1232)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1232 : run true 40 node1232 = true := by decide +kernel

private def node1233 : Node := ⟨[73, 524287, 1048447, 1142333, 4194271, 5978143],[2],2658456592395946053512598338085925389,122,5978144⟩
private def point1233 : ℕ × Node := (41,node1233)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1233 : run true 41 node1233 = true := by
  apply cut_sound (refs := [point1231, point1232])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1231
    · exact pass1232
  · decide +kernel

private def node1234 : Node := ⟨[73, 127, 1048447, 4194271, 12050431, 16777183, 18277327, 18874367],[],730750923161224493156861265758727808221842471623,160,18874368⟩
private def point1234 : ℕ × Node := (38,node1234)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1234 : run true 38 node1234 = true := by decide +kernel

private def node1235 : Node := ⟨[73, 127, 1048447, 1142333, 4194271, 12050431, 16777183],[2],21778076942535800802555532682781463089459,135,16777184⟩
private def point1235 : ℕ × Node := (40,node1235)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1235 : run true 40 node1235 = true := by
  apply cut_sound (refs := [point1234])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1234
  · decide +kernel

private def node1236 : Node := ⟨[73, 127, 524287, 1048447, 4194271, 12050431, 18277327],[2],10889038524538886265934338311856854291169,134,18277328⟩
private def point1236 : ℕ × Node := (40,node1236)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1236 : run true 40 node1236 = true := by decide +kernel

private def node1237 : Node := ⟨[73, 127, 1471, 524287, 1048447, 1142333, 4194271],[2],83076782409124949650596026847500691,117,4194272⟩
private def point1237 : ℕ × Node := (42,node1237)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1237 : run true 42 node1237 = true := by
  apply cut_sound (refs := [point1228, point1233, point1235, point1236])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1228
    · exact pass1233
    · exact pass1235
    · exact pass1236
  · decide +kernel

private def node1238 : Node := ⟨[73, 131071, 524287, 1048447, 1142333, 4681727, 12050431],[],87112315124932571977708111914851152070939,137,12050432⟩
private def point1238 : ℕ × Node := (41,node1238)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1238 : run true 41 node1238 = true := by decide +kernel

private def node1239 : Node := ⟨[73, 127, 131071, 524287, 1048447, 1142333, 12050431],[2],21267659602492398589349693375686977651,125,12050432⟩
private def point1239 : ℕ × Node := (42,node1239)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1239 : run true 42 node1239 = true := by decide +kernel

private def node1240 : Node := ⟨[63463, 131071, 524287, 1335023, 2096893, 12050431],[2],340282434355439708121774149122275290067,129,12050432⟩
private def point1240 : ℕ × Node := (41,node1240)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1240 : run true 41 node1240 = true := by decide +kernel

private def node1241 : Node := ⟨[1471, 63463, 131071, 524287, 1048447, 1335023],[2],20769203178283688348243666488686513,115,1335024⟩
private def point1241 : ℕ × Node := (43,node1241)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1241 : run true 43 node1241 = true := by
  apply cut_sound (refs := [point1240])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1240
  · decide +kernel

private def node1242 : Node := ⟨[73, 127, 1471, 63463, 131071, 524287, 2096893],[2, 2],2596151103839682992032789157869971,112,2096894⟩
private def point1242 : ℕ × Node := (43,node1242)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1242 : run true 43 node1242 = true := by decide +kernel

private def node1243 : Node := ⟨[73, 127, 1471, 63463, 131071, 524287, 1048447],[2, 2],1298076170966951634607870642041009,111,1048448⟩
private def point1243 : ℕ × Node := (44,node1243)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1243 : run true 44 node1243 = true := by
  apply cut_sound (refs := [point1205, point1222, point1237, point1238, point1239, point1241, point1242])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1205
    · exact pass1222
    · exact pass1237
    · exact pass1238
    · exact pass1239
    · exact pass1241
    · exact pass1242
  · decide +kernel

private def node1244 : Node := ⟨[73, 8191, 1048573, 4194271, 4681727, 12050431, 18277327],[],696898316795393983838792109088246734280267,140,18277328⟩
private def point1244 : ℕ × Node := (39,node1244)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1244 : run true 39 node1244 = true := by decide +kernel

private def node1245 : Node := ⟨[73, 1471, 8191, 1048573, 4194271, 4681727, 18277327],[],85070602371485679659662230543356577547,127,18277328⟩
private def point1245 : ℕ × Node := (40,node1245)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1245 : run true 40 node1245 = true := by decide +kernel

private def node1246 : Node := ⟨[73, 8191, 1048573, 4194271, 5978143, 18277327],[2],664614111812395272905352617238774717,120,18277328⟩
private def point1246 : ℕ × Node := (40,node1246)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1246 : run true 40 node1246 = true := by decide +kernel

private def node1247 : Node := ⟨[73, 127, 8191, 1048573, 4194271, 12050431, 18277327],[2],170141226965420094663302533592382900003,128,18277328⟩
private def point1247 : ℕ × Node := (40,node1247)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1247 : run true 40 node1247 = true := by decide +kernel

private def node1248 : Node := ⟨[73, 127, 1471, 8191, 1048573, 4194271, 18277327],[2],20769194468325071464225472675159523,115,18277328⟩
private def point1248 : ℕ × Node := (41,node1248)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1248 : run true 41 node1248 = true := by decide +kernel

private def node1249 : Node := ⟨[73, 127, 1471, 8191, 1048573, 1142333, 4194271],[2],1298074725291350527401686082293817,111,4194272⟩
private def point1249 : ℕ × Node := (42,node1249)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1249 : run true 42 node1249 = true := by
  apply cut_sound (refs := [point1244, point1245, point1246, point1247, point1248])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1244
    · exact pass1245
    · exact pass1246
    · exact pass1247
    · exact pass1248
  · decide +kernel

private def node1250 : Node := ⟨[73, 127, 1471, 8191, 131071, 1048573, 1142333],[2],40564844836841159042195031387417,106,1142334⟩
private def point1250 : ℕ × Node := (43,node1250)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1250 : run true 43 node1250 = true := by
  apply cut_sound (refs := [point1249])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1249
  · decide +kernel

private def node1251 : Node := ⟨[73, 127, 1471, 8191, 63463, 131071, 524287],[2, 2],10141229758290405560865802876977,104,524288⟩
private def point1251 : ℕ × Node := (45,node1251)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1251 : run true 45 node1251 = true := by
  apply cut_sound (refs := [point1160, point1169, point1243, point1250])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1160
    · exact pass1169
    · exact pass1243
    · exact pass1250
  · decide +kernel

private def node1252 : Node := ⟨[127, 131071, 1142333, 2096893, 2691067, 12050431],[],332307039213418104002255848555913197,119,12050432⟩
private def point1252 : ℕ × Node := (40,node1252)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1252 : run true 40 node1252 = true := by decide +kernel

private def node1253 : Node := ⟨[127, 1471, 131071, 672767, 1142333, 2096893],[],10141210640717286302626671834377,104,2096894⟩
private def point1253 : ℕ × Node := (42,node1253)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1253 : run true 42 node1253 = true := by
  apply cut_sound (refs := [point1252])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1252
  · decide +kernel

private def node1254 : Node := ⟨[127, 1471, 63463, 131071, 672767, 1048447],[2],2535306088663921044279587395617,102,1048448⟩
private def point1254 : ℕ × Node := (44,node1254)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1254 : run true 44 node1254 = true := by
  apply cut_sound (refs := [point1253])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1253
  · decide +kernel

private def node1255 : Node := ⟨[73, 127, 1471, 8191, 63463, 131071],[2, 2],19342897608161952443729871,85,131072⟩
private def point1255 : ℕ × Node := (46,node1255)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1255 : run true 46 node1255 = true := by
  apply cut_sound (refs := [point1152, point1153, point1154, point1157, point1159, point1251, point1254])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1152
    · exact pass1153
    · exact pass1154
    · exact pass1157
    · exact pass1159
    · exact pass1251
    · exact pass1254
  · decide +kernel

private def node1256 : Node := ⟨[127, 1471, 149503, 262111, 1142333],[2],19342825073315105881166469,85,1142334⟩
private def point1256 : ℕ × Node := (44,node1256)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1256 : run true 44 node1256 = true := by decide +kernel

private def node1257 : Node := ⟨[127, 1471, 8191, 63463, 149503, 294911, 524287],[2],5192296913903570009086678827179103,113,524288⟩
private def point1257 : ℕ × Node := (44,node1257)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1257 : run true 44 node1257 = true := by decide +kernel

private def node1258 : Node := ⟨[127, 1471, 63463, 149503, 294911, 1048447],[2],1267651822526534873079411594273,101,1048448⟩
private def point1258 : ℕ × Node := (44,node1258)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1258 : run true 44 node1258 = true := by decide +kernel

private def node1259 : Node := ⟨[127, 149503, 1048573, 2096893, 12050431, 18277327],[2],21267648018679654780129214494796918529,125,18277328⟩
private def point1259 : ℕ × Node := (39,node1259)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1259 : run true 39 node1259 = true := by decide +kernel

private def node1260 : Node := ⟨[127, 1471, 149503, 1048573, 2096893, 18277327],[2],2596148655220528807772109937133889,112,18277328⟩
private def point1260 : ℕ × Node := (40,node1260)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1260 : run true 40 node1260 = true := by decide +kernel

private def node1261 : Node := ⟨[127, 1471, 149503, 1048573, 1142333, 2096893],[2],162259299828910011544288596511731,108,2096894⟩
private def point1261 : ℕ × Node := (41,node1261)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1261 : run true 41 node1261 = true := by
  apply cut_sound (refs := [point1259, point1260])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1259
    · exact pass1260
  · decide +kernel

private def node1262 : Node := ⟨[127, 1471, 149503, 1048447, 1048573, 1142333],[2],81129688604865014511267263588049,107,1142334⟩
private def point1262 : ℕ × Node := (42,node1262)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1262 : run true 42 node1262 = true := by
  apply cut_sound (refs := [point1261])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1261
  · decide +kernel

private def node1263 : Node := ⟨[127, 1471, 63463, 149503, 1048573, 2096893],[2, 2],81129720935470694240398101782769,107,2096894⟩
private def point1263 : ℕ × Node := (42,node1263)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1263 : run true 42 node1263 = true := by decide +kernel

private def node1264 : Node := ⟨[127, 1471, 63463, 149503, 524287, 1048447],[2, 2],20282459249375996490533310723369,105,1048448⟩
private def point1264 : ℕ × Node := (44,node1264)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1264 : run true 44 node1264 = true := by
  apply cut_sound (refs := [point1262, point1263])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1262
    · exact pass1263
  · decide +kernel

private def node1265 : Node := ⟨[127, 1471, 8191, 63463, 149503, 524287],[2, 2],158456864020440506057014182057,98,524288⟩
private def point1265 : ℕ × Node := (45,node1265)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1265 : run true 45 node1265 = true := by
  apply cut_sound (refs := [point1264])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1264
  · decide +kernel

private def node1266 : Node := ⟨[127, 1471, 8191, 63463, 149503],[2, 2],302233059412956083322711,79,149504⟩
private def point1266 : ℕ × Node := (46,node1266)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1266 : run true 46 node1266 = true := by
  apply cut_sound (refs := [point1256, point1257, point1258, point1265])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1256
    · exact pass1257
    · exact pass1258
    · exact pass1265
  · decide +kernel

private def node1267 : Node := ⟨[73, 127, 1471, 63463, 294911, 524221, 1048573],[2],324518561133000245217422418331377,109,1048574⟩
private def point1267 : ℕ × Node := (42,node1267)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1267 : run true 42 node1267 = true := by decide +kernel

private def node1268 : Node := ⟨[73, 127, 1471, 63463, 294911, 524221, 524287],[2],162259435309451320570248087104763,108,524288⟩
private def point1268 : ℕ × Node := (43,node1268)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1268 : run true 43 node1268 = true := by
  apply cut_sound (refs := [point1267])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1267
  · decide +kernel

private def node1269 : Node := ⟨[73, 127, 1471, 63463, 262111, 294911],[2],154743246384440517997613559,88,294912⟩
private def point1269 : ℕ × Node := (45,node1269)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1269 : run true 45 node1269 = true := by
  apply cut_sound (refs := [point1268])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1268
  · decide +kernel

private def node1270 : Node := ⟨[73, 127, 1471, 63463, 524221, 524287],[2, 2],4951781784284281987217271597,93,524288⟩
private def point1270 : ℕ × Node := (44,node1270)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1270 : run true 44 node1270 = true := by decide +kernel

private def node1271 : Node := ⟨[73, 127, 1471, 8191, 63463, 294911],[2],4835744898668702507405079,83,294912⟩
private def point1271 : ℕ × Node := (46,node1271)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1271 : run true 46 node1271 = true := by decide +kernel

private def node1272 : Node := ⟨[73, 127, 1471, 8191, 63463],[2, 2],147575723143654602801,68,63464⟩
private def point1272 : ℕ × Node := (47,node1272)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1272 : run true 47 node1272 = true := by
  apply cut_sound (refs := [point1255, point1266, point1269, point1270, point1271])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1255
    · exact pass1266
    · exact pass1269
    · exact pass1270
    · exact pass1271
  · decide +kernel

private def node1273 : Node := ⟨[73, 127, 73727, 524221, 2284703, 4194271, 12050431],[],10633824817135171293349268943241675547,124,12050432⟩
private def point1273 : ℕ × Node := (41,node1273)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1273 : run true 41 node1273 = true := by decide +kernel

private def node1274 : Node := ⟨[73, 127, 1471, 73727, 131071, 524221, 2284703],[],40564835490799934684482659989627,106,2284704⟩
private def point1274 : ℕ × Node := (43,node1274)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1274 : run true 43 node1274 = true := by
  apply cut_sound (refs := [point1273])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1273
  · decide +kernel

private def node1275 : Node := ⟨[1471, 73727, 524221, 4194271, 4632871, 4681727],[],1329228223411254115723298872625905643,121,4681728⟩
private def point1275 : ℕ × Node := (41,node1275)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1275 : run true 41 node1275 = true := by decide +kernel

private def node1276 : Node := ⟨[5978143, 33554167, 74125927, 603902587, 603971551],[],1393796579691667759665273019704203467696283,141,603971552⟩
private def point1276 : ℕ × Node := (34,node1276)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1276 : run true 34 node1276 = true := by decide +kernel

private def node1277 : Node := ⟨[5978143, 18874111, 33554167, 74125927, 150975647],[],10889035814901321506630313908198762916703,134,150975648⟩
private def point1277 : ℕ × Node := (36,node1277)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1277 : run true 36 node1277 = true := by
  apply cut_sound (refs := [point1276])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1276
  · decide +kernel

private def node1278 : Node := ⟨[524221, 4194271, 5978143, 9265741, 18874111],[2],5316912284397486243074019747168519519,123,18874112⟩
private def point1278 : ℕ × Node := (39,node1278)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1278 : run true 39 node1278 = true := by
  apply cut_sound (refs := [point1277])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1277
  · decide +kernel

private def node1279 : Node := ⟨[73727, 524221, 4194271, 5978143, 9265741],[2],20769189711333872532757609293465183,115,9265742⟩
private def point1279 : ℕ × Node := (40,node1279)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1279 : run true 40 node1279 = true := by
  apply cut_sound (refs := [point1278])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1278
  · decide +kernel

private def node1280 : Node := ⟨[4632871, 5978143, 9435977, 18874111, 33554167],[],42535297090338972159094986790942659529,126,33554168⟩
private def point1280 : ℕ × Node := (38,node1280)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1280 : run true 38 node1280 = true := by decide +kernel

private def node1281 : Node := ⟨[73727, 524221, 4194271, 4632871, 5978143],[2],10384595976418623116565558882449373,114,5978144⟩
private def point1281 : ℕ × Node := (41,node1281)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1281 : run true 41 node1281 = true := by
  apply cut_sound (refs := [point1279, point1280])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1279
    · exact pass1280
  · decide +kernel

private def node1282 : Node := ⟨[127, 9265741, 9435977, 12050431, 18874111, 33554167],[],21778071595572099749307658917895020330781,135,33554168⟩
private def point1282 : ℕ × Node := (37,node1282)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1282 : run true 37 node1282 = true := by decide +kernel

private def node1283 : Node := ⟨[127, 73727, 4194271, 9265741, 9435977, 12050431],[],10633824901598551933399327057702400021,124,12050432⟩
private def point1283 : ℕ × Node := (39,node1283)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1283 : run true 39 node1283 = true := by
  apply cut_sound (refs := [point1282])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1282
  · decide +kernel

private def node1284 : Node := ⟨[127, 524221, 18874367, 24100861, 33554167, 74125927, 603971551],[],11692013116520887406499649677898936301586748899127,164,603971552⟩
private def point1284 : ℕ × Node := (34,node1284)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1284 : run true 34 node1284 = true := by decide +kernel

private def node1285 : Node := ⟨[127, 524221, 9265741, 18874111, 18874367, 24100861, 33554167],[],45671926928168748581382775587130073834948166301,156,33554168⟩
private def point1285 : ℕ × Node := (36,node1285)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1285 : run true 36 node1285 = true := by
  apply cut_sound (refs := [point1284])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1284
  · decide +kernel

private def node1286 : Node := ⟨[127, 73727, 524221, 4194271, 9265741, 12050431],[2],5316913014271659462258837390727244097,123,12050432⟩
private def point1286 : ℕ × Node := (40,node1286)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1286 : run true 40 node1286 = true := by
  apply cut_sound (refs := [point1285])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1285
  · decide +kernel

private def node1287 : Node := ⟨[127, 1471, 73727, 4194271, 4632871, 9435977],[],649037288311272111063239435299391,110,9435978⟩
private def point1287 : ℕ × Node := (41,node1287)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1287 : run true 41 node1287 = true := by decide +kernel

private def node1288 : Node := ⟨[127, 73727, 524221, 4194271, 4632871, 12050431],[2],2658456794048285749037725341256130307,122,12050432⟩
private def point1288 : ℕ × Node := (41,node1288)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1288 : run true 41 node1288 = true := by decide +kernel

private def node1289 : Node := ⟨[127, 1471, 73727, 524221, 4194271, 4632871],[2],324518678547267590415188799221187,109,4632872⟩
private def point1289 : ℕ × Node := (42,node1289)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1289 : run true 42 node1289 = true := by
  apply cut_sound (refs := [point1275, point1281, point1283, point1286, point1287, point1288])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1275
    · exact pass1281
    · exact pass1283
    · exact pass1286
    · exact pass1287
    · exact pass1288
  · decide +kernel

private def node1290 : Node := ⟨[73, 127, 1471, 7933, 73727, 524221, 4194271],[2],40564843574282466966541820466873,106,4194272⟩
private def point1290 : ℕ × Node := (43,node1290)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1290 : run true 43 node1290 = true := by
  apply cut_sound (refs := [point1289])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1289
  · decide +kernel

private def node1291 : Node := ⟨[127, 1471, 73727, 131071, 524221, 4632871],[2],10141211122473705285926734610787,104,4632872⟩
private def point1291 : ℕ × Node := (43,node1291)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1291 : run true 43 node1291 = true := by decide +kernel

private def node1292 : Node := ⟨[73, 127, 73727, 262111, 524287, 2284703, 4194271, 12050431],[],2787593373532487458857666516059365612430999,142,12050432⟩
private def point1292 : ℕ × Node := (41,node1292)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1292 : run true 41 node1292 = true := by decide +kernel

private def node1293 : Node := ⟨[73, 127, 1471, 73727, 262111, 524287, 2284703, 4194271],[],340282422468232800302298519042458051159,129,4194272⟩
private def point1293 : ℕ × Node := (42,node1293)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1293 : run true 42 node1293 = true := by
  apply cut_sound (refs := [point1292])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1292
  · decide +kernel

private def node1294 : Node := ⟨[73, 127, 73727, 131071, 262111, 2284703, 12050431, 16777183],[],2787593871997898454303334224010895709283991,142,16777184⟩
private def point1294 : ℕ × Node := (41,node1294)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1294 : run true 41 node1294 = true := by decide +kernel

private def node1295 : Node := ⟨[73, 127, 1471, 73727, 131071, 262111, 524287, 2284703],[],10633828237453836761721540927950058359,124,2284704⟩
private def point1295 : ℕ × Node := (43,node1295)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1295 : run true 43 node1295 = true := by
  apply cut_sound (refs := [point1293, point1294])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1293
    · exact pass1294
  · decide +kernel

private def node1296 : Node := ⟨[73727, 262111, 524287, 4194271, 4632871, 4681727, 12050431],[],2854495638042097682861945356926692896041954791,152,12050432⟩
private def point1296 : ℕ × Node := (40,node1296)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1296 : run true 40 node1296 = true := by decide +kernel

private def node1297 : Node := ⟨[1471, 73727, 262111, 524287, 4194271, 4632871, 4681727],[],348449203481595445962880632239557676408231,139,4681728⟩
private def point1297 : ℕ × Node := (41,node1297)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1297 : run true 41 node1297 = true := by
  apply cut_sound (refs := [point1296])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1296
  · decide +kernel

private def node1298 : Node := ⟨[127, 73727, 524287, 4194271, 4632871, 4717997, 12050431],[],1393796700551412861798812755867074062914757,141,12050432⟩
private def point1298 : ℕ × Node := (40,node1298)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1298 : run true 40 node1298 = true := by decide +kernel

private def node1299 : Node := ⟨[127, 1471, 73727, 524287, 4194271, 4632871, 4717997],[],170141212916876443648036619095239493637,128,4717998⟩
private def point1299 : ℕ × Node := (41,node1299)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1299 : run true 41 node1299 = true := by
  apply cut_sound (refs := [point1298])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1298
  · decide +kernel

private def node1300 : Node := ⟨[73727, 262111, 5978143, 16777183, 33554167, 74125927],[2],11150372677152752996008142777313112065747081,144,74125928⟩
private def point1300 : ℕ × Node := (37,node1300)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1300 : run true 37 node1300 = true := by decide +kernel

private def node1301 : Node := ⟨[262111, 524287, 5978143, 9265741, 18874111, 33554167],[2],11150372901416745063713495249340939938513571,144,33554168⟩
private def point1301 : ℕ × Node := (38,node1301)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1301 : run true 38 node1301 = true := by decide +kernel

private def node1302 : Node := ⟨[73727, 262111, 524287, 4194271, 5978143, 9265741],[2],5444518468995338585851439431080718314411,133,9265742⟩
private def point1302 : ℕ × Node := (40,node1302)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1302 : run true 40 node1302 = true := by
  apply cut_sound (refs := [point1300, point1301])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1300
    · exact pass1301
  · decide +kernel

private def node1303 : Node := ⟨[262111, 4194271, 4632871, 5978143, 16777183, 18874111],[2],22300747545017798794433404705189228401768417,145,18874112⟩
private def point1303 : ℕ × Node := (39,node1303)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1303 : run true 39 node1303 = true := by decide +kernel

private def node1304 : Node := ⟨[73727, 262111, 524287, 4194271, 4632871, 5978143],[2],2722259528295999561133010737998219304641,132,5978144⟩
private def point1304 : ℕ × Node := (41,node1304)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1304 : run true 41 node1304 = true := by
  apply cut_sound (refs := [point1302, point1303])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1302
    · exact pass1303
  · decide +kernel

private def node1305 : Node := ⟨[127, 262111, 4194271, 9265741, 16777183, 18874111, 24100861],[2],22835963998899042130674478516691264976873815103,155,24100862⟩
private def point1305 : ℕ × Node := (37,node1305)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1305 : run true 37 node1305 = true := by decide +kernel

private def node1306 : Node := ⟨[127, 262111, 4194271, 9265741, 12050431, 16777183, 18874111],[2],11417982473207782210012571203425904033326216213,154,18874112⟩
private def point1306 : ℕ × Node := (38,node1306)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1306 : run true 38 node1306 = true := by
  apply cut_sound (refs := [point1305])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1305
  · decide +kernel

private def node1307 : Node := ⟨[127, 73727, 262111, 4194271, 9265741, 12050431, 16777183],[2],44601496399072261416582579021336773248024341,146,16777184⟩
private def point1307 : ℕ × Node := (39,node1307)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1307 : run true 39 node1307 = true := by
  apply cut_sound (refs := [point1306])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1306
  · decide +kernel

private def node1308 : Node := ⟨[127, 262111, 524287, 18874367, 24100861, 33554167, 74125927, 603971551],[],3064991087153270158525106766269329542589790085044469859,182,603971552⟩
private def point1308 : ℕ × Node := (34,node1308)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1308 : run true 34 node1308 = true := by decide +kernel

private def node1309 : Node := ⟨[127, 262111, 524287, 9265741, 18874111, 18874367, 24100861, 33554167],[],11972621615532941324147674542041894445742553298393217,174,33554168⟩
private def point1309 : ℕ × Node := (36,node1309)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1309 : run true 36 node1309 = true := by
  apply cut_sound (refs := [point1308])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1308
  · decide +kernel

private def node1310 : Node := ⟨[127, 262111, 524287, 4194271, 9265741, 12050431, 18874111],[2],356811973555434694342957391507892412446147957,149,18874112⟩
private def point1310 : ℕ × Node := (39,node1310)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1310 : run true 39 node1310 = true := by
  apply cut_sound (refs := [point1309])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1309
  · decide +kernel

private def node1311 : Node := ⟨[127, 73727, 262111, 524287, 4194271, 9265741, 12050431],[2],1393796845547932493870742818228757046751349,141,12050432⟩
private def point1311 : ℕ × Node := (40,node1311)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1311 : run true 40 node1311 = true := by
  apply cut_sound (refs := [point1307, point1310])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1307
    · exact pass1310
  · decide +kernel

private def node1312 : Node := ⟨[127, 1471, 73727, 262111, 524287, 4194271, 9265741],[2],170141230616648375355525680833698115509,128,9265742⟩
private def point1312 : ℕ × Node := (41,node1312)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1312 : run true 41 node1312 = true := by
  apply cut_sound (refs := [point1311])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1311
  · decide +kernel

private def node1313 : Node := ⟨[127, 262111, 4194271, 4632871, 12050431, 16777183, 18874111],[2],5708991852743629589374789427395711950590898303,153,18874112⟩
private def point1313 : ℕ × Node := (39,node1313)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1313 : run true 39 node1313 = true := by decide +kernel

private def node1314 : Node := ⟨[127, 73727, 262111, 4194271, 4632871, 12050431, 16777183],[2],22300750606332111681224885246971560937689471,145,16777184⟩
private def point1314 : ℕ × Node := (40,node1314)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1314 : run true 40 node1314 = true := by
  apply cut_sound (refs := [point1313])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1313
  · decide +kernel

private def node1315 : Node := ⟨[127, 262111, 524287, 4194271, 4632871, 12050431, 18874111],[2],178406006032085322459946954415471037744503967,148,18874112⟩
private def point1315 : ℕ × Node := (40,node1315)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1315 : run true 40 node1315 = true := by decide +kernel

private def node1316 : Node := ⟨[127, 73727, 262111, 524287, 4194271, 4632871, 12050431],[2],696898497986345135355223306050782110997919,140,12050432⟩
private def point1316 : ℕ × Node := (41,node1316)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1316 : run true 41 node1316 = true := by
  apply cut_sound (refs := [point1314, point1315])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1314
    · exact pass1315
  · decide +kernel

private def node1317 : Node := ⟨[127, 1471, 73727, 262111, 524287, 4194271, 4632871],[2],85070624489523544353520092617492310879,127,4632872⟩
private def point1317 : ℕ × Node := (42,node1317)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1317 : run true 42 node1317 = true := by
  apply cut_sound (refs := [point1297, point1299, point1304, point1312, point1316])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1297
    · exact pass1299
    · exact pass1304
    · exact pass1312
    · exact pass1316
  · decide +kernel

private def node1318 : Node := ⟨[73, 7933, 73727, 262111, 524287, 4194271, 4681727, 12050431],[],356812031772721741448121114035866786779506789,149,12050432⟩
private def point1318 : ℕ × Node := (41,node1318)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1318 : run true 41 node1318 = true := by decide +kernel

private def node1319 : Node := ⟨[73, 127, 1471, 7933, 73727, 524287, 4194271, 4717997],[],21267656205208260796506278384963675423,125,4717998⟩
private def point1319 : ℕ × Node := (42,node1319)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1319 : run true 42 node1319 = true := by decide +kernel

private def node1320 : Node := ⟨[73, 7933, 73727, 262111, 524287, 4194271, 5978143],[2],340282514486582512193449097864242449939,129,5978144⟩
private def point1320 : ℕ × Node := (42,node1320)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1320 : run true 42 node1320 = true := by decide +kernel

private def node1321 : Node := ⟨[73, 127, 7933, 73727, 262111, 4194271, 12050431, 16777183],[2],2787594427490509203386509589947238695630509,142,16777184⟩
private def point1321 : ℕ × Node := (41,node1321)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1321 : run true 41 node1321 = true := by decide +kernel

private def node1322 : Node := ⟨[73, 127, 1471, 7933, 73727, 262111, 524287, 4194271],[2],10633830356490282213129324627347352141,124,4194272⟩
private def point1322 : ℕ × Node := (43,node1322)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1322 : run true 43 node1322 = true := by
  apply cut_sound (refs := [point1317, point1318, point1319, point1320, point1321])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1317
    · exact pass1318
    · exact pass1319
    · exact pass1320
    · exact pass1321
  · decide +kernel

private def node1323 : Node := ⟨[73727, 131071, 262111, 524287, 4681727, 9265741, 12050431],[],178406000658895923793293437484333970993178861,148,12050432⟩
private def point1323 : ℕ × Node := (40,node1323)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1323 : run true 40 node1323 = true := by decide +kernel

private def node1324 : Node := ⟨[73727, 131071, 524287, 4632871, 4717997, 5978143],[],170141225021473963513028692328068131323,128,5978144⟩
private def point1324 : ℕ × Node := (41,node1324)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1324 : run true 41 node1324 = true := by decide +kernel

private def node1325 : Node := ⟨[127, 73727, 131071, 524287, 4717997, 9265741, 12050431],[],87112305152268409742888998150150179222647,137,12050432⟩
private def point1325 : ℕ × Node := (40,node1325)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1325 : run true 40 node1325 = true := by decide +kernel

private def node1326 : Node := ⟨[127, 1471, 73727, 131071, 524287, 4632871, 4717997],[],5316914171313182277776473599686843237,123,4717998⟩
private def point1326 : ℕ × Node := (42,node1326)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1326 : run true 42 node1326 = true := by
  apply cut_sound (refs := [point1324, point1325])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1324
    · exact pass1325
  · decide +kernel

private def node1327 : Node := ⟨[73727, 131071, 262111, 524287, 4632871, 5978143],[2],85070630541823587097081912551707937441,127,5978144⟩
private def point1327 : ℕ × Node := (42,node1327)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1327 : run true 42 node1327 = true := by decide +kernel

private def node1328 : Node := ⟨[127, 73727, 131071, 262111, 524287, 9265741, 12050431],[2],43556161808050328627819263926451441710549,136,12050432⟩
private def point1328 : ℕ × Node := (41,node1328)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1328 : run true 41 node1328 = true := by decide +kernel

private def node1329 : Node := ⟨[127, 1471, 73727, 131071, 262111, 524287, 4632871],[2],2658457649128141811046599530518494079,122,4632872⟩
private def point1329 : ℕ × Node := (43,node1329)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1329 : run true 43 node1329 = true := by
  apply cut_sound (refs := [point1323, point1326, point1327, point1328])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1323
    · exact pass1326
    · exact pass1327
    · exact pass1328
  · decide +kernel

private def node1330 : Node := ⟨[73, 127, 1471, 7933, 73727, 131071, 262111, 524287],[2],332307277869154801861175328973984941,119,524288⟩
private def point1330 : ℕ × Node := (44,node1330)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1330 : run true 44 node1330 = true := by
  apply cut_sound (refs := [point1295, point1322, point1329])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1295
    · exact pass1322
    · exact pass1329
  · decide +kernel

private def node1331 : Node := ⟨[127, 1471, 73727, 131071, 262111, 672767, 1015423],[],83076772623779016490320535663288223,117,1015424⟩
private def point1331 : ℕ × Node := (43,node1331)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1331 : run true 43 node1331 = true := by decide +kernel

private def node1332 : Node := ⟨[73, 127, 1471, 7933, 73727, 131071, 262111],[2],633827041046516129259690453843,100,262112⟩
private def point1332 : ℕ × Node := (45,node1332)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1332 : run true 45 node1332 = true := by
  apply cut_sound (refs := [point1274, point1290, point1291, point1330, point1331])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1274
    · exact pass1290
    · exact pass1291
    · exact pass1330
    · exact pass1331
  · decide +kernel

private def node1333 : Node := ⟨[73, 127, 1471, 8191, 73727, 294911, 524287, 1015423, 33554167],[],11150372717922448662119106379188657102023633,144,33554168⟩
private def point1333 : ℕ × Node := (41,node1333)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1333 : run true 41 node1333 = true := by decide +kernel

private def node1334 : Node := ⟨[73, 127, 8191, 294911, 524287, 8123383, 12050431, 536866807, 603971551],[],95780971435937673004760522785694373524338838887699129,177,603971552⟩
private def point1334 : ℕ × Node := (37,node1334)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1334 : run true 37 node1334 = true := by decide +kernel

private def node1335 : Node := ⟨[73, 127, 8191, 294911, 524287, 8123383, 12050431, 18874111, 67108351],[],374144420988008734628213566954976140462175468710417,169,67108352⟩
private def point1335 : ℕ × Node := (39,node1335)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1335 : run true 39 node1335 = true := by
  apply cut_sound (refs := [point1334])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1334
  · decide +kernel

private def node1336 : Node := ⟨[73, 127, 8191, 73727, 131071, 294911, 524287, 8123383, 12050431],[],2854495593157902622916099156760274638636095249,152,12050432⟩
private def point1336 : ℕ × Node := (41,node1336)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1336 : run true 41 node1336 = true := by
  apply cut_sound (refs := [point1335])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1335
  · decide +kernel

private def node1337 : Node := ⟨[127, 1471, 8191, 131071, 294911, 8123383, 16777183, 18874111, 38273023],[],1496577702139990351721709324531807392355745882415383,171,38273024⟩
private def point1337 : ℕ × Node := (39,node1337)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1337 : run true 39 node1337 = true := by decide +kernel

private def node1338 : Node := ⟨[73, 127, 1471, 8191, 131071, 294911, 8123383, 16777183, 18874111],[],2854495508656823258400173424785963200293048433,152,18874112⟩
private def point1338 : ℕ × Node := (40,node1338)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1338 : run true 40 node1338 = true := by
  apply cut_sound (refs := [point1337])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1337
  · decide +kernel

private def node1339 : Node := ⟨[73, 127, 1471, 8191, 73727, 131071, 294911, 524287, 8123383],[],348449198002567274009500727367706930435409,139,8123384⟩
private def point1339 : ℕ × Node := (42,node1339)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1339 : run true 42 node1339 = true := by
  apply cut_sound (refs := [point1336, point1338])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1336
    · exact pass1338
  · decide +kernel

private def node1340 : Node := ⟨[73, 127, 8191, 131071, 294911, 1015423, 16777183, 18874111, 24100861],[],5846006793688234887585343035721607420294694858043,163,24100862⟩
private def point1340 : ℕ × Node := (39,node1340)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1340 : run true 39 node1340 = true := by decide +kernel

private def node1341 : Node := ⟨[73, 127, 8191, 73727, 131071, 294911, 1015423, 12050431, 16777183],[],11417983097635313461815517500703420110180252521,154,16777184⟩
private def point1341 : ℕ × Node := (41,node1341)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1341 : run true 41 node1341 = true := by
  apply cut_sound (refs := [point1340])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1340
  · decide +kernel

private def node1342 : Node := ⟨[73, 127, 1471, 8191, 73727, 131071, 294911, 524287, 1015423],[],43556155112144887059559946525468400840329,136,1015424⟩
private def point1342 : ℕ × Node := (43,node1342)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1342 : run true 43 node1342 = true := by
  apply cut_sound (refs := [point1333, point1339, point1341])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1333
    · exact pass1339
    · exact pass1341
  · decide +kernel

private def node1343 : Node := ⟨[73, 127, 1471, 7933, 73727, 294911, 1048447, 4194271, 16777183],[],44601490925986193297396074042265251122728027,146,16777184⟩
private def point1343 : ℕ × Node := (41,node1343)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1343 : run true 41 node1343 = true := by decide +kernel

private def node1344 : Node := ⟨[73, 127, 1471, 7933, 294911, 524287, 1048447, 4194271, 18874111],[],356811929770745859441400847541806881367721979,149,18874112⟩
private def point1344 : ℕ × Node := (41,node1344)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1344 : run true 41 node1344 = true := by decide +kernel

private def node1345 : Node := ⟨[73, 127, 1471, 7933, 73727, 294911, 524287, 1048447, 4194271],[],1393796674513982670708896450101135674289403,141,4194272⟩
private def point1345 : ℕ × Node := (42,node1345)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1345 : run true 42 node1345 = true := by
  apply cut_sound (refs := [point1343, point1344])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1343
    · exact pass1344
  · decide +kernel

private def node1346 : Node := ⟨[127, 1471, 73727, 131071, 294911, 524287, 1048447, 4632871],[],348449176493541739278064451661026480760857,139,4632872⟩
private def point1346 : ℕ × Node := (42,node1346)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1346 : run true 42 node1346 = true := by decide +kernel

private def node1347 : Node := ⟨[73, 7933, 131071, 294911, 1048447, 5978143, 16777183, 18874111],[],11417981884423437698203694999976611577575048869,154,18874112⟩
private def point1347 : ℕ × Node := (40,node1347)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1347 : run true 40 node1347 = true := by decide +kernel

private def node1348 : Node := ⟨[73, 127, 7933, 131071, 294911, 1048447, 12050431, 16777183, 18874111],[],2923003608796546948969824110742653905657642810171,162,18874112⟩
private def point1348 : ℕ × Node := (40,node1348)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1348 : run true 40 node1348 = true := by decide +kernel

private def node1349 : Node := ⟨[73, 127, 7933, 73727, 131071, 294911, 524287, 1048447, 12050431],[],356812004136951073996538228195375275100325083,149,12050432⟩
private def point1349 : ℕ × Node := (42,node1349)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1349 : run true 42 node1349 = true := by
  apply cut_sound (refs := [point1348])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1348
  · decide +kernel

private def node1350 : Node := ⟨[73, 127, 1471, 7933, 8191, 294911, 1048573, 4194271, 18874111],[],5575186403306879796037242866192078270447473,143,18874112⟩
private def point1350 : ℕ × Node := (41,node1350)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1350 : run true 41 node1350 = true := by decide +kernel

private def node1351 : Node := ⟨[73, 127, 1471, 7933, 8191, 73727, 294911, 1048573, 4194271],[],21778073041776978355295134419615491010161,135,4194272⟩
private def point1351 : ℕ × Node := (42,node1351)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1351 : run true 42 node1351 = true := by
  apply cut_sound (refs := [point1350])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1350
  · decide +kernel

private def node1352 : Node := ⟨[127, 1471, 8191, 73727, 131071, 294911, 1048573, 4632871],[],5444518383335589471671570924143888544459,133,4632872⟩
private def point1352 : ℕ × Node := (42,node1352)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1352 : run true 42 node1352 = true := by decide +kernel

private def node1353 : Node := ⟨[73, 127, 1471, 7933, 8191, 73727, 131071, 294911, 1048573],[],680564944816095652857645241214366458961,130,1048574⟩
private def point1353 : ℕ × Node := (43,node1353)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1353 : run true 43 node1353 = true := by
  apply cut_sound (refs := [point1351, point1352])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1351
    · exact pass1352
  · decide +kernel

private def node1354 : Node := ⟨[127, 1471, 8191, 73727, 294911, 524287, 1158217, 4194271],[],21778075007921059363039578774282923626967,135,4194272⟩
private def point1354 : ℕ × Node := (42,node1354)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1354 : run true 42 node1354 = true := by decide +kernel

private def node1355 : Node := ⟨[127, 1471, 8191, 73727, 131071, 294911, 524287, 1158217],[],680565006258112833379855672064117240567,130,1158218⟩
private def point1355 : ℕ × Node := (43,node1355)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1355 : run true 43 node1355 = true := by
  apply cut_sound (refs := [point1354])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1354
  · decide +kernel

private def node1356 : Node := ⟨[73, 127, 1471, 7933, 8191, 73727, 131071, 294911, 524287],[],340282796927630543176084307511786540059,129,524288⟩
private def point1356 : ℕ × Node := (44,node1356)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1356 : run true 44 node1356 = true := by
  apply cut_sound (refs := [point1342, point1345, point1346, point1347, point1349, point1353, point1355])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1342
    · exact pass1345
    · exact pass1346
    · exact pass1347
    · exact pass1349
    · exact pass1353
    · exact pass1355
  · decide +kernel

private def node1357 : Node := ⟨[73, 127, 1471, 73727, 294911, 1015423, 2096893, 4194271],[],680565085767032603251806261589167323141,130,4194272⟩
private def point1357 : ℕ × Node := (41,node1357)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1357 : run true 41 node1357 = true := by decide +kernel

private def node1358 : Node := ⟨[73, 127, 1471, 7933, 73727, 131071, 294911, 1048447],[],83076933937400931821230636217108069,117,1048448⟩
private def point1358 : ℕ × Node := (44,node1358)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1358 : run true 44 node1358 = true := by decide +kernel

private def node1359 : Node := ⟨[73, 127, 1471, 7933, 73727, 131071, 524287, 589751],[],83076995552186293233880137904991309,117,589752⟩
private def point1359 : ℕ × Node := (44,node1359)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1359 : run true 44 node1359 = true := by decide +kernel

private def node1360 : Node := ⟨[127, 672767, 1048447, 1048573, 8123383, 12050431, 18874111, 67108351],[],2993155358871828266412709813244190965206172251128859,172,67108352⟩
private def point1360 : ℕ × Node := (37,node1360)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1360 : run true 37 node1360 = true := by decide +kernel

private def node1361 : Node := ⟨[127, 1471, 73727, 131071, 672767, 1015423, 1048447, 1048573],[],348449239845667494481329556268999992470083,139,1048574⟩
private def point1361 : ℕ × Node := (41,node1361)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1361 : run true 41 node1361 = true := by
  apply cut_sound (refs := [point1360])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1360
  · decide +kernel

private def node1362 : Node := ⟨[127, 73727, 524287, 1015423, 2096893, 2691067, 4194271, 12050431],[],365375431117426741114245646036795734364630652143,159,12050432⟩
private def point1362 : ℕ × Node := (38,node1362)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1362 : run true 38 node1362 = true := by decide +kernel

private def node1363 : Node := ⟨[127, 1471, 73727, 524287, 1015423, 2096893, 2691067, 4194271],[],44601496757562840381315435549162227081369263,146,4194272⟩
private def point1363 : ℕ × Node := (39,node1363)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1363 : run true 39 node1363 = true := by
  apply cut_sound (refs := [point1362])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1362
  · decide +kernel

private def node1364 : Node := ⟨[73727, 131071, 524287, 2096893, 2691067, 5978143, 8123383],[],356811955521623680038350153860430237803593817,149,8123384⟩
private def point1364 : ℕ × Node := (38,node1364)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1364 : run true 38 node1364 = true := by decide +kernel

private def node1365 : Node := ⟨[127, 131071, 2096893, 2691067, 8123383, 16777183, 18874111, 24100861],[],1496577707848627892514567411853417551598503009564341,171,24100862⟩
private def point1365 : ℕ × Node := (35,node1365)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1365 : run true 35 node1365 = true := by decide +kernel

private def node1366 : Node := ⟨[127, 73727, 131071, 524287, 2096893, 2691067, 8123383, 12050431],[],91343868313040719477948824096827605628145136903,157,12050432⟩
private def point1366 : ℕ × Node := (38,node1366)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1366 : run true 38 node1366 = true := by
  apply cut_sound (refs := [point1365])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1365
  · decide +kernel

private def node1367 : Node := ⟨[127, 1471, 73727, 131071, 524287, 1015423, 2096893, 2691067],[],1393797105983499647881454358305470072339663,141,2691068⟩
private def point1367 : ℕ × Node := (40,node1367)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1367 : run true 40 node1367 = true := by
  apply cut_sound (refs := [point1363, point1364, point1366])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1363
    · exact pass1364
    · exact pass1366
  · decide +kernel

private def node1368 : Node := ⟨[127, 1471, 73727, 524287, 672767, 1015423, 2096893, 4194271],[],11150378332867698736157978091256451075670563,144,4194272⟩
private def point1368 : ℕ × Node := (40,node1368)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1368 : run true 40 node1368 = true := by decide +kernel

private def node1369 : Node := ⟨[127, 1471, 73727, 524287, 1015423, 1048447, 2691067, 4194271],[],22300759013920351352820112640565107278616677,145,4194272⟩
private def point1369 : ℕ × Node := (40,node1369)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1369 : run true 40 node1369 = true := by decide +kernel

private def node1370 : Node := ⟨[127, 1471, 73727, 131071, 524287, 672767, 1015423, 1048447],[],174224786076854423754123774947099724150977,138,1048448⟩
private def point1370 : ℕ × Node := (42,node1370)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1370 : run true 42 node1370 = true := by
  apply cut_sound (refs := [point1361, point1367, point1368, point1369])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1361
    · exact pass1367
    · exact pass1368
    · exact pass1369
  · decide +kernel

private def node1371 : Node := ⟨[127, 1471, 8191, 73727, 131071, 672767, 1015423, 1048573],[],2722262282762850623156507096113946568899,132,1048574⟩
private def point1371 : ℕ × Node := (42,node1371)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1371 : run true 42 node1371 = true := by decide +kernel

private def node1372 : Node := ⟨[127, 7933, 1048573, 2096893, 2691067, 4194271, 12050431, 18874111],[],1461501692538166436491157291182182089147396937191,161,18874112⟩
private def point1372 : ℕ × Node := (37,node1372)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1372 : run true 37 node1372 = true := by decide +kernel

private def node1373 : Node := ⟨[127, 1471, 7933, 73727, 1048573, 2096893, 2691067, 4194271],[],696898408534280180110442560119540571635367,140,4194272⟩
private def point1373 : ℕ × Node := (39,node1373)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1373 : run true 39 node1373 = true := by
  apply cut_sound (refs := [point1372])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1372
  · decide +kernel

private def node1374 : Node := ⟨[127, 1471, 7933, 73727, 131071, 672767, 1048447, 1048573],[],2722262367206258114815586578088123806793,132,1048574⟩
private def point1374 : ℕ × Node := (42,node1374)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1374 : run true 42 node1374 = true := by
  apply cut_sound (refs := [point1373])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1373
  · decide +kernel

private def node1375 : Node := ⟨[127, 1471, 7933, 8191, 73727, 131071, 524287, 672767],[],10633857655621072103385205711320573251,124,672768⟩
private def point1375 : ℕ × Node := (44,node1375)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1375 : run true 44 node1375 = true := by
  apply cut_sound (refs := [point1370, point1371, point1374])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1370
    · exact pass1371
    · exact pass1374
  · decide +kernel

private def node1376 : Node := ⟨[1471, 73727, 131071, 1015423, 1048573, 1335023, 2096893],[],10889041581240441600601712680743424791719,134,2096894⟩
private def point1376 : ℕ × Node := (40,node1376)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1376 : run true 40 node1376 = true := by decide +kernel

private def node1377 : Node := ⟨[73, 127, 1471, 73727, 131071, 1015423, 1048447, 1048573],[2],340282966582194941003695957840876551693,129,1048574⟩
private def point1377 : ℕ × Node := (42,node1377)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1377 : run true 42 node1377 = true := by
  apply cut_sound (refs := [point1376])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1376
  · decide +kernel

private def node1378 : Node := ⟨[73, 127, 1471, 7933, 73727, 131071, 1048447, 1048573],[2],2658463294505395748355434172312104103,122,1048574⟩
private def point1378 : ℕ × Node := (43,node1378)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1378 : run true 43 node1378 = true := by decide +kernel

private def node1379 : Node := ⟨[73, 127, 1471, 7933, 8191, 73727, 131071, 524287],[2],10384642052513045931093647804273421,114,524288⟩
private def point1379 : ℕ × Node := (45,node1379)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1379 : run true 45 node1379 = true := by
  apply cut_sound (refs := [point1359, point1375, point1377, point1378])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1359
    · exact pass1375
    · exact pass1377
    · exact pass1378
  · decide +kernel

private def node1380 : Node := ⟨[73, 127, 1471, 7933, 8191, 73727, 131071],[2],19807170600287716329212144883,95,131072⟩
private def point1380 : ℕ × Node := (46,node1380)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1380 : run true 46 node1380 = true := by
  apply cut_sound (refs := [point1332, point1356, point1357, point1358, point1379])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1332
    · exact pass1356
    · exact pass1357
    · exact pass1358
    · exact pass1379
  · decide +kernel

private def node1381 : Node := ⟨[127, 1471, 73727, 149503, 524221, 1015423],[2],2535303215816117783665021875483,102,1015424⟩
private def point1381 : ℕ × Node := (43,node1381)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1381 : run true 43 node1381 = true := by decide +kernel

private def node1382 : Node := ⟨[127, 1471, 73727, 262111, 524287, 1015423, 2691053],[],1329228558789341671828181989542452429,121,2691054⟩
private def point1382 : ℕ × Node := (42,node1382)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1382 : run true 42 node1382 = true := by decide +kernel

private def node1383 : Node := ⟨[127, 1471, 73727, 149503, 262111, 524287, 1015423],[2],664614526366499110820172708543119511,120,1015424⟩
private def point1383 : ℕ × Node := (43,node1383)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1383 : run true 43 node1383 = true := by
  apply cut_sound (refs := [point1382])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1382
  · decide +kernel

private def node1384 : Node := ⟨[127, 1471, 7933, 73727, 149503, 262111, 1048573],[2],10384602297792630336188356525339599,114,1048574⟩
private def point1384 : ℕ × Node := (43,node1384)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1384 : run true 43 node1384 = true := by decide +kernel

private def node1385 : Node := ⟨[127, 1471, 7933, 73727, 149503, 262111],[2],9903556831801534405509541563,94,262112⟩
private def point1385 : ℕ × Node := (45,node1385)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1385 : run true 45 node1385 = true := by
  apply cut_sound (refs := [point1381, point1383, point1384])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1381
    · exact pass1383
    · exact pass1384
  · decide +kernel

private def node1386 : Node := ⟨[127, 1471, 73727, 149503, 294911, 524287, 1015423, 1048447],[],87112309076656338117529660563485092050113,137,1048448⟩
private def point1386 : ℕ × Node := (42,node1386)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1386 : run true 42 node1386 = true := by decide +kernel

private def node1387 : Node := ⟨[127, 1471, 8191, 73727, 149503, 294911, 1015423, 1048573],[],1361129829478755258727543642499411188931,131,1048574⟩
private def point1387 : ℕ × Node := (42,node1387)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1387 : run true 42 node1387 = true := by decide +kernel

private def node1388 : Node := ⟨[127, 1471, 7933, 8191, 73727, 149503, 294911],[],10141246498922912712680620533437,104,294912⟩
private def point1388 : ℕ × Node := (45,node1388)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1388 : run true 45 node1388 = true := by
  apply cut_sound (refs := [point1386, point1387])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1386
    · exact pass1387
  · decide +kernel

private def node1389 : Node := ⟨[127, 1471, 7933, 8191, 73727, 149503, 524287],[2],162260184695135733277289285508261,108,524288⟩
private def point1389 : ℕ × Node := (45,node1389)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1389 : run true 45 node1389 = true := by decide +kernel

private def node1390 : Node := ⟨[73, 127, 1471, 7933, 73727, 262111],[2],4835753454589620352783533,83,262112⟩
private def point1390 : ℕ × Node := (46,node1390)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1390 : run true 46 node1390 = true := by decide +kernel

private def node1391 : Node := ⟨[73, 127, 1471, 7933, 8191, 73727],[2],151117871995237057237773,78,73728⟩
private def point1391 : ℕ × Node := (47,node1391)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1391 : run true 47 node1391 = true := by
  apply cut_sound (refs := [point1380, point1385, point1388, point1389, point1390])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1380
    · exact pass1385
    · exact pass1388
    · exact pass1389
    · exact pass1390
  · decide +kernel

private def node1392 : Node := ⟨[74167, 524221, 2284703, 4194271, 12050431],[2],10384595383584834340442579518021773,114,12050432⟩
private def point1392 : ℕ × Node := (41,node1392)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1392 : run true 41 node1392 = true := by decide +kernel

private def node1393 : Node := ⟨[1471, 74167, 131071, 524221, 2284703],[2],39614100346551210288937832493,96,2284704⟩
private def point1393 : ℕ × Node := (43,node1393)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1393 : run true 43 node1393 = true := by
  apply cut_sound (refs := [point1392])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1392
  · decide +kernel

private def node1394 : Node := ⟨[1471, 7933, 131071, 524221, 2670011],[2],4951762856088743747393590059,93,2670012⟩
private def point1394 : ℕ × Node := (43,node1394)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1394 : run true 43 node1394 = true := by decide +kernel

private def node1395 : Node := ⟨[74167, 262111, 16777183, 24100861, 33554167, 36555247],[2],22300745253484896182502616897432781301993147,145,36555248⟩
private def point1395 : ℕ × Node := (37,node1395)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1395 : run true 37 node1395 = true := by decide +kernel

private def node1396 : Node := ⟨[74167, 262111, 2284703, 4194271, 16777183, 24100861],[2],174224582251250735378883812816598956004339,138,24100862⟩
private def point1396 : ℕ × Node := (39,node1396)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1396 : run true 39 node1396 = true := by
  apply cut_sound (refs := [point1395])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1395
  · decide +kernel

private def node1397 : Node := ⟨[74167, 262111, 2284703, 4194271, 12050431, 16777183],[2],87112294740114124984269161311844476178769,137,16777184⟩
private def point1397 : ℕ × Node := (40,node1397)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1397 : run true 40 node1397 = true := by
  apply cut_sound (refs := [point1396])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1396
  · decide +kernel

private def node1398 : Node := ⟨[74167, 262111, 524287, 2284703, 4194271, 12050431],[2],2722259372888178798885815680540827675441,132,12050432⟩
private def point1398 : ℕ × Node := (41,node1398)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1398 : run true 41 node1398 = true := by
  apply cut_sound (refs := [point1397])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1397
  · decide +kernel

private def node1399 : Node := ⟨[1471, 74167, 262111, 524287, 2284703, 4194271],[2],332307079930876415388050009669824881,119,4194272⟩
private def point1399 : ℕ × Node := (42,node1399)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1399 : run true 42 node1399 = true := by
  apply cut_sound (refs := [point1398])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1398
  · decide +kernel

private def node1400 : Node := ⟨[1471, 74167, 131071, 262111, 524287, 2284703],[2],10384598723740049854033538323449681,114,2284704⟩
private def point1400 : ℕ × Node := (43,node1400)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1400 : run true 43 node1400 = true := by
  apply cut_sound (refs := [point1399])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1399
  · decide +kernel

private def node1401 : Node := ⟨[7933, 262111, 524287, 2670011, 4194271, 12050431],[2],340282443104395359683346534070352043783,129,12050432⟩
private def point1401 : ℕ × Node := (41,node1401)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1401 : run true 41 node1401 = true := by decide +kernel

private def node1402 : Node := ⟨[1471, 7933, 131071, 262111, 524287, 2670011],[2],1298074922458243833612056112060903,111,2670012⟩
private def point1402 : ℕ × Node := (43,node1402)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1402 : run true 43 node1402 = true := by
  apply cut_sound (refs := [point1401])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1401
  · decide +kernel

private def node1403 : Node := ⟨[1471, 7933, 74167, 131071, 262111],[2, 2],618971769577838014237977237,90,262112⟩
private def point1403 : ℕ × Node := (45,node1403)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1403 : run true 45 node1403 = true := by
  apply cut_sound (refs := [point1393, point1394, point1400, point1402])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1393
    · exact pass1394
    · exact pass1400
    · exact pass1402
  · decide +kernel

private def node1404 : Node := ⟨[8191, 74167, 294911, 524287, 1015423, 12050431, 33554167],[2],89202981518667047266921340449291809674910567,147,33554168⟩
private def point1404 : ℕ × Node := (40,node1404)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1404 : run true 40 node1404 = true := by decide +kernel

private def node1405 : Node := ⟨[1471, 8191, 74167, 294911, 524287, 1015423, 4194271],[2],1361129632257332813061468571660149972111,131,4194272⟩
private def point1405 : ℕ × Node := (42,node1405)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1405 : run true 42 node1405 = true := by
  apply cut_sound (refs := [point1404])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1404
  · decide +kernel

private def node1406 : Node := ⟨[1471, 8191, 74167, 131071, 294911, 524287, 8123383],[2],340282447305366547887828865929947870631,129,8123384⟩
private def point1406 : ℕ × Node := (42,node1406)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1406 : run true 42 node1406 = true := by decide +kernel

private def node1407 : Node := ⟨[1471, 8191, 74167, 131071, 294911, 524287, 1015423],[2],42535311149327468144232870779228980911,126,1015424⟩
private def point1407 : ℕ × Node := (43,node1407)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1407 : run true 43 node1407 = true := by
  apply cut_sound (refs := [point1405, point1406])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1405
    · exact pass1406
  · decide +kernel

private def node1408 : Node := ⟨[7933, 74167, 294911, 524287, 1048447, 4194271, 12050431],[2],11150373368022791903480318136418096433842797,144,12050432⟩
private def point1408 : ℕ × Node := (41,node1408)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1408 : run true 41 node1408 = true := by decide +kernel

private def node1409 : Node := ⟨[1471, 7933, 74167, 294911, 524287, 1048447, 4194271],[2],1361129674478989746509444183255438735277,131,4194272⟩
private def point1409 : ℕ × Node := (42,node1409)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1409 : run true 42 node1409 = true := by
  apply cut_sound (refs := [point1408])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1408
  · decide +kernel

private def node1410 : Node := ⟨[1471, 7933, 74167, 131071, 294911, 524287, 1048447],[2],42535312468754561892815070495796196877,126,1048448⟩
private def point1410 : ℕ × Node := (43,node1410)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1410 : run true 43 node1410 = true := by
  apply cut_sound (refs := [point1409])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1409
  · decide +kernel

private def node1411 : Node := ⟨[7933, 8191, 74167, 294911, 1048573, 4194271, 12050431],[2],174224583895324116445327325396722959031239,138,12050432⟩
private def point1411 : ℕ × Node := (41,node1411)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1411 : run true 41 node1411 = true := by decide +kernel

private def node1412 : Node := ⟨[1471, 7933, 8191, 74167, 294911, 1048573, 4194271],[2],21267651166171714131310033280849412999,125,4194272⟩
private def point1412 : ℕ × Node := (42,node1412)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1412 : run true 42 node1412 = true := by
  apply cut_sound (refs := [point1411])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1411
  · decide +kernel

private def node1413 : Node := ⟨[1471, 7933, 8191, 74167, 131071, 294911, 1048573],[2],664614257400461902176787663971692199,120,1048574⟩
private def point1413 : ℕ × Node := (43,node1413)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1413 : run true 43 node1413 = true := by
  apply cut_sound (refs := [point1412])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1412
  · decide +kernel

private def node1414 : Node := ⟨[1471, 74167, 131071, 294911, 1015423, 1048447],[2],10384607350899962674510078765941201,114,1048448⟩
private def point1414 : ℕ × Node := (43,node1414)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1414 : run true 43 node1414 = true := by decide +kernel

private def node1415 : Node := ⟨[1471, 7933, 8191, 74167, 131071, 294911],[2],633827360994858633759201947763,100,294912⟩
private def point1415 : ℕ × Node := (45,node1415)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1415 : run true 45 node1415 = true := by
  apply cut_sound (refs := [point1407, point1410, point1413, point1414])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1407
    · exact pass1410
    · exact pass1413
    · exact pass1414
  · decide +kernel

private def node1416 : Node := ⟨[1471, 8191, 74167, 131071, 524287, 1015423],[2, 2],1298079082651875356626561359234009,111,1015424⟩
private def point1416 : ℕ × Node := (44,node1416)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1416 : run true 44 node1416 = true := by decide +kernel

private def node1417 : Node := ⟨[1471, 7933, 8191, 74167, 131071, 524287],[2, 2],10141252820427868192978208355339,104,524288⟩
private def point1417 : ℕ × Node := (45,node1417)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1417 : run true 45 node1417 = true := by
  apply cut_sound (refs := [point1416])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1416
  · decide +kernel

private def node1418 : Node := ⟨[1471, 7933, 74167, 262111],[2, 2],4722415862989051843947,73,262112⟩
private def point1418 : ℕ × Node := (46,node1418)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1418 : run true 46 node1418 = true := by decide +kernel

private def node1419 : Node := ⟨[1471, 7933, 8191, 74167],[2, 2],147576058745124484107,68,74168⟩
private def point1419 : ℕ × Node := (47,node1419)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1419 : run true 47 node1419 = true := by
  apply cut_sound (refs := [point1403, point1415, point1417, point1418])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1403
    · exact pass1415
    · exact pass1417
    · exact pass1418
  · decide +kernel

private def node1420 : Node := ⟨[127, 1471, 131071, 294911, 524221, 1015423, 1048573, 2691053],[],2787593443848396140798568277574833604709803,142,2691054⟩
private def point1420 : ℕ × Node := (39,node1420)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1420 : run true 39 node1420 = true := by decide +kernel

private def node1421 : Node := ⟨[127, 149503, 294911, 524221, 1048573, 8123383, 33554167, 867631031],[],187072209881218568954939644098711786411813447446561,168,867631032⟩
private def point1421 : ℕ × Node := (35,node1421)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1421 : run true 35 node1421 = true := by decide +kernel

private def node1422 : Node := ⟨[127, 294911, 524221, 1048573, 8123383, 12050431, 1073733343, 1377819647],[],766247771286860437604386709693045347096399959487292081,180,1377819648⟩
private def point1422 : ℕ × Node := (34,node1422)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1422 : run true 34 node1422 = true := by decide +kernel

private def node1423 : Node := ⟨[127, 149503, 294911, 524221, 1048573, 8123383, 12050431, 1073733343],[2],748288839690421009091995939823577088781764009995321,170,1073733344⟩
private def point1423 : ℕ × Node := (35,node1423)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1423 : run true 35 node1423 = true := by
  apply cut_sound (refs := [point1422])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1422
  · decide +kernel

private def node1424 : Node := ⟨[127, 294911, 524221, 1048573, 8123383, 12050431, 33554167, 1377819647],[],23945242875015310043390048277210817988955354010488089,175,1377819648⟩
private def point1424 : ℕ × Node := (35,node1424)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1424 : run true 35 node1424 = true := by decide +kernel

private def node1425 : Node := ⟨[127, 149503, 294911, 524221, 1048573, 8123383, 12050431, 33554167],[2],23384026262103900073615717201549413162218560391649,165,33554168⟩
private def point1425 : ℕ × Node := (36,node1425)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1425 : run true 36 node1425 = true := by
  apply cut_sound (refs := [point1421, point1423, point1424])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1421
    · exact pass1423
    · exact pass1424
  · decide +kernel

private def node1426 : Node := ⟨[127, 1471, 149503, 294911, 524221, 1048573, 4194271, 8123383],[2],356811964409201597220897458297666547524324217,149,8123384⟩
private def point1426 : ℕ × Node := (38,node1426)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1426 : run true 38 node1426 = true := by
  apply cut_sound (refs := [point1425])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1425
  · decide +kernel

private def node1427 : Node := ⟨[127, 149503, 294911, 1015423, 1048573, 4194271, 9435977, 12050431],[],730750854982406629690871687746676770980830106821,160,12050432⟩
private def point1427 : ℕ × Node := (37,node1427)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1427 : run true 37 node1427 = true := by decide +kernel

private def node1428 : Node := ⟨[127, 149503, 294911, 524221, 1015423, 1048573, 4194271, 12050431],[2],365375466212729182405659321043306463341641851697,159,12050432⟩
private def point1428 : ℕ × Node := (38,node1428)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1428 : run true 38 node1428 = true := by decide +kernel

private def node1429 : Node := ⟨[127, 1471, 149503, 294911, 524221, 1015423, 1048573, 4194271],[2],44601501041657732185572853058509177603320177,146,4194272⟩
private def point1429 : ℕ × Node := (39,node1429)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1429 : run true 39 node1429 = true := by
  apply cut_sound (refs := [point1426, point1427, point1428])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1426
    · exact pass1427
    · exact pass1428
  · decide +kernel

private def node1430 : Node := ⟨[1471, 131071, 149503, 294911, 524221, 1015423, 1048573, 4681727],[],5708992275052534090756663081995103662497078153,153,4681728⟩
private def point1430 : ℕ × Node := (39,node1430)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1430 : run true 39 node1430 = true := by decide +kernel

private def node1431 : Node := ⟨[127, 1471, 131071, 149503, 294911, 524221, 1048573, 8123383],[2],11150376546264765092513156817128280945737817,144,8123384⟩
private def point1431 : ℕ × Node := (39,node1431)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1431 : run true 39 node1431 = true := by decide +kernel

private def node1432 : Node := ⟨[127, 1471, 131071, 149503, 294911, 524221, 1015423, 1048573],[2],1393797239861496936009909570276183016701777,141,1048574⟩
private def point1432 : ℕ × Node := (40,node1432)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1432 : run true 40 node1432 = true := by
  apply cut_sound (refs := [point1420, point1429, point1430, point1431])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1420
    · exact pass1429
    · exact pass1430
    · exact pass1431
  · decide +kernel

private def node1433 : Node := ⟨[127, 1471, 131071, 294911, 524221, 524287, 1015423, 2691053],[],1393798051156137023813181310738381387001657,141,2691054⟩
private def point1433 : ℕ × Node := (40,node1433)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1433 : run true 40 node1433 = true := by decide +kernel

private def node1434 : Node := ⟨[127, 1471, 131071, 149503, 294911, 524221, 524287, 1015423],[2],696899284546964917168215716856517538862363,140,1015424⟩
private def point1434 : ℕ × Node := (41,node1434)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1434 : run true 41 node1434 = true := by
  apply cut_sound (refs := [point1432, point1433])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1432
    · exact pass1433
  · decide +kernel

private def node1435 : Node := ⟨[127, 1471, 7933, 131071, 149503, 294911, 524221, 524287],[2],5444531022353317472516828239879098302673,133,524288⟩
private def point1435 : ℕ × Node := (42,node1435)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1435 : run true 42 node1435 = true := by
  apply cut_sound (refs := [point1434])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1434
  · decide +kernel

private def node1436 : Node := ⟨[127, 1471, 7933, 131071, 149503, 262111, 294911, 524287],[2],2722270704149681901409631370706153197243,132,524288⟩
private def point1436 : ℕ × Node := (43,node1436)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1436 : run true 43 node1436 = true := by decide +kernel

private def node1437 : Node := ⟨[127, 1471, 7933, 8191, 131071, 149503],[2, 2],4951826692047230534360440371,93,149504⟩
private def point1437 : ℕ × Node := (46,node1437)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1437 : run true 46 node1437 = true := by
  apply cut_sound (refs := [point1435, point1436])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1435
    · exact pass1436
  · decide +kernel

private def node1438 : Node := ⟨[73, 127, 1471, 7933, 131071, 262111, 294911],[2],2535333955024198979968052022099,102,294912⟩
private def point1438 : ℕ × Node := (45,node1438)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1438 : run true 45 node1438 = true := by decide +kernel

private def node1439 : Node := ⟨[73, 127, 1471, 7933, 8191, 131071],[2, 2],2417900299789621806975861,82,131072⟩
private def point1439 : ℕ × Node := (47,node1439)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1439 : run true 47 node1439 = true := by
  apply cut_sound (refs := [point1437, point1438])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1437
    · exact pass1438
  · decide +kernel

private def node1440 : Node := ⟨[73, 127, 1471, 7933, 8191],[2, 2],18447256065717220491,65,8192⟩
private def point1440 : ℕ × Node := (48,node1440)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1440 : run true 48 node1440 = true := by
  apply cut_sound (refs := [point1272, point1391, point1419, point1439])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1272
    · exact pass1391
    · exact pass1419
    · exact pass1439
  · decide +kernel

private def node1441 : Node := ⟨[9343, 63463, 73727, 294911, 524287, 4194271, 5978143],[],43556149602912153722556592454307655936871,136,5978144⟩
private def point1441 : ℕ × Node := (41,node1441)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1441 : run true 41 node1441 = true := by decide +kernel

private def node1442 : Node := ⟨[127, 1471, 9343, 63463, 73727, 131071, 294911, 524287],[],42535319603018046887696483072026383449,126,524288⟩
private def point1442 : ℕ × Node := (43,node1442)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1442 : run true 43 node1442 = true := by
  apply cut_sound (refs := [point1441])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1441
  · decide +kernel

private def node1443 : Node := ⟨[127, 1471, 7933, 9343],[2, 2],288242714476122291,59,9344⟩
private def point1443 : ℕ × Node := (48,node1443)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1443 : run true 48 node1443 = true := by
  apply cut_sound (refs := [point1442])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1442
  · decide +kernel

private def node1444 : Node := ⟨[73, 127, 1471, 7933],[2, 2],2252137231805301,52,7934⟩
private def point1444 : ℕ × Node := (49,node1444)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1444 : run true 49 node1444 = true := by
  apply cut_sound (refs := [point1440, point1443])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1440
    · exact pass1443
  · decide +kernel

private def node1445 : Node := ⟨[127, 1471, 3967, 8191, 9343, 73727],[2],9671727776688498726214857,84,73728⟩
private def point1445 : ℕ × Node := (47,node1445)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1445 : run true 47 node1445 = true := by decide +kernel

private def node1446 : Node := ⟨[16381, 18287, 126943, 149503, 524287, 12050431, 18874111, 33554167],[],5846006579414959681630159313181508647303688323499,163,33554168⟩
private def point1446 : ℕ × Node := (38,node1446)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1446 : run true 38 node1446 = true := by decide +kernel

private def node1447 : Node := ⟨[16381, 18287, 73727, 126943, 149503, 524287, 4194271, 12050431],[],2854495636414896935102626210062355251595865459,152,12050432⟩
private def point1447 : ℕ × Node := (40,node1447)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1447 : run true 40 node1447 = true := by
  apply cut_sound (refs := [point1446])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1446
  · decide +kernel

private def node1448 : Node := ⟨[1471, 16381, 18287, 73727, 126943, 149503, 524287, 4194271],[],348449203282962525700198038974848665172019,139,4194272⟩
private def point1448 : ℕ × Node := (41,node1448)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1448 : run true 41 node1448 = true := by
  apply cut_sound (refs := [point1447])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1447
  · decide +kernel

private def node1449 : Node := ⟨[16381, 126943, 131071, 149503, 524287, 4681471, 12050431, 18874111],[],5846006898694228770866662138007811746094643695971,163,18874112⟩
private def point1449 : ℕ × Node := (39,node1449)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1449 : run true 39 node1449 = true := by decide +kernel

private def node1450 : Node := ⟨[16381, 73727, 126943, 131071, 149503, 524287, 4681471, 12050431],[],22835965657933738155385776816131998831855963747,155,12050432⟩
private def point1450 : ℕ × Node := (40,node1450)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1450 : run true 40 node1450 = true := by
  apply cut_sound (refs := [point1449])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1449
  · decide +kernel

private def node1451 : Node := ⟨[1471, 16381, 73727, 131071, 149503, 524287, 4681471, 16248703],[],356811971055694446574226510992000685801356867,149,16248704⟩
private def point1451 : ℕ × Node := (40,node1451)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1451 : run true 40 node1451 = true := by decide +kernel

private def node1452 : Node := ⟨[16381, 18287, 73727, 131071, 149503, 524287, 12050431, 16248703],[],11417984565238890489488591653182573371236863539,154,16248704⟩
private def point1452 : ℕ × Node := (40,node1452)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1452 : run true 40 node1452 = true := by decide +kernel

private def node1453 : Node := ⟨[1471, 16381, 18287, 73727, 126943, 131071, 149503, 524287],[],10889040198761878096587144027286837067219,134,524288⟩
private def point1453 : ℕ × Node := (42,node1453)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1453 : run true 42 node1453 = true := by
  apply cut_sound (refs := [point1448, point1450, point1451, point1452])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1448
    · exact pass1450
    · exact pass1451
    · exact pass1452
  · decide +kernel

private def node1454 : Node := ⟨[73, 1471, 3967, 16381, 18287],[2],295159143415008497571,69,18288⟩
private def point1454 : ℕ × Node := (47,node1454)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1454 : run true 47 node1454 = true := by
  apply cut_sound (refs := [point1453])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1453
  · decide +kernel

private def node1455 : Node := ⟨[1471, 3967, 16381, 18541, 73727],[2],302239089828883625203647,79,73728⟩
private def point1455 : ℕ × Node := (46,node1455)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1455 : run true 46 node1455 = true := by decide +kernel

private def node1456 : Node := ⟨[73, 127, 1471, 3967, 16381],[2, 2],18448455237237092619,65,16382⟩
private def point1456 : ℕ × Node := (48,node1456)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1456 : run true 48 node1456 = true := by
  apply cut_sound (refs := [point1454, point1455])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1454
    · exact pass1455
  · decide +kernel

private def node1457 : Node := ⟨[73, 127, 1471, 3967, 8191],[2, 2],9224790723900190809,64,8192⟩
private def point1457 : ℕ × Node := (49,node1457)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1457 : run true 49 node1457 = true := by
  apply cut_sound (refs := [point1445, point1456])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1445
    · exact pass1456
  · decide +kernel

private def node1458 : Node := ⟨[127, 4463, 9343, 16381, 73727, 12050431],[],19807042486415573240374042547,95,12050432⟩
private def point1458 : ℕ × Node := (45,node1458)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1458 : run true 45 node1458 = true := by decide +kernel

private def node1459 : Node := ⟨[127, 1471, 9343, 16381, 524287, 2285047, 4194271],[2],332307007720943975769035556881191917,119,4194272⟩
private def point1459 : ℕ × Node := (42,node1459)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1459 : run true 42 node1459 = true := by decide +kernel

private def node1460 : Node := ⟨[9343, 16381, 131071, 2285047, 5978143, 16777183],[2],10633824369780870342259289579114934387,124,16777184⟩
private def point1460 : ℕ × Node := (41,node1460)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1460 : run true 41 node1460 = true := by decide +kernel

private def node1461 : Node := ⟨[9343, 16381, 131071, 524287, 2285047, 5978143],[2],332307031362732537943473356377255443,119,5978144⟩
private def point1461 : ℕ × Node := (42,node1461)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1461 : run true 42 node1461 = true := by
  apply cut_sound (refs := [point1460])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1460
  · decide +kernel

private def node1462 : Node := ⟨[127, 9343, 16381, 131071, 2285047, 12050431, 16777183, 18874367],[],5708991166197869810668746484629974568811085179,153,18874368⟩
private def point1462 : ℕ × Node := (40,node1462)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1462 : run true 40 node1462 = true := by decide +kernel

private def node1463 : Node := ⟨[127, 9343, 16381, 131071, 2285047, 16777183, 24100861],[2],5444518310348493216937487551123264726023,133,24100862⟩
private def point1463 : ℕ × Node := (40,node1463)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1463 : run true 40 node1463 = true := by decide +kernel

private def node1464 : Node := ⟨[127, 9343, 16381, 131071, 524287, 2285047, 12050431, 18874367],[],178405984577529050581738608214930687515195931,148,18874368⟩
private def point1464 : ℕ × Node := (41,node1464)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1464 : run true 41 node1464 = true := by decide +kernel

private def node1465 : Node := ⟨[127, 9343, 16381, 131071, 524287, 2285047, 12050431],[2],85070607199582452499500909033631495437,127,12050432⟩
private def point1465 : ℕ × Node := (42,node1465)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1465 : run true 42 node1465 = true := by
  apply cut_sound (refs := [point1462, point1463, point1464])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1462
    · exact pass1463
    · exact pass1464
  · decide +kernel

private def node1466 : Node := ⟨[127, 1471, 9343, 16381, 131071, 524287, 2285047],[2],10384596467179123105784833520765517,114,2285048⟩
private def point1466 : ℕ × Node := (43,node1466)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1466 : run true 43 node1466 = true := by
  apply cut_sound (refs := [point1459, point1461, point1465])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1459
    · exact pass1461
    · exact pass1465
  · decide +kernel

private def node1467 : Node := ⟨[127, 1471, 16381, 285631, 2690783, 4194271, 16777183],[],42535297259823489859339322603266726621,126,16777184⟩
private def point1467 : ℕ × Node := (41,node1467)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1467 : run true 41 node1467 = true := by decide +kernel

private def node1468 : Node := ⟨[127, 16381, 131071, 285631, 2690783, 12050431, 16777183],[],10889037791061485931038671283183193424381,134,16777184⟩
private def point1468 : ℕ × Node := (41,node1468)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1468 : run true 41 node1468 = true := by decide +kernel

private def node1469 : Node := ⟨[127, 1471, 16381, 131071, 285631, 524287, 2690783],[],41538388609780555496875263040749469,116,2690784⟩
private def point1469 : ℕ × Node := (43,node1469)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1469 : run true 43 node1469 = true := by
  apply cut_sound (refs := [point1467, point1468])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1467
    · exact pass1468
  · decide +kernel

private def node1470 : Node := ⟨[9343, 16381, 285631, 4194271, 4681727, 16777183, 24100861],[],89202986713196110640326064248955898640003831,147,24100862⟩
private def point1470 : ℕ × Node := (39,node1470)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1470 : run true 39 node1470 = true := by decide +kernel

private def node1471 : Node := ⟨[9343, 16381, 285631, 4194271, 4681727, 12050431, 16777183],[],44601495207216311514332000617472125937922301,146,16777184⟩
private def point1471 : ℕ × Node := (40,node1471)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1471 : run true 40 node1471 = true := by
  apply cut_sound (refs := [point1470])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1470
  · decide +kernel

private def node1472 : Node := ⟨[1471, 9343, 16381, 285631, 524287, 4194271, 4681727],[],170141226070078093952111668581823483549,128,4681728⟩
private def point1472 : ℕ × Node := (42,node1472)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1472 : run true 42 node1472 = true := by
  apply cut_sound (refs := [point1471])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1471
  · decide +kernel

private def node1473 : Node := ⟨[9343, 16381, 285631, 524287, 4194271, 5978143],[2],1329228390242819627936063888909262939,121,5978144⟩
private def point1473 : ℕ × Node := (42,node1473)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1473 : run true 42 node1473 = true := by decide +kernel

private def node1474 : Node := ⟨[127, 9343, 16381, 285631, 4194271, 12050431, 16777183, 18874367],[],22835969213881372709748806010324017331054484867,155,18874368⟩
private def point1474 : ℕ × Node := (40,node1474)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1474 : run true 40 node1474 = true := by decide +kernel

private def node1475 : Node := ⟨[127, 9343, 16381, 285631, 524287, 4194271, 12050431],[2],340282496585059229735710522267764047301,129,12050432⟩
private def point1475 : ℕ × Node := (42,node1475)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1475 : run true 42 node1475 = true := by
  apply cut_sound (refs := [point1474])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1474
  · decide +kernel

private def node1476 : Node := ⟨[127, 1471, 16381, 571261, 2690783, 4194271],[],5070603664673460347833724975497,103,4194272⟩
private def point1476 : ℕ × Node := (42,node1476)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1476 : run true 42 node1476 = true := by decide +kernel

private def node1477 : Node := ⟨[9343, 16381, 4194271, 4570087, 4681727, 12050431],[],42535300351596597666190026120571973419,126,12050432⟩
private def point1477 : ℕ × Node := (40,node1477)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1477 : run true 40 node1477 = true := by decide +kernel

private def node1478 : Node := ⟨[127, 1471, 9343, 16381, 4194271, 4570087],[2],1267651109896846783547544028611,101,4570088⟩
private def point1478 : ℕ × Node := (42,node1478)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1478 : run true 42 node1478 = true := by
  apply cut_sound (refs := [point1477])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1477
  · decide +kernel

private def node1479 : Node := ⟨[127, 1471, 9343, 16381, 131071, 571261],[2],4951764412152148168356745233,93,571262⟩
private def point1479 : ℕ × Node := (44,node1479)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1479 : run true 44 node1479 = true := by
  apply cut_sound (refs := [point1476, point1478])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1476
    · exact pass1478
  · decide +kernel

private def node1480 : Node := ⟨[127, 1471, 9343, 16381, 131071, 285631],[2],2475886540140899227281234843,92,285632⟩
private def point1480 : ℕ × Node := (45,node1480)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1480 : run true 45 node1480 = true := by
  apply cut_sound (refs := [point1466, point1469, point1472, point1473, point1475, point1479])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1466
    · exact pass1469
    · exact pass1472
    · exact pass1473
    · exact pass1475
    · exact pass1479
  · decide +kernel

private def node1481 : Node := ⟨[127, 1471, 4463, 9343, 16381, 294911, 524287, 4194271],[],21267660144440657084665478913318824147,125,4194272⟩
private def point1481 : ℕ × Node := (43,node1481)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1481 : run true 43 node1481 = true := by decide +kernel

private def node1482 : Node := ⟨[127, 1471, 4463, 9343, 16381, 131071, 294911, 524287],[],664614537971433263311833924571781747,120,524288⟩
private def point1482 : ℕ × Node := (44,node1482)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1482 : run true 44 node1482 = true := by
  apply cut_sound (refs := [point1481])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1481
  · decide +kernel

private def node1483 : Node := ⟨[127, 1471, 4463, 9343, 16381],[2],295151960610869957109,69,16382⟩
private def point1483 : ℕ × Node := (47,node1483)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1483 : run true 47 node1483 = true := by
  apply cut_sound (refs := [point1458, point1480, point1482])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1458
    · exact pass1480
    · exact pass1482
  · decide +kernel

private def node1484 : Node := ⟨[127, 1471, 9343, 571231, 2096893, 16777183, 18874111],[],170141183855637828122553513018639946493,128,18874112⟩
private def point1484 : ℕ × Node := (40,node1484)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1484 : run true 40 node1484 = true := by decide +kernel

private def node1485 : Node := ⟨[127, 1471, 8191, 9343, 17851, 73727, 524287],[],2535309557332231101399299131003,102,524288⟩
private def point1485 : ℕ × Node := (45,node1485)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1485 : run true 45 node1485 = true := by
  apply cut_sound (refs := [point1484])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1484
  · decide +kernel

private def node1486 : Node := ⟨[127, 1471, 9343, 294911, 524221, 571231, 33554167],[],1329228002633602994503889107344468229,121,33554168⟩
private def point1486 : ℕ × Node := (40,node1486)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1486 : run true 40 node1486 = true := by decide +kernel

private def node1487 : Node := ⟨[127, 1471, 9343, 17851, 131071, 294911, 524221],[],162259605238931252408692919136817,108,524222⟩
private def point1487 : ℕ × Node := (43,node1487)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1487 : run true 43 node1487 = true := by
  apply cut_sound (refs := [point1486])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1486
  · decide +kernel

private def node1488 : Node := ⟨[127, 1471, 262111, 294911, 524287, 571231, 33554167, 306151423],[],11417981565924126763636647892503381017892340873,154,306151424⟩
private def point1488 : ℕ × Node := (39,node1488)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1488 : run true 39 node1488 = true := by decide +kernel

private def node1489 : Node := ⟨[127, 1471, 9343, 131071, 262111, 294911, 524287, 571231],[],1361129840109925553689381089630388593409,131,571232⟩
private def point1489 : ℕ × Node := (42,node1489)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1489 : run true 42 node1489 = true := by
  apply cut_sound (refs := [point1488])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1488
  · decide +kernel

private def node1490 : Node := ⟨[127, 1471, 9343, 131071, 524221, 571231, 1048573],[2],166153632927008234266960664483472399,118,1048574⟩
private def point1490 : ℕ × Node := (41,node1490)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1490 : run true 41 node1490 = true := by decide +kernel

private def node1491 : Node := ⟨[127, 1471, 9343, 17851, 131071, 262111],[2],2475898208064639463581596493,92,262112⟩
private def point1491 : ℕ × Node := (45,node1491)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1491 : run true 45 node1491 = true := by
  apply cut_sound (refs := [point1487, point1489, point1490])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1487
    · exact pass1489
    · exact pass1490
  · decide +kernel

private def node1492 : Node := ⟨[127, 1471, 8191, 9343, 17851, 131071],[2],77372114189246013506479533,87,131072⟩
private def point1492 : ℕ × Node := (46,node1492)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1492 : run true 46 node1492 = true := by
  apply cut_sound (refs := [point1491])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1491
  · decide +kernel

private def node1493 : Node := ⟨[127, 1471, 8191, 9343, 17851],[2],590306888550831331923,70,17852⟩
private def point1493 : ℕ × Node := (47,node1493)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1493 : run true 47 node1493 = true := by
  apply cut_sound (refs := [point1485, point1492])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1485
    · exact pass1492
  · decide +kernel

private def node1494 : Node := ⟨[9343, 524221, 1048573, 4681471, 24100861, 36560767, 67108351],[],365375412251758266895378356329821391603556306341,159,67108352⟩
private def point1494 : ℕ × Node := (36,node1494)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1494 : run true 36 node1494 = true := by decide +kernel

private def node1495 : Node := ⟨[1471, 9343, 18287, 131071, 285631, 524221, 1048573],[],1329228511960208001261286500017373991,121,1048574⟩
private def point1495 : ℕ × Node := (41,node1495)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1495 : run true 41 node1495 = true := by
  apply cut_sound (refs := [point1494])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1494
  · decide +kernel

private def node1496 : Node := ⟨[1471, 9343, 18287, 131071, 285631, 524221],[],1267654719280591815029841985267,101,524222⟩
private def point1496 : ℕ × Node := (43,node1496)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1496 : run true 43 node1496 = true := by
  apply cut_sound (refs := [point1495])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1495
  · decide +kernel

private def node1497 : Node := ⟨[1471, 9343, 18287, 262111, 571261, 1048573, 4194271],[],42535308922834588266794369902845009511,126,4194272⟩
private def point1497 : ℕ × Node := (40,node1497)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1497 : run true 40 node1497 = true := by decide +kernel

private def node1498 : Node := ⟨[1471, 9343, 18287, 131071, 262111, 1048573, 4570087],[],10633827439197968282248893338369342437,124,4570088⟩
private def point1498 : ℕ × Node := (40,node1498)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1498 : run true 40 node1498 = true := by decide +kernel

private def node1499 : Node := ⟨[1471, 4463, 9343, 18287, 131071, 262111],[],9903606058928096503320052481,94,262112⟩
private def point1499 : ℕ × Node := (45,node1499)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1499 : run true 45 node1499 = true := by
  apply cut_sound (refs := [point1496, point1497, point1498])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1496
    · exact pass1497
    · exact pass1498
  · decide +kernel

private def node1500 : Node := ⟨[1471, 4463, 8191, 9343, 18287],[],2361230707723173525791,72,18288⟩
private def point1500 : ℕ × Node := (47,node1500)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1500 : run true 47 node1500 = true := by
  apply cut_sound (refs := [point1499])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1499
  · decide +kernel

private def node1501 : Node := ⟨[1471, 16381, 18287, 524287, 4194271, 10424983],[],2596148936912102809848550892321419,112,10424984⟩
private def point1501 : ℕ × Node := (42,node1501)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1501 : run true 42 node1501 = true := by decide +kernel

private def node1502 : Node := ⟨[73, 16381, 17851, 18287, 4194271, 12050431, 16777183],[],85070604394837053173654885493751145911,127,16777184⟩
private def point1502 : ℕ × Node := (41,node1502)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1502 : run true 41 node1502 = true := by decide +kernel

private def node1503 : Node := ⟨[73, 1471, 16381, 17851, 18287, 524287, 4194271],[],324518648242947748680095994828439,109,4194272⟩
private def point1503 : ℕ × Node := (43,node1503)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1503 : run true 43 node1503 = true := by
  apply cut_sound (refs := [point1501, point1502])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1501
    · exact pass1502
  · decide +kernel

private def node1504 : Node := ⟨[73, 1471, 16381, 17851, 131071, 524287, 4681471],[],2596149250360212937547248735334087,112,4681472⟩
private def point1504 : ℕ × Node := (43,node1504)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1504 : run true 43 node1504 = true := by decide +kernel

private def node1505 : Node := ⟨[73, 1471, 16381, 17851, 18287, 131071],[],19342860256812555804647497,85,131072⟩
private def point1505 : ℕ × Node := (45,node1505)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1505 : run true 45 node1505 = true := by
  apply cut_sound (refs := [point1503, point1504])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1503
    · exact pass1504
  · decide +kernel

private def node1506 : Node := ⟨[16381, 17851, 18541, 1048573, 4194271, 12050431],[2],664614000478291421149404442179212079,120,12050432⟩
private def point1506 : ℕ × Node := (41,node1506)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1506 : run true 41 node1506 = true := by decide +kernel

private def node1507 : Node := ⟨[1471, 17851, 18541, 4194271, 18874313, 33548287],[],332307000303859178706054536490736777,119,33548288⟩
private def point1507 : ℕ × Node := (40,node1507)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1507 : run true 40 node1507 = true := by decide +kernel

private def node1508 : Node := ⟨[16381, 18541, 18874313, 33554167, 840282271],[],41538374988765537669707997292612777,116,840282272⟩
private def point1508 : ℕ × Node := (39,node1508)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1508 : run true 39 node1508 = true := by decide +kernel

private def node1509 : Node := ⟨[1471, 16381, 17851, 18541, 18874313, 33554167],[],1298074219943730390376901600932627,111,33554168⟩
private def point1509 : ℕ × Node := (40,node1509)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1509 : run true 40 node1509 = true := by
  apply cut_sound (refs := [point1508])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1508
  · decide +kernel

private def node1510 : Node := ⟨[1471, 17851, 18541, 1048573, 4194271, 18874367, 33548287],[],348449145150672261100019756710026608182339,139,33548288⟩
private def point1510 : ℕ × Node := (40,node1510)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1510 : run true 40 node1510 = true := by decide +kernel

private def node1511 : Node := ⟨[16381, 18541, 1048573, 18874367, 33554167, 840282271],[],43556143092226414793686399518975762514339,136,840282272⟩
private def point1511 : ℕ × Node := (39,node1511)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1511 : run true 39 node1511 = true := by decide +kernel

private def node1512 : Node := ⟨[1471, 16381, 17851, 18541, 1048573, 18874367, 33554167],[],1361129473251923361761803844012401698289,131,33554168⟩
private def point1512 : ℕ × Node := (40,node1512)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1512 : run true 40 node1512 = true := by
  apply cut_sound (refs := [point1511])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1511
  · decide +kernel

private def node1513 : Node := ⟨[1471, 16381, 17851, 18541, 1048573, 4194271],[2],81129645462769479407896193459439,107,4194272⟩
private def point1513 : ℕ × Node := (42,node1513)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1513 : run true 42 node1513 = true := by
  apply cut_sound (refs := [point1506, point1507, point1509, point1510, point1512])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1506
    · exact pass1507
    · exact pass1509
    · exact pass1510
    · exact pass1512
  · decide +kernel

private def node1514 : Node := ⟨[16381, 17851, 131071, 1048573, 9492991, 12050431],[2],10633825422797321557501553720124719829,124,12050432⟩
private def point1514 : ℕ × Node := (41,node1514)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1514 : run true 41 node1514 = true := by decide +kernel

private def node1515 : Node := ⟨[1471, 16381, 17851, 18541, 131071, 1048573],[2],2535302025179264390754045690639,102,1048574⟩
private def point1515 : ℕ × Node := (43,node1515)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1515 : run true 43 node1515 = true := by
  apply cut_sound (refs := [point1513, point1514])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1513
    · exact pass1514
  · decide +kernel

private def node1516 : Node := ⟨[16381, 17851, 524287, 4194271, 4746493, 12050431],[2],85070619422581739485885773405937837173,127,12050432⟩
private def point1516 : ℕ × Node := (40,node1516)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1516 : run true 40 node1516 = true := by decide +kernel

private def node1517 : Node := ⟨[1471, 16381, 17851, 18541, 131071, 524287],[2],1267652221519303844019697582341,101,524288⟩
private def point1517 : ℕ × Node := (44,node1517)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1517 : run true 44 node1517 = true := by
  apply cut_sound (refs := [point1515, point1516])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1515
    · exact pass1516
  · decide +kernel

private def node1518 : Node := ⟨[1471, 16381, 17851, 18541, 131071],[2],2417859343297285349474043,82,131072⟩
private def point1518 : ℕ × Node := (45,node1518)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1518 : run true 45 node1518 = true := by
  apply cut_sound (refs := [point1517])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1517
  · decide +kernel

private def node1519 : Node := ⟨[73, 127, 1471, 16381, 17851],[2],9223969258603460223,64,17852⟩
private def point1519 : ℕ × Node := (47,node1519)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1519 : run true 47 node1519 = true := by
  apply cut_sound (refs := [point1505, point1518])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1505
    · exact pass1518
  · decide +kernel

private def node1520 : Node := ⟨[73, 127, 1471, 4463, 8191],[2],1153131137460901089,61,8192⟩
private def point1520 : ℕ × Node := (49,node1520)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1520 : run true 49 node1520 = true := by
  apply cut_sound (refs := [point1483, point1493, point1500, point1519])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1483
    · exact pass1493
    · exact pass1500
    · exact pass1519
  · decide +kernel

private def node1521 : Node := ⟨[31, 73, 127, 1471],[2, 2],8800737953607,44,1472⟩
private def point1521 : ℕ × Node := (51,node1521)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1521 : run true 51 node1521 = true := by
  apply cut_sound (refs := [point1444, point1457, point1520])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1444
    · exact pass1457
    · exact pass1520
  · decide +kernel

private def node1522 : Node := ⟨[23, 31, 73, 127],[2, 2],137605012191,38,128⟩
private def point1522 : ℕ × Node := (52,node1522)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1522 : run true 52 node1522 = true := by
  apply cut_sound (refs := [point1033, point1143, point1521])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1033
    · exact pass1143
    · exact pass1521
  · decide +kernel

private def node1523 : Node := ⟨[37, 23, 31],[2, 2],549173277,30,32⟩
private def point1523 : ℕ × Node := (54,node1523)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1523 : run true 54 node1523 = true := by
  apply cut_sound (refs := [point16, point546, point1522])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass16
    · exact pass546
    · exact pass1522
  · decide +kernel

private def node1524 : Node := ⟨[73, 6673, 8191, 31231],[2],288232158452755617,59,31232⟩
private def point1524 : ℕ × Node := (48,node1524)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1524 : run true 48 node1524 = true := by decide +kernel

private def node1525 : Node := ⟨[61, 6673, 8191, 73727, 131071, 149503],[],1237952815938255116404808461,91,149504⟩
private def point1525 : ℕ × Node := (46,node1525)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1525 : run true 46 node1525 = true := by decide +kernel

private def node1526 : Node := ⟨[61, 73, 6673, 8191, 73727],[],4611799647504883381,63,73728⟩
private def point1526 : ℕ × Node := (48,node1526)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1526 : run true 48 node1526 = true := by
  apply cut_sound (refs := [point1525])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1525
  · decide +kernel

private def node1527 : Node := ⟨[61, 73, 6673, 8191, 131071],[2],73789232226769204317,67,131072⟩
private def point1527 : ℕ × Node := (48,node1527)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1527 : run true 48 node1527 = true := by decide +kernel

private def node1528 : Node := ⟨[61, 73, 6673, 8191],[2],562971459947427,50,8192⟩
private def point1528 : ℕ × Node := (49,node1528)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1528 : run true 49 node1528 = true := by
  apply cut_sound (refs := [point1524, point1526, point1527])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1524
    · exact pass1526
    · exact pass1527
  · decide +kernel

private def node1529 : Node := ⟨[61, 73, 6673],[2],68730491997,37,6674⟩
private def point1529 : ℕ × Node := (50,node1529)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1529 : run true 50 node1529 = true := by
  apply cut_sound (refs := [point1528])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1528
  · decide +kernel

private def node1530 : Node := ⟨[47, 8783, 16381, 131071, 524287, 2653687],[],316912721794540007546163491483,99,2653688⟩
private def point1530 : ℕ × Node := (44,node1530)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1530 : run true 44 node1530 = true := by decide +kernel

private def node1531 : Node := ⟨[47, 8783, 16381, 131071, 331711],[],75558053417805963519677,77,331712⟩
private def point1531 : ℕ × Node := (46,node1531)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1531 : run true 46 node1531 = true := by
  apply cut_sound (refs := [point1530])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1530
  · decide +kernel

private def node1532 : Node := ⟨[73, 770047, 1048573, 1163263, 2248447, 33548287, 67108351],[],89202982262129712421629903941334325690631387,147,67108352⟩
private def point1532 : ℕ × Node := (40,node1532)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1532 : run true 40 node1532 = true := by decide +kernel

private def node1533 : Node := ⟨[73, 8783, 16381, 131071, 770047, 1048573, 1163263],[],332307167066134036855140091360769089,119,1163264⟩
private def point1533 : ℕ × Node := (43,node1533)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1533 : run true 43 node1533 = true := by
  apply cut_sound (refs := [point1532])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1532
  · decide +kernel

private def node1534 : Node := ⟨[47, 71, 73, 8783, 16381, 131071, 524287],[],618972258997048581506321347,90,524288⟩
private def point1534 : ℕ × Node := (46,node1534)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1534 : run true 46 node1534 = true := by
  apply cut_sound (refs := [point1533])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1533
  · decide +kernel

private def node1535 : Node := ⟨[47, 71, 73, 16381, 281053, 524287],[],151115814071817266903687,78,524288⟩
private def point1535 : ℕ × Node := (45,node1535)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1535 : run true 45 node1535 = true := by decide +kernel

private def node1536 : Node := ⟨[47, 71, 73, 16381, 140527],[],144116058331698659,58,140528⟩
private def point1536 : ℕ × Node := (47,node1536)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1536 : run true 47 node1536 = true := by
  apply cut_sound (refs := [point1535])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1535
  · decide +kernel

private def node1537 : Node := ⟨[47, 71, 73, 8783, 16381],[],9007317741980611,54,16382⟩
private def point1537 : ℕ × Node := (48,node1537)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1537 : run true 48 node1537 = true := by
  apply cut_sound (refs := [point1531, point1534, point1536])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1531
    · exact pass1534
    · exact pass1536
  · decide +kernel

private def node1538 : Node := ⟨[47, 20731, 131071, 262111, 281053],[],2417860935049678544149057,82,281054⟩
private def point1538 : ℕ × Node := (44,node1538)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1538 : run true 44 node1538 = true := by decide +kernel

private def node1539 : Node := ⟨[47, 8191, 20731, 131071, 140527],[],37779355664311585768603,76,140528⟩
private def point1539 : ℕ × Node := (46,node1539)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1539 : run true 46 node1539 = true := by
  apply cut_sound (refs := [point1538])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1538
  · decide +kernel

private def node1540 : Node := ⟨[47, 71, 73, 8191, 8783],[],4503933802854721,53,8784⟩
private def point1540 : ℕ × Node := (49,node1540)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1540 : run true 49 node1540 = true := by
  apply cut_sound (refs := [point1537, point1539])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1537
    · exact pass1539
  · decide +kernel

private def node1541 : Node := ⟨[47, 71, 9343, 16381, 73727, 499711, 524287],[],2535307554516448822752090789733,102,524288⟩
private def point1541 : ℕ × Node := (45,node1541)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1541 : run true 45 node1541 = true := by decide +kernel

private def node1542 : Node := ⟨[47, 61, 71, 9343, 16381, 73727],[],590299596963070030609,70,73728⟩
private def point1542 : ℕ × Node := (47,node1542)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1542 : run true 47 node1542 = true := by
  apply cut_sound (refs := [point1541])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1541
  · decide +kernel

private def node1543 : Node := ⟨[61, 9343, 16381, 106783, 131071, 18874313],[],633825344495423933969572151119,100,18874314⟩
private def point1543 : ℕ × Node := (43,node1543)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1543 : run true 43 node1543 = true := by decide +kernel

private def node1544 : Node := ⟨[61, 9343, 16381, 106783, 131071, 1048573, 18874367],[],664614044429734391105002377880848133,120,18874368⟩
private def point1544 : ℕ × Node := (43,node1544)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1544 : run true 43 node1544 = true := by decide +kernel

private def node1545 : Node := ⟨[61, 9343, 16381, 106783, 131071, 524287],[2],158456495635377613618145766129,98,524288⟩
private def point1545 : ℕ × Node := (45,node1545)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1545 : run true 45 node1545 = true := by
  apply cut_sound (refs := [point1543, point1544])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1543
    · exact pass1544
  · decide +kernel

private def node1546 : Node := ⟨[61, 9343, 16381, 106783],[2],2305867482302491377,62,106784⟩
private def point1546 : ℕ × Node := (47,node1546)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1546 : run true 47 node1546 = true := by
  apply cut_sound (refs := [point1545])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1545
  · decide +kernel

private def node1547 : Node := ⟨[71, 9343, 16381, 108287, 131071, 1048573, 7995391],[],332307041480809226799546306622278911,119,7995392⟩
private def point1547 : ℕ × Node := (43,node1547)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1547 : run true 43 node1547 = true := by decide +kernel

private def node1548 : Node := ⟨[61, 71, 9343, 16381, 108287, 131071, 1048573],[],2535301842064930012149790385981,102,1048574⟩
private def point1548 : ℕ × Node := (44,node1548)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1548 : run true 44 node1548 = true := by
  apply cut_sound (refs := [point1547])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1547
  · decide +kernel

private def node1549 : Node := ⟨[61, 9343, 16381, 108287, 524287, 1163263, 4194271],[],664614070119782709652184154850502167,120,4194272⟩
private def point1549 : ℕ × Node := (43,node1549)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1549 : run true 43 node1549 = true := by decide +kernel

private def node1550 : Node := ⟨[9343, 16381, 131071, 524287, 1163263, 6930367, 7995391],[],174224585406254590960878893461739120576957,138,7995392⟩
private def point1550 : ℕ × Node := (42,node1550)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1550 : run true 42 node1550 = true := by decide +kernel

private def node1551 : Node := ⟨[61, 9343, 16381, 108287, 131071, 524287, 1163263],[],20769194643042864787902696168275767,115,1163264⟩
private def point1551 : ℕ × Node := (44,node1551)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1551 : run true 44 node1551 = true := by
  apply cut_sound (refs := [point1549, point1550])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1549
    · exact pass1550
  · decide +kernel

private def node1552 : Node := ⟨[61, 71, 9343, 16381, 108287, 131071],[],2417859168665348060792897,82,131072⟩
private def point1552 : ℕ × Node := (46,node1552)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1552 : run true 46 node1552 = true := by
  apply cut_sound (refs := [point1548, point1551])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1548
    · exact pass1551
  · decide +kernel

private def node1553 : Node := ⟨[9343, 16381, 1048573, 1163263, 4194271, 6605513],[],1329228079967044475212234596813047887,121,6605514⟩
private def point1553 : ℕ × Node := (40,node1553)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1553 : run true 40 node1553 = true := by decide +kernel

private def node1554 : Node := ⟨[9343, 16381, 366973, 1048573, 1163263, 4194271],[2],664614140598575146217793273628629843,120,4194272⟩
private def point1554 : ℕ × Node := (41,node1554)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1554 : run true 41 node1554 = true := by
  apply cut_sound (refs := [point1553])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1553
  · decide +kernel

private def node1555 : Node := ⟨[71, 9343, 16381, 131071, 366973, 524287],[2],633826736660345403902892727689,100,524288⟩
private def point1555 : ℕ × Node := (44,node1555)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1555 : run true 44 node1555 = true := by
  apply cut_sound (refs := [point1554])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1554
  · decide +kernel

private def node1556 : Node := ⟨[47, 61, 71, 9343, 16381, 131071, 294911],[],309487782177385315983961327,89,294912⟩
private def point1556 : ℕ × Node := (46,node1556)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1556 : run true 46 node1556 = true := by decide +kernel

private def node1557 : Node := ⟨[47, 61, 71, 9343, 16381, 131071],[2],9444849597324168457113,74,131072⟩
private def point1557 : ℕ × Node := (47,node1557)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1557 : run true 47 node1557 = true := by
  apply cut_sound (refs := [point1555, point1556])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1555
    · exact pass1556
  · decide +kernel

private def node1558 : Node := ⟨[47, 61, 71, 9343, 16381],[2],72059033633100903,57,16382⟩
private def point1558 : ℕ × Node := (48,node1558)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1558 : run true 48 node1558 = true := by
  apply cut_sound (refs := [point1542, point1546, point1552, point1557])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1542
    · exact pass1546
    · exact pass1552
    · exact pass1557
  · decide +kernel

private def node1559 : Node := ⟨[47, 71, 8191, 9343, 31231],[2],18447648054801104943,65,31232⟩
private def point1559 : ℕ × Node := (48,node1559)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1559 : run true 48 node1559 = true := by decide +kernel

private def node1560 : Node := ⟨[61, 13723, 131071, 163567, 524287, 1048447],[],2535303135207639402344461951583,102,1048448⟩
private def point1560 : ℕ × Node := (44,node1560)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1560 : run true 44 node1560 = true := by decide +kernel

private def node1561 : Node := ⟨[61, 8191, 13723, 131071, 163567],[],37779068784109036530977,76,163568⟩
private def point1561 : ℕ × Node := (46,node1561)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1561 : run true 46 node1561 = true := by
  apply cut_sound (refs := [point1560])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1560
  · decide +kernel

private def node1562 : Node := ⟨[61, 10223, 13723, 131071, 262111],[],75558311239831379499073,77,262112⟩
private def point1562 : ℕ × Node := (46,node1562)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1562 : run true 46 node1562 = true := by decide +kernel

private def node1563 : Node := ⟨[61, 8191, 13723, 163567],[],288233619825201887,59,163568⟩
private def point1563 : ℕ × Node := (47,node1563)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1563 : run true 47 node1563 = true := by decide +kernel

private def node1564 : Node := ⟨[16381, 131071, 149503, 163567, 183487],[],2475888270614860821149264909,92,183488⟩
private def point1564 : ℕ × Node := (44,node1564)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1564 : run true 44 node1564 = true := by decide +kernel

private def node1565 : Node := ⟨[47, 61, 16381, 131071, 149503, 327133],[],77371693615198732085124331,87,327134⟩
private def point1565 : ℕ × Node := (44,node1565)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1565 : run true 44 node1565 = true := by decide +kernel

private def node1566 : Node := ⟨[47, 61, 73, 16381, 131071, 163567],[],18889757728831678713679,75,163568⟩
private def point1566 : ℕ × Node := (46,node1566)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1566 : run true 46 node1566 = true := by decide +kernel

private def node1567 : Node := ⟨[47, 61, 73, 10223, 16381, 131071],[],1180617075949587945551,71,131072⟩
private def point1567 : ℕ × Node := (47,node1567)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1567 : run true 47 node1567 = true := by
  apply cut_sound (refs := [point1564, point1565, point1566])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1564
    · exact pass1565
    · exact pass1566
  · decide +kernel

private def node1568 : Node := ⟨[47, 61, 73, 10223, 16381],[],9007462184232881,54,16382⟩
private def point1568 : ℕ × Node := (48,node1568)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1568 : run true 48 node1568 = true := by
  apply cut_sound (refs := [point1567])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1567
  · decide +kernel

private def node1569 : Node := ⟨[47, 61, 73, 8191, 10223],[],4504006028389691,53,10224⟩
private def point1569 : ℕ × Node := (49,node1569)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1569 : run true 49 node1569 = true := by
  apply cut_sound (refs := [point1561, point1562, point1563, point1568])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1561
    · exact pass1562
    · exact pass1563
    · exact pass1568
  · decide +kernel

private def node1570 : Node := ⟨[71, 73, 8191, 11467],[2],1126013455044963,51,11468⟩
private def point1570 : ℕ × Node := (49,node1570)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1570 : run true 49 node1570 = true := by decide +kernel

private def node1571 : Node := ⟨[71, 13723, 16381, 31231],[2],1152947004985209519,61,31232⟩
private def point1571 : ℕ × Node := (47,node1571)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1571 : run true 47 node1571 = true := by decide +kernel

private def node1572 : Node := ⟨[47, 61, 71, 73, 16381],[2],563021455123233,50,16382⟩
private def point1572 : ℕ × Node := (49,node1572)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1572 : run true 49 node1572 = true := by decide +kernel

private def node1573 : Node := ⟨[47, 61, 71, 73, 8191],[2],281527912759563,49,8192⟩
private def point1573 : ℕ × Node := (50,node1573)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1573 : run true 50 node1573 = true := by
  apply cut_sound (refs := [point1540, point1558, point1559, point1569, point1570, point1571, point1572])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1540
    · exact pass1558
    · exact pass1559
    · exact pass1569
    · exact pass1570
    · exact pass1571
    · exact pass1572
  · decide +kernel

private def node1574 : Node := ⟨[47, 61, 71, 73],[2],34370395893,36,74⟩
private def point1574 : ℕ × Node := (51,node1574)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1574 : run true 51 node1574 = true := by
  apply cut_sound (refs := [point1529, point1573])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1529
    · exact pass1573
  · decide +kernel

private def node1575 : Node := ⟨[47, 127, 283, 487, 10651],[],2251855318252543,52,10652⟩
private def point1575 : ℕ × Node := (47,node1575)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1575 : run true 47 node1575 = true := by decide +kernel

private def node1576 : Node := ⟨[47, 283, 487, 8191, 9397],[2],1153227633183840537,61,9398⟩
private def point1576 : ℕ × Node := (47,node1576)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1576 : run true 47 node1576 = true := by decide +kernel

private def node1577 : Node := ⟨[37, 47, 127, 283, 487],[2],70403513376969,47,488⟩
private def point1577 : ℕ × Node := (49,node1577)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1577 : run true 49 node1577 = true := by
  apply cut_sound (refs := [point1575, point1576])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1575
    · exact pass1576
  · decide +kernel

private def node1578 : Node := ⟨[37, 127, 283, 1097, 6007, 131071, 524221],[],154742742945259476211363141,88,524222⟩
private def point1578 : ℕ × Node := (43,node1578)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1578 : run true 43 node1578 = true := by decide +kernel

private def node1579 : Node := ⟨[1097, 131071, 262111, 1048573, 56898271, 294428671],[],170141183706512754331582386565025977957,128,294428672⟩
private def point1579 : ℕ × Node := (39,node1579)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1579 : run true 39 node1579 = true := by decide +kernel

private def node1580 : Node := ⟨[127, 283, 1097, 131071, 262111, 1048573, 56898271],[],20769187534714562167865107659755047,115,56898272⟩
private def point1580 : ℕ × Node := (40,node1580)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1580 : run true 40 node1580 = true := by
  apply cut_sound (refs := [point1579])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1579
  · decide +kernel

private def node1581 : Node := ⟨[127, 283, 1097, 262111, 1048573, 67108351, 227593087],[],42535295997940872903044640736371214279,126,227593088⟩
private def point1581 : ℕ × Node := (39,node1581)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1581 : run true 39 node1581 = true := by decide +kernel

private def node1582 : Node := ⟨[127, 283, 1097, 262111, 1048573, 1778071, 67108351],[],332307001444005747958370490395256607,119,67108352⟩
private def point1582 : ℕ × Node := (40,node1582)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1582 : run true 40 node1582 = true := by
  apply cut_sound (refs := [point1581])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1581
  · decide +kernel

private def node1583 : Node := ⟨[131071, 262111, 1048573, 71892991, 227593087, 294428671],[],44601490429083865441412670153404126309929187,146,294428672⟩
private def point1583 : ℕ × Node := (38,node1583)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1583 : run true 38 node1583 = true := by decide +kernel

private def node1584 : Node := ⟨[127, 283, 131071, 262111, 1048573, 1778071, 71892991],[],42535296227015555020960013149541895641,126,71892992⟩
private def point1584 : ℕ × Node := (40,node1584)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1584 : run true 40 node1584 = true := by
  apply cut_sound (refs := [point1583])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1583
  · decide +kernel

private def node1585 : Node := ⟨[37, 127, 262111, 1048573, 3399961, 143785981, 1073733343],[],174224571982898200942872848337244241040827,138,1073733344⟩
private def point1585 : ℕ × Node := (36,node1585)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1585 : run true 36 node1585 = true := by decide +kernel

private def node1586 : Node := ⟨[37, 127, 262111, 1048573, 3399961, 33554167, 143785981],[],5444517879536211234558553718000322528563,133,143785982⟩
private def point1586 : ℕ × Node := (37,node1586)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1586 : run true 37 node1586 = true := by
  apply cut_sound (refs := [point1585])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1585
  · decide +kernel

private def node1587 : Node := ⟨[37, 127, 262111, 1048573, 3399961, 33554167, 71892991],[],2722258958700820203467659280505334699793,132,71892992⟩
private def point1587 : ℕ × Node := (38,node1587)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1587 : run true 38 node1587 = true := by
  apply cut_sound (refs := [point1586])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1586
  · decide +kernel

private def node1588 : Node := ⟨[37, 127, 1097, 262111, 1048573, 3399961, 4194271],[],5192297130005894374990118577148303,113,4194272⟩
private def point1588 : ℕ × Node := (40,node1588)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1588 : run true 40 node1588 = true := by
  apply cut_sound (refs := [point1587])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1587
  · decide +kernel

private def node1589 : Node := ⟨[37, 127, 1097, 131071, 262111, 1048573, 13599841],[],649037152822833266419766913675943,110,13599842⟩
private def point1589 : ℕ × Node := (39,node1589)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1589 : run true 39 node1589 = true := by decide +kernel

private def node1590 : Node := ⟨[37, 1097, 6007, 262111, 1048573, 4194271, 4600447],[],332307041825214058432122722773108321,119,4600448⟩
private def point1590 : ℕ × Node := (40,node1590)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1590 : run true 40 node1590 = true := by decide +kernel

private def node1591 : Node := ⟨[37, 127, 283, 1097, 6007, 131071, 262111, 1048573],[],81129685861247415986814976563163,107,1048574⟩
private def point1591 : ℕ × Node := (42,node1591)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1591 : run true 42 node1591 = true := by
  apply cut_sound (refs := [point1580, point1582, point1584, point1588, point1589, point1590])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1580
    · exact pass1582
    · exact pass1584
    · exact pass1588
    · exact pass1589
    · exact pass1590
  · decide +kernel

private def node1592 : Node := ⟨[127, 283, 131071, 262111, 1123327, 1778071, 16777183],[],10633824245706881101779930160394333267,124,16777184⟩
private def point1592 : ℕ × Node := (40,node1592)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1592 : run true 40 node1592 = true := by decide +kernel

private def node1593 : Node := ⟨[37, 127, 131071, 262111, 524287, 1123327, 3399961],[],83076779159697314923010037809240387,117,3399962⟩
private def point1593 : ℕ × Node := (41,node1593)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1593 : run true 41 node1593 = true := by decide +kernel

private def node1594 : Node := ⟨[37, 127, 283, 6007, 262111, 524287, 1123327, 4194271],[],1329228540593917118527718986835260127,121,4194272⟩
private def point1594 : ℕ × Node := (41,node1594)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1594 : run true 41 node1594 = true := by decide +kernel

private def node1595 : Node := ⟨[37, 131071, 262111, 524287, 2229103, 3399961],[],1298075247602113963553992823936909,111,3399962⟩
private def point1595 : ℕ × Node := (41,node1595)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1595 : run true 41 node1595 = true := by decide +kernel

private def node1596 : Node := ⟨[37, 127, 283, 1097, 6007, 131071, 262111, 524287],[],40564881616383240828706502663497,106,524288⟩
private def point1596 : ℕ × Node := (43,node1596)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1596 : run true 43 node1596 = true := by
  apply cut_sound (refs := [point1591, point1592, point1593, point1594, point1595])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1591
    · exact pass1592
    · exact pass1593
    · exact pass1594
    · exact pass1595
  · decide +kernel

private def node1597 : Node := ⟨[37, 127, 1097, 6007, 131071, 262111, 579583],[],158456597648899513135353453931,98,579584⟩
private def point1597 : ℕ × Node := (43,node1597)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1597 : run true 43 node1597 = true := by decide +kernel

private def node1598 : Node := ⟨[37, 127, 283, 1097, 6007, 131071, 262111],[],77371519065670598028763831,87,262112⟩
private def point1598 : ℕ × Node := (44,node1598)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1598 : run true 44 node1598 = true := by
  apply cut_sound (refs := [point1578, point1596, point1597])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1578
    · exact pass1596
    · exact pass1597
  · decide +kernel

private def node1599 : Node := ⟨[127, 1097, 8191, 131071, 444517, 524287, 579583],[],5192304016975284940677840706599091,113,579584⟩
private def point1599 : ℕ × Node := (42,node1599)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1599 : run true 42 node1599 = true := by decide +kernel

private def node1600 : Node := ⟨[127, 283, 1097, 131071, 444517, 1048573, 2096893],[],1298075148829147865784076215732247,111,2096894⟩
private def point1600 : ℕ × Node := (40,node1600)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1600 : run true 40 node1600 = true := by decide +kernel

private def node1601 : Node := ⟨[127, 283, 1097, 131071, 444517, 524287, 1048447],[],324519251455282033493054160710047,109,1048448⟩
private def point1601 : ℕ × Node := (42,node1601)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1601 : run true 42 node1601 = true := by
  apply cut_sound (refs := [point1600])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1600
  · decide +kernel

private def node1602 : Node := ⟨[127, 283, 1097, 8191, 131071, 444517],[],4835727512123550829888993,83,444518⟩
private def point1602 : ℕ × Node := (44,node1602)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1602 : run true 44 node1602 = true := by
  apply cut_sound (refs := [point1599, point1601])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1599
    · exact pass1601
  · decide +kernel

private def node1603 : Node := ⟨[127, 6007, 131071, 524287, 579583, 649423, 1048447],[],5316918016117114805606588175350320583,123,1048448⟩
private def point1603 : ℕ × Node := (41,node1603)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1603 : run true 41 node1603 = true := by decide +kernel

private def node1604 : Node := ⟨[37, 127, 6007, 131071, 579583, 1048447, 1048573, 1123327],[],680565299129130170992815874809560492441,130,1123328⟩
private def point1604 : ℕ × Node := (40,node1604)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1604 : run true 40 node1604 = true := by decide +kernel

private def node1605 : Node := ⟨[127, 1097, 131071, 579583, 1048447, 1048573, 1778071],[],5316918142359767706548509031701560019,123,1778072⟩
private def point1605 : ℕ × Node := (40,node1605)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1605 : run true 40 node1605 = true := by decide +kernel

private def node1606 : Node := ⟨[37, 127, 1097, 6007, 131071, 524287, 579583, 1048447],[],332307887703665519768726711941668469,119,1048448⟩
private def point1606 : ℕ × Node := (42,node1606)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1606 : run true 42 node1606 = true := by
  apply cut_sound (refs := [point1604, point1605])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1604
    · exact pass1605
  · decide +kernel

private def node1607 : Node := ⟨[37, 127, 1097, 6007, 8191, 131071, 524287, 579583],[],2596157848876218132557621412922357,112,579584⟩
private def point1607 : ℕ × Node := (43,node1607)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1607 : run true 43 node1607 = true := by
  apply cut_sound (refs := [point1603, point1606])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1603
    · exact pass1606
  · decide +kernel

private def node1608 : Node := ⟨[37, 127, 283, 1097, 6007, 131071, 1048447, 1048573],[],324519672017455465620016717088251,109,1048574⟩
private def point1608 : ℕ × Node := (42,node1608)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1608 : run true 42 node1608 = true := by decide +kernel

private def node1609 : Node := ⟨[37, 127, 283, 1097, 6007, 8191, 131071, 524287],[],1267657386831514608802892527657,101,524288⟩
private def point1609 : ℕ × Node := (44,node1609)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1609 : run true 44 node1609 = true := by
  apply cut_sound (refs := [point1607, point1608])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1607
    · exact pass1608
  · decide +kernel

private def node1610 : Node := ⟨[37, 127, 283, 1097, 6007, 8191, 131071],[],2417869195367259933591511,82,131072⟩
private def point1610 : ℕ × Node := (45,node1610)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1610 : run true 45 node1610 = true := by
  apply cut_sound (refs := [point1598, point1602, point1609])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1598
    · exact pass1602
    · exact pass1609
  · decide +kernel

private def node1611 : Node := ⟨[37, 127, 283, 1097, 6007, 262111],[],590302348083638623561,70,262112⟩
private def point1611 : ℕ × Node := (45,node1611)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1611 : run true 45 node1611 = true := by decide +kernel

private def node1612 : Node := ⟨[37, 127, 283, 1097, 6007, 8191],[],18447018755996825641,65,8192⟩
private def point1612 : ℕ × Node := (46,node1612)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1612 : run true 46 node1612 = true := by
  apply cut_sound (refs := [point1610, point1611])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1610
    · exact pass1611
  · decide +kernel

private def node1613 : Node := ⟨[751, 9397, 16381, 131071, 579583, 1048573, 1123327],[],2658458084437526983408914797391575597,122,1123328⟩
private def point1613 : ℕ × Node := (40,node1613)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1613 : run true 40 node1613 = true := by decide +kernel

private def node1614 : Node := ⟨[283, 751, 1097, 9397, 16381, 131071, 524287],[],633828061389478964457703912573,100,524288⟩
private def point1614 : ℕ × Node := (43,node1614)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1614 : run true 43 node1614 = true := by
  apply cut_sound (refs := [point1613])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1613
  · decide +kernel

private def node1615 : Node := ⟨[283, 751, 9397, 131071, 140407, 524287, 1048447],[],5192298675219106566862265568316481,113,1048448⟩
private def point1615 : ℕ × Node := (41,node1615)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1615 : run true 41 node1615 = true := by decide +kernel

private def node1616 : Node := ⟨[283, 751, 8191, 9397, 131071, 140407, 524287],[],40564872090548880285955148204993,106,524288⟩
private def point1616 : ℕ × Node := (42,node1616)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1616 : run true 42 node1616 = true := by
  apply cut_sound (refs := [point1615])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1615
  · decide +kernel

private def node1617 : Node := ⟨[751, 8191, 9397, 131071, 140407, 579583],[],158456560438602270977016416339,98,579584⟩
private def point1617 : ℕ × Node := (42,node1617)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1617 : run true 42 node1617 = true := by decide +kernel

private def node1618 : Node := ⟨[751, 9397, 524221, 579583, 1048573, 67108351, 143777791],[],5575186311494694723885268332970200012426221,143,143777792⟩
private def point1618 : ℕ × Node := (37,node1618)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1618 : run true 37 node1618 = true := by decide +kernel

private def node1619 : Node := ⟨[751, 9397, 524221, 524287, 579583, 2246527, 4194271],[],2722259736008026668413550666063845106863,132,4194272⟩
private def point1619 : ℕ × Node := (38,node1619)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1619 : run true 38 node1619 = true := by decide +kernel

private def node1620 : Node := ⟨[751, 9397, 131071, 524221, 524287, 579583, 2246527],[],85070637032825981786973826763138157263,127,2246528⟩
private def point1620 : ℕ × Node := (39,node1620)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1620 : run true 39 node1620 = true := by
  apply cut_sound (refs := [point1619])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1619
  · decide +kernel

private def node1621 : Node := ⟨[751, 9397, 17551, 524221, 524287, 579583, 4194271],[],21267663654466149775776666712702115519,125,4194272⟩
private def point1621 : ℕ × Node := (39,node1621)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1621 : run true 39 node1621 = true := by decide +kernel

private def node1622 : Node := ⟨[283, 751, 9397, 17551, 131071, 524221, 524287],[],324519430845471598548386127485819,109,524288⟩
private def point1622 : ℕ × Node := (41,node1622)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1622 : run true 41 node1622 = true := by
  apply cut_sound (refs := [point1618, point1620, point1621])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1618
    · exact pass1620
    · exact pass1621
  · decide +kernel

private def node1623 : Node := ⟨[751, 9397, 17551, 131071, 262111, 579583, 1048573],[],664615281645274751945043954353400191,120,1048574⟩
private def point1623 : ℕ × Node := (40,node1623)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1623 : run true 40 node1623 = true := by decide +kernel

private def node1624 : Node := ⟨[283, 751, 8191, 9397, 17551, 131071],[],9671506493517616463224727,84,131072⟩
private def point1624 : ℕ × Node := (44,node1624)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1624 : run true 44 node1624 = true := by
  apply cut_sound (refs := [point1616, point1617, point1622, point1623])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1616
    · exact pass1617
    · exact pass1622
    · exact pass1623
  · decide +kernel

private def node1625 : Node := ⟨[283, 751, 9397, 140407, 262111],[],18889598635649400529889,75,262112⟩
private def point1625 : ℕ × Node := (43,node1625)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1625 : run true 43 node1625 = true := by decide +kernel

private def node1626 : Node := ⟨[283, 751, 8191, 18793, 70207],[],590300228373966161021,70,70208⟩
private def point1626 : ℕ × Node := (44,node1626)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1626 : run true 44 node1626 = true := by decide +kernel

private def node1627 : Node := ⟨[283, 751, 1097, 131071, 150343, 262111, 524287],[],162259556644643145368800474043797,108,524288⟩
private def point1627 : ℕ × Node := (41,node1627)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1627 : run true 41 node1627 = true := by decide +kernel

private def node1628 : Node := ⟨[751, 1097, 131071, 150343, 262111, 579583],[],633826508482768653531390850831,100,579584⟩
private def point1628 : ℕ × Node := (41,node1628)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1628 : run true 41 node1628 = true := by decide +kernel

private def node1629 : Node := ⟨[131071, 579583, 1048447, 1048573, 1123327, 1202743, 6152191],[],178405965625798186891617988820056975284550181,148,6152192⟩
private def point1629 : ℕ × Node := (36,node1629)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1629 : run true 36 node1629 = true := by decide +kernel

private def node1630 : Node := ⟨[579583, 1048573, 2096893, 4194271, 6152191, 9621943, 17973247],[],1461501692809334562800271778270575695548545030479,161,17973248⟩
private def point1630 : ℕ × Node := (33,node1630)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1630 : run true 33 node1630 = true := by decide +kernel

private def node1631 : Node := ⟨[751, 1097, 579583, 1048573, 1202743, 2096893, 4194271],[],1361129957787012969135185600720176504969,131,4194272⟩
private def point1631 : ℕ × Node := (36,node1631)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1631 : run true 36 node1631 = true := by
  apply cut_sound (refs := [point1630])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1630
  · decide +kernel

private def node1632 : Node := ⟨[751, 1097, 131071, 579583, 1048573, 1202743, 2096893],[],42535321322132398425737848572968760169,126,2096894⟩
private def point1632 : ℕ × Node := (37,node1632)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1632 : run true 37 node1632 = true := by
  apply cut_sound (refs := [point1631])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1631
  · decide +kernel

private def node1633 : Node := ⟨[751, 1097, 131071, 150343, 579583, 1048447, 1048573],[],2658461060771138669601953409981515251,122,1048574⟩
private def point1633 : ℕ × Node := (39,node1633)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1633 : run true 39 node1633 = true := by
  apply cut_sound (refs := [point1629, point1632])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1629
    · exact pass1632
  · decide +kernel

private def node1634 : Node := ⟨[751, 524287, 579583, 1123327, 1202743, 2096893, 4194271],[],696898582615096676873667484828810950654101,140,4194272⟩
private def point1634 : ℕ × Node := (36,node1634)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1634 : run true 36 node1634 = true := by decide +kernel

private def node1635 : Node := ⟨[751, 131071, 524287, 579583, 1048447, 1123327, 1202743],[],10889048142472468760030231640372991389479,134,1202744⟩
private def point1635 : ℕ × Node := (38,node1635)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1635 : run true 38 node1635 = true := by
  apply cut_sound (refs := [point1634])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1634
  · decide +kernel

private def node1636 : Node := ⟨[751, 1097, 8191, 131071, 150343, 524287, 579583],[],10384633326971960544507536395816657,114,579584⟩
private def point1636 : ℕ × Node := (41,node1636)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1636 : run true 41 node1636 = true := by
  apply cut_sound (refs := [point1633, point1635])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1633
    · exact pass1635
  · decide +kernel

private def node1637 : Node := ⟨[283, 751, 1097, 8191, 131071, 150343, 524287],[],5070630490426849707627091891957,103,524288⟩
private def point1637 : ℕ × Node := (42,node1637)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1637 : run true 42 node1637 = true := by
  apply cut_sound (refs := [point1636])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1636
  · decide +kernel

private def node1638 : Node := ⟨[283, 751, 1097, 8191, 131071, 150343],[],9671478580294475559430411,84,150344⟩
private def point1638 : ℕ × Node := (43,node1638)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1638 : run true 43 node1638 = true := by
  apply cut_sound (refs := [point1627, point1628, point1637])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1627
    · exact pass1628
    · exact pass1637
  · decide +kernel

private def node1639 : Node := ⟨[283, 751, 1097, 8191, 150343],[],73788088748040951541,67,150344⟩
private def point1639 : ℕ × Node := (44,node1639)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1639 : run true 44 node1639 = true := by decide +kernel

private def node1640 : Node := ⟨[283, 751, 1097, 8191, 18793],[],9223572443292561691,64,18794⟩
private def point1640 : ℕ × Node := (45,node1640)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1640 : run true 45 node1640 = true := by
  apply cut_sound (refs := [point1626, point1638, point1639])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1626
    · exact pass1638
    · exact pass1639
  · decide +kernel

private def node1641 : Node := ⟨[37, 127, 283, 751, 16381, 17551],[],73791649326366366389,67,17552⟩
private def point1641 : ℕ × Node := (45,node1641)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1641 : run true 45 node1641 = true := by decide +kernel

private def node1642 : Node := ⟨[37, 127, 283, 751, 1097, 8191],[],2306261209547796913,62,8192⟩
private def point1642 : ℕ × Node := (47,node1642)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1642 : run true 47 node1642 = true := by
  apply cut_sound (refs := [point1614, point1624, point1625, point1640, point1641])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1614
    · exact pass1624
    · exact pass1625
    · exact pass1640
    · exact pass1641
  · decide +kernel

private def node1643 : Node := ⟨[37, 127, 283, 751, 1097],[],281560396721743,49,1098⟩
private def point1643 : ℕ × Node := (48,node1643)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1643 : run true 48 node1643 = true := by
  apply cut_sound (refs := [point1612, point1642])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1612
    · exact pass1642
  · decide +kernel

private def node1644 : Node := ⟨[127, 283, 751, 1151, 4513, 8191],[],295148649174191968171,69,8192⟩
private def point1644 : ℕ × Node := (46,node1644)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1644 : run true 46 node1644 = true := by decide +kernel

private def node1645 : Node := ⟨[37, 127, 283, 4603, 262111, 1048573, 5863807],[],2535301214502976844165480514647,102,5863808⟩
private def point1645 : ℕ × Node := (42,node1645)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1645 : run true 42 node1645 = true := by decide +kernel

private def node1646 : Node := ⟨[37, 61, 4603, 262111, 1048573, 196870111, 294428671],[],42535296080279051827884391338215499521,126,294428672⟩
private def point1646 : ℕ × Node := (40,node1646)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1646 : run true 40 node1646 = true := by decide +kernel

private def node1647 : Node := ⟨[37, 61, 127, 283, 4603, 262111, 1048573, 196870111],[],5192296902434849497880567850971291,113,196870112⟩
private def point1647 : ℕ × Node := (41,node1647)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1647 : run true 41 node1647 = true := by
  apply cut_sound (refs := [point1646])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1646
  · decide +kernel

private def node1648 : Node := ⟨[37, 61, 127, 283, 4603, 262111, 1048573, 6152191],[],162259279025283625543419074963771,108,6152192⟩
private def point1648 : ℕ × Node := (42,node1648)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1648 : run true 42 node1648 = true := by
  apply cut_sound (refs := [point1647])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1647
  · decide +kernel

private def node1649 : Node := ⟨[127, 751, 4603, 262111, 1048573, 7995391, 21444607],[],5316912006396972743391770595624639137,123,21444608⟩
private def point1649 : ℕ × Node := (41,node1649)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1649 : run true 41 node1649 = true := by decide +kernel

private def node1650 : Node := ⟨[37, 127, 4603, 262111, 1048573, 217633783, 255852511],[],85070592218846809903075089660271675331,127,255852512⟩
private def point1650 : ℕ × Node := (39,node1650)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1650 : run true 39 node1650 = true := by decide +kernel

private def node1651 : Node := ⟨[37, 127, 4603, 262111, 1048573, 7995391, 27204223],[],332307003680601955222552467373841291,119,27204224⟩
private def point1651 : ℕ × Node := (41,node1651)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1651 : run true 41 node1651 = true := by
  apply cut_sound (refs := [point1650])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1650
  · decide +kernel

private def node1652 : Node := ⟨[37, 61, 127, 283, 751, 4603, 262111, 1048573],[],19807044116151140753449905131,95,1048574⟩
private def point1652 : ℕ × Node := (43,node1652)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1652 : run true 43 node1652 = true := by
  apply cut_sound (refs := [point1645, point1648, point1649, point1651])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1645
    · exact pass1648
    · exact pass1649
    · exact pass1651
  · decide +kernel

private def node1653 : Node := ⟨[37, 61, 127, 283, 751, 4603, 262111, 524287],[],9903531502837220805994423289,94,524288⟩
private def point1653 : ℕ × Node := (44,node1653)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1653 : run true 44 node1653 = true := by
  apply cut_sound (refs := [point1652])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1652
  · decide +kernel

private def node1654 : Node := ⟨[37, 61, 127, 283, 751, 4603, 262111],[],18889523300858538941447,75,262112⟩
private def point1654 : ℕ × Node := (45,node1654)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1654 : run true 45 node1654 = true := by
  apply cut_sound (refs := [point1653])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1653
  · decide +kernel

private def node1655 : Node := ⟨[37, 127, 4603, 579583, 1048447, 6152191, 16777183, 63963007],[],22300745796627372990543817807844305180603559,145,63963008⟩
private def point1655 : ℕ × Node := (39,node1655)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1655 : run true 39 node1655 = true := by decide +kernel

private def node1656 : Node := ⟨[37, 127, 4603, 499711, 524287, 579583, 1048447, 6152191],[],5444518426393730066608374691082845796423,133,6152192⟩
private def point1656 : ℕ × Node := (41,node1656)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1656 : run true 41 node1656 = true := by
  apply cut_sound (refs := [point1655])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1655
  · decide +kernel

private def node1657 : Node := ⟨[37, 127, 4603, 1048573, 4636663, 49211527, 63963007],[],85070592843799611350929555126541392619,127,63963008⟩
private def point1657 : ℕ × Node := (39,node1657)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1657 : run true 39 node1657 = true := by decide +kernel

private def node1658 : Node := ⟨[37, 127, 4603, 8191, 499711, 579583, 1048573, 6152191],[],85070600422152029172916048422552034901,127,6152192⟩
private def point1658 : ℕ × Node := (41,node1658)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1658 : run true 41 node1658 = true := by decide +kernel

private def node1659 : Node := ⟨[37, 127, 751, 4603, 8191, 499711, 524287, 579583],[],5192303184798323593972814526843959,113,579584⟩
private def point1659 : ℕ × Node := (43,node1659)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1659 : run true 43 node1659 = true := by
  apply cut_sound (refs := [point1656, point1657, point1658])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1656
    · exact pass1657
    · exact pass1658
  · decide +kernel

private def node1660 : Node := ⟨[37, 127, 283, 751, 4603, 8191, 499711],[],4835726737095545192446157,83,499712⟩
private def point1660 : ℕ × Node := (45,node1660)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1660 : run true 45 node1660 = true := by
  apply cut_sound (refs := [point1659])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1659
  · decide +kernel

private def node1661 : Node := ⟨[751, 4603, 524287, 573277, 579583, 1048447],[],162259361431357863384520551307679,108,1048448⟩
private def point1661 : ℕ × Node := (42,node1661)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1661 : run true 42 node1661 = true := by decide +kernel

private def node1662 : Node := ⟨[37, 61, 127, 751, 4603, 579583, 1048447, 1048573],[],162259489726531479696450653936687,108,1048574⟩
private def point1662 : ℕ × Node := (42,node1662)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1662 : run true 42 node1662 = true := by decide +kernel

private def node1663 : Node := ⟨[37, 61, 127, 283, 751, 4603, 524287, 1048447],[],39614239362541730955138987353,96,1048448⟩
private def point1663 : ℕ × Node := (44,node1663)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1663 : run true 44 node1663 = true := by decide +kernel

private def node1664 : Node := ⟨[37, 61, 127, 283, 751, 4603, 8191, 524287],[],309486540205255314053589209,89,524288⟩
private def point1664 : ℕ × Node := (45,node1664)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1664 : run true 45 node1664 = true := by
  apply cut_sound (refs := [point1661, point1662, point1663])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1661
    · exact pass1662
    · exact pass1663
  · decide +kernel

private def node1665 : Node := ⟨[37, 61, 127, 283, 751, 4603, 8191],[],590299855241986381607,70,8192⟩
private def point1665 : ℕ × Node := (46,node1665)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1665 : run true 46 node1665 = true := by
  apply cut_sound (refs := [point1654, point1660, point1664])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1654
    · exact pass1660
    · exact pass1664
  · decide +kernel

private def node1666 : Node := ⟨[283, 4603, 9397, 91621, 131071, 524287],[],19807081579991229586316705057,95,524288⟩
private def point1666 : ℕ × Node := (43,node1666)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1666 : run true 43 node1666 = true := by decide +kernel

private def node1667 : Node := ⟨[61, 283, 751, 4603, 9397],[],144118433407631831,58,9398⟩
private def point1667 : ℕ × Node := (46,node1667)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1667 : run true 46 node1667 = true := by
  apply cut_sound (refs := [point1666])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1666
  · decide +kernel

private def node1668 : Node := ⟨[37, 6007, 31231, 71881, 1048447, 1178623, 4194271, 16777183],[],11150373178277730118815482446690138830028469,144,16777184⟩
private def point1668 : ℕ × Node := (38,node1668)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1668 : run true 38 node1668 = true := by decide +kernel

private def node1669 : Node := ⟨[37, 6007, 31231, 71881, 131071, 524287, 1048447, 1178623],[],10889039552119408462911508723221640711541,134,1178624⟩
private def point1669 : ℕ × Node := (40,node1669)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1669 : run true 40 node1669 = true := by
  apply cut_sound (refs := [point1668])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1668
  · decide +kernel

private def node1670 : Node := ⟨[37, 1151, 6007, 31231, 71881, 131071, 524287, 1048447],[],10633836709863492516955079393858857717,124,1048448⟩
private def point1670 : ℕ × Node := (41,node1670)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1670 : run true 41 node1670 = true := by
  apply cut_sound (refs := [point1669])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1669
  · decide +kernel

private def node1671 : Node := ⟨[37, 6007, 8191, 31231, 71881, 131071, 1048573, 1178623],[],170141243021365755831253203428826732767,128,1178624⟩
private def point1671 : ℕ × Node := (40,node1671)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1671 : run true 40 node1671 = true := by decide +kernel

private def node1672 : Node := ⟨[37, 1151, 6007, 8191, 31231, 71881, 131071],[],158456968289914058549571235723,98,131072⟩
private def point1672 : ℕ × Node := (43,node1672)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1672 : run true 43 node1672 = true := by
  apply cut_sound (refs := [point1670, point1671])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1670
    · exact pass1671
  · decide +kernel

private def node1673 : Node := ⟨[6007, 8191, 31231, 71881, 170347],[],4835731415622549544830053,83,170348⟩
private def point1673 : ℕ × Node := (43,node1673)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1673 : run true 43 node1673 = true := by decide +kernel

private def node1674 : Node := ⟨[37, 1151, 6007, 31231, 71881, 262111],[],38685930831565577646276373,86,262112⟩
private def point1674 : ℕ × Node := (43,node1674)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1674 : run true 43 node1674 = true := by decide +kernel

private def node1675 : Node := ⟨[127, 283, 6007, 31231, 131071, 340693, 524221, 524287],[],21267680592738588419317861802481603149,125,524288⟩
private def point1675 : ℕ × Node := (39,node1675)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1675 : run true 39 node1675 = true := by decide +kernel

private def node1676 : Node := ⟨[127, 6007, 31231, 131071, 262111, 340693, 524287, 579583],[],21778108895232859493165447887960603967459,135,579584⟩
private def point1676 : ℕ × Node := (39,node1676)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1676 : run true 39 node1676 = true := by decide +kernel

private def node1677 : Node := ⟨[127, 283, 6007, 31231, 131071, 262111, 340693],[],20282518127289666244454065436657,105,340694⟩
private def point1677 : ℕ × Node := (41,node1677)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1677 : run true 41 node1677 = true := by
  apply cut_sound (refs := [point1675, point1676])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1675
    · exact pass1676
  · decide +kernel

private def node1678 : Node := ⟨[127, 283, 6007, 8191, 31231, 131071, 170347],[],316916485031983808819619660143,99,170348⟩
private def point1678 : ℕ × Node := (43,node1678)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1678 : run true 43 node1678 = true := by
  apply cut_sound (refs := [point1677])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1677
  · decide +kernel

private def node1679 : Node := ⟨[37, 127, 283, 1151, 6007, 31231, 131071, 262111],[],2535337090832171533763726536063,102,262112⟩
private def point1679 : ℕ × Node := (43,node1679)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1679 : run true 43 node1679 = true := by decide +kernel

private def node1680 : Node := ⟨[37, 127, 283, 1151, 6007, 8191, 31231, 131071],[],79229586362290468668078348703,97,131072⟩
private def point1680 : ℕ × Node := (44,node1680)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1680 : run true 44 node1680 = true := by
  apply cut_sound (refs := [point1678, point1679])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1678
    · exact pass1679
  · decide +kernel

private def node1681 : Node := ⟨[37, 127, 283, 1151, 6007, 31231, 262111],[],19343234512837862942708353,85,262112⟩
private def point1681 : ℕ × Node := (44,node1681)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1681 : run true 44 node1681 = true := by decide +kernel

private def node1682 : Node := ⟨[37, 127, 283, 1151, 6007, 8191, 31231],[],604478384709741046212193,80,31232⟩
private def point1682 : ℕ × Node := (45,node1682)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1682 : run true 45 node1682 = true := by
  apply cut_sound (refs := [point1672, point1673, point1674, point1680, point1681])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1672
    · exact pass1673
    · exact pass1674
    · exact pass1680
    · exact pass1681
  · decide +kernel

private def node1683 : Node := ⟨[283, 6007, 75181, 131071, 280843, 524221],[],633825809657047145662625717801,100,524222⟩
private def point1683 : ℕ × Node := (40,node1683)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1683 : run true 40 node1683 = true := by decide +kernel

private def node1684 : Node := ⟨[283, 6007, 131071, 262111, 280843, 524287, 4811581],[],10633825887400171037703340937748853517,124,4811582⟩
private def point1684 : ℕ × Node := (38,node1684)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1684 : run true 38 node1684 = true := by decide +kernel

private def node1685 : Node := ⟨[283, 6007, 75181, 131071, 262111, 280843, 524287],[],166153633086636649946363757575918717,118,524288⟩
private def point1685 : ℕ × Node := (40,node1685)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1685 : run true 40 node1685 = true := by
  apply cut_sound (refs := [point1684])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1684
  · decide +kernel

private def node1686 : Node := ⟨[6007, 131071, 262111, 280843, 579583, 2405791],[],20769199282272824406979393568940701,115,2405792⟩
private def point1686 : ℕ × Node := (39,node1686)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1686 : run true 39 node1686 = true := by decide +kernel

private def node1687 : Node := ⟨[283, 1151, 131071, 499711, 524221, 524287, 2405791, 49209343],[],178405965179298521588672125970789648095088911,148,49209344⟩
private def point1687 : ℕ × Node := (37,node1687)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1687 : run true 37 node1687 = true := by decide +kernel

private def node1688 : Node := ⟨[283, 1151, 6007, 524221, 524287, 2405791, 67108351, 127926013],[],2854495391399409665078972675980731526136421397,152,127926014⟩
private def point1688 : ℕ × Node := (35,node1688)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1688 : run true 35 node1688 = true := by decide +kernel

private def node1689 : Node := ⟨[283, 1151, 6007, 131071, 499711, 524221, 524287, 2405791],[],21778072363860785932117676529567432268039,135,2405792⟩
private def point1689 : ℕ × Node := (38,node1689)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1689 : run true 38 node1689 = true := by
  apply cut_sound (refs := [point1687, point1688])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1687
    · exact pass1688
  · decide +kernel

private def node1690 : Node := ⟨[1151, 75181, 131071, 499711, 524221, 524287, 3399961],[],1361129688176585908936716321481762650769,131,3399962⟩
private def point1690 : ℕ × Node := (38,node1690)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1690 : run true 38 node1690 = true := by decide +kernel

private def node1691 : Node := ⟨[283, 1151, 6007, 499711, 524221, 524287, 4194271, 9623167],[],2787593466980885206316258931147048794291143,142,9623168⟩
private def point1691 : ℕ × Node := (37,node1691)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1691 : run true 37 node1691 = true := by decide +kernel

private def node1692 : Node := ⟨[6007, 75181, 131071, 499711, 524221, 524287, 5211727],[],10889038618773475717776773375027131486031,134,5211728⟩
private def point1692 : ℕ × Node := (38,node1692)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1692 : run true 38 node1692 = true := by decide +kernel

private def node1693 : Node := ⟨[283, 1151, 6007, 75181, 131071, 499711, 524221, 524287],[],680565044256719618272135459468178709349,130,524288⟩
private def point1693 : ℕ × Node := (39,node1693)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1693 : run true 39 node1693 = true := by
  apply cut_sound (refs := [point1689, point1690, point1691, point1692])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1689
    · exact pass1690
    · exact pass1691
    · exact pass1692
  · decide +kernel

private def node1694 : Node := ⟨[1151, 6007, 75181, 131071, 499711, 524221, 579583],[],2658457687896674606241911308274054527,122,579584⟩
private def point1694 : ℕ × Node := (39,node1694)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1694 : run true 39 node1694 = true := by decide +kernel

private def node1695 : Node := ⟨[131071, 499711, 524221, 1178623, 2405791, 3399961],[],85070660231825494008292991552267935061,127,3399962⟩
private def point1695 : ℕ × Node := (37,node1695)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1695 : run true 37 node1695 = true := by decide +kernel

private def node1696 : Node := ⟨[283, 1151, 6007, 75181, 131071, 499711, 524221],[],1298077282588962950201197930652827,111,524222⟩
private def point1696 : ℕ × Node := (40,node1696)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1696 : run true 40 node1696 = true := by
  apply cut_sound (refs := [point1693, point1694, point1695])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1693
    · exact pass1694
    · exact pass1695
  · decide +kernel

private def node1697 : Node := ⟨[1151, 6007, 131071, 262111, 499711, 524287, 579583, 2405791],[],22300750164094358979707725141154495514221449,145,2405792⟩
private def point1697 : ℕ × Node := (38,node1697)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1697 : run true 38 node1697 = true := by decide +kernel

private def node1698 : Node := ⟨[1151, 6007, 262111, 499711, 524287, 4194271, 4636663, 9623167],[],22835964917446461027431381728190636312306322193,155,9623168⟩
private def point1698 : ℕ × Node := (36,node1698)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1698 : run true 36 node1698 = true := by decide +kernel

private def node1699 : Node := ⟨[1151, 6007, 75181, 131071, 262111, 499711, 524287, 579583],[],696898732303337240206404664344133022051659,140,579584⟩
private def point1699 : ℕ × Node := (39,node1699)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1699 : run true 39 node1699 = true := by
  apply cut_sound (refs := [point1697, point1698])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1697
    · exact pass1698
  · decide +kernel

private def node1700 : Node := ⟨[131071, 262111, 499711, 1048573, 1178623, 6799921, 9623167],[],356811929057736283969041275816935006425373811,149,9623168⟩
private def point1700 : ℕ × Node := (35,node1700)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1700 : run true 35 node1700 = true := by decide +kernel

private def node1701 : Node := ⟨[283, 6007, 75181, 131071, 262111, 499711, 1048573, 1178623],[],696898678818436584612562617397620125715653,140,1178624⟩
private def point1701 : ℕ × Node := (38,node1701)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1701 : run true 38 node1701 = true := by
  apply cut_sound (refs := [point1700])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1700
  · decide +kernel

private def node1702 : Node := ⟨[1151, 262111, 499711, 1048573, 4194271, 6799921, 9623161],[],11150372632874112991664878005962687924250181,144,9623162⟩
private def point1702 : ℕ × Node := (33,node1702)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1702 : run true 33 node1702 = true := by decide +kernel

private def node1703 : Node := ⟨[1151, 262111, 499711, 1048573, 4194271, 4811581, 13599841],[],11150372971685822751370079252291724798524521,144,13599842⟩
private def point1703 : ℕ × Node := (33,node1703)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1703 : run true 33 node1703 = true := by decide +kernel

private def node1704 : Node := ⟨[1151, 131071, 262111, 499711, 1048573, 2405791, 3399961],[],43556173465771382810730429359513635787851,136,3399962⟩
private def point1704 : ℕ × Node := (37,node1704)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1704 : run true 37 node1704 = true := by
  apply cut_sound (refs := [point1702, point1703])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1702
    · exact pass1703
  · decide +kernel

private def node1705 : Node := ⟨[283, 1151, 6007, 131071, 262111, 499711, 1048573, 2405791],[],21778093138278792351432362322101738837671,135,2405792⟩
private def point1705 : ℕ × Node := (38,node1705)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1705 : run true 38 node1705 = true := by
  apply cut_sound (refs := [point1704])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1704
  · decide +kernel

private def node1706 : Node := ⟨[262111, 499711, 1178623, 6799921, 9623161, 16777183, 33554167],[],1461501664859823447835535663558413231378922613071,161,33554168⟩
private def point1706 : ℕ × Node := (31,node1706)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1706 : run true 31 node1706 = true := by decide +kernel

private def node1707 : Node := ⟨[262111, 499711, 524287, 1178623, 4194271, 4811581, 6799921],[],2854495991019790640103273590833247861467111187,152,6799922⟩
private def point1707 : ℕ × Node := (34,node1707)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1707 : run true 34 node1707 = true := by
  apply cut_sound (refs := [point1706])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1706
  · decide +kernel

private def node1708 : Node := ⟨[131071, 262111, 499711, 524287, 1178623, 2405791, 3399961],[],22300763161166907107699326778562895222698137,145,3399962⟩
private def point1708 : ℕ × Node := (37,node1708)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1708 : run true 37 node1708 = true := by
  apply cut_sound (refs := [point1707])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1707
  · decide +kernel

private def node1709 : Node := ⟨[283, 1151, 6007, 75181, 131071, 262111, 499711, 524287],[],340283171248715781826610718412012852759,129,524288⟩
private def point1709 : ℕ × Node := (40,node1709)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1709 : run true 40 node1709 = true := by
  apply cut_sound (refs := [point1699, point1701, point1705, point1708])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1699
    · exact pass1701
    · exact pass1705
    · exact pass1708
  · decide +kernel

private def node1710 : Node := ⟨[283, 1151, 6007, 75181, 131071, 262111, 499711],[],649039879395666460977691070753257,110,499712⟩
private def point1710 : ℕ × Node := (41,node1710)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1710 : run true 41 node1710 = true := by
  apply cut_sound (refs := [point1696, point1709])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1696
    · exact pass1709
  · decide +kernel

private def node1711 : Node := ⟨[61, 1151, 524221, 2405791, 4636663, 16777183, 49209343, 67108351],[],5846006582809106373444116916694774013389061993809,163,67108352⟩
private def point1711 : ℕ × Node := (34,node1711)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1711 : run true 34 node1711 = true := by decide +kernel

private def node1712 : Node := ⟨[61, 1151, 6007, 131071, 524221, 524287, 2405791, 4636663],[],43556147345681609201387681847227392636729,136,4636664⟩
private def point1712 : ℕ × Node := (37,node1712)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1712 : run true 37 node1712 = true := by
  apply cut_sound (refs := [point1711])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1711
  · decide +kernel

private def node1713 : Node := ⟨[61, 1151, 6007, 131071, 524221, 524287, 579583, 9623161],[],21778071580501553164034911544968621851319,135,9623162⟩
private def point1713 : ℕ × Node := (36,node1713)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1713 : run true 36 node1713 = true := by decide +kernel

private def node1714 : Node := ⟨[61, 1151, 524221, 579583, 16777183, 49209343, 67108351, 153970591],[],46768052725408845711464945590197907528833973154569,166,153970592⟩
private def point1714 : ℕ × Node := (33,node1714)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1714 : run true 33 node1714 = true := by decide +kernel

private def node1715 : Node := ⟨[61, 1151, 6007, 131071, 524221, 579583, 4811581, 16777183],[],348449160728222504194994933015779589628691,139,16777184⟩
private def point1715 : ℕ × Node := (36,node1715)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1715 : run true 36 node1715 = true := by
  apply cut_sound (refs := [point1714])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1714
  · decide +kernel

private def node1716 : Node := ⟨[61, 1151, 6007, 131071, 524221, 524287, 579583, 4811581],[],10889036921795368868354199179090079288499,134,4811582⟩
private def point1716 : ℕ × Node := (37,node1716)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1716 : run true 37 node1716 = true := by
  apply cut_sound (refs := [point1713, point1715])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1713
    · exact pass1715
  · decide +kernel

private def node1717 : Node := ⟨[61, 1151, 6007, 131071, 524221, 524287, 579583, 2405791],[],5444519592442276720513842996150808007089,133,2405792⟩
private def point1717 : ℕ × Node := (38,node1717)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1717 : run true 38 node1717 = true := by
  apply cut_sound (refs := [point1712, point1716])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1712
    · exact pass1716
  · decide +kernel

private def node1718 : Node := ⟨[1151, 6007, 75181, 524221, 524287, 4194271, 4636663, 7995391],[],5708991642737788939672673933621765192884381609,153,7995392⟩
private def point1718 : ℕ × Node := (36,node1718)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1718 : run true 36 node1718 = true := by decide +kernel

private def node1719 : Node := ⟨[61, 1151, 6007, 75181, 524221, 524287, 4194271, 4636663],[],43556155065712874494822468338437441866939,136,4636664⟩
private def point1719 : ℕ × Node := (37,node1719)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1719 : run true 37 node1719 = true := by
  apply cut_sound (refs := [point1718])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1718
  · decide +kernel

private def node1720 : Node := ⟨[61, 1151, 6007, 75181, 524221, 524287, 579583, 4194271],[],5444520557446393006852706497538550433699,133,4194272⟩
private def point1720 : ℕ × Node := (38,node1720)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1720 : run true 38 node1720 = true := by
  apply cut_sound (refs := [point1719])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1719
  · decide +kernel

private def node1721 : Node := ⟨[61, 1151, 6007, 75181, 131071, 524221, 524287, 579583],[],170141307985358165412104056542573272899,128,579584⟩
private def point1721 : ℕ × Node := (39,node1721)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1721 : run true 39 node1721 = true := by
  apply cut_sound (refs := [point1717, point1720])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1717
    · exact pass1720
  · decide +kernel

private def node1722 : Node := ⟨[283, 6007, 1048573, 1178623, 4194271, 1023279391, 19708239871],[],45671926168060973058045325605536743773602655833,156,19708239872⟩
private def point1722 : ℕ × Node := (34,node1722)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1722 : run true 34 node1722 = true := by decide +kernel

private def node1723 : Node := ⟨[283, 6007, 524221, 1048573, 1178623, 2405791, 4194271, 2046820351],[],5846006552665302687799548477059378768616143278133,163,2046820352⟩
private def point1723 : ℕ × Node := (35,node1723)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1723 : run true 35 node1723 = true := by decide +kernel

private def node1724 : Node := ⟨[61, 283, 6007, 524221, 1178623, 2405791, 4194271, 2147477503, 2147483647],[],766247770531681737044558068775924854646735851821797771,180,2147483648⟩
private def point1724 : ℕ × Node := (34,node1724)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1724 : run true 34 node1724 = true := by decide +kernel

private def node1725 : Node := ⟨[61, 283, 6007, 524221, 1048573, 1178623, 2405791, 4194271],[],174224572048230266963850633074256600884063,138,4194272⟩
private def point1725 : ℕ × Node := (36,node1725)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1725 : run true 36 node1725 = true := by
  apply cut_sound (refs := [point1722, point1723, point1724])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1722
    · exact pass1723
    · exact pass1724
  · decide +kernel

private def node1726 : Node := ⟨[61, 283, 131071, 524221, 1048573, 1178623, 49209343, 153970591],[],2854495399206679307366468364921962581956537287,152,153970592⟩
private def point1726 : ℕ × Node := (34,node1726)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1726 : run true 34 node1726 = true := by decide +kernel

private def node1727 : Node := ⟨[61, 131071, 524221, 1048573, 1178623, 54399391, 153970591],[],11150372674769271807528141698011233310320293,144,153970592⟩
private def point1727 : ℕ × Node := (34,node1727)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1727 : run true 34 node1727 = true := by decide +kernel

private def node1728 : Node := ⟨[61, 283, 6007, 524221, 1048573, 1178623, 67108351, 153970591],[],178405963417390097017648667199678832914424703,148,153970592⟩
private def point1728 : ℕ × Node := (34,node1728)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1728 : run true 34 node1728 = true := by decide +kernel

private def node1729 : Node := ⟨[61, 283, 6007, 131071, 524221, 1048573, 1178623, 4811581],[],10889036086094238989100233535524822003933,134,4811582⟩
private def point1729 : ℕ × Node := (36,node1729)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1729 : run true 36 node1729 = true := by
  apply cut_sound (refs := [point1726, point1727, point1728])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1726
    · exact pass1727
    · exact pass1728
  · decide +kernel

private def node1730 : Node := ⟨[61, 75181, 131071, 524221, 1048573, 1178623, 3399961],[],340282489770806487359696088330899846873,129,3399962⟩
private def point1730 : ℕ × Node := (37,node1730)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1730 : run true 37 node1730 = true := by decide +kernel

private def node1731 : Node := ⟨[61, 283, 6007, 75181, 131071, 524221, 1048573, 1178623],[],170141294927519869547981143294541158733,128,1178624⟩
private def point1731 : ℕ × Node := (38,node1731)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1731 : run true 38 node1731 = true := by
  apply cut_sound (refs := [point1725, point1729, point1730])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1725
    · exact pass1729
    · exact pass1730
  · decide +kernel

private def node1732 : Node := ⟨[61, 1151, 524221, 1048573, 4194271, 4811581, 6799921],[],1361129740582306675609727860523981259361,131,6799922⟩
private def point1732 : ℕ × Node := (34,node1732)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1732 : run true 34 node1732 = true := by decide +kernel

private def node1733 : Node := ⟨[61, 1151, 524221, 1048573, 2405791, 3399961, 4194271],[],340282555909246552361110587054131701411,129,4194272⟩
private def point1733 : ℕ × Node := (36,node1733)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1733 : run true 36 node1733 = true := by
  apply cut_sound (refs := [point1732])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1732
  · decide +kernel

private def node1734 : Node := ⟨[61, 1151, 131071, 524221, 1048573, 2405791, 3399961],[],10633832407486510734409656828510150211,124,3399962⟩
private def point1734 : ℕ × Node := (37,node1734)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1734 : run true 37 node1734 = true := by
  apply cut_sound (refs := [point1733])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1733
  · decide +kernel

private def node1735 : Node := ⟨[6007, 524221, 1048573, 4194271, 4811581, 5211727, 7995391],[],713624078087134656021085421678758646615504669,150,7995392⟩
private def point1735 : ℕ × Node := (34,node1735)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1735 : run true 34 node1735 = true := by decide +kernel

private def node1736 : Node := ⟨[61, 283, 1151, 6007, 524221, 1048573, 4194271, 4811581],[],340282585271924524521637939332150797821,129,4811582⟩
private def point1736 : ℕ × Node := (36,node1736)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1736 : run true 36 node1736 = true := by
  apply cut_sound (refs := [point1735])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1735
  · decide +kernel

private def node1737 : Node := ⟨[61, 283, 1151, 6007, 131071, 524221, 1048573, 2405791],[],5316917767560076719936629515746655231,123,2405792⟩
private def point1737 : ℕ × Node := (38,node1737)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1737 : run true 38 node1737 = true := by
  apply cut_sound (refs := [point1734, point1736])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1734
    · exact pass1736
  · decide +kernel

private def node1738 : Node := ⟨[61, 283, 1151, 6007, 75181, 131071, 524221, 1048573],[],166153749300306688270741616218262221,118,1048574⟩
private def point1738 : ℕ × Node := (39,node1738)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1738 : run true 39 node1738 = true := by
  apply cut_sound (refs := [point1731, point1737])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1731
    · exact pass1737
  · decide +kernel

private def node1739 : Node := ⟨[524221, 524287, 1178623, 4194271, 4811581, 7995391, 13599841],[],182687724236068408268466069262671267085239890057,158,13599842⟩
private def point1739 : ℕ × Node := (32,node1739)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1739 : run true 32 node1739 = true := by decide +kernel

private def node1740 : Node := ⟨[524221, 524287, 1178623, 4194271, 4811581, 6799921, 7995391],[],91343868834573178232106982880659624266896320217,157,7995392⟩
private def point1740 : ℕ × Node := (33,node1740)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1740 : run true 33 node1740 = true := by
  apply cut_sound (refs := [point1739])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1739
  · decide +kernel

private def node1741 : Node := ⟨[61, 524221, 524287, 1178623, 4194271, 4811581, 6799921],[],696898500512228091428990271485189039570507,140,6799922⟩
private def point1741 : ℕ × Node := (34,node1741)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1741 : run true 34 node1741 = true := by
  apply cut_sound (refs := [point1740])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1740
  · decide +kernel

private def node1742 : Node := ⟨[61, 524221, 524287, 1178623, 2405791, 3399961, 4194271],[],174224686959062509616698454135256755733857,138,4194272⟩
private def point1742 : ℕ × Node := (36,node1742)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1742 : run true 36 node1742 = true := by
  apply cut_sound (refs := [point1741])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1741
  · decide +kernel

private def node1743 : Node := ⟨[61, 131071, 524221, 524287, 1178623, 4811581, 6799921],[],21778083333346426154077593906982932816107,135,6799922⟩
private def point1743 : ℕ × Node := (35,node1743)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1743 : run true 35 node1743 = true := by decide +kernel

private def node1744 : Node := ⟨[61, 283, 6007, 131071, 524221, 524287, 1178623, 2405791],[],2722262183452291127065345191106575498197,132,2405792⟩
private def point1744 : ℕ × Node := (38,node1744)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1744 : run true 38 node1744 = true := by
  apply cut_sound (refs := [point1742, point1743])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1742
    · exact pass1743
  · decide +kernel

private def node1745 : Node := ⟨[61, 283, 6007, 75181, 131071, 524221, 524287, 1178623],[],85070728593683615585850856043847305327,127,1178624⟩
private def point1745 : ℕ × Node := (39,node1745)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1745 : run true 39 node1745 = true := by
  apply cut_sound (refs := [point1744])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1744
  · decide +kernel

private def node1746 : Node := ⟨[61, 283, 1151, 6007, 75181, 131071, 524221, 524287],[],83076953878661659868604579502069999,117,524288⟩
private def point1746 : ℕ × Node := (40,node1746)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1746 : run true 40 node1746 = true := by
  apply cut_sound (refs := [point1721, point1738, point1745])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1721
    · exact pass1738
    · exact pass1745
  · decide +kernel

private def node1747 : Node := ⟨[61, 6007, 75181, 131071, 524221, 579583, 1178623],[],332307594040254278580999442604681021,119,1178624⟩
private def point1747 : ℕ × Node := (39,node1747)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1747 : run true 39 node1747 = true := by decide +kernel

private def node1748 : Node := ⟨[262111, 579583, 1048573, 1178623, 49209343, 1073733343, 1231764991, 2147483647, 261992970751],[],1766847064782777369771201611593390420243267131352838979129062325473095997,241,261992970752⟩
private def point1748 : ℕ × Node := (27,node1748)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1748 : run true 27 node1748 = true := by decide +kernel

private def node1749 : Node := ⟨[262111, 579583, 1048573, 1178623, 2405791, 33554167, 49209343, 511705021],[],98079714832676956743419837902061903165831344316897192849,187,511705022⟩
private def point1749 : ℕ × Node := (31,node1749)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1749 : run true 31 node1749 = true := by
  apply cut_sound (refs := [point1748])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1748
  · decide +kernel

private def node1750 : Node := ⟨[262111, 579583, 1048573, 1178623, 2405791, 33554167, 49209343, 255852511],[],49039857512174664072022752839971664070141689788077585659,186,255852512⟩
private def point1750 : ℕ × Node := (32,node1750)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1750 : run true 32 node1750 = true := by
  apply cut_sound (refs := [point1749])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1749
  · decide +kernel

private def node1751 : Node := ⟨[61, 6007, 262111, 579583, 1048573, 1178623, 2405791, 4194271],[],178405994285393826371684751257676050887898033,148,4194272⟩
private def point1751 : ℕ × Node := (36,node1751)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1751 : run true 36 node1751 = true := by
  apply cut_sound (refs := [point1750])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1750
  · decide +kernel

private def node1752 : Node := ⟨[61, 6007, 131071, 262111, 1048573, 1178623, 2405791, 4636663],[],44601499585947859798940187610867090307327513,146,4636664⟩
private def point1752 : ℕ × Node := (36,node1752)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1752 : run true 36 node1752 = true := by decide +kernel

private def node1753 : Node := ⟨[6007, 262111, 579583, 1048573, 1178623, 15990781, 67108351, 153970591],[],47890485884724990017630129558497647960269334368049233,176,153970592⟩
private def point1753 : ℕ × Node := (32,node1753)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1753 : run true 32 node1753 = true := by decide +kernel

private def node1754 : Node := ⟨[61, 6007, 131071, 262111, 579583, 1048573, 1178623, 4811581],[],11150374983910939935686597178868793738373203,144,4811582⟩
private def point1754 : ℕ × Node := (36,node1754)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1754 : run true 36 node1754 = true := by
  apply cut_sound (refs := [point1753])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1753
  · decide +kernel

private def node1755 : Node := ⟨[61, 6007, 75181, 262111, 579583, 1048573, 1178623, 4194271],[],5575189638821573968997984980533780025697603,143,4194272⟩
private def point1755 : ℕ × Node := (37,node1755)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1755 : run true 37 node1755 = true := by decide +kernel

private def node1756 : Node := ⟨[61, 1151, 6007, 131071, 262111, 579583, 1048573, 2405791],[],5444524786048210606031583739186212303121,133,2405792⟩
private def point1756 : ℕ × Node := (38,node1756)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1756 : run true 38 node1756 = true := by decide +kernel

private def node1757 : Node := ⟨[61, 1151, 6007, 75181, 131071, 262111, 579583, 1048573],[],170141470285611061630898318721683898211,128,1048574⟩
private def point1757 : ℕ × Node := (39,node1757)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1757 : run true 39 node1757 = true := by
  apply cut_sound (refs := [point1751, point1752, point1754, point1755, point1756])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass1751
    · exact pass1752
    · exact pass1754
    · exact pass1755
    · exact pass1756
  · decide +kernel

private def node1758 : Node := ⟨[61, 6007, 262111, 524287, 579583, 1178623, 2405791, 4194271],[],89203082213547624292187080139039631663092027,147,4194272⟩
private def point1758 : ℕ × Node := (37,node1758)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1758 : run true 37 node1758 = true := by decide +kernel

private def node1759 : Node := ⟨[61, 1151, 6007, 75181, 131071, 262111, 524287, 579583],[],85070816272812829120412967745341035809,127,579584⟩
private def point1759 : ℕ × Node := (40,node1759)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1759 : run true 40 node1759 = true := by
  apply cut_sound (refs := [point1757, point1758])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1757
    · exact pass1758
  · decide +kernel

private def node1760 : Node := ⟨[61, 283, 1151, 6007, 75181, 131071, 262111, 524287],[],41538556177814101933764223367371909,116,524288⟩
private def point1760 : ℕ × Node := (41,node1760)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1760 : run true 41 node1760 = true := by
  apply cut_sound (refs := [point1759])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1759
  · decide +kernel

private def node1761 : Node := ⟨[61, 283, 1151, 6007, 75181, 131071, 262111],[],79228659451434237228396323707,97,262112⟩
private def point1761 : ℕ × Node := (42,node1761)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1761 : run true 42 node1761 = true := by
  apply cut_sound (refs := [point1683, point1685, point1686, point1710, point1746, point1747, point1760])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1683
    · exact pass1685
    · exact pass1686
    · exact pass1710
    · exact pass1746
    · exact pass1747
    · exact pass1760
  · decide +kernel

private def node1762 : Node := ⟨[6007, 75181, 131071, 280843, 579583, 1048573, 2096893],[],5444520645188043092540382394280289075809,133,2096894⟩
private def point1762 : ℕ × Node := (37,node1762)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1762 : run true 37 node1762 = true := by decide +kernel

private def node1763 : Node := ⟨[6007, 131071, 280843, 1048447, 1048573, 4636663, 9623161],[],2787593270793918370210572090573271523488151,142,9623162⟩
private def point1763 : ℕ × Node := (34,node1763)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1763 : run true 34 node1763 = true := by decide +kernel

private def node1764 : Node := ⟨[6007, 75181, 131071, 280843, 579583, 1048447, 1048573],[],2722261620829230779178854762801910369611,132,1048574⟩
private def point1764 : ℕ × Node := (38,node1764)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1764 : run true 38 node1764 = true := by
  apply cut_sound (refs := [point1762, point1763])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1762
    · exact pass1763
  · decide +kernel

private def node1765 : Node := ⟨[6007, 75181, 131071, 280843, 524287, 579583, 1048447],[],1361132108493824385639668603926598512409,131,1048448⟩
private def point1765 : ℕ × Node := (39,node1765)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1765 : run true 39 node1765 = true := by
  apply cut_sound (refs := [point1764])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1764
  · decide +kernel

private def node1766 : Node := ⟨[283, 6007, 8191, 75181, 131071, 280843, 524287],[],5192320843507677280658444469344477,113,524288⟩
private def point1766 : ℕ × Node := (41,node1766)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1766 : run true 41 node1766 = true := by
  apply cut_sound (refs := [point1765])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1765
  · decide +kernel

private def node1767 : Node := ⟨[499711, 1048573, 1178623, 2096893, 4194271, 4636663, 9623161, 49209343],[],3064991139539953313577761098542823073729861685279500951,182,49209344⟩
private def point1767 : ℕ × Node := (30,node1767)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1767 : run true 30 node1767 = true := by decide +kernel

private def node1768 : Node := ⟨[6007, 499711, 1048573, 1178623, 2096893, 4194271, 4636663, 9623161],[],374144433816490895939448143393150731638406128353999,169,9623162⟩
private def point1768 : ℕ × Node := (31,node1768)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1768 : run true 31 node1768 = true := by
  apply cut_sound (refs := [point1767])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1767
  · decide +kernel

private def node1769 : Node := ⟨[6007, 75181, 131071, 499711, 579583, 1048573, 1178623, 2096893],[],11417995479430271521780874879792645935778572739,154,2096894⟩
private def point1769 : ℕ × Node := (36,node1769)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1769 : run true 36 node1769 = true := by
  apply cut_sound (refs := [point1768])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1768
  · decide +kernel

private def node1770 : Node := ⟨[1151, 6007, 75181, 131071, 499711, 579583, 1048447, 1048573],[],5575200494240309706563010795793577739333697,143,1048574⟩
private def point1770 : ℕ × Node := (38,node1770)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1770 : run true 38 node1770 = true := by
  apply cut_sound (refs := [point1769])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1769
  · decide +kernel

private def node1771 : Node := ⟨[1151, 6007, 8191, 75181, 131071, 499711, 524287, 579583],[],21778168471741496291764407467228745011179,135,579584⟩
private def point1771 : ℕ × Node := (40,node1771)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1771 : run true 40 node1771 = true := by
  apply cut_sound (refs := [point1770])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1770
  · decide +kernel

private def node1772 : Node := ⟨[283, 1151, 6007, 75181, 131071, 499711, 524287, 1048447],[],1361136579716998963449700805715592399543,131,1048448⟩
private def point1772 : ℕ × Node := (40,node1772)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1772 : run true 40 node1772 = true := by decide +kernel

private def node1773 : Node := ⟨[61, 283, 1151, 6007, 8191, 75181, 131071, 524287],[],1298084832961895185396502831251429,111,524288⟩
private def point1773 : ℕ × Node := (42,node1773)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1773 : run true 42 node1773 = true := by decide +kernel

private def node1774 : Node := ⟨[61, 283, 1151, 6007, 75181, 262111],[],604471312887169833360517,80,262112⟩
private def point1774 : ℕ × Node := (43,node1774)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1774 : run true 43 node1774 = true := by decide +kernel

private def node1775 : Node := ⟨[61, 283, 1151, 6007, 8191, 75181],[],18889800595392059490277,75,75182⟩
private def point1775 : ℕ × Node := (44,node1775)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1775 : run true 44 node1775 = true := by
  apply cut_sound (refs := [point1761, point1766, point1771, point1772, point1773, point1774])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1761
    · exact pass1766
    · exact pass1771
    · exact pass1772
    · exact pass1773
    · exact pass1774
  · decide +kernel

private def node1776 : Node := ⟨[61, 283, 1151, 6007, 8191, 37591],[],9445025926515780693247,74,37592⟩
private def point1776 : ℕ × Node := (45,node1776)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1776 : run true 45 node1776 = true := by
  apply cut_sound (refs := [point1775])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1775
  · decide +kernel

private def node1777 : Node := ⟨[37, 61, 127, 283, 1151, 6007, 8191],[],1180659648019410323683,71,8192⟩
private def point1777 : ℕ × Node := (46,node1777)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1777 : run true 46 node1777 = true := by
  apply cut_sound (refs := [point1682, point1776])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1682
    · exact pass1776
  · decide +kernel

private def node1778 : Node := ⟨[283, 6007, 131071, 150343, 280843],[],2417857042512726615318743,82,280844⟩
private def point1778 : ℕ × Node := (42,node1778)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1778 : run true 42 node1778 = true := by decide +kernel

private def node1779 : Node := ⟨[283, 1151, 6007, 131071, 150343, 499711, 1048573],[],5192301704317792375131321788716753,113,1048574⟩
private def point1779 : ℕ × Node := (40,node1779)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1779 : run true 40 node1779 = true := by decide +kernel

private def node1780 : Node := ⟨[283, 6007, 131071, 499711, 1178623, 9621943, 16777183],[],5444518107714766829522664114506406969899,133,16777184⟩
private def point1780 : ℕ × Node := (37,node1780)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1780 : run true 37 node1780 = true := by decide +kernel

private def node1781 : Node := ⟨[283, 6007, 131071, 150343, 499711, 524287, 1178623],[],2658458752358256122840524167765142811,122,1178624⟩
private def point1781 : ℕ × Node := (40,node1781)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1781 : run true 40 node1781 = true := by
  apply cut_sound (refs := [point1780])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1780
  · decide +kernel

private def node1782 : Node := ⟨[283, 1151, 6007, 131071, 499711, 524287, 1202743],[],20769209356184720654043746471631307,115,1202744⟩
private def point1782 : ℕ × Node := (40,node1782)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1782 : run true 40 node1782 = true := by decide +kernel

private def node1783 : Node := ⟨[6007, 131071, 499711, 579583, 1178623, 1202743],[],83076782056218405860156841342385553,117,1202744⟩
private def point1783 : ℕ × Node := (39,node1783)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1783 : run true 39 node1783 = true := by decide +kernel

private def node1784 : Node := ⟨[283, 1151, 6007, 131071, 150343, 499711],[],4951778945593480258533570661,93,499712⟩
private def point1784 : ℕ × Node := (42,node1784)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1784 : run true 42 node1784 = true := by
  apply cut_sound (refs := [point1779, point1781, point1782, point1783])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1779
    · exact pass1781
    · exact pass1782
    · exact pass1783
  · decide +kernel

private def node1785 : Node := ⟨[61, 6007, 131071, 150343, 1048573, 1178623, 4636663],[],10633825507348776320542893189557723759,124,4636664⟩
private def point1785 : ℕ × Node := (38,node1785)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1785 : run true 38 node1785 = true := by decide +kernel

private def node1786 : Node := ⟨[61, 1151, 6007, 579583, 1048573, 9621943, 33554167],[],21267648048607489893513992489044075231,125,33554168⟩
private def point1786 : ℕ × Node := (36,node1786)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1786 : run true 36 node1786 = true := by decide +kernel

private def node1787 : Node := ⟨[61, 1151, 6007, 579583, 1048573, 1202743, 4194271],[],332307045199463428803671518040964103,119,4194272⟩
private def point1787 : ℕ × Node := (38,node1787)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1787 : run true 38 node1787 = true := by
  apply cut_sound (refs := [point1786])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1786
  · decide +kernel

private def node1788 : Node := ⟨[61, 1151, 6007, 131071, 1048573, 1202743, 4636663],[],83076763189704430680589835776882783,117,4636664⟩
private def point1788 : ℕ × Node := (38,node1788)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1788 : run true 38 node1788 = true := by decide +kernel

private def node1789 : Node := ⟨[61, 1151, 6007, 131071, 150343, 579583, 1048573],[],1298075784059799727122134893986103,111,1048574⟩
private def point1789 : ℕ × Node := (40,node1789)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1789 : run true 40 node1789 = true := by
  apply cut_sound (refs := [point1785, point1787, point1788])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1785
    · exact pass1787
    · exact pass1788
  · decide +kernel

private def node1790 : Node := ⟨[6007, 524287, 579583, 1178623, 1202743, 4194271, 7995391],[],22300747860022876013660474971148874531008591,145,7995392⟩
private def point1790 : ℕ × Node := (37,node1790)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1790 : run true 37 node1790 = true := by decide +kernel

private def node1791 : Node := ⟨[61, 6007, 524287, 579583, 1178623, 1202743, 4194271],[],170141225045954029869619756337129897261,128,4194272⟩
private def point1791 : ℕ × Node := (38,node1791)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1791 : run true 38 node1791 = true := by
  apply cut_sound (refs := [point1790])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1790
  · decide +kernel

private def node1792 : Node := ⟨[6007, 131071, 524287, 1178623, 1202743, 4636663, 7995391],[],5575187091830636296452184039513356004056551,143,7995392⟩
private def point1792 : ℕ × Node := (37,node1792)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1792 : run true 37 node1792 = true := by decide +kernel

private def node1793 : Node := ⟨[61, 6007, 131071, 524287, 1178623, 1202743, 4636663],[],42535307229085958908524076734998290421,126,4636664⟩
private def point1793 : ℕ × Node := (38,node1793)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1793 : run true 38 node1793 = true := by
  apply cut_sound (refs := [point1792])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1792
  · decide +kernel

private def node1794 : Node := ⟨[61, 6007, 131071, 150343, 524287, 579583, 1178623],[],664614871375523354018771617785011261,120,1178624⟩
private def point1794 : ℕ × Node := (40,node1794)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1794 : run true 40 node1794 = true := by
  apply cut_sound (refs := [point1791, point1793])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1791
    · exact pass1793
  · decide +kernel

private def node1795 : Node := ⟨[61, 283, 6007, 131071, 1048573, 1178623, 1202743],[],5192303372473922548446469887883619,113,1202744⟩
private def point1795 : ℕ × Node := (39,node1795)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1795 : run true 39 node1795 = true := by decide +kernel

private def node1796 : Node := ⟨[61, 283, 1151, 6007, 131071, 150343, 524287],[],316913882245839111091517296657,99,524288⟩
private def point1796 : ℕ × Node := (42,node1796)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1796 : run true 42 node1796 = true := by
  apply cut_sound (refs := [point1789, point1794, point1795])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1789
    · exact pass1794
    · exact pass1795
  · decide +kernel

private def node1797 : Node := ⟨[61, 283, 1151, 6007, 18793, 131071],[],75558804191430480164161,77,131072⟩
private def point1797 : ℕ × Node := (44,node1797)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1797 : run true 44 node1797 = true := by
  apply cut_sound (refs := [point1778, point1784, point1796])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1778
    · exact pass1784
    · exact pass1796
  · decide +kernel

private def node1798 : Node := ⟨[61, 283, 1151, 6007, 18793],[],576472325620697791,60,18794⟩
private def point1798 : ℕ × Node := (45,node1798)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1798 : run true 45 node1798 = true := by
  apply cut_sound (refs := [point1797])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1797
  · decide +kernel

private def node1799 : Node := ⟨[61, 16381, 18793, 1048573, 5211727, 6152191],[],162259308829527155697399640649501,108,6152192⟩
private def point1799 : ℕ × Node := (40,node1799)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1799 : run true 40 node1799 = true := by decide +kernel

private def node1800 : Node := ⟨[61, 283, 751, 1151, 16381, 18793, 1048573],[],1237940722177618288227395119,91,1048574⟩
private def point1800 : ℕ × Node := (42,node1800)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1800 : run true 42 node1800 = true := by
  apply cut_sound (refs := [point1799])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1799
  · decide +kernel

private def node1801 : Node := ⟨[61, 283, 751, 16381, 18793, 524287, 1178623],[],633825716451927636375376417253,100,1178624⟩
private def point1801 : ℕ × Node := (42,node1801)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1801 : run true 42 node1801 = true := by decide +kernel

private def node1802 : Node := ⟨[61, 283, 751, 1151, 16381, 18793],[],1180595649685447067803,71,18794⟩
private def point1802 : ℕ × Node := (44,node1802)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1802 : run true 44 node1802 = true := by
  apply cut_sound (refs := [point1800, point1801])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1800
    · exact pass1801
  · decide +kernel

private def node1803 : Node := ⟨[283, 751, 1151, 8191, 18793, 31231, 131071],[],39615064045355615583942465853,96,131072⟩
private def point1803 : ℕ × Node := (43,node1803)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1803 : run true 43 node1803 = true := by decide +kernel

private def node1804 : Node := ⟨[61, 283, 751, 1151, 8191, 9397],[],295182636397184681557,69,9398⟩
private def point1804 : ℕ × Node := (46,node1804)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1804 : run true 46 node1804 = true := by
  apply cut_sound (refs := [point1802, point1803])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1802
    · exact pass1803
  · decide +kernel

private def node1805 : Node := ⟨[37, 61, 127, 283, 751, 1151],[],18020635382160709,55,1152⟩
private def point1805 : ℕ × Node := (48,node1805)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1805 : run true 48 node1805 = true := by
  apply cut_sound (refs := [point1644, point1665, point1667, point1777, point1798, point1804])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass1644
    · exact pass1665
    · exact pass1667
    · exact pass1777
    · exact pass1798
    · exact pass1804
  · decide +kernel

private def node1806 : Node := ⟨[1951, 2663, 6007, 8191, 71881],[],4722481087870192922377,73,71882⟩
private def point1806 : ℕ × Node := (44,node1806)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1806 : run true 44 node1806 = true := by decide +kernel

private def node1807 : Node := ⟨[127, 283, 6007, 10651, 15607],[],9223393274213307863,64,15608⟩
private def point1807 : ℕ × Node := (44,node1807)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1807 : run true 44 node1807 = true := by decide +kernel

private def node1808 : Node := ⟨[127, 283, 751, 1951, 2663, 8191],[],295208310024915691021,69,8192⟩
private def point1808 : ℕ × Node := (46,node1808)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1808 : run true 46 node1808 = true := by decide +kernel

private def node1809 : Node := ⟨[37, 127, 283, 1951, 6007, 8191],[2],295270011245714003127,69,8192⟩
private def point1809 : ℕ × Node := (46,node1809)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1809 : run true 46 node1809 = true := by decide +kernel

private def node1810 : Node := ⟨[37, 127, 283, 751, 1951],[2],4506762995475921,53,1952⟩
private def point1810 : ℕ × Node := (48,node1810)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1810 : run true 48 node1810 = true := by
  apply cut_sound (refs := [point1806, point1807, point1808, point1809])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1806
    · exact pass1807
    · exact pass1808
    · exact pass1809
  · decide +kernel

private def node1811 : Node := ⟨[37, 61, 127, 283, 751],[2],140908530355731,48,752⟩
private def point1811 : ℕ × Node := (49,node1811)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1811 : run true 49 node1811 = true := by
  apply cut_sound (refs := [point1643, point1805, point1810])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass1643
    · exact pass1805
    · exact pass1810
  · decide +kernel

private def node1812 : Node := ⟨[37, 47, 61, 71, 127],[2],2212417675359,42,128⟩
private def point1812 : ℕ × Node := (51,node1812)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1812 : run true 51 node1812 = true := by
  apply cut_sound (refs := [point1577, point1811])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1577
    · exact pass1811
  · decide +kernel

private def node1813 : Node := ⟨[37, 31, 47, 71],[2],8853097707,34,72⟩
private def point1813 : ℕ × Node := (53,node1813)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1813 : run true 53 node1813 = true := by decide +kernel

private def node1814 : Node := ⟨[61, 71, 73, 127],[2, 1],278619592239,39,128⟩
private def point1814 : ℕ × Node := (51,node1814)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1814 : run true 51 node1814 = true := by decide +kernel

private def node1815 : Node := ⟨[37, 31],[2, 2, 1],71631297,27,32⟩
private def point1815 : ℕ × Node := (55,node1815)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1815 : run true 55 node1815 = true := by
  apply cut_sound (refs := [point1574, point1812, point1813, point1814])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass1574
    · exact pass1812
    · exact pass1813
    · exact pass1814
  · decide +kernel

private def node1816 : Node := ⟨[37],[2, 2, 1],2310687,22,4⟩
private def point1816 : ℕ × Node := (56,node1816)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1816 : run true 56 node1816 = true := by
  apply cut_sound (refs := [point1523, point1815])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass1523
    · exact pass1815
  · decide +kernel

theorem certified : run true 56 (start true [2, 2, 1]) = true := pass1816
#print axioms certified
end OMA.ElevenPiecesPresent221
