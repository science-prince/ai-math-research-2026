import WiderRaw23869SharedV4
namespace WiderRaw23869PrimesLargeV4
open WiderStrippedRawAPGateV3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t347821_2 : Trial 347821 2 130 :=
  trialSound (p:=347821) (lo:=2) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t347821_130 : Trial 347821 130 258 :=
  trialSound (p:=347821) (lo:=130) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t347821_258 : Trial 347821 258 386 :=
  trialSound (p:=347821) (lo:=258) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t347821_386 : Trial 347821 386 514 :=
  trialSound (p:=347821) (lo:=386) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t347821_514 : Trial 347821 514 590 :=
  trialSound (p:=347821) (lo:=514) (len:=76) (by decide +kernel)
theorem p347821 : (347821:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 347821<590*590)
    (joinTrial (joinTrial t347821_2 t347821_130) (joinTrial t347821_258 (joinTrial t347821_386 t347821_514)))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_2 : Trial 1288981 2 130 :=
  trialSound (p:=1288981) (lo:=2) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_130 : Trial 1288981 130 258 :=
  trialSound (p:=1288981) (lo:=130) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_258 : Trial 1288981 258 386 :=
  trialSound (p:=1288981) (lo:=258) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_386 : Trial 1288981 386 514 :=
  trialSound (p:=1288981) (lo:=386) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_514 : Trial 1288981 514 642 :=
  trialSound (p:=1288981) (lo:=514) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_642 : Trial 1288981 642 770 :=
  trialSound (p:=1288981) (lo:=642) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_770 : Trial 1288981 770 898 :=
  trialSound (p:=1288981) (lo:=770) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_898 : Trial 1288981 898 1026 :=
  trialSound (p:=1288981) (lo:=898) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t1288981_1026 : Trial 1288981 1026 1136 :=
  trialSound (p:=1288981) (lo:=1026) (len:=110) (by decide +kernel)
theorem p1288981 : (1288981:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 1288981<1136*1136)
    (joinTrial (joinTrial (joinTrial t1288981_2 t1288981_130) (joinTrial t1288981_258 t1288981_386)) (joinTrial (joinTrial t1288981_514 t1288981_642) (joinTrial t1288981_770 (joinTrial t1288981_898 t1288981_1026))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2 : Trial 20910121 2 130 :=
  trialSound (p:=20910121) (lo:=2) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_130 : Trial 20910121 130 258 :=
  trialSound (p:=20910121) (lo:=130) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_258 : Trial 20910121 258 386 :=
  trialSound (p:=20910121) (lo:=258) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_386 : Trial 20910121 386 514 :=
  trialSound (p:=20910121) (lo:=386) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_514 : Trial 20910121 514 642 :=
  trialSound (p:=20910121) (lo:=514) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_642 : Trial 20910121 642 770 :=
  trialSound (p:=20910121) (lo:=642) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_770 : Trial 20910121 770 898 :=
  trialSound (p:=20910121) (lo:=770) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_898 : Trial 20910121 898 1026 :=
  trialSound (p:=20910121) (lo:=898) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1026 : Trial 20910121 1026 1154 :=
  trialSound (p:=20910121) (lo:=1026) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1154 : Trial 20910121 1154 1282 :=
  trialSound (p:=20910121) (lo:=1154) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1282 : Trial 20910121 1282 1410 :=
  trialSound (p:=20910121) (lo:=1282) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1410 : Trial 20910121 1410 1538 :=
  trialSound (p:=20910121) (lo:=1410) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1538 : Trial 20910121 1538 1666 :=
  trialSound (p:=20910121) (lo:=1538) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1666 : Trial 20910121 1666 1794 :=
  trialSound (p:=20910121) (lo:=1666) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1794 : Trial 20910121 1794 1922 :=
  trialSound (p:=20910121) (lo:=1794) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_1922 : Trial 20910121 1922 2050 :=
  trialSound (p:=20910121) (lo:=1922) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2050 : Trial 20910121 2050 2178 :=
  trialSound (p:=20910121) (lo:=2050) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2178 : Trial 20910121 2178 2306 :=
  trialSound (p:=20910121) (lo:=2178) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2306 : Trial 20910121 2306 2434 :=
  trialSound (p:=20910121) (lo:=2306) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2434 : Trial 20910121 2434 2562 :=
  trialSound (p:=20910121) (lo:=2434) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2562 : Trial 20910121 2562 2690 :=
  trialSound (p:=20910121) (lo:=2562) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2690 : Trial 20910121 2690 2818 :=
  trialSound (p:=20910121) (lo:=2690) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2818 : Trial 20910121 2818 2946 :=
  trialSound (p:=20910121) (lo:=2818) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_2946 : Trial 20910121 2946 3074 :=
  trialSound (p:=20910121) (lo:=2946) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3074 : Trial 20910121 3074 3202 :=
  trialSound (p:=20910121) (lo:=3074) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3202 : Trial 20910121 3202 3330 :=
  trialSound (p:=20910121) (lo:=3202) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3330 : Trial 20910121 3330 3458 :=
  trialSound (p:=20910121) (lo:=3330) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3458 : Trial 20910121 3458 3586 :=
  trialSound (p:=20910121) (lo:=3458) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3586 : Trial 20910121 3586 3714 :=
  trialSound (p:=20910121) (lo:=3586) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3714 : Trial 20910121 3714 3842 :=
  trialSound (p:=20910121) (lo:=3714) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3842 : Trial 20910121 3842 3970 :=
  trialSound (p:=20910121) (lo:=3842) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_3970 : Trial 20910121 3970 4098 :=
  trialSound (p:=20910121) (lo:=3970) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_4098 : Trial 20910121 4098 4226 :=
  trialSound (p:=20910121) (lo:=4098) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_4226 : Trial 20910121 4226 4354 :=
  trialSound (p:=20910121) (lo:=4226) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_4354 : Trial 20910121 4354 4482 :=
  trialSound (p:=20910121) (lo:=4354) (len:=128) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem t20910121_4482 : Trial 20910121 4482 4573 :=
  trialSound (p:=20910121) (lo:=4482) (len:=91) (by decide +kernel)
theorem p20910121 : (20910121:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 20910121<4573*4573)
    (joinTrial (joinTrial (joinTrial (joinTrial (joinTrial t20910121_2 t20910121_130) (joinTrial t20910121_258 t20910121_386)) (joinTrial (joinTrial t20910121_514 t20910121_642) (joinTrial t20910121_770 (joinTrial t20910121_898 t20910121_1026)))) (joinTrial (joinTrial (joinTrial t20910121_1154 t20910121_1282) (joinTrial t20910121_1410 t20910121_1538)) (joinTrial (joinTrial t20910121_1666 t20910121_1794) (joinTrial t20910121_1922 (joinTrial t20910121_2050 t20910121_2178))))) (joinTrial (joinTrial (joinTrial (joinTrial t20910121_2306 t20910121_2434) (joinTrial t20910121_2562 t20910121_2690)) (joinTrial (joinTrial t20910121_2818 t20910121_2946) (joinTrial t20910121_3074 (joinTrial t20910121_3202 t20910121_3330)))) (joinTrial (joinTrial (joinTrial t20910121_3458 t20910121_3586) (joinTrial t20910121_3714 t20910121_3842)) (joinTrial (joinTrial t20910121_3970 t20910121_4098) (joinTrial t20910121_4226 (joinTrial t20910121_4354 t20910121_4482))))))
#print axioms p347821
#print axioms p1288981
#print axioms p20910121
end WiderRaw23869PrimesLargeV4
