import WiderRaw23869SharedV4
namespace WiderRaw23869PrimesSmallV4
open WiderStrippedRawAPGateV3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p5 : (5:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 5<3*3)
    (trialSound (p:=5) (lo:=2) (len:=1) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p11 : (11:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 11<4*4)
    (trialSound (p:=11) (lo:=2) (len:=2) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p13 : (13:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 13<4*4)
    (trialSound (p:=13) (lo:=2) (len:=2) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p29 : (29:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 29<6*6)
    (trialSound (p:=29) (lo:=2) (len:=4) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p71 : (71:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 71<9*9)
    (trialSound (p:=71) (lo:=2) (len:=7) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p89 : (89:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 89<10*10)
    (trialSound (p:=89) (lo:=2) (len:=8) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p199 : (199:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 199<15*15)
    (trialSound (p:=199) (lo:=2) (len:=13) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p311 : (311:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 311<18*18)
    (trialSound (p:=311) (lo:=2) (len:=16) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p331 : (331:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 331<19*19)
    (trialSound (p:=331) (lo:=2) (len:=17) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p433 : (433:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 433<21*21)
    (trialSound (p:=433) (lo:=2) (len:=19) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p557 : (557:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 557<24*24)
    (trialSound (p:=557) (lo:=2) (len:=22) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p661 : (661:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 661<26*26)
    (trialSound (p:=661) (lo:=2) (len:=24) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p911 : (911:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 911<31*31)
    (trialSound (p:=911) (lo:=2) (len:=29) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p2417 : (2417:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 2417<50*50)
    (trialSound (p:=2417) (lo:=2) (len:=48) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p2729 : (2729:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 2729<53*53)
    (trialSound (p:=2729) (lo:=2) (len:=51) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p3851 : (3851:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 3851<63*63)
    (trialSound (p:=3851) (lo:=2) (len:=61) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p8681 : (8681:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 8681<94*94)
    (trialSound (p:=8681) (lo:=2) (len:=92) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p12959 : (12959:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 12959<114*114)
    (trialSound (p:=12959) (lo:=2) (len:=112) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p18229 : (18229:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 18229<136*136)
    (trialSound (p:=18229) (lo:=2) (len:=134) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p21701 : (21701:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 21701<148*148)
    (trialSound (p:=21701) (lo:=2) (len:=146) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p39161 : (39161:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 39161<198*198)
    (trialSound (p:=39161) (lo:=2) (len:=196) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p44269 : (44269:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 44269<211*211)
    (trialSound (p:=44269) (lo:=2) (len:=209) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p47741 : (47741:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 47741<219*219)
    (trialSound (p:=47741) (lo:=2) (len:=217) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p67271 : (67271:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 67271<260*260)
    (trialSound (p:=67271) (lo:=2) (len:=258) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p109121 : (109121:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 109121<331*331)
    (trialSound (p:=109121) (lo:=2) (len:=329) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p141961 : (141961:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 141961<377*377)
    (trialSound (p:=141961) (lo:=2) (len:=375) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p229769 : (229769:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 229769<480*480)
    (trialSound (p:=229769) (lo:=2) (len:=478) (by decide +kernel))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem p47737 : (47737:Nat).Prime :=
  primeFromTrials (by decide) (by decide : 47737<219*219)
    (trialSound (p:=47737) (lo:=2) (len:=217) (by decide +kernel))
#print axioms p5
#print axioms p11
#print axioms p13
#print axioms p29
#print axioms p71
#print axioms p89
#print axioms p199
#print axioms p311
#print axioms p331
#print axioms p433
#print axioms p557
#print axioms p661
#print axioms p911
#print axioms p2417
#print axioms p2729
#print axioms p3851
#print axioms p8681
#print axioms p12959
#print axioms p18229
#print axioms p21701
#print axioms p39161
#print axioms p44269
#print axioms p47741
#print axioms p67271
#print axioms p109121
#print axioms p141961
#print axioms p229769
#print axioms p47737
end WiderRaw23869PrimesSmallV4
