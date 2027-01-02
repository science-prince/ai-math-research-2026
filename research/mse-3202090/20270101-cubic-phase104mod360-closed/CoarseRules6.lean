import CoarseInputs
import CoarseMarks
namespace CubicPhase104mod360
open CubicSevenFinePhases CubicOneWholePhase
set_option maxRecDepth 30000
set_option maxHeartbeats 21000000
def decisions30 : List Decision360 := [.direct 18 1 ,.direct 14 1 ,.direct 2 1 ,.direct 40 1 ,.factor 383 ,.factor 5417 ,.factor 2399 ,.factor 839 ,.direct 32 1 ,.direct 78 1 ,.factor 283 ,.factor 347 ,.factor 809 ,.factor 1289 ,.direct 102 1 ,.factor 2749 ,.direct 26 1 ,.direct 10 1 ,.factor 593 ,.factor 503 ,.factor 13441 ,.factor 367 ,.direct 93 2 ,.direct 24 1 ,.factor 181 ,.factor 199 ,.factor 7907 ,.factor 263 ,.factor 479 ,.factor 607 ,.direct 35 2 ,.direct 23 1 ,.factor 677 ,.factor 337 ,.factor 11987 ,.factor 971 ,.direct 12 1 ,.factor 863 ,.direct 9 1 ,.direct 141 1 ,.factor 313 ,.factor 367 ,.factor 6101 ,.direct 5 1 ,.direct 42 1 ,.factor 547 ,.direct 127 1 ,.factor 349 ,.direct 131 1 ,.factor 12409 ,.direct 21 1 ,.direct 10 1 ,.factor 491 ,.direct 42 1 ,.direct 8 1 ,.factor 1483 ,.direct 18 1 ,.direct 21 1 ,.factor 457 ,.direct 37 1 ,.factor 337 ,.direct 58 1 ,.factor 3863 ,.direct 95 1]
theorem good30 : checked360 2944 104 marks104 keys30 decisions30=true := by decide +kernel
def batch30 : CheckedCoarse 2944 104 := pack360 2944 104 marks104 keys30 decisions30 good30
#print axioms good30
def decisions31 : List Decision360 := [.factor 491 ,.factor 1289 ,.direct 154 1 ,.factor 1627 ,.factor 5059 ,.direct 49 1 ,.factor 1279 ,.direct 106 1 ,.direct 18 1 ,.factor 1861 ,.direct 3 1 ,.factor 761 ,.factor 13313 ,.factor 613 ,.direct 149 1 ,.factor 449 ,.direct 20 1 ,.refine7 #[.period 1 1,.period 1 1,.period 7 1,.period 0 1,.period 1 1,.period 0 1,.period 3 1] ,.direct 60 2 ,.direct 78 1 ,.factor 593 ,.factor 167 ,.factor 5783 ,.factor 2111 ,.direct 12 1 ,.direct 55 1 ,.direct 5 1 ,.direct 0 1 ,.factor 10223 ,.factor 2221 ,.direct 98 1 ,.direct 4 1 ,.factor 271 ,.direct 12 1 ,.direct 9 1 ,.direct 14 3 ,.factor 3307 ,.factor 163 ,.direct 46 2 ,.factor 433 ,.factor 2473 ,.factor 1993 ,.direct 148 1 ,.direct 156 1 ,.factor 479 ,.direct 155 1 ,.direct 14 1 ,.direct 80 1 ,.direct 7 1 ,.direct 12 1 ,.factor 3373 ,.factor 577 ,.direct 3 1 ,.factor 11527 ,.factor 229 ,.factor 179 ,.direct 60 2 ,.factor 509 ,.direct 2 1 ,.direct 5 1 ,.direct 60 1 ,.factor 1993 ,.factor 349 ,.direct 3 1]
theorem good31 : checked360 2944 104 marks104 keys31 decisions31=true := by decide +kernel
def batch31 : CheckedCoarse 2944 104 := pack360 2944 104 marks104 keys31 decisions31 good31
#print axioms good31
def decisions32 : List Decision360 := [.direct 14 1 ,.factor 443 ,.factor 1987 ,.factor 4079 ,.factor 569 ,.direct 27 1 ,.direct 12 1 ,.direct 1 1 ,.factor 881 ,.factor 2371 ,.factor 179 ,.direct 34 1 ,.direct 20 1 ,.direct 52 1 ,.direct 3 1 ,.direct 111 3 ,.factor 937 ,.factor 2113 ,.direct 1 1 ,.direct 136 1 ,.factor 4177 ,.factor 491 ,.direct 66 1 ,.direct 127 1 ,.direct 138 1 ,.factor 179 ,.factor 521 ,.direct 1 1 ,.direct 14 3 ,.factor 331 ,.direct 18 1 ,.direct 18 1 ,.factor 2141 ,.direct 12 1 ,.direct 6 1 ,.direct 125 1 ,.factor 9533 ,.factor 163 ,.factor 8513 ,.direct 35 2 ,.factor 6571 ,.factor 293 ,.factor 347 ,.direct 5 1 ,.direct 53 1 ,.factor 5419 ,.factor 173 ,.factor 401 ,.direct 116 1 ,.direct 112 1 ,.factor 3089 ,.factor 5119 ,.factor 173 ,.factor 277 ,.direct 9 1 ,.direct 150 1 ,.direct 5 1 ,.factor 1499 ,.factor 1451 ,.direct 27 1 ,.factor 4229 ,.factor 283 ,.direct 10 1 ,.factor 571]
theorem good32 : checked360 2944 104 marks104 keys32 decisions32=true := by decide +kernel
def batch32 : CheckedCoarse 2944 104 := pack360 2944 104 marks104 keys32 decisions32 good32
#print axioms good32
def decisions33 : List Decision360 := [.factor 173 ,.direct 3 1 ,.factor 823 ,.factor 167 ,.direct 5 1 ,.factor 5477 ,.direct 7 1 ,.factor 271 ,.factor 233 ,.factor 659 ,.factor 1783 ,.factor 1087 ,.direct 29 1 ,.factor 1019 ,.direct 1 1 ,.factor 163 ,.direct 20 1 ,.direct 5 1 ,.direct 12 1 ,.direct 12 1 ,.factor 173 ,.factor 383 ,.factor 1877 ,.refine7 #[.period 45 1,.period 1 1,.period 3 1,.period 93 1,.period 1 1,.period 21 1,.period 40 3] ,.factor 8291 ,.direct 27 2 ,.factor 8863 ,.factor 8053 ,.factor 193 ,.factor 983 ,.direct 3 1 ,.direct 26 1 ,.direct 0 1 ,.direct 23 1 ,.direct 11 1 ,.direct 0 1 ,.factor 1583 ,.factor 181 ,.factor 3119 ,.factor 281 ,.direct 9 1 ,.factor 5483 ,.factor 2357 ,.factor 367 ,.direct 8 1 ,.direct 9 1 ,.direct 43 1 ,.direct 5 1 ,.factor 5813 ,.factor 181 ,.factor 167 ,.direct 14 1 ,.factor 1733 ,.direct 18 1 ,.factor 241 ,.factor 269 ,.direct 29 1 ,.factor 223 ,.factor 5653 ,.direct 138 1 ,.direct 1 1 ,.factor 211 ,.factor 457 ,.factor 11047]
theorem good33 : checked360 2944 104 marks104 keys33 decisions33=true := by decide +kernel
def batch33 : CheckedCoarse 2944 104 := pack360 2944 104 marks104 keys33 decisions33 good33
#print axioms good33
def decisions34 : List Decision360 := [.direct 125 1]
theorem good34 : checked360 2944 104 marks104 keys34 decisions34=true := by decide +kernel
def batch34 : CheckedCoarse 2944 104 := pack360 2944 104 marks104 keys34 decisions34 good34
#print axioms good34
end CubicPhase104mod360
