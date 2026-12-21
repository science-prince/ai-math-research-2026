import Std
namespace SteinerR43

def weight (x : Nat) : Nat := ((List.range 45).filter fun j => x.testBit j).length

def checkOne (a e : Nat) (B : List Nat) : Bool :=
  B.length == 9 &&
  (B.all fun b => weight b == 9 && b &&& a == a && weight (b &&& e) == 4) &&
  (B.foldl (fun n b => n ||| (b &&& e)) 0 == e) && weight e == 36

def rows : List (Nat × Nat × List Nat) :=
  [(12213813248, 35115786829823, [8808306837510,287209160704,1111725445280,12218548736,12214239296,12222268424,19803423113473,4478982946816,699408588816]),
   (12482248704, 35115786829823, [562239180800,13206655337472,356079648832,12482904336,12549390341,149937979432,1111995981826,17604668555904,2211518089216]),
   (6253472382976, 68719476735, [6253480775840,6253472391196,6253477232642,6253608732672,6271189450752,6262129443328,6255888303105,6257784127808,6288940466176]),
   (6390911336448, 68719476735, [6390953345028,6390978707496,6391448340992,6391313997952,6408095416321,6425271080192,6399503892544,6397354868736,6392001855506])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem four_exterior_partitions :
    rows.length = 4 ∧ (rows.all fun r => checkOne r.1 r.2.1 r.2.2) = true := by decide

theorem spill_saturation {s : Nat} (h : s ≤ 1) (hs : 9 ≤ 8 + s) : s = 1 := by omega

theorem two_spill_contact {a b c : Nat} (ha : a ≤ 2) (hb : b ≤ 2)
    (hc : c ≤ 2) (h : 6 ≤ a+b+c) : a = 2 ∧ b = 2 ∧ c = 2 := by omega

theorem witness_arithmetic :
    413 + 4 * 9 * 27 = 1385 ∧ 1385 + 5 * 27 = 1520 ∧
    1520 * 84 = 127680 ∧ 1520 + 4 * 27 = 1628 ∧ 1628 * 84 = 136752 ∧
    972 = 27 * 36 ∧ 540 = 5 * 108 ∧ 432 = 4 * 108 := by decide

#print axioms SteinerR43.four_exterior_partitions
#print axioms SteinerR43.spill_saturation
#print axioms SteinerR43.two_spill_contact
#print axioms SteinerR43.witness_arithmetic
end SteinerR43
