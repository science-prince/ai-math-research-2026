import WiderModularStripGenericV4

namespace WiderModularStrip29204V6
open WiderResidualData WiderModularStripGenericV4

def ex : Exponents := [(3,1),(13,1),(29,1),(97,1),(281,1),(5881,1),(110557,1),
  (162709,1),(183569,1),(952111,1),(1280803,1)]
def r : Row := ⟨29204,1793133,false,
  [3,13,29,97,281,5881,110557,162709,183569,952111,1280803],
  [2,5,17,61,89,197,353,661,1181,1297,3541,7433,7789,19801,35401,75521,86461,
   109441,160481,233641,468577,474541,518101,737501,900241]⟩

def part0 : List Nat := [699686633331530968391872105100639040000, 117185449020601917433350582531875471213]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular0 : part0.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular0

def part1 : List Nat := [1136346917477773178942732284246743713203, 2926941502295236828970050966794481268381]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular1 : part1.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular1

def part2 : List Nat := [732784939506751445188797868886441727269, 30324914675758041192281132037539557679]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular2 : part2.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular2

def part3 : List Nat := [424245566722244859638729967853263291607, 2755491100416560482299846665881929404923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular3 : part3.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular3

def part4 : List Nat := [24060581762701535131589025916732266917, 106768633290740064373724085541823957261]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular4 : part4.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular4

def part5 : List Nat := [403323543826671667708586382524878143061, 971230541]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular5 : part5.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular5

def part6 : List Nat := [730060616534684409337853373219253569327]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem modular6 : part6.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by
  decide +kernel
#print axioms modular6

def allBlocks : List Nat := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6
theorem factorsExact : allBlocks.prod = WiderRankFastCutoff.q1001 * (keys ex).prod := by decide +kernel
theorem dSmall : WiderFrontRankCore.resIter (powers ex) 15 29204 = 0 := by decide +kernel
#print axioms dSmall

private theorem joinAll {p : Nat → Bool} {xs ys : List Nat}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs++ys).all p = true := by
  simp only [List.all_append,hx,hy,Bool.true_and]

theorem allGood : allBlocks.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true :=
  (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part0 (part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6) modular0
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part1 (part2 ++ part3 ++ part4 ++ part5 ++ part6) modular1
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part2 (part3 ++ part4 ++ part5 ++ part6) modular2
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part3 (part4 ++ part5 ++ part6) modular3
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part4 (part5 ++ part6) modular4
    (@joinAll (fun k => decide (smallBlock 29204 (powers ex) k)) part5 (part6) modular5
    modular6))))))

#print axioms allGood

theorem blocksGood (k : Nat) (hk : k ∈ allBlocks) :
    smallBlock 29204 (powers ex) k :=
  of_decide_eq_true ((List.all_eq_true.mp allGood) k hk)

#print axioms blocksGood

theorem exactModularData : certificate 29204 ex WiderRankFastCutoff.q1001 :=
  @splitCertificate 29204 WiderRankFastCutoff.q1001 ex allBlocks
    (by decide) factorsExact dSmall blocksGood

#print axioms exactModularData

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem primeKeys : (keys ex).all (fun p => decide p.Prime) = true := by
  decide +kernel

#print axioms primeKeys

private theorem keysPrime (p : Nat) (hp : p ∈ keys ex) : p.Prime :=
  of_decide_eq_true ((List.all_eq_true.mp primeKeys) p hp)

private theorem exBound (p : Nat×Nat) (hp : p ∈ ex) : p.2 ≤ 64 :=
  of_decide_eq_true ((List.all_eq_true.mp
    (show ex.all (fun z => decide (z.2 ≤ (64:Nat))) = true by decide)) p hp)

private theorem actualCore :
    WiderRankStripped.stripMany 64 (keys ex) (WiderRankFastCutoff.fastFib 29204) =
      (WiderRankFastCutoff.fastFib 29204) / powers ex ∧
      ((WiderRankFastCutoff.fastFib 29204) / powers ex).Coprime WiderRankFastCutoff.q1001 :=
  @certificateSound 29204 64 WiderRankFastCutoff.q1001 ex
    (by decide) (by decide) (by decide) keysPrime exBound exactModularData

theorem exactCofactor :
    WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower) =
      (WiderRankFastCutoff.fastFib r.lower) / powers ex :=
  actualCore.1

theorem exactOldSmallGate : WiderResidualBatch.smallCoprime r :=
  Eq.mpr (congrArg (fun q => q.Coprime WiderRankFastCutoff.q1001) actualCore.1) actualCore.2

#print axioms exactCofactor
#print axioms exactOldSmallGate
end WiderModularStrip29204V6
