import WiderModularData29204V7

namespace WiderOldSmallGate29204V8
open WiderModularStripGenericV4 WiderModularData29204V7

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
  @directWithoutUnsplitResidue 29204 64 WiderRankFastCutoff.q1001 ex allBlocks
    (by decide) (by decide) (by decide) keysPrime exBound factorsExact dSmall blocksGood

theorem exactCofactor :
    WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower) =
      (WiderRankFastCutoff.fastFib r.lower) / powers ex :=
  actualCore.1

theorem exactOldSmallGate : WiderResidualBatch.smallCoprime r :=
  Eq.mpr (congrArg (fun q : Nat => q.Coprime WiderRankFastCutoff.q1001) actualCore.1) actualCore.2

#print axioms exactCofactor
#print axioms exactOldSmallGate
end WiderOldSmallGate29204V8
