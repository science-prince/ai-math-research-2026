import WiderHardPrime29204V9

namespace WiderOldSmallGate29204V10
open WiderModularStripGenericV4 WiderModularData29204V7

private theorem exBound (p : Nat×Nat) (hp : p ∈ ex) : p.2 ≤ 64 :=
  of_decide_eq_true ((List.all_eq_true.mp
    (show ex.all (fun z => decide (z.2 ≤ (64:Nat))) = true by decide)) p hp)

theorem exactTypedPair :
    WiderRankStripped.stripMany 64 (keys ex) (WiderRankFastCutoff.fastFib 29204) =
      (WiderRankFastCutoff.fastFib 29204) / powers ex ∧
      ((WiderRankFastCutoff.fastFib 29204) / powers ex).Coprime WiderRankFastCutoff.q1001 :=
  @directWithoutUnsplitResidue 29204 64 WiderRankFastCutoff.q1001 ex allBlocks
    (by decide) (by decide) (by decide) WiderHardPrime29204V9.keysPrime exBound factorsExact dSmall blocksGood

theorem exactCofactor :
    WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower) =
      (WiderRankFastCutoff.fastFib r.lower) / powers ex :=
  exactTypedPair.1

theorem exactOldSmallGate : WiderResidualBatch.smallCoprime r :=
  Eq.mpr (congrArg (fun q : Nat => q.Coprime WiderRankFastCutoff.q1001) exactTypedPair.1) exactTypedPair.2

#print axioms exactTypedPair
#print axioms exactCofactor
#print axioms exactOldSmallGate
end WiderOldSmallGate29204V10
