import Init

namespace Green87NumericAudit

def K : List Nat := [908,914,931,959,995,1040,1093,1152,1216,1284,1357,1433,1512,1593,1676]
def prodK (r : Nat) : Nat := (K.take r).prod
def prodD (r : Nat) : Nat := ((List.range r).map (fun j => 86+1000*j)).prod

theorem derivativeMargin (r : Fin 16) :
    50*602*66*prodK r.val*1000^r.val
      < 49*5*prodD r.val*100^(r.val+1)*(100000000-66*2^r.val) := by
  revert r
  decide

theorem geometricDenominator (r : Fin 16) : 66*2^r.val < 100000000 := by
  revert r
  decide

theorem upperFactors (j : Fin 15) :
    (K.getD j.val 0)^2 * 100 < 1000000000000 ∧
    (1000*j.val+87)^2+9070^2 < (K.getD j.val 0)^2 * 100 := by
  revert j
  decide

#print axioms derivativeMargin
#print axioms geometricDenominator
#print axioms upperFactors
end Green87NumericAudit