import Std
namespace JohnsonK16
def primes : List Nat := [2,3,5,7,11,13,17,19,23,29,31]
def admissible (q r f s : Nat) : List Nat :=
  (List.range (r+1)).filter fun j => q*j ≤ s && s ≤ q*j+f
def candidates (q r : Nat) : List (Nat × Nat × Nat × List Nat) := Id.run do
  let f := 32-q*r
  let js := admissible q r f 15
  if js.length > 1 || q > 17 then return []
  if js.isEmpty then
    return if q == 2 && r == 16 then [(q,r,f,List.range 8)] else []
  let k := r-js.head!
  let c := 17-q*k
  if q % 2 == 1 && c > 0 && (admissible q r f 14).any (fun j => (r-j)%2==1) then
    return []
  return [(q,r,f,[k])]
def table : List (Nat × Nat × Nat × List Nat) :=
  primes.flatMap fun q => ((List.range (32/q)).map (·+1)).flatMap (candidates q)
theorem exact_filter_table :
    table = [(2,15,2,[8]), (2,16,0,[0,1,2,3,4,5,6,7]),
             (3,10,2,[5]), (5,6,2,[3]), (7,4,4,[2]), (17,1,15,[1])] := by
  decide
#print axioms exact_filter_table
end JohnsonK16
