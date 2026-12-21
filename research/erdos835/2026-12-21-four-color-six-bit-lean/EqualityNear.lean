import Std
namespace EqualityNear
def table : Array (Array Nat) := #[
 #[0,9345,33048,6180,16920,0], #[33060,0,10305,0,5250,8520],
 #[6273,33300,0,16680,0,6180], #[9240,0,5250,0,33300,24585],
 #[6210,16680,0,10305,0,33810], #[0,4740,9240,36870,18465,0]]
def range6 := List.range 6
def packed (x i j : Nat) : Nat :=
  ((range6.filter (fun l => l != i && l != j)).foldl
    (fun (p,n) l => (p + ((x / 2^l) % 2)*2^n,n+1)) (0,0)).1
def arc (x i j : Nat) : Bool :=
  i != j && (((table[i]!)[j]! / 2^(packed x i j)) % 2 == 1)
def p (x i : Nat) : Nat := (range6.find? (arc x i)).getD 6
theorem rowsCols : (List.range 64).all (fun x =>
    range6.all (fun i => (range6.filter (arc x i)).length == 1) &&
    range6.all (fun j => (range6.filter (fun i => arc x i j)).length == 1)) = true := by decide
theorem antipodalDisjoint :
    (List.range 64).all (fun x => range6.all (fun i => p x i != p (63-x) i)) = true := by decide
theorem flipAgreement : (List.range 64).all (fun x =>
    range6.all (fun i => range6.all (fun l =>
      (p x i == p (x ^^^ (2^l)) i) == (l == i || l == p x i)))) = true := by decide
#print axioms rowsCols
#print axioms antipodalDisjoint
#print axioms flipAgreement
end EqualityNear
