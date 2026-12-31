import Init

/-! Closed enumeration only. Root bounds, Schur recursion soundness, and
factor-exclusion transfer to Stern polynomials are not formalized here. -/
namespace SternSmallFactor
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def schur : Nat → List Int → Bool
  | _, [] => false
  | _, [a] => a != 0
  | 0, _ => false
  | n+1, w@(_::_::_) =>
    let c := w.headD 0
    let l := w.getLastD 0
    decide (c.natAbs < l.natAbs) &&
      schur n ((List.zipWith (fun a b => l*a-c*b) w w.reverse).drop 1)

def sqfree (v : Nat) : Bool :=
  (List.range 28).all fun k => decide (v % ((k+2)*(k+2)) ≠ 0)

def quadrOK (a b : Int) : Bool :=
  let delta := b*b-4*a
  let v := 4*a+2*b+1
  decide (1<v ∧ v%3≠0) && sqfree v.natAbs &&
  (List.range 16).all (fun k => delta != (Int.ofNat k)^2) &&
  schur 2 [a,4*b,16] &&
  schur 2 [a,b+4*a,v]

def quadr : List (Int × Int) :=
  ((List.range 15).flatMap fun i =>
    let a := Int.ofNat (i+1)
    [(a,a),(a,a+2)]).filter (fun (a,b) => quadrOK a b)

theorem quadratic_list :
    quadr = [(1,1),(1,3),(2,2),(2,4),(3,3),(5,5)] := by
  decide +kernel

#print axioms quadratic_list
end SternSmallFactor
