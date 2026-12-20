import Std
namespace ZeroCornerLift

def residues (p : Nat) : List Nat := ((List.range p).map (fun x => x*x%p)).eraseDups
def boundary (a d e : Nat) : List Nat := [a,a+d,a+e,a+d+e]
def core (a b d e : Nat) : List Nat :=
  [a+b,a+b+d,a+b+2*d,a+b+e,a+b+d+e,a+b+2*d+e,
    a+b+2*e,a+b+d+2*e,a+b+2*d+2*e]
def ok (p : Nat) (r : List Nat) (v : List Nat) : Bool :=
  v.all (fun z => r.contains (z%p))
def zeros (p : Nat) (v : List Nat) : Bool :=
  v.any (fun z => z%p == 0)
def check (p nr : Nat) (zeroRequired : Bool) : Bool :=
  let r := residues p
  [1,nr].all (fun d =>
    (List.range p).all (fun e =>
      let good := r.filter (fun a => ok p r (boundary a d e))
      good.all (fun a => good.all (fun b =>
        let c := core a b d e
        !(ok p r c) ||
          (e == 0 && (!zeroRequired || zeros p (boundary a d e ++ boundary b d e ++ c)))))))

def normalization (p nr : Nat) : Bool :=
  let r := residues p
  (List.range p).all (fun d =>
    d == 0 || r.contains d || r.any (fun q => (nr*q)%p == d))
  && !(r.contains nr)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
theorem table5 : normalization 5 2 = true ∧ check 5 2 true = true := by decide
theorem table7 : normalization 7 3 = true ∧ check 7 3 true = true := by decide
theorem table11 : normalization 11 2 = true ∧ check 11 2 true = true := by decide
theorem table13 : normalization 13 2 = true ∧ check 13 2 true = true := by decide
theorem table19 : normalization 19 2 = true ∧ check 19 2 true = true := by decide
theorem table31 : normalization 31 3 = true ∧ check 31 3 false = true := by decide
theorem table43 : normalization 43 2 = true ∧ check 43 2 false = true := by decide
theorem table59 : normalization 59 2 = true ∧ check 59 2 false = true := by decide

-- The bare 3×3 square lattice does not give the p=43 or p=59 gap exclusion.
theorem bare43 : ok 43 (residues 43) (core 13 0 1 1) = true := by decide
theorem bare59 : ok 59 (residues 59) (core 25 0 1 1) = true := by decide

def check17 : Bool :=
  let r := residues 17
  [1,3].all (fun d =>
    (List.range 17).all (fun e =>
      let good := r.filter (fun a => ok 17 r (boundary a d e))
      good.all (fun a => good.all (fun b =>
        if e == 0 || !(ok 17 r (core a b d e)) then true else
        let z := a+b
        (e==d && [z+2*d,z+d+e,z+2*e].all (fun t => t%17==0)) ||
        (d+e==17 && [z,z+d+e,z+2*d+2*e].all (fun t => t%17==0))))))
theorem table17 : normalization 17 3 = true ∧ check17 = true := by decide

def productBound : Nat := 144^2 * (5*7*11*13*19)^2 * (31*43*59)
theorem product_value : productBound = 14747639427653932800 := by decide
theorem max_gap_floor : 3840265541^2 < productBound := by decide
theorem replay_height_floor : 632455^2 < 2*200000000000 := by decide

#print axioms table5
#print axioms table7
#print axioms table11
#print axioms table13
#print axioms table17
#print axioms table19
#print axioms table31
#print axioms table43
#print axioms table59
#print axioms bare43
#print axioms bare59
#print axioms product_value
#print axioms max_gap_floor
#print axioms replay_height_floor
end ZeroCornerLift
