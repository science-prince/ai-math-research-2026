import Lean
set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
namespace A023393Stress
abbrev Pt := Int × Int
def coord (i : Nat) : Pt :=
  let p := (#[(4103877519,-2876366170),(4932957107,-903079382),(4893590910,1096533716),(4075907745,2921745068),(2609958671,4282258040),(728900292,4961685455),(-1268088388,4851965584),(2056507091,-3013923640),(2959776796,-1229517275),(2920410599,770095823),(1824349848,2443013354),(-56708531,3122440769),(918257679,660038532),(-962800700,1339465946)]:Array Pt)[i%14]!
  if i<14 then p else (-p.1,-p.2)
def edges : List (Nat × Nat × Int) :=
  [(1,2,18163464548),(1,8,52625597043),(2,3,17924680307),(2,9,4144928426),(3,4,17924680314),(4,5,24383817173),(4,10,44203127773),(5,6,9668073510),(5,11,56556528640),(6,21,15435257415),(7,8,14839736429),(7,20,15435257415),(7,27,1129040413),(8,9,7133794774),(8,27,45145596586),(9,10,7718113731),(10,11,3787117687),(10,12,39799592681),(11,13,56898292601),(12,13,20173886863),(12,27,42344673087),(13,21,1129040413),(13,22,45145596586),(13,26,42344673087),(15,16,18163464548),(15,22,52625597043),(16,17,17924680307),(16,23,4144928426),(17,18,17924680314),(18,19,24383817173),(18,24,44203127773),(19,20,9668073510),(19,25,56556528640),(21,22,14839736429),(22,23,7133794774),(23,24,7718113731),(24,25,3787117687),(24,26,39799592681),(25,27,56898292601),(26,27,20173886863)]
def rim : List (Nat × Int) :=
  [(1,21195160670),(2,4520274451),(3,2850888663),(4,20811472183),(5,24517698574),(6,5628620050),(15,21195160670),(16,4520274451),(17,2850888663),(18,20811472183),(19,24517698574),(20,5628620050)]
def cycles : List (List Nat × Int) :=
  [([7,8,27],1129030413),([13,21,22],1129030413),([2,3,4,10,9],4144918426),([8,9,10,12,27],3573175304),([13,22,23,24,26],7133784774),([16,17,18,24,23],584308956)]
def idx := List.range 28
def norm (p : Pt) : Int := p.1*p.1+p.2*p.2
def sqDist (p q : Pt) : Int := norm (p.1-q.1,p.2-q.2)
def coord1 (i : Nat) (b : Bool) : Int := if b then (coord i).1 else (coord i).2
def sum (v : List Int) : Int := v.foldl (· + ·) 0
def boundary (i : Nat) : Int := sum (rim.map (fun (j,w) => if i==j then w else 0))
def deg (i : Nat) : Int := sum (edges.map (fun (a,b,w) => if i==a || i==b then w else 0))
def gradient (i : Nat) (b : Bool) : Int :=
  sum (edges.map (fun (u,v,w) => if i==u then w*(coord1 u b - coord1 v b)
    else if i==v then w*(coord1 v b - coord1 u b) else 0))
    - boundary i * coord1 i b
def totalGrad : Int := sum (idx.map (fun i => (gradient i true).natAbs + (gradient i false).natAbs))
def margin : Int :=
  (4*sum (edges.map (fun (_,_,w)=> w)) -25*sum (rim.map (fun (_,w)=>w)))*1000000000000000000
    -sum (edges.map (fun (i,j,w) => w*sqDist (coord i) (coord j)))
    +sum (rim.map (fun (i,w) => w*norm (coord i)))
def cycleGain (i : Nat) : Int :=
  sum (cycles.map (fun (V,w) => if V.contains i then (if V.length==3 then 1000 else 381)*w else 0))
def coef : Int := sum (idx.map (fun i => max 0 (1000*(2*deg i - boundary i) - cycleGain i)))
theorem stress_gap :
    margin*1000000000000000 >
      2*79080*totalGrad*1000000000000000000 + 79080*79080*coef*1000000000000000000 := by
  decide
#print axioms A023393Stress.stress_gap
end A023393Stress
