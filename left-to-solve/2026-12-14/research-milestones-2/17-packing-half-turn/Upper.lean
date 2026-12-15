import Init
/- A wholly integer certificate: divide the following points by 10^13. -/
namespace C2
abbrev Pt := Int × Int
def half : List Pt :=
  [(36486915018368,0),
   (47225907943625,16872285884019),
   (26111865609115,17130532684537),
   (36876630804033,33986387165966),
   (20662190836844,45695013752856),
   (9897425641926,28839159271428),
   (276543658798,11305231306835),
   (1161466006026,50135929319887),
   (-10099053418806,28463892467016),
   (-18523987936307,46602814110174),
   (-35263234399973,35657603841319),
   (-26838299882472,17518682198161),
   (-46835718072121,17926960833356),
   (-16490983625987,403395280055)]
def points := half ++ half.map (fun p => (-p.1, -p.2))

set_option maxHeartbeats 1500000 in
theorem upper : points.length = 28 ∧
    (∀ p ∈ points, p.1*p.1+p.2*p.2 < 50149380974000^2) ∧
    points.Pairwise (fun p q => 4*10000000000000^2 <
      (p.1-q.1)*(p.1-q.1)+(p.2-q.2)*(p.2-q.2)) := by
  decide +kernel

/-- Squared midpoint tolerances and squared pair separation can be encoded
    with an arbitrary common positive denominator s. -/
theorem midpointScale (s m v : Nat) (hs : 0 < s)
    (hp : 4*s ≤ m+v) (hm : 400^2*m ≤ 61^2*s) :
    4*25000^2*s < 25073^2*v := by
  omega
#print axioms upper
#print axioms midpointScale
end C2
