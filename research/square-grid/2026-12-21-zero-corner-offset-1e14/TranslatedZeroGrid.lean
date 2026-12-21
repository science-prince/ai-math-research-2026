
import Std

namespace TranslatedZeroGrid

theorem quarticSquare (m n : Int) :
    ((m*m-n*n)*(m*m-n*n) - (2*m*n)*(2*m*n)) =
      (m*m-3*n*n)*(m*m-3*n*n) - 8*(n*n)*(n*n) := by
  grind

theorem factorDiff (u v : Int) :
    v*v-u*u=(v-u)*(v+u) := by grind

theorem forwardCross (u v x y t : Int) (hv : v*v-u*u=t) (hy : y*y-x*x=t) :
    u*u+y*y = x*x+v*v ∧ x*x+v*v = u*u+x*x+t := by omega

theorem scaledDiff (u v k : Int) :
    k*v*(k*v)-k*u*(k*u)=k*k*(v*v-u*u) := by grind

theorem heightTransfer (T H u v t : Int)
    (hlt : T<t) (hpos : 0<u) (hv : v*v=u*u+t) (hvH : v*v≤H*H) :
    T < H*H := by
  have hp : 0≤u*u := Int.mul_nonneg (by omega) (by omega)
  omega

theorem mod4Side (u v w : Fin 4)
    (h : u*u+v*v=w*w) (hzero : (u.val*u.val)%4=(v.val*v.val)%4) :
    u.val%2=0 ∧ v.val%2=0 := by
  revert h hzero
  decide +revert

theorem mod3Side (u v w : Fin 3)
    (h : u*u+v*v=w*w) (hzero : (u.val*u.val)%3=(v.val*v.val)%3) :
    u.val%3=0 ∧ v.val%3=0 := by
  revert h hzero
  decide +revert


theorem fixtureLegOrders :
    (4:Nat)^2-3^2=7 ∧ 3^2+4^2=5^2 ∧
    (15:Nat)^2-8^2=161 ∧ 8^2+15^2=17^2 := by decide

theorem fixtureLift :
    (28:Nat)^2-21^2=343 ∧ 21^2+28^2=35^2 := by decide

theorem fixtureNonEdge :
    (1755:Nat)^2 < 52^2 + 1748^2 + 24521 ∧
    52^2 + 1748^2 + 24521 < (1756:Nat)^2 := by decide

#print axioms quarticSquare
#print axioms factorDiff
#print axioms forwardCross
#print axioms scaledDiff
#print axioms heightTransfer
#print axioms mod4Side
#print axioms mod3Side
#print axioms fixtureLegOrders
#print axioms fixtureLift
#print axioms fixtureNonEdge

end TranslatedZeroGrid
