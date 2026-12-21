import Std
namespace ExcessStem47
set_option maxHeartbeats 5000000

theorem low_row_range (t : Int) (h0 : 4 ≤ t) (h1 : t ≤ 39) :
    344 ≤ (47-t)*(4+t) := by
  have p := Int.mul_nonneg (show 0 ≤ t-4 by omega) (show 0 ≤ 39-t by omega)
  have e : (47-t)*(4+t)-344=(t-4)*(39-t) := by grind
  omega

theorem hall_range (B lo hi q : Int) (b : lo+hi ≤ B+1)
    (h0 : lo ≤ q) (h1 : q ≤ hi) :
    lo*(B+1-lo) ≤ q*(B+1-q) := by
  have p := Int.mul_nonneg (show 0 ≤ q-lo by omega) (show 0 ≤ B+1-q-lo by omega)
  have e : q*(B+1-q)-lo*(B+1-lo)=(q-lo)*(B+1-q-lo) := by grind
  omega

def c (n k : Nat) : Nat :=
  (List.range k).foldl (fun z i => z*(n-i)) 1 /
  ((List.range k).foldl (fun z i => z*(i+1)) 1)
def theta : Rat := (c 177 3 : Rat)/c 177 4
def phi : Rat := (c 177 2 : Rat)/c 177 4
def delta : Rat := 44 * ((c 7 2 : Rat)*c 177 3 + (c 7 3 : Rat)*c 177 2 +
    (c 7 4 : Rat)*177 + (c 7 5 : Rat)) / c 177 4
def pay2 (v : Nat) : Rat := (c v 2 : Rat)*theta
def pay3 (v : Nat) : Rat := (c v 3 : Rat)*phi
def cross (h v : Nat) : Rat := (min ((h-1)*c v 2) (h*c (v-2) 2) : Rat)*theta
def gates : List Rat :=
  [188+4*pay2 47+20*pay3 47, 228+4*(pay2 44+pay3 44),
   280+cross 4 46, 314+2*pay2 45, 326+(4/3)*pay2 46,
   235+cross 5 47, 277+(5/2)*pay2 45, 327+(5/3)*pay2 46,
   282+2*pay2 47, 323+2*pay2 46, 329+(7/4)*pay2 47,
   230+4*(pay2 44+pay3 44), 320+2*pay2 45, 276+(5/2)*pay2 45,
   322+2*pay2 46, 270+4*pay2 44, 315+(5/2)*pay2 45,
   308+4*pay2 44]
theorem benchmark_excess :
    theta=2/87 ∧ phi=2/5075 ∧ delta=934856/42775 ∧ delta<22 ∧ 44*4≤(177 : Nat) := by
  decide +kernel
theorem all_eighteen_gates :
    gates.length=18 ∧ (gates.all fun p => decide (308+delta < p))=true ∧
    gates[8]!-(308+delta) = 236882/128325 ∧
    (gates.all fun p => decide (236882/128325 ≤ p-(308+delta)))=true := by
  decide +kernel

#print axioms low_row_range
#print axioms hall_range
#print axioms benchmark_excess
#print axioms all_eighteen_gates
end ExcessStem47
