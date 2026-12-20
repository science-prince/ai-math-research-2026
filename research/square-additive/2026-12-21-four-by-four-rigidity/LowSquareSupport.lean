import Std
namespace LowSquareSupport

def checkTriples (n : Nat) (test : Nat → Nat → Nat → Bool) : Bool :=
  (List.range n).all fun a =>
    (List.range n).all fun b => (List.range n).all fun c => test a b c
def sq (a m : Nat) : Nat := (a*a)%m

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oddEven16 :
    checkTriples 16 (fun a b c =>
      if a%2=0 ∧ b%2=1 ∧ (a*a+b*b)%16=sq c 16 then decide (a%4=0) else true)=true := by decide

theorem noTwoUnits3 :
    checkTriples 3 (fun a b c =>
      decide (¬(a%3 ≠ 0 ∧ b%3 ≠ 0 ∧ (a*a+b*b)%3=sq c 3)))=true := by decide

theorem noTwoOdd4 :
    checkTriples 4 (fun a b c =>
      decide (¬(a%2=1 ∧ b%2=1 ∧ (a*a+b*b)%4=sq c 4)))=true := by decide

theorem noInertUnit5 :
    (List.range 5).all (fun u => (List.range 5).all fun w =>
      decide (2*(u*u)%5 = sq w 5 → u=0 ∧ w=0)) = true := by decide

theorem compatibleDiff144 (d : Nat) (h16 : 16 ∣ d) (h9 : 9 ∣ d) :
    144 ∣ d := by
  rcases h16 with ⟨a,rfl⟩
  rcases h9 with ⟨b,h⟩
  exact ⟨a/9,by omega⟩

#print axioms oddEven16
#print axioms noTwoUnits3
#print axioms noTwoOdd4
#print axioms noInertUnit5
#print axioms compatibleDiff144
end LowSquareSupport