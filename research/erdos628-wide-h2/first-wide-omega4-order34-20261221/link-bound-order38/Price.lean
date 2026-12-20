import Std

namespace Wide628Price

def sumCharge : List (Int × Int × Int) → Int
  | [] => 0
  | (e,_,_) :: rest => e + sumCharge rest

def sumScore : List (Int × Int × Int) → Int
  | [] => 0
  | (_,f,_) :: rest => f + sumScore rest

def sumOffset : List (Int × Int × Int) → Int
  | [] => 0
  | (_,_,m) :: rest => m + sumOffset rest

def certified : List (Int × Int × Int) → Prop
  | [] => True
  | (e,f,m) :: rest => f ≤ 8*e+m ∧ certified rest

theorem combined (xs : List (Int × Int × Int)) (h : certified xs) :
    sumScore xs ≤ 8*sumCharge xs+sumOffset xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨e,f,m⟩
    simp only [certified] at h
    have H := ih h.2
    have K := h.1
    simp only [sumScore,sumCharge,sumOffset]
    omega

theorem excludes (xs : List (Int × Int × Int)) (E : Int)
    (h : certified xs) (hBudget : sumCharge xs ≤ E)
    (hMargin : 8*E+sumOffset xs < 0) : sumScore xs < 0 := by
  have H := combined xs h
  omega

end Wide628Price
#print axioms Wide628Price.excludes
