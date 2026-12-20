import Std
namespace ActiveNeighbourhood

def types : List (List Nat) :=
  [[6,57,513,306,170,90,928,848,712,452],[14,57,561,259,166,86,928,848,712,452],[14,49,553,277,170,86,928,848,712,452],[14,49,553,261,162,86,928,848,712,452],[14,49,521,261,162,82,928,848,712,452],[14,561,297,149,42,86,928,840,708,450],[14,561,281,149,46,82,928,840,708,450],[14,561,281,133,38,82,928,840,708,450],[14,897,193,113,616,344,60,774,674,402],[14,389,195,113,616,344,60,774,674,400],[30,57,561,291,135,78,928,848,712,452],[30,561,297,165,99,30,912,840,708,450]]

def quads : List (Nat × Nat × Nat × Nat) :=
  (List.range 10).flatMap fun a =>
    ((List.range 10).filter (a < ·)).flatMap fun b =>
      ((List.range 10).filter (b < ·)).flatMap fun c =>
        ((List.range 10).filter (c < ·)).map fun d => (a,b,c,d)

def adj (F : List Nat) (v w : Nat) : Bool := (F[v]!).testBit w

def complete4 (F : List Nat) (q : Nat × Nat × Nat × Nat) : Bool :=
  let (a,b,c,d) := q
  adj F a b && adj F a c && adj F a d &&
    adj F b c && adj F b d && adj F c d

def fours (F : List Nat) := quads.filter (complete4 F)
def degree (F : List Nat) (v : Nat) : Nat :=
  ((List.range 10).filter (adj F v)).length

def saturated (F : List Nat) (q : Nat × Nat × Nat × Nat) : Bool :=
  let (a,b,c,d) := q
  [a,b,c,d].all fun v => degree F v == 4

theorem clique_counts :
    types.map (fun F => (fours F).length) = [2,1,1,1,1,1,1,1,2,1,1,1] := by decide

theorem saturated_cliques :
    types.all (fun F => (fours F).all (saturated F)) = true := by decide

theorem seven_residual (e : Nat) (h : 2*e+8 ≤ 7*4) : e ≤ 10 := by omega
theorem triangle_free_not_short_odd (c e : Nat) (hc : 5 ≤ c)
    (hodd : c % 2 = 1) (hle : c ≤ 7)
    (hb : e ≤ c + 2*(7-c) + (if c = 5 then 1 else 0)) : e ≤ 10 := by
  have hc' : c=5 ∨ c=7 := by omega
  rcases hc' with h|h <;> subst c <;> simp at hb <;> omega
theorem bipartite_shores (a b : Nat) (h : a+b=7) (horder : a ≤ b)
    (hcap : 11 ≤ a*b) : a=3 ∧ b=4 := by
  have hor : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases hor with ha|ha|ha|ha <;> subst a <;> omega

#print axioms clique_counts
#print axioms saturated_cliques
#print axioms seven_residual
#print axioms triangle_free_not_short_odd
#print axioms bipartite_shores
end ActiveNeighbourhood
