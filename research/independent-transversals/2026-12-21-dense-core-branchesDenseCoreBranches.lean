import Std

namespace DenseCoreBranches
set_option linter.unusedVariables false

theorem tripleCap (a b c : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c ≤ 1) :
    a*b*c ≤ 1/27 := by
  have sq : 0 ≤ (a-b)*(a-b) := by
    by_cases h : 0 ≤ a-b
    · exact Rat.mul_nonneg h h
    · have J := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b-a by grind)
      grind
  have h₁ : a*b ≤ ((a+b)/2)*((a+b)/2) := by grind
  have h₂ := Rat.mul_nonneg (show 0 ≤ 1-c-a-b by grind) (show 0 ≤ 1-c+a+b by grind)
  have h₃ : ((a+b)/2)*((a+b)/2) ≤ ((1-c)/2)*((1-c)/2) := by grind
  have h₄ := Rat.mul_le_mul_of_nonneg_right h₁ hc
  have h₅ := Rat.mul_le_mul_of_nonneg_right h₃ hc
  have sq₁ : 0 ≤ (c-1/3)*(c-1/3) := by
    by_cases h : 0 ≤ c-1/3
    · exact Rat.mul_nonneg h h
    · have J := Rat.mul_nonneg (show 0 ≤ 1/3-c by grind) (show 0 ≤ 1/3-c by grind)
      grind
  have H := Rat.mul_nonneg sq₁ (show 0 ≤ 4/3-c by grind)
  grind

theorem trimmedDual (a b c x y z : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c ≤ 1)
    (hmA : x+y ≤ 2-a) (hmB : x+z ≤ 2-b) (hmC : y+z ≤ 2-c) :
    2-2*(a+b+c)+(a+b+c)*(a+b+c)/2-a*b*c ≤
      (2-a)*(2-b)*(2-c)-x*(2-c)-y*(2-b)-z*(2-a) := by
  have A : 0 ≤ (2+a-b-c)/2 := by grind
  have B : 0 ≤ (2+b-a-c)/2 := by grind
  have C : 0 ≤ (2+c-a-b)/2 := by grind
  have hA := Rat.mul_nonneg A (show 0 ≤ 2-a-x-y by grind)
  have hB := Rat.mul_nonneg B (show 0 ≤ 2-b-x-z by grind)
  have hC := Rat.mul_nonneg C (show 0 ≤ 2-c-y-z by grind)
  grind

theorem uniformTrim (a b c F : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c ≤ 1)
    (hF : 2-2*(a+b+c)+(a+b+c)*(a+b+c)/2-a*b*c ≤ F) :
    25/54 ≤ F := by
  have H := tripleCap a b c ha hb hc hs
  have J := Rat.mul_nonneg (show 0 ≤ 1-a-b-c by grind) (show 0 ≤ 1-a-b-c by grind)
  grind

theorem coreSlack (e C : Rat) (he : 0 ≤ e) (he' : e ≤ 1)
    (h1 : 2+10*e-8*e*e ≤ C) (h2 : 16*e ≤ C) :
    2+6*e ≤ C := by
  by_cases h : e ≤ 1/2
  · have hh := Rat.mul_nonneg he (show 0 ≤ 4-8*e by grind)
    grind
  · grind

theorem mulMono (a b c d : Rat) (h₁ : a ≤ b) (h₂ : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a*c ≤ b*d := by
  have H := Rat.mul_le_mul_of_nonneg_left h₂ ha
  have J := Rat.mul_le_mul_of_nonneg_right h₁ hd
  grind

theorem pairProducts (a b : Rat) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    1+a+b ≤ (1+a)*(1+b) ∧ 2*(a+b) ≤ (1+a)*(1+b) := by
  have A := Rat.mul_nonneg ha hb
  have B := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1-b by grind)
  grind

theorem fourProducts (a b c d : Rat)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let S := a+b+c+d
    let P := (1+a)*(1+b)*(1+c)*(1+d)
    1+S ≤ P ∧ 2*S ≤ P := by
  dsimp
  have p := pairProducts a b ha ha' hb hb'
  have q := pairProducts c d hc hc' hd hd'
  have C := Rat.mul_nonneg (show 0 ≤ a+b by grind) (show 0 ≤ c+d by grind)
  have low := mulMono _ _ _ _ p.1 q.1 (by grind) (by grind)
  constructor
  · grind
  · by_cases h1 : a+b ≤ 1
    · by_cases h2 : c+d ≤ 1
      · have J := Rat.mul_nonneg (show 0 ≤ 1-a-b by grind) (show 0 ≤ 1-c-d by grind)
        grind
      · have J := Rat.mul_nonneg (show 0 ≤ a+b by grind) (show 0 ≤ c+d-1 by grind)
        have H := mulMono _ _ _ _ p.1 q.2 (by grind) (by grind)
        grind
    · by_cases h2 : c+d ≤ 1
      · have J := Rat.mul_nonneg (show 0 ≤ c+d by grind) (show 0 ≤ a+b-1 by grind)
        have H := mulMono _ _ _ _ p.2 q.1 (by grind) (by grind)
        grind
      · have J := Rat.mul_nonneg (show 0 ≤ a+b-1 by grind) (show 0 ≤ c+d-1 by grind)
        grind

theorem fourMarked (delta Z : Rat) (hd : 0 ≤ delta) (hd' : delta ≤ 4)
    (h1 : (81/256)*(2+(5/2)*delta-delta*delta/2+(25/27)*(4-delta)) ≤ Z)
    (h2 : (81/256)*(4*delta+(25/27)*(4-delta)) ≤ Z)
    (h3 : (81/256)*(50/27)*(4-delta) ≤ Z) :
    4125/2048 ≤ Z := by
  by_cases hδ : delta ≤ 1/2
  · grind
  · by_cases hδ' : delta ≤ 1
    · have X := Rat.mul_nonneg (show 0 ≤ delta-1/2 by grind)
        (show 0 ≤ 85/54-(delta+1/2)/2 by grind)
      grind
    · grind

theorem fewerMarked (k : Nat) (hk : 1 ≤ k) (hk' : k ≤ 3) :
    (129:Rat)/64 ≤ ((3:Rat)/4)^k * (2+(25:Rat)/27*(k:Rat)) := by
  have J : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases J with rfl | rfl | rfl <;> simp <;> grind

theorem fewerMarkedJoin (k : Nat) (e m C L Z : Rat)
    (hk : 1 ≤ k) (hk' : k ≤ 3) (hm : m ≤ (k:Rat))
    (hδ : (k:Rat)-m ≤ 4*e)
    (hC : 2+6*e ≤ C) (hL : (25/27)*m ≤ L)
    (hZ : ((3:Rat)/4)^k*(C+L) ≤ Z) :
    129/64 ≤ Z := by
  have B : 2+(25/27)*(k:Rat) ≤ C+L := by grind
  have Jk : k=1 ∨ k=2 ∨ k=3 := by omega
  have Pos : 0 ≤ ((3:Rat)/4)^k := by
    rcases Jk with rfl | rfl | rfl <;> (try simp) <;> grind
  have H := Rat.mul_le_mul_of_nonneg_left B Pos
  have J := fewerMarked k hk hk'
  grind

end DenseCoreBranches

#print axioms DenseCoreBranches.trimmedDual
#print axioms DenseCoreBranches.uniformTrim
#print axioms DenseCoreBranches.coreSlack
#print axioms DenseCoreBranches.fourProducts
#print axioms DenseCoreBranches.fourMarked
#print axioms DenseCoreBranches.fewerMarked

#print axioms DenseCoreBranches.fewerMarkedJoin
