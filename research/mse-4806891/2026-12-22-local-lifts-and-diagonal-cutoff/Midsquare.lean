import Lean

namespace Midsquare

def Opp (a b c d : Int) : Prop := a^2 + c^2 = b^2 + d^2
def Quart (a b c e : Int) : Prop :=
  2*e^4 + a^4 + 2*b^4 + c^4 =
  2*(a^2+c^2)*e^2 + 2*a^2*b^2 + 2*b^2*c^2

def u (a b e : Int) : Int := e^2 + b^2 - a^2
def v (b c e : Int) : Int := e^2 + b^2 - c^2
def side (e : Int) : Int := 2*e^2

theorem recoverB (a b c e : Int) (hq : Quart a b c e) :
    (u a b e)^2 + (v b c e)^2 = (2*e*b)^2 := by
  unfold Quart at hq
  unfold u v
  grind

theorem recoverA (a b c e : Int) (hq : Quart a b c e) :
    (u a b e-side e)^2 + (v b c e)^2 = (2*e*a)^2 := by
  have hb := recoverB a b c e hq
  unfold u v side at *
  grind

theorem recoverC (a b c e : Int) (hq : Quart a b c e) :
    (u a b e)^2 + (v b c e-side e)^2 = (2*e*c)^2 := by
  have hb := recoverB a b c e hq
  unfold u v side at *
  grind

theorem recoverD (a b c d e : Int) (hq : Quart a b c e) (ho : Opp a b c d) :
    (u a b e-side e)^2 + (v b c e-side e)^2 = (2*e*d)^2 := by
  have hb := recoverB a b c e hq
  unfold u v side Opp at *
  grind

theorem quartFromB (a b c e : Int)
    (h : (u a b e)^2 + (v b c e)^2 = (2*e*b)^2) : Quart a b c e := by
  unfold Quart u v at *
  grind

theorem circleIdentity (a b c e : Int) (hq : Quart a b c e) :
  (side e)*(u a b e+v b c e) - ((u a b e)^2+(v b c e)^2) =
    side e*(2*e^2-(a^2+c^2)) := by
  rw [recoverB a b c e hq]
  unfold side u v
  grind

def sq (p x y : Nat) : Bool :=
  (List.range p).any fun a => a*a%p == (x*x+y*y)%p

def four (p x y : Nat) : Bool :=
  sq p x y && sq p (x+p-1) y && sq p x (y+p-1) && sq p (x+p-1) (y+p-1)

set_option maxRecDepth 3000
set_option maxHeartbeats 40000000

theorem sevenBase : ∀ x y : Fin 7,
    four 7 x.val y.val = true ↔
      ((x.val = 0 ∨ x.val = 1) ∧ (y.val = 0 ∨ y.val = 1)) ∨
      (x.val = 4 ∧ y.val = 4) := by decide

theorem elevenBase : ∀ x y : Fin 11,
    four 11 x.val y.val = true ↔
      ((x.val = 0 ∨ x.val = 1) ∧ y.val = 6) ∨
      (x.val = 6 ∧ (y.val = 0 ∨ y.val = 1)) := by decide

theorem threeBase : ∀ x y : Fin 3, four 3 x.val y.val = false := by decide

theorem sevenAnisotropic : ∀ x y : Fin 7,
    (x.val*x.val+y.val*y.val)%7 = 0 ↔ (x.val = 0 ∧ y.val = 0) := by decide

theorem elevenAnisotropic : ∀ x y : Fin 11,
    (x.val*x.val+y.val*y.val)%11 = 0 ↔ (x.val = 0 ∧ y.val = 0) := by decide

def sqBits (m : Nat) : Nat :=
  (List.range m).foldl (fun bits i => bits ||| (1 <<< ((i*i)%m))) 0

def fourFast (m bits x y : Nat) : Bool :=
  let u := x+m-1
  let v := y+m-1
  bits.testBit ((x*x+y*y)%m) && bits.testBit ((u*u+y*y)%m) &&
    bits.testBit ((x*x+v*v)%m) && bits.testBit ((u*u+v*v)%m)

def row (m bits x : Nat) : Nat :=
  (List.range m).foldl (fun t y => if fourFast m bits x y then t+1 else t) 0

def cnt (m : Nat) : Nat :=
  let bits := sqBits m
  (List.range m).foldl (fun t x => t+row m bits x) 0

def normCount (m : Nat) : Nat :=
  (List.range m).foldl (fun t x =>
    (List.range m).foldl (fun s y => if (x=0 ∧ y=0) then s else if sq m x y then s+1 else s) t) 0

theorem normCount7 : normCount 7 = 24 := by decide
theorem normCount11 : normCount 11 = 60 := by decide

theorem sevenTableOk : ∀ x y : Fin 7,
    fourFast 7 (sqBits 7) x.val y.val = four 7 x.val y.val := by decide

theorem elevenTableOk : ∀ x y : Fin 11,
    fourFast 11 (sqBits 11) x.val y.val = four 11 x.val y.val := by decide

theorem sevenCount1 : cnt 7 = 5 := by decide
theorem elevenCount1 : cnt 11 = 4 := by decide
theorem sevenCount2 : cnt (7^2) = 245 := by decide
theorem elevenCount2 : cnt (11^2) = 484 := by decide

#print axioms recoverA
#print axioms recoverB
#print axioms recoverC
#print axioms recoverD
#print axioms quartFromB
#print axioms circleIdentity
#print axioms threeBase
#print axioms sevenBase
#print axioms elevenBase
#print axioms sevenAnisotropic
#print axioms elevenAnisotropic
#print axioms normCount7
#print axioms normCount11
#print axioms sevenTableOk
#print axioms elevenTableOk
#print axioms sevenCount1
#print axioms elevenCount1
#print axioms sevenCount2
#print axioms elevenCount2


section Modulus

def Cong (m a b : Int) : Prop := a % m = b % m

private theorem congAdd {m a b c d : Int} (ha : Cong m a c) (hb : Cong m b d) :
    Cong m (a+b) (c+d) := by
  unfold Cong at *
  rw [Int.add_emod a b, Int.add_emod c d, ha, hb]

private theorem congSub {m a b c d : Int} (ha : Cong m a c) (hb : Cong m b d) :
    Cong m (a-b) (c-d) := by
  unfold Cong at *
  rw [Int.sub_emod a b, Int.sub_emod c d, ha, hb]

private theorem congMul {m a b c d : Int} (ha : Cong m a c) (hb : Cong m b d) :
    Cong m (a*b) (c*d) := by
  unfold Cong at *
  rw [Int.mul_emod a b, Int.mul_emod c d, ha, hb]

private theorem congRefl (m a : Int) : Cong m a a := rfl

private theorem congResid (m a : Int) : Cong m (a%m) a := by
  unfold Cong
  exact Int.emod_emod a m

def q (A B C E : Int) : Int :=
  2*(E*E) + A*A + 2*(B*B) + C*C - (2*(A+C)*E+2*A*B+2*B*C)

theorem qFromQuart (a b c e : Int) (h : Quart a b c e) :
    q (a*a) (b*b) (c*c) (e*e) = 0 := by
  unfold q Quart at *
  grind

theorem qResid (m A B C E : Int) :
    q (A%m) (B%m) (C%m) (E%m) %m = q A B C E %m := by
  unfold q
  have ha := congResid m A
  have hb := congResid m B
  have hc := congResid m C
  have he := congResid m E
  have h2 := congRefl m 2
  exact congSub
    (congAdd (congAdd (congAdd (congMul h2 (congMul he he)) (congMul ha ha))
      (congMul h2 (congMul hb hb))) (congMul hc hc))
    (congAdd (congAdd (congMul (congMul h2 (congAdd ha hc)) he)
      (congMul (congMul h2 ha) hb)) (congMul (congMul h2 hb) hc))

theorem oppResid (m A B C D : Int) (h : A+C=B+D) :
    ((A%m)+(C%m)-(B%m))%m = D%m := by
  have he : A+C-B=D := by omega
  have hc := congSub (congAdd (congResid m A) (congResid m C)) (congResid m B)
  unfold Cong at hc
  rw [hc, he]

def residue64 : List Int := [0,1,4,9,16,17,25,33,36,41,49,57]
def residue3 : List Int := [0,1]

theorem square64Fin : ∀ i : Fin 64,
    (((i.val : Int)*(i.val : Int))%64) ∈ residue64 := by decide

theorem square3Fin : ∀ i : Fin 3,
    (((i.val : Int)*(i.val : Int))%3) ∈ residue3 := by decide

theorem square64 (i : Int) : (i*i)%64 ∈ residue64 := by
  let j : Fin 64 := ⟨(i%64).toNat, by omega⟩
  have h : (j.val : Int) = i%64 := by dsimp [j]; omega
  simpa only [h, ← Int.mul_emod] using square64Fin j

theorem square3 (i : Int) : (i*i)%3 ∈ residue3 := by
  let j : Fin 3 := ⟨(i%3).toNat, by omega⟩
  have h : (j.val : Int) = i%3 := by dsimp [j]; omega
  simpa only [h, ← Int.mul_emod] using square3Fin j

def excluded (m : Int) (R : List Int) (div : Int) : Bool :=
  R.all fun A => R.all fun B => R.all fun C => R.all fun E =>
    !(R.contains ((A+C-B)%m) && q A B C E %m == 0 && !(E%div == 0))

theorem excluded64 : excluded 64 residue64 16 = true := by decide
theorem excluded3 : excluded 3 residue3 3 = true := by decide

theorem useExcluded (m n A B C D E : Int) (R : List Int)
    (hE : excluded m R n = true)
    (ha : A%m∈R) (hb : B%m∈R) (hc : C%m∈R) (hd : D%m∈R) (he : E%m∈R)
    (ho : A+C=B+D) (hq : q A B C E = 0) (hm : m = n * (m/n)) (_hn : 0<n) :
    E%n=0 := by
  unfold excluded at hE
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hE _ ha) _ hb) _ hc) _ he
  have h1 := oppResid m A B C D ho
  have h2 : q (A%m) (B%m) (C%m) (E%m) %m = 0 := by rw [qResid, hq, Int.zero_emod]
  rw [h1, h2] at t
  have t2 : (E%m)%n=0 := by
    simpa [hd] using t
  have hdiv := Int.emod_add_mul_ediv E m
  have z : E = n * ((E%m)/n + (m/n)*(E/m)) := by
    have hdiv2 := Int.emod_add_mul_ediv (E%m) n
    rw [t2, Int.zero_add] at hdiv2
    calc E = E%m + m*(E/m) := hdiv.symm
      _ = n*((E%m)/n) + m*(E/m) := by rw [hdiv2]
      _ = n * ((E%m)/n + (m/n)*(E/m)) := by
        calc n*((E%m)/n) + m*(E/m) =
              n*((E%m)/n) + (n*(m/n))*(E/m) := by rw [← hm]
          _ = _ := by grind
  have hz := Int.mul_emod_right n ((E%m)/n + (m/n)*(E/m))
  rwa [← z] at hz

theorem diagonalMod4 (a b c d e : Int) (ho : Opp a b c d)
    (hq : Quart a b c e) : e%4=0 := by
  have hE := useExcluded 64 16 (a*a) (b*b) (c*c) (d*d) (e*e) residue64
    excluded64 (square64 a) (square64 b) (square64 c) (square64 d) (square64 e)
    (by unfold Opp at ho; grind)
    (qFromQuart a b c e hq) (by decide) (by decide)
  have h := Int.mul_emod e e 16
  have h16 : ∀ i : Fin 16,
      ((i.val : Int)*(i.val : Int))%16=0 → (i.val : Int)%4=0 := by decide
  let j : Fin 16 := ⟨(e%16).toNat, by omega⟩
  have hj : (j.val : Int) = e%16 := by dsimp [j]; omega
  have t : (e%16)%4=0 := by
    have hh := h16 j
    rw [hj, ← h] at hh
    exact hh hE
  omega

theorem diagonalMod3 (a b c d e : Int) (ho : Opp a b c d)
    (hq : Quart a b c e) : e%3=0 := by
  have hE := useExcluded 3 3 (a*a) (b*b) (c*c) (d*d) (e*e) residue3
    excluded3 (square3 a) (square3 b) (square3 c) (square3 d) (square3 e)
    (by unfold Opp at ho; grind)
    (qFromQuart a b c e hq) (by decide) (by decide)
  have h := Int.mul_emod e e 3
  have h3 : ∀ i : Fin 3,
      ((i.val : Int)*(i.val : Int))%3=0 → (i.val : Int)%3=0 := by decide
  let j : Fin 3 := ⟨(e%3).toNat, by omega⟩
  have hj : (j.val : Int) = e%3 := by dsimp [j]; omega
  have t : (e%3)%3=0 := by
    have hh := h3 j
    rw [hj, ← h] at hh
    exact hh hE
  omega

theorem diagonalMod12 (a b c d e : Int) (ho : Opp a b c d)
    (hq : Quart a b c e) : e%12=0 := by
  have h3 := diagonalMod3 a b c d e ho hq
  have h4 := diagonalMod4 a b c d e ho hq
  omega

#print axioms excluded64
#print axioms excluded3
#print axioms diagonalMod12

end Modulus


section CoordinateMod

def natRem (m : Nat) (x : Int) : Nat := (x % (m : Int)).toNat

private theorem natRemCoerce (m : Nat) (hm : 0 < m) (x : Int) :
    (natRem m x : Int) = x % (m : Int) := by
  unfold natRem
  have h0 := Int.emod_nonneg x (b := (m : Int)) (by omega)
  omega

private theorem natRemLt (m : Nat) (hm : 0 < m) (x : Int) : natRem m x < m := by
  have hr := natRemCoerce m hm x
  have h0 := Int.emod_lt_of_pos x (b := (m : Int)) (by omega)
  omega

private theorem natRemMod (m : Nat) (hm : 0 < m) (x : Int) :
    Cong (m : Int) (natRem m x : Int) x := by
  unfold Cong
  rw [natRemCoerce m hm x, Int.emod_emod]

private theorem sqFromCong (m X Y : Nat) (W : Int) (hm : 0<m)
    (h : Cong (m : Int) ((X : Int)*(X : Int)+(Y : Int)*(Y : Int)) (W*W)) :
    sq m X Y = true := by
  unfold sq
  apply List.any_eq_true.mpr
  refine ⟨natRem m W, List.mem_range.mpr (natRemLt m hm W), ?_⟩
  have hw := natRemMod m hm W
  have ht := congMul hw hw
  unfold Cong at ht h
  apply beq_iff_eq.mpr
  have hv : Int.ofNat (natRem m W * natRem m W % m) = Int.ofNat ((X*X+Y*Y)%m) := by
    change ((natRem m W : Int)*(natRem m W : Int)) % (m : Int) =
      ((X : Int)*(X : Int)+(Y : Int)*(Y : Int)) % (m : Int)
    exact ht.trans h.symm
  exact Int.ofNat.inj hv

private theorem shiftNatRemMod (m : Nat) (hm : 0<m) (x : Int) :
    Cong (m : Int) ((natRem m x + m - 1 : Nat) : Int) (x - 1) := by
  have hx := natRemCoerce m hm x
  have hc :
      ((natRem m x + m - 1 : Nat) : Int) = (x % (m : Int)) + (m : Int) - 1 := by
    omega
  rw [hc]
  have ha : Cong (m : Int) (x % (m : Int)) x := congResid _ _
  have h0 : Cong (m : Int) (m : Int) 0 := by
    unfold Cong
    simp
  have hh : Cong (m : Int) (x % (m : Int) + (m : Int) - 1) (x+0-1) :=
    congSub (congAdd ha h0) (congRefl _ _)
  simpa using hh

private theorem fourFromCong (m : Nat) (hm : 0<m) (X Y A B C D : Int)
    (hb : Cong (m : Int) (X*X+Y*Y) (B*B))
    (ha : Cong (m : Int) ((X-1)*(X-1)+Y*Y) (A*A))
    (hc : Cong (m : Int) (X*X+(Y-1)*(Y-1)) (C*C))
    (hd : Cong (m : Int) ((X-1)*(X-1)+(Y-1)*(Y-1)) (D*D)) :
    four m (natRem m X) (natRem m Y) = true := by
  have hx := natRemMod m hm X
  have hy := natRemMod m hm Y
  have hx' := shiftNatRemMod m hm X
  have hy' := shiftNatRemMod m hm Y
  have liftB := congAdd (congMul hx hx) (congMul hy hy)
  have liftA := congAdd (congMul hx' hx') (congMul hy hy)
  have liftC := congAdd (congMul hx hx) (congMul hy' hy')
  have liftD := congAdd (congMul hx' hx') (congMul hy' hy')
  unfold four
  rw [sqFromCong _ _ _ B hm (liftB.trans hb), sqFromCong _ _ _ A hm (liftA.trans ha),
      sqFromCong _ _ _ C hm (liftC.trans hc), sqFromCong _ _ _ D hm (liftD.trans hd)]
  rfl

theorem normalizedSquares (m : Nat) (hm : 0<m) (a b c d e t : Int)
    (hq : Quart a b c e) (ho : Opp a b c d)
    (hInv : Cong (m : Int) (t*side e) 1) :
    four m (natRem m (t*u a b e)) (natRem m (t*v b c e)) = true := by
  let U := u a b e
  let V := v b c e
  let S := side e
  have qB : U^2 + V^2 = (2*e*b)^2 := recoverB a b c e hq
  have qA : (U-S)^2 + V^2 = (2*e*a)^2 := recoverA a b c e hq
  have qC : U^2 + (V-S)^2 = (2*e*c)^2 := recoverC a b c e hq
  have qD : (U-S)^2 + (V-S)^2 = (2*e*d)^2 := recoverD a b c d e hq ho
  have scale (X Y W : Int) (h : X^2+Y^2=(2*e*W)^2) :
     (t*X)*(t*X)+(t*Y)*(t*Y) = (t*(2*e*W))*(t*(2*e*W)) := by grind
  have tB := scale U V b qB
  have tA := scale (U-S) V a qA
  have tC := scale U (V-S) c qC
  have tD := scale (U-S) (V-S) d qD
  have sh (X : Int) : Cong (m : Int) (t*X-1) (t*(X-S)) := by
    have h := congSub (congRefl (m : Int) (t*X)) hInv.symm
    rwa [Int.mul_sub]
  have u1 := sh U
  have v1 := sh V
  have lA := congAdd (congMul u1 u1) (congRefl _ ((t*V)*(t*V)))
  have lC := congAdd (congRefl _ ((t*U)*(t*U))) (congMul v1 v1)
  have lD := congAdd (congMul u1 u1) (congMul v1 v1)
  apply fourFromCong m hm (t*U) (t*V) (t*(2*e*a)) (t*(2*e*b))
      (t*(2*e*c)) (t*(2*e*d))
  · unfold Cong
    rw [tB]
  · unfold Cong at lA ⊢
    rw [lA, tA]
  · unfold Cong at lC ⊢
    rw [lC, tC]
  · unfold Cong at lD ⊢
    rw [lD, tD]

theorem sevenMidsquare (a b c d e t : Int) (hq : Quart a b c e)
    (ho : Opp a b c d) (hInv : Cong 7 (t*side e) 1) :
    let x := natRem 7 (t*u a b e)
    let y := natRem 7 (t*v b c e)
    ((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)) ∨ (x=4 ∧ y=4) := by
  have hx := natRemLt 7 (by decide) (t*u a b e)
  have hy := natRemLt 7 (by decide) (t*v b c e)
  exact (sevenBase ⟨_,hx⟩ ⟨_,hy⟩).mp (normalizedSquares 7 (by decide) a b c d e t hq ho hInv)

theorem elevenMidsquare (a b c d e t : Int) (hq : Quart a b c e)
    (ho : Opp a b c d) (hInv : Cong 11 (t*side e) 1) :
    let x := natRem 11 (t*u a b e)
    let y := natRem 11 (t*v b c e)
    ((x = 0 ∨ x = 1) ∧ y=6) ∨ (x=6 ∧ (y=0 ∨ y=1)) := by
  have hx := natRemLt 11 (by decide) (t*u a b e)
  have hy := natRemLt 11 (by decide) (t*v b c e)
  exact (elevenBase ⟨_,hx⟩ ⟨_,hy⟩).mp (normalizedSquares 11 (by decide) a b c d e t hq ho hInv)

theorem complexNorm (a b x y : Int) :
    (a*x-b*y)^2+(a*y+b*x)^2 = (a^2+b^2)*(x^2+y^2) := by grind

theorem squareDigit (x t q : Int) :
    (x+t*q)^2 = x^2 + 2*x*t*q + (t*q)^2 := by grind

#print axioms normalizedSquares
#print axioms sevenMidsquare
#print axioms elevenMidsquare
#print axioms complexNorm
#print axioms squareDigit

end CoordinateMod


section SieveSoundness

private theorem setBitSemantics (i j : Nat) :
    ((1 : Nat) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_shiftLeft]
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private theorem foldBitsSemantics (l : List Nat) (m j bits : Nat) :
    (l.foldl (fun b i => b ||| (1 <<< (i*i%m))) bits).testBit j =
    (bits.testBit j || l.any fun i => (i*i%m) == j) := by
  induction l generalizing bits with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, setBitSemantics]
    simp only [List.any_cons, Bool.or_assoc]

theorem fourFastSound (m x y : Nat) :
    fourFast m (sqBits m) x y = four m x y := by
  simp [fourFast, four, sq, sqBits, foldBitsSemantics]

theorem nearestHalf (E B U V : Int) (hE : 0 < E) (hB : 0 ≤ B)
    (h1 : U^2+V^2 = 4*E*B) (h2 : 2*B ≤ U+V) (hu : U ≤ E) (hv : V ≤ E) :
    2*B ≤ E := by
  have h0u : 0 ≤ E+U := by omega
  have h0v : 0 ≤ E+V := by omega
  have hu' : 0 ≤ (E-U)*(E+U) := Int.mul_nonneg (by omega) h0u
  have hv' : 0 ≤ (E-V)*(E+V) := Int.mul_nonneg (by omega) h0v
  by_cases ht : 2*B ≤ E
  · exact ht
  · have heq : (E-U)*(E+U)+(E-V)*(E+V) + 2*E*(2*B-E) = 0 := by grind
    have htp : 0 < 2*B-E := by omega
    have hpos := Int.mul_pos (Int.mul_pos (by decide : (0 : Int)<2) hE) htp
    omega

theorem nearestAdjacentBound (E B U V A : Int)
    (h1 : A = B+E-U) (h2 : 2*B ≤ U+V) (h3 : V ≤ E) :
    A ≤ 2*E-B := by omega

theorem natMod12 (a b c d e : Nat)
    (hOpp : a^2+c^2=b^2+d^2)
    (hQuart : 2*e^4+a^4+2*b^4+c^4 = 2*(a^2+c^2)*e^2 + 2*a^2*b^2+2*b^2*c^2) :
    12 ∣ e := by
  have ho : Opp (a : Int) (b : Int) (c : Int) (d : Int) := by
    unfold Opp
    exact congrArg Int.ofNat hOpp
  have hq : Quart (a : Int) (b : Int) (c : Int) (e : Int) := by
    unfold Quart
    exact congrArg Int.ofNat hQuart
  have he := diagonalMod12 (a : Int) (b : Int) (c : Int) (d : Int) (e : Int) ho hq
  exact Nat.dvd_of_mod_eq_zero (by omega)

#print axioms fourFastSound
#print axioms nearestHalf
#print axioms nearestAdjacentBound
#print axioms natMod12

end SieveSoundness

end Midsquare
