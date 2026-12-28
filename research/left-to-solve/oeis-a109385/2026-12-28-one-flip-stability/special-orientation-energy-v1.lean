import Std

set_option maxHeartbeats 1000000

namespace PrimeFlipSpecial

abbrev Vertex (n : Nat) := Fin n → Bool
abbrev Face (n : Nat) := Fin n → Option Bool

def setBit {n : Nat} (x : Vertex n) (i : Fin n) (b : Bool) : Vertex n :=
  fun j => if j = i then b else x j

def fixFace {n : Nat} (F : Face n) (i : Fin n) (b : Bool) : Face n :=
  fun j => if j = i then some b else F j

def Fits {n : Nat} (F : Face n) (x : Vertex n) : Prop :=
  ∀ j b, F j = some b → x j = b

@[simp] theorem bit_at {n : Nat} (x : Vertex n) (i : Fin n) (b : Bool) :
    setBit x i b i = b := by simp [setBit]

theorem bit_away {n : Nat} (x : Vertex n) (i j : Fin n) (b : Bool) (h : j ≠ i) :
    setBit x i b j = x j := by simp [setBit, h]

theorem set_own_bit {n : Nat} (x : Vertex n) (i : Fin n) (b : Bool)
    (h : x i = b) : setBit x i b = x := by
  funext j
  by_cases hi : j = i
  · subst j
    simp [setBit, h]
  · simp [setBit, hi]

theorem fits_fix {n : Nat} {F : Face n} {x : Vertex n} {i : Fin n} {b : Bool}
    (hx : Fits F x) (hb : x i = b) : Fits (fixFace F i b) x := by
  intro j d hd
  by_cases hi : j = i
  · subst j
    simp [fixFace] at hd
    exact hb.trans hd
  · exact hx j d (by simpa [fixFace, hi] using hd)

theorem bool_eq_of_two_ne {a b c : Bool} (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

structure Endpoints (n : Nat) where
  L : Vertex n → Int
  H : Vertex n → Int
  left : Face n → Int
  right : Face n → Int
  leftBound : ∀ {F x}, Fits F x → L x ≤ left F
  rightBound : ∀ {F x}, Fits F x → right F ≤ H x
  leftAttained : ∀ F, ∃ x, Fits F x ∧ L x = left F
  rightAttained : ∀ F, ∃ x, Fits F x ∧ H x = right F
  essential : ∀ {F i}, F i = none → ∀ b,
    left (fixFace F i b) < left F ∨ right F < right (fixFace F i b)

theorem extrema_opposite {n : Nat} (E : Endpoints n) {F : Face n} {p q : Vertex n}
    (hp : Fits F p) (hq : Fits F q) (hl : E.L p = E.left F) (hh : E.H q = E.right F)
    {i : Fin n} (hi : F i = none) : p i ≠ q i := by
  intro same
  have fp := fits_fix (i := i) hp (b := p i) rfl
  have fq := fits_fix (i := i) hq same.symm
  have b1 := E.leftBound fp
  have b2 := E.rightBound fq
  rcases E.essential hi (p i) with sl | sr <;> omega

theorem left_unique {n : Nat} (E : Endpoints n) {F : Face n} {p q : Vertex n}
    (hp : Fits F p) (hq : Fits F q) (hl : E.L p = E.left F) (hr : E.L q = E.left F) :
    p = q := by
  obtain ⟨z, hz, hzr⟩ := E.rightAttained F
  funext j
  cases hj : F j with
  | none =>
    exact bool_eq_of_two_ne (extrema_opposite E hp hz hl hzr hj)
      (extrema_opposite E hq hz hr hzr hj)
  | some b =>
    exact (hp j b hj).trans (hq j b hj).symm

theorem right_unique {n : Nat} (E : Endpoints n) {F : Face n} {p q : Vertex n}
    (hp : Fits F p) (hq : Fits F q) (hl : E.H p = E.right F) (hr : E.H q = E.right F) :
    p = q := by
  obtain ⟨z, hz, hzl⟩ := E.leftAttained F
  funext j
  cases hj : F j with
  | none =>
    exact bool_eq_of_two_ne (Ne.symm (extrema_opposite E hz hp hzl hl hj))
      (Ne.symm (extrema_opposite E hz hq hzl hr hj))
  | some b =>
    exact (hp j b hj).trans (hq j b hj).symm

theorem left_strict {n : Nat} (E : Endpoints n) {F : Face n} {p q : Vertex n}
    (hp : Fits F p) (hq : Fits F q) (hg : E.L q = E.left F) (hne : p ≠ q) :
    E.L p < E.L q := by
  have hle := E.leftBound hp
  by_cases h : E.L p = E.left F
  · exact False.elim (hne (left_unique E hp hq h hg))
  · omega

theorem right_strict {n : Nat} (E : Endpoints n) {F : Face n} {p q : Vertex n}
    (hp : Fits F p) (hq : Fits F q) (hg : E.H p = E.right F) (hne : p ≠ q) :
    E.H p < E.H q := by
  have hle := E.rightBound hq
  by_cases h : E.H q = E.right F
  · exact False.elim (hne (right_unique E hp hq hg h))
  · omega

def line {n : Nat} (x : Vertex n) (i : Fin n) : Face n :=
  fun j => if j = i then none else some (x j)

theorem fits_line_bit {n : Nat} (x : Vertex n) (i : Fin n) (b : Bool) :
    Fits (line x i) (setBit x i b) := by
  intro j d hj
  by_cases h : j = i
  · subst j
    simp [line] at hj
  · simpa [setBit, line, h] using hj

theorem line_point {n : Nat} {x p : Vertex n} {i : Fin n} (hp : Fits (line x i) p) :
    p = setBit x i (p i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [setBit]
  · have hval := hp j (x j) (by simp [line, h])
    simpa [setBit,h] using hval

theorem bit_faces_distinct {n : Nat} (x : Vertex n) (i : Fin n) :
    setBit x i false ≠ setBit x i true := by
  intro h
  have h' := congrFun h i
  simp at h'

theorem edge_agreement {n : Nat} (E : Endpoints n) (x : Vertex n) (i : Fin n) :
    (E.L (setBit x i false) < E.L (setBit x i true) ↔
       E.H (setBit x i false) < E.H (setBit x i true)) ∧
    E.L (setBit x i false) ≠ E.L (setBit x i true) ∧
    E.H (setBit x i false) ≠ E.H (setBit x i true) := by
  obtain ⟨p, hp, hl⟩ := E.leftAttained (line x i)
  obtain ⟨q, hq, hh⟩ := E.rightAttained (line x i)
  have ho := extrema_opposite E hp hq hl hh (i := i) (by simp [line])
  have ep := line_point hp
  have eq := line_point hq
  have hx0 := fits_line_bit x i false
  have hx1 := fits_line_bit x i true
  have hne := bit_faces_distinct x i
  cases hpi : p i <;> cases hqi : q i
  · exact False.elim (ho (hpi.trans hqi.symm))
  · have lp : E.L (setBit x i false) = E.left (line x i) := by
      rwa [ep, hpi] at hl
    have hq1 : E.H (setBit x i true) = E.right (line x i) := by
      rwa [eq,hqi] at hh
    have sl := left_strict E hx1 hx0 lp (Ne.symm hne)
    have sh := right_strict E hx1 hx0 hq1 (Ne.symm hne)
    exact ⟨⟨fun h => by omega, fun h => by omega⟩, (by omega), (by omega)⟩
  · have lp : E.L (setBit x i true) = E.left (line x i) := by
      rwa [ep,hpi] at hl
    have hq0 : E.H (setBit x i false) = E.right (line x i) := by
      rwa [eq,hqi] at hh
    have sl := left_strict E hx0 hx1 lp hne
    have sh := right_strict E hx0 hx1 hq0 hne
    exact ⟨⟨fun _ => sh, fun _ => sl⟩, (by omega), (by omega)⟩
  · exact False.elim (ho (hpi.trans hqi.symm))

theorem fits_change_free {n : Nat} {F : Face n} {x : Vertex n} {i : Fin n}
    (hf : F i = none) (hx : Fits F x) (b : Bool) : Fits F (setBit x i b) := by
  intro j d hj
  by_cases h : j = i
  · subst j
    rw [hf] at hj
    contradiction
  · simpa [setBit,h] using hx j d hj

def square {n : Nat} (x : Vertex n) (i j : Fin n) : Face n :=
  fun z => if z = i ∨ z = j then none else some (x z)

theorem fits_square_base {n : Nat} (x : Vertex n) (i j : Fin n) :
    Fits (square x i j) x := by
  intro z d h
  by_cases e : z = i ∨ z = j
  · simp [square,e] at h
  · simpa [square,e] using h

theorem square_eq_of_bits {n : Nat} {base x y : Vertex n} {i j : Fin n}
    (hx : Fits (square base i j) x) (hy : Fits (square base i j) y)
    (hi : x i = y i) (hj : x j = y j) : x = y := by
  funext z
  by_cases a : z = i
  · subst z
    exact hi
  · by_cases b : z = j
    · subst z
      exact hj
    · have h : square base i j z = some (base z) := by simp [square,a,b]
      exact (hx z (base z) h).trans (hy z (base z) h).symm

theorem square_edge_sign {n : Nat} (E : Endpoints n)
    {base low p q : Vertex n} {i j : Fin n} (hij : i ≠ j)
    (hlo : low i = false) (hlofit : Fits (square base i j) low)
    (hp : Fits (square base i j) p) (hq : Fits (square base i j) q)
    (lp : E.L p = E.left (square base i j)) (hqval : E.H q = E.right (square base i j)) :
    E.L low < E.L (setBit low i true) ↔ p i = true := by
  let high := setBit low i true
  have hhi : high i = true := by simp [high]
  have hother : high j = low j := by simp [high,setBit,Ne.symm hij]
  have hne : low ≠ high := by
    intro e
    have f := congrFun e i
    rw [hlo,hhi] at f
    contradiction
  have hif : square base i j i = none := by simp [square]
  have hjf : square base i j j = none := by simp [square]
  have hhifit : Fits (square base i j) high := fits_change_free hif hlofit true
  have hopi := extrema_opposite E hp hq lp hqval hif
  have hopj := extrema_opposite E hp hq lp hqval hjf
  have agree := (edge_agreement E low i).1
  rw [set_own_bit low i false hlo] at agree
  change E.L low < E.L high ↔ E.H low < E.H high at agree
  change E.L low < E.L high ↔ p i = true
  cases hpi : p i with
  | false =>
    have hqi : q i = true := by
      cases e : q i
      · exact False.elim (hopi (hpi.trans e.symm))
      · rfl
    by_cases hlj : low j = q j
    · have eh : high = q := square_eq_of_bits hhifit hq (hhi.trans hqi.symm)
        (hother.trans hlj)
      have v : E.H high = E.right (square base i j) := eh ▸ hqval
      have sh := right_strict E hhifit hlofit v (Ne.symm hne)
      constructor
      · intro h
        have th := agree.mp h
        omega
      · intro h
        contradiction
    · have hjp := bool_eq_of_two_ne hlj hopj
      have el : low = p := square_eq_of_bits hlofit hp (hlo.trans hpi.symm) hjp
      have v : E.L low = E.left (square base i j) := el ▸ lp
      have sh := left_strict E hhifit hlofit v (Ne.symm hne)
      constructor
      · intro h
        omega
      · intro h
        contradiction
  | true =>
    have hqi : q i = false := by
      cases e : q i
      · rfl
      · exact False.elim (hopi (hpi.trans e.symm))
    by_cases hlj : low j = q j
    · have el : low = q := square_eq_of_bits hlofit hq (hlo.trans hqi.symm) hlj
      have v : E.H low = E.right (square base i j) := el ▸ hqval
      have sh := right_strict E hlofit hhifit v hne
      exact ⟨fun _ => rfl,fun _ => agree.mpr sh⟩
    · have hjp := bool_eq_of_two_ne hlj hopj
      have eh : high = p := square_eq_of_bits hhifit hp (hhi.trans hpi.symm)
        (hother.trans hjp)
      have v : E.L high = E.left (square base i j) := eh ▸ lp
      have sh := left_strict E hlofit hhifit v hne
      exact ⟨fun _ => rfl,fun _ => sh⟩

def edgeUp {n : Nat} (E : Endpoints n) (x : Vertex n) (i : Fin n) : Prop :=
  E.L x < E.L (setBit x i true)

theorem square_parallel_sign {n : Nat} (E : Endpoints n) (x : Vertex n)
    {i j : Fin n} (hij : i ≠ j) (hx : x i = false) (b : Bool) :
    edgeUp E x i ↔ edgeUp E (setBit x j b) i := by
  let F := square x i j
  obtain ⟨p,hp,lp⟩ := E.leftAttained F
  obtain ⟨q,hq,hh⟩ := E.rightAttained F
  have hf : F j = none := by simp [F,square]
  have hfx : Fits F x := fits_square_base x i j
  have hfy : Fits F (setBit x j b) := fits_change_free hf hfx b
  have hy : setBit x j b i = false := by simp [setBit,hij,hx]
  exact (square_edge_sign E hij hx hfx hp hq lp hh).trans
    (square_edge_sign E hij hy hfy hp hq lp hh).symm

def blend {n : Nat} (x y : Vertex n) (t : Nat) : Vertex n :=
  fun j => if j.val < t then y j else x j

theorem blend_step {n : Nat} (x y : Vertex n) (t : Nat) (ht : t < n) :
    blend x y (t+1) = setBit (blend x y t) ⟨t,ht⟩ (y ⟨t,ht⟩) := by
  funext z
  by_cases hz : z = ⟨t,ht⟩
  · subst z
    simp [blend,setBit]
  · have hnat : z.val ≠ t := fun e => hz (Fin.ext e)
    have hlt : z.val < t+1 ↔ z.val < t := by omega
    simp [blend,setBit,hz,hlt]

theorem parallel_global_sign {n : Nat} (E : Endpoints n) {x y : Vertex n}
    {i : Fin n} (hx : x i = false) (hy : y i = false) :
    edgeUp E x i ↔ edgeUp E y i := by
  have step : ∀ t, t ≤ n → (edgeUp E x i ↔ edgeUp E (blend x y t) i) := by
    intro t
    induction t with
    | zero =>
      intro _ht
      have e : blend x y 0 = x := by funext j; simp [blend]
      rw [e]
    | succ t ih =>
      intro ht
      have htn : t < n := by omega
      let j : Fin n := ⟨t,htn⟩
      have hb : blend x y t i = false := by simp [blend,hx,hy]
      have hnext : blend x y (t+1) = setBit (blend x y t) j (y j) :=
        blend_step x y t htn
      have hp := ih (by omega : t ≤ n)
      rw [hnext]
      by_cases hij : i = j
      · have hr : setBit (blend x y t) j (y j) = blend x y t := by
          rw [← hij]
          exact set_own_bit _ i (y i) (hb.trans hy.symm)
        rw [hr]
        exact hp
      · exact hp.trans (square_parallel_sign E _ hij hb (y j))
  have last : blend x y n = y := by funext j; simp [blend,j.isLt]
  simpa [last] using step n (Nat.le_refl n)

def baseZero (n : Nat) : Vertex n := fun _ => false

def direction {n : Nat} (E : Endpoints n) (i : Fin n) : Bool :=
  decide (E.L (baseZero n) < E.L (setBit (baseZero n) i true))

theorem common_orientation {n : Nat} (E : Endpoints n) (x : Vertex n)
    (i : Fin n) (hx : x i = false) :
    (E.L x < E.L (setBit x i true) ↔ direction E i = true) ∧
    (E.H x < E.H (setBit x i true) ↔ direction E i = true) := by
  have hL : edgeUp E x i ↔ direction E i = true := by
    simpa [direction,edgeUp] using (parallel_global_sign E (x := x) (y := baseZero n) hx rfl)
  have hBoth := (edge_agreement E x i).1
  rw [set_own_bit x i false hx] at hBoth
  exact ⟨hL,hBoth.symm.trans hL⟩

inductive IntProfile : Nat → Type
  | leaf : Int → IntProfile 0
  | node {n : Nat} : IntProfile n → IntProfile n → IntProfile (n+1)

namespace IntProfile

def Pointwise {n : Nat} : IntProfile n → IntProfile n → Prop
  | .leaf a, .leaf b => a ≤ b
  | .node l r, .node l' r' => Pointwise l l' ∧ Pointwise r r'

def Increasing {n : Nat} : IntProfile n → Prop
  | .leaf _ => True
  | .node l r => Increasing l ∧ Increasing r ∧ Pointwise l r

def Decreasing {n : Nat} : IntProfile n → Prop
  | .leaf _ => True
  | .node l r => Decreasing l ∧ Decreasing r ∧ Pointwise r l

def uniform : (n : Nat) → Int → IntProfile n
  | 0, a => .leaf a
  | n+1, a => .node (uniform n a) (uniform n a)

def Constant {n : Nat} (p : IntProfile n) : Prop := ∃ a, p = uniform n a

def topMass {n : Nat} : IntProfile n → Int
  | .leaf u => u
  | .node l r => topMass l + 2 * topMass r

def bottomMass {n : Nat} : IntProfile n → Int
  | .leaf u => u
  | .node l r => 2 * bottomMass l + bottomMass r

def topMoment {n : Nat} : IntProfile n → Int
  | .leaf _ => 0
  | .node l r => topMoment l + 2 * topMoment r + (topMass l - topMass r)

def bottomMoment {n : Nat} : IntProfile n → Int
  | .leaf _ => 0
  | .node l r => 2 * bottomMoment l + bottomMoment r + (bottomMass r - bottomMass l)

def shiftRows (s : List (Int × Int)) (d : Int) : List (Int × Int) :=
  s.map (fun p => (p.1, p.2+d))

def massRows (s : List (Int × Int)) : Int := (s.map Prod.fst).sum

def momentRows (s : List (Int × Int)) : Int := (s.map (fun p => p.1 * p.2)).sum

def topRows {n : Nat} : IntProfile n → List (Int × Int)
  | .leaf u => [(u, 0)]
  | .node l r => shiftRows (topRows l) 1 ++ topRows r ++ shiftRows (topRows r) (-1)

def bottomRows {n : Nat} : IntProfile n → List (Int × Int)
  | .leaf u => [(u, 0)]
  | .node l r => bottomRows l ++ shiftRows (bottomRows r) 1 ++ shiftRows (bottomRows l) (-1)

theorem mass_append (s t : List (Int × Int)) :
    massRows (s++t) = massRows s+massRows t := by
  simp [massRows, List.sum_append]

theorem moment_append (s t : List (Int × Int)) :
    momentRows (s++t) = momentRows s+momentRows t := by
  simp [momentRows, List.sum_append]

theorem mass_shift (s : List (Int × Int)) (d : Int) :
    massRows (shiftRows s d) = massRows s := by
  simp [massRows,shiftRows,List.map_map,Function.comp_def]

theorem moment_shift (s : List (Int × Int)) (d : Int) :
    momentRows (shiftRows s d) = momentRows s + d * massRows s := by
  induction s with
  | nil => simp [momentRows,massRows,shiftRows]
  | cons h t ih =>
    change h.1 * (h.2+d) + momentRows (shiftRows t d) =
      h.1 * h.2 + momentRows t + d * (h.1 + massRows t)
    rw [ih, Int.mul_add, Int.mul_add, Int.mul_comm h.1 d]
    omega

theorem top_mass_exact {n : Nat} (f : IntProfile n) : massRows (topRows f) = topMass f := by
  induction f with
  | leaf _ => simp [massRows,topRows,topMass]
  | node l r ihl ihr =>
    rw [topRows, mass_append, mass_append, mass_shift, mass_shift, ihl,ihr,topMass]
    omega

theorem bottom_mass_exact {n : Nat} (f : IntProfile n) :
    massRows (bottomRows f) = bottomMass f := by
  induction f with
  | leaf _ => simp [massRows,bottomRows,bottomMass]
  | node l r ihl ihr =>
    rw [bottomRows, mass_append, mass_append, mass_shift, mass_shift, ihl,ihr,bottomMass]
    omega

theorem top_moment_exact {n : Nat} (f : IntProfile n) :
    momentRows (topRows f) = topMoment f := by
  induction f with
  | leaf _ => simp [momentRows,topRows,topMoment]
  | node l r ihl ihr =>
    rw [topRows,moment_append,moment_append,moment_shift,moment_shift,ihl,ihr,
      top_mass_exact,top_mass_exact,topMoment]
    omega

theorem bottom_moment_exact {n : Nat} (f : IntProfile n) :
    momentRows (bottomRows f) = bottomMoment f := by
  induction f with
  | leaf _ => simp [momentRows,bottomRows,bottomMoment]
  | node l r ihl ihr =>
    rw [bottomRows,moment_append,moment_append,moment_shift,moment_shift,ihl,ihr,
      bottom_mass_exact,bottom_mass_exact,bottomMoment]
    omega

theorem top_mass_mono {n : Nat} {f g : IntProfile n} (h : Pointwise f g) :
    topMass f ≤ topMass g := by
  induction f with
  | leaf a =>
    cases g with
    | leaf b => exact h
  | node l r ihl ihr =>
    cases g with
    | node L R =>
      have hh : Pointwise l L ∧ Pointwise r R := h
      have h1 := ihl hh.1
      have h2 := ihr hh.2
      simp only [topMass]
      omega

theorem bottom_mass_mono {n : Nat} {f g : IntProfile n} (h : Pointwise f g) :
    bottomMass f ≤ bottomMass g := by
  induction f with
  | leaf a =>
    cases g with
    | leaf b => exact h
  | node l r ihl ihr =>
    cases g with
    | node L R =>
      have hh : Pointwise l L ∧ Pointwise r R := h
      have h1 := ihl hh.1
      have h2 := ihr hh.2
      simp only [bottomMass]
      omega

theorem top_equal_of_le {n : Nat} {f g : IntProfile n} (h : Pointwise f g)
    (hm : topMass f = topMass g) : f = g := by
  induction f with
  | leaf a =>
    cases g with
    | leaf b =>
      have e : a = b := hm
      simp [e]
  | node l r ihl ihr =>
    cases g with
    | node L R =>
      have hh : Pointwise l L ∧ Pointwise r R := h
      have h1 := top_mass_mono hh.1
      have h2 := top_mass_mono hh.2
      simp only [topMass] at hm
      have e1 := ihl hh.1 (by omega)
      have e2 := ihr hh.2 (by omega)
      simp [e1,e2]

theorem bottom_equal_of_le {n : Nat} {f g : IntProfile n} (h : Pointwise f g)
    (hm : bottomMass f = bottomMass g) : f = g := by
  induction f with
  | leaf a =>
    cases g with
    | leaf b =>
      have e : a = b := hm
      simp [e]
  | node l r ihl ihr =>
    cases g with
    | node L R =>
      have hh : Pointwise l L ∧ Pointwise r R := h
      have h1 := bottom_mass_mono hh.1
      have h2 := bottom_mass_mono hh.2
      simp only [bottomMass] at hm
      have e1 := ihl hh.1 (by omega)
      have e2 := ihr hh.2 (by omega)
      simp [e1,e2]

theorem increasing_moment_sign {n : Nat} {f : IntProfile n} (hf : Increasing f) :
    topMoment f ≤ 0 := by
  induction f with
  | leaf _ => simp [topMoment]
  | node l r ihl ihr =>
    have h : Increasing l ∧ Increasing r ∧ Pointwise l r := hf
    have h1 := ihl h.1
    have h2 := ihr h.2.1
    have h3 := top_mass_mono h.2.2
    simp only [topMoment]
    omega

theorem decreasing_moment_sign {n : Nat} {f : IntProfile n} (hf : Decreasing f) :
    bottomMoment f ≤ 0 := by
  induction f with
  | leaf _ => simp [bottomMoment]
  | node l r ihl ihr =>
    have h : Decreasing l ∧ Decreasing r ∧ Pointwise r l := hf
    have h1 := ihl h.1
    have h2 := ihr h.2.1
    have h3 := bottom_mass_mono h.2.2
    simp only [bottomMoment]
    omega

theorem increasing_zero_constant {n : Nat} {f : IntProfile n} (hf : Increasing f)
    (h0 : topMoment f = 0) : Constant f := by
  induction f with
  | leaf a => exact ⟨a,rfl⟩
  | node l r ihl _ihr =>
    have h : Increasing l ∧ Increasing r ∧ Pointwise l r := hf
    have h1 := increasing_moment_sign h.1
    have h2 := increasing_moment_sign h.2.1
    have h3 := top_mass_mono h.2.2
    simp only [topMoment] at h0
    have e := top_equal_of_le h.2.2 (by omega)
    obtain ⟨a,ha⟩ := ihl h.1 (by omega)
    exact ⟨a, by simp [uniform, ← e,ha]⟩

theorem decreasing_zero_constant {n : Nat} {f : IntProfile n} (hf : Decreasing f)
    (h0 : bottomMoment f = 0) : Constant f := by
  induction f with
  | leaf a => exact ⟨a,rfl⟩
  | node l r ihl _ihr =>
    have h : Decreasing l ∧ Decreasing r ∧ Pointwise r l := hf
    have h1 := decreasing_moment_sign h.1
    have h2 := decreasing_moment_sign h.2.1
    have h3 := bottom_mass_mono h.2.2
    simp only [bottomMoment] at h0
    have e := bottom_equal_of_le h.2.2 (by omega)
    obtain ⟨a,ha⟩ := ihl h.1 (by omega)
    exact ⟨a, by simp [uniform,e,ha]⟩

theorem uniform_top_moment (n : Nat) (a : Int) : topMoment (uniform n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [uniform,topMoment,ih]

theorem uniform_bottom_moment (n : Nat) (a : Int) : bottomMoment (uniform n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [uniform,bottomMoment,ih]

def scaledEnergyGap {n : Nat} (penalty : Int) (upper lower : IntProfile n) : Int :=
  penalty - 18 * (topMoment upper + bottomMoment lower)

theorem energy_gap_nonnegative {n : Nat} {upper lower : IntProfile n} {penalty : Int}
    (hu : Increasing upper) (hl : Decreasing lower) (hp : 0 ≤ penalty) :
    0 ≤ scaledEnergyGap penalty upper lower := by
  have au := increasing_moment_sign hu
  have bl := decreasing_moment_sign hl
  unfold scaledEnergyGap
  omega

theorem energy_gap_quantized {n : Nat} {upper lower : IntProfile n} {penalty : Int}
    (hu : Increasing upper) (hl : Decreasing lower) (hp : 0 ≤ penalty)
    (h : 18 ≤ penalty ∨ ¬ Constant upper ∨ ¬ Constant lower) :
    18 ≤ scaledEnergyGap penalty upper lower := by
  have au := increasing_moment_sign hu
  have bl := decreasing_moment_sign hl
  unfold scaledEnergyGap
  rcases h with h | h | h
  · omega
  · have nz : topMoment upper ≠ 0 := fun hh => h (increasing_zero_constant hu hh)
    omega
  · have nz : bottomMoment lower ≠ 0 := fun hh => h (decreasing_zero_constant hl hh)
    omega

theorem energy_zero_iff {n : Nat} {upper lower : IntProfile n} {penalty : Int}
    (hu : Increasing upper) (hl : Decreasing lower) (hp : 0 ≤ penalty) :
    scaledEnergyGap penalty upper lower = 0 ↔
      penalty = 0 ∧ Constant upper ∧ Constant lower := by
  have au := increasing_moment_sign hu
  have bl := decreasing_moment_sign hl
  unfold scaledEnergyGap
  constructor
  · intro h
    exact ⟨by omega,increasing_zero_constant hu (by omega),
      decreasing_zero_constant hl (by omega)⟩
  · rintro ⟨h, ⟨a,ha⟩, ⟨b,hb⟩⟩
    rw [h,ha,hb,uniform_top_moment,uniform_bottom_moment]
    omega

end IntProfile

namespace IntProfile

def eval {n : Nat} (f : IntProfile n) : Vertex n → Int :=
  match f with
  | .leaf a => fun _ => a
  | .node l r => fun x =>
      if x 0 = true then eval r (fun j => x j.succ) else eval l (fun j => x j.succ)

def ofFn : (n : Nat) → (Vertex n → Int) → IntProfile n
  | 0, f => .leaf (f (fun j => Fin.elim0 j))
  | n+1, f => .node (ofFn n (fun x => f (Fin.cases false x)))
                    (ofFn n (fun x => f (Fin.cases true x)))

theorem split_vertex {n : Nat} (x : Vertex (n+1)) :
    Fin.cases (x 0) (fun j : Fin n => x j.succ) = x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem eval_ofFn (n : Nat) (f : Vertex n → Int) (x : Vertex n) :
    eval (ofFn n f) x = f x := by
  induction n with
  | zero =>
    have h : (fun j : Fin 0 => (Fin.elim0 j : Bool)) = x := by
      funext j
      exact Fin.elim0 j
    simp [ofFn,eval,h]
  | succ n ih =>
    have h := split_vertex x
    cases e : x 0 with
    | false =>
      simp only [ofFn,eval,e,Bool.false_eq_true,if_false]
      rw [ih]
      rw [e] at h
      exact congrArg f h
    | true =>
      simp only [ofFn,eval,e,if_true]
      rw [ih]
      rw [e] at h
      exact congrArg f h

theorem pointwise_iff_eval {n : Nat} (f g : IntProfile n) :
    Pointwise f g ↔ ∀ x, eval f x ≤ eval g x := by
  induction f with
  | leaf a =>
    cases g with
    | leaf b =>
      constructor
      · intro h _
        exact h
      · intro h
        exact h (fun j => Fin.elim0 j)
  | node l r ihl ihr =>
    cases g with
    | node L R =>
      change (Pointwise l L ∧ Pointwise r R) ↔ _
      rw [ihl,ihr]
      constructor
      · intro h x
        cases e : x 0
        · simpa [eval,e] using h.1 (fun j => x j.succ)
        · simpa [eval,e] using h.2 (fun j => x j.succ)
      · intro h
        constructor
        · intro x
          simpa [eval] using h (Fin.cases false x)
        · intro x
          simpa [eval] using h (Fin.cases true x)

theorem step_vertex_zero {n : Nat} (x : Vertex n) :
    setBit (Fin.cases false x) 0 true = Fin.cases true x := by
  funext i
  exact Fin.cases (by simp [setBit]) (fun j => by simp [setBit,Fin.succ_ne_zero]) i

theorem step_vertex_succ {n : Nat} (a : Bool) (x : Vertex n) (i : Fin n) :
    setBit (Fin.cases a x) i.succ true = Fin.cases a (setBit x i true) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hn : (0 : Fin (n+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
    simp [setBit,hn]
  · by_cases h : k = i
    · subst k
      simp [setBit]
    · have hs : k.succ ≠ i.succ := fun z => h (Fin.succ_inj.mp z)
      simp [setBit,h,hs]

theorem ofFn_increasing (n : Nat) (f : Vertex n → Int)
    (h : ∀ (x : Vertex n) i, x i = false → f x ≤ f (setBit x i true)) :
    Increasing (ofFn n f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change Increasing (ofFn n _) ∧ Increasing (ofFn n _) ∧ Pointwise (ofFn n _) (ofFn n _)
    have lift : ∀ (b : Bool) (x : Vertex n) (i : Fin n), x i = false →
        f (Fin.cases b x) ≤ f (Fin.cases b (setBit x i true)) := by
      intro b x i hi
      have hh : Fin.cases b x i.succ = false := by simpa using hi
      simpa [step_vertex_succ] using h (Fin.cases b x) i.succ hh
    refine ⟨ih _ (lift false), ih _ (lift true), ?_⟩
    rw [pointwise_iff_eval]
    intro x
    simp only [eval_ofFn]
    simpa [step_vertex_zero] using h (Fin.cases false x) (0 : Fin (n+1)) rfl

theorem ofFn_decreasing (n : Nat) (f : Vertex n → Int)
    (h : ∀ (x : Vertex n) i, x i = false → f (setBit x i true) ≤ f x) :
    Decreasing (ofFn n f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change Decreasing (ofFn n _) ∧ Decreasing (ofFn n _) ∧ Pointwise (ofFn n _) (ofFn n _)
    have lift : ∀ (b : Bool) (x : Vertex n) (i : Fin n), x i = false →
        f (Fin.cases b (setBit x i true)) ≤ f (Fin.cases b x) := by
      intro b x i hi
      have hh : Fin.cases b x i.succ = false := by simpa using hi
      simpa [step_vertex_succ] using h (Fin.cases b x) i.succ hh
    refine ⟨ih _ (lift false), ih _ (lift true), ?_⟩
    rw [pointwise_iff_eval]
    intro x
    simp only [eval_ofFn]
    simpa [step_vertex_zero] using h (Fin.cases false x) (0 : Fin (n+1)) rfl

theorem const_values_of_profile {n : Nat} {f : Vertex n → Int}
    (h : Constant (ofFn n f)) : ∃ a, ∀ x, f x = a := by
  obtain ⟨a,ha⟩ := h
  have uni : ∀ (m : Nat) (x : Vertex m), eval (uniform m a) x = a := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro x; simp [uniform,eval,ih]
  exact ⟨a, fun x => by rw [← eval_ofFn n f x,ha,uni]⟩

theorem functional_energy_quantized {n : Nat} (A C : Vertex n → Int) {penalty : Int}
    (ha : ∀ x i, x i = false → A x ≤ A (setBit x i true))
    (hc : ∀ x i, x i = false → C (setBit x i true) ≤ C x)
    (hp : 0 ≤ penalty)
    (h : 18 ≤ penalty ∨ ¬ (∃ a, ∀ x, A x = a) ∨ ¬ (∃ c, ∀ x, C x = c)) :
    18 ≤ scaledEnergyGap penalty (ofFn n A) (ofFn n C) := by
  apply energy_gap_quantized (ofFn_increasing n A ha) (ofFn_decreasing n C hc) hp
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (fun z => h (const_values_of_profile z)))
  · exact Or.inr (Or.inr (fun z => h (const_values_of_profile z)))

end IntProfile

def norm3 (a b c : Int) : Int := a*a+b*b+c*c

theorem squared_deviation_split (a b c z d o : Int) (h : a+b+c = 0) :
    norm3 (a-z) (b-d) (c-o) =
      norm3 a b c + norm3 z d o - 2*(a*(z-d)+c*(o-d)) := by
  have hb : b = -a-c := by omega
  rw [hb]
  simp only [norm3, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul]
  simp only [Int.mul_comm a z, Int.mul_comm a d, Int.mul_comm c o, Int.mul_comm c d,
    Int.mul_comm a c]
  omega

namespace IntProfile

def affine {n : Nat} (m b : Int) : IntProfile n → IntProfile n
  | .leaf v => .leaf (m*v+b)
  | .node l r => .node (affine m b l) (affine m b r)

theorem top_mass_affine {n : Nat} (f : IntProfile n) (m b : Int) :
    topMass (affine m b f) = m*topMass f + b*(3:Int)^n := by
  induction f with
  | leaf _ => simp [affine,topMass]
  | @node d l r ihl ihr =>
    have hpow : b*((3:Int)^d*3) = 3*(b*(3:Int)^d) := by
      rw [← Int.mul_assoc, Int.mul_comm (b*(3:Int)^d) 3]
    simp only [affine,topMass,ihl,ihr,Int.pow_succ,Int.mul_add,hpow,Int.mul_left_comm m 2]
    omega

theorem bottom_mass_affine {n : Nat} (f : IntProfile n) (m b : Int) :
    bottomMass (affine m b f) = m*bottomMass f + b*(3:Int)^n := by
  induction f with
  | leaf _ => simp [affine,bottomMass]
  | @node d l r ihl ihr =>
    have hpow : b*((3:Int)^d*3) = 3*(b*(3:Int)^d) := by
      rw [← Int.mul_assoc, Int.mul_comm (b*(3:Int)^d) 3]
    simp only [affine,bottomMass,ihl,ihr,Int.pow_succ,Int.mul_add,hpow,Int.mul_left_comm m 2]
    omega

theorem top_moment_affine {n : Nat} (f : IntProfile n) (m b : Int) :
    topMoment (affine m b f) = m*topMoment f := by
  induction f with
  | leaf _ => simp [affine,topMoment]
  | node l r ihl ihr =>
    rw [affine,topMoment,ihl,ihr,top_mass_affine,top_mass_affine,topMoment]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm]
    omega

theorem bottom_moment_affine {n : Nat} (f : IntProfile n) (m b : Int) :
    bottomMoment (affine m b f) = m*bottomMoment f := by
  induction f with
  | leaf _ => simp [affine,bottomMoment]
  | node l r ihl ihr =>
    rw [affine,bottomMoment,ihl,ihr,bottom_mass_affine,bottom_mass_affine,bottomMoment]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm]
    omega

theorem scaled_energy_exact_row_moments {n : Nat} (penalty shift : Int)
    (upper lower : IntProfile n) :
    scaledEnergyGap penalty upper lower =
      penalty - 6 * (momentRows (topRows (affine 3 shift upper)) +
                     momentRows (bottomRows (affine 3 shift lower))) := by
  rw [top_moment_exact, bottom_moment_exact, top_moment_affine,bottom_moment_affine]
  unfold scaledEnergyGap
  omega

end IntProfile

theorem scaled_balance_decrease (a b c : Int) :
    norm3 a b c - norm3 (a-3) (b+3) c = 6*(a-b)-18 := by
  simp only [norm3, Int.sub_eq_add_neg,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg]
  omega

theorem scaled_balance_strict (a b c : Int) (h : b+6≤a) :
    18 ≤ norm3 a b c - norm3 (a-3) (b+3) c := by rw [scaled_balance_decrease]; omega

end PrimeFlipSpecial

#print axioms PrimeFlipSpecial.fits_fix
#print axioms PrimeFlipSpecial.extrema_opposite
#print axioms PrimeFlipSpecial.left_unique
#print axioms PrimeFlipSpecial.right_unique
#print axioms PrimeFlipSpecial.left_strict
#print axioms PrimeFlipSpecial.right_strict
#print axioms PrimeFlipSpecial.edge_agreement
#print axioms PrimeFlipSpecial.fits_change_free
#print axioms PrimeFlipSpecial.square_eq_of_bits
#print axioms PrimeFlipSpecial.square_edge_sign
#print axioms PrimeFlipSpecial.square_parallel_sign
#print axioms PrimeFlipSpecial.blend_step
#print axioms PrimeFlipSpecial.parallel_global_sign
#print axioms PrimeFlipSpecial.common_orientation
#print axioms PrimeFlipSpecial.IntProfile.mass_shift
#print axioms PrimeFlipSpecial.IntProfile.moment_shift
#print axioms PrimeFlipSpecial.IntProfile.top_mass_exact
#print axioms PrimeFlipSpecial.IntProfile.bottom_mass_exact
#print axioms PrimeFlipSpecial.IntProfile.top_moment_exact
#print axioms PrimeFlipSpecial.IntProfile.bottom_moment_exact
#print axioms PrimeFlipSpecial.IntProfile.top_mass_mono
#print axioms PrimeFlipSpecial.IntProfile.bottom_mass_mono
#print axioms PrimeFlipSpecial.IntProfile.top_equal_of_le
#print axioms PrimeFlipSpecial.IntProfile.bottom_equal_of_le
#print axioms PrimeFlipSpecial.IntProfile.increasing_moment_sign
#print axioms PrimeFlipSpecial.IntProfile.decreasing_moment_sign
#print axioms PrimeFlipSpecial.IntProfile.increasing_zero_constant
#print axioms PrimeFlipSpecial.IntProfile.decreasing_zero_constant
#print axioms PrimeFlipSpecial.IntProfile.uniform_top_moment
#print axioms PrimeFlipSpecial.IntProfile.uniform_bottom_moment
#print axioms PrimeFlipSpecial.IntProfile.energy_gap_nonnegative
#print axioms PrimeFlipSpecial.IntProfile.energy_gap_quantized
#print axioms PrimeFlipSpecial.IntProfile.energy_zero_iff
#print axioms PrimeFlipSpecial.IntProfile.split_vertex
#print axioms PrimeFlipSpecial.IntProfile.eval_ofFn
#print axioms PrimeFlipSpecial.IntProfile.pointwise_iff_eval
#print axioms PrimeFlipSpecial.IntProfile.ofFn_increasing
#print axioms PrimeFlipSpecial.IntProfile.ofFn_decreasing
#print axioms PrimeFlipSpecial.IntProfile.const_values_of_profile
#print axioms PrimeFlipSpecial.IntProfile.functional_energy_quantized
#print axioms PrimeFlipSpecial.squared_deviation_split
#print axioms PrimeFlipSpecial.IntProfile.top_mass_affine
#print axioms PrimeFlipSpecial.IntProfile.bottom_mass_affine
#print axioms PrimeFlipSpecial.IntProfile.top_moment_affine
#print axioms PrimeFlipSpecial.IntProfile.bottom_moment_affine
#print axioms PrimeFlipSpecial.IntProfile.scaled_energy_exact_row_moments
#print axioms PrimeFlipSpecial.scaled_balance_decrease
#print axioms PrimeFlipSpecial.scaled_balance_strict
