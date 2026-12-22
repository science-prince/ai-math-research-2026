import Std
namespace Diamond109385

abbrev Bits (n : Nat) := Fin n → Bool
def Inc {n : Nat} (a b : Bits n) : Prop := ∀ i, a i = true → b i = true
def put {n : Nat} (x : Bits n) (i : Fin n) : Bits n :=
  fun j => if j = i then true else x j

@[simp] theorem put_self {n : Nat} (x : Bits n) (i : Fin n) : put x i i = true := by simp [put]
@[simp] theorem put_other {n : Nat} (x : Bits n) {i j : Fin n} (h : j ≠ i) :
    put x i j = x j := by simp [put, h]

theorem put_comm {n : Nat} (x : Bits n) (i j : Fin n) :
    put (put x i) j = put (put x j) i := by
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [put, hki, hkj]

def fill {n : Nat} (x : Bits n) : List (Fin n) → Bits n
  | [] => x
  | i :: l => fill (put x i) l

theorem fill_mem {n : Nat} (x : Bits n) (xs : List (Fin n)) (i : Fin n) :
    fill x xs i = true ↔ x i = true ∨ i ∈ xs := by
  induction xs generalizing x with
  | nil => simp [fill]
  | cons j js ih =>
    simp only [fill, ih, List.mem_cons]
    by_cases h : i = j
    · simp [put, h]
    · simp [put, h]

theorem fill_append {n : Nat} (x : Bits n) (xs ys : List (Fin n)) :
    fill x (xs ++ ys) = fill (fill x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons i xs ih => exact ih (put x i)

def Walk {n : Nat} (F : Bits n → Prop) (x : Bits n) : List (Fin n) → Prop
  | [] => F x
  | i :: l => x i = false ∧ F x ∧ Walk F (put x i) l

def Diamond {n : Nat} (F : Bits n → Prop) : Prop :=
  ∀ x i j, i ≠ j → x i = false → x j = false →
    F x → F (put x i) → F (put (put x i) j) → F (put x j)

theorem walk_first {n : Nat} {F : Bits n → Prop}
    {x : Bits n} {xs : List (Fin n)} (h : Walk F x xs) : F x := by
  cases xs with
  | nil => exact h
  | cons _ _ => exact h.2.1

theorem walk_swap {n : Nat} {F : Bits n → Prop} (hd : Diamond F)
    {x : Bits n} {i j : Fin n} {xs : List (Fin n)} (h : Walk F x (i :: j :: xs)) :
    Walk F x (j :: i :: xs) := by
  rcases h with ⟨hi,hx,hj',hxi,ht⟩
  have hij : i ≠ j := by
    intro he
    subst j
    simp at hj'
  have hj : x j = false := by simpa [put,Ne.symm hij] using hj'
  have hxj : F (put x j) := hd x i j hij hi hj hx hxi (walk_first ht)
  refine ⟨hj,hx,?_,hxj,?_⟩
  · simpa [put,hij] using hi
  · rw [put_comm]
    exact ht

theorem walk_perm {n : Nat} {F : Bits n → Prop} (hd : Diamond F)
    {xs ys : List (Fin n)} (p : xs.Perm ys) :
    ∀ x, Walk F x xs → Walk F x ys := by
  induction p with
  | nil => intro x h; exact h
  | cons i p ih =>
    intro x h
    exact ⟨h.1,h.2.1,ih (put x i) h.2.2⟩
  | swap i j xs =>
    intro x h
    exact walk_swap hd h
  | trans p q ip iq =>
    intro x h
    exact iq x (ip x h)

theorem walk_cut {n : Nat} {F : Bits n → Prop} {xs ys : List (Fin n)}
    (x : Bits n) (h : Walk F x (xs ++ ys)) :
    Walk F (fill x xs) ys := by
  induction xs generalizing x with
  | nil => exact h
  | cons i xs ih => exact ih (put x i) h.2.2

theorem fill_filter {n : Nat} {x z : Bits n} {xs : List (Fin n)}
    (lo : Inc x z) (hi : Inc z (fill x xs)) :
    fill x (xs.filter z) = z := by
  funext i
  have q : fill x (xs.filter z) i = true ↔ z i = true := by
    rw [fill_mem,List.mem_filter]
    constructor
    · intro h
      exact h.elim (lo i) And.right
    · intro hz
      rcases (fill_mem x xs i).mp (hi i hz) with hx | hm
      · exact Or.inl hx
      · exact Or.inr ⟨hm,hz⟩
  cases hg : fill x (xs.filter z) i <;> cases hz : z i <;> simp_all

theorem walk_fills {n : Nat} {F : Bits n → Prop} (hd : Diamond F)
    {x z : Bits n} {xs : List (Fin n)} (h : Walk F x xs)
    (lo : Inc x z) (hi : Inc z (fill x xs)) : F z := by
  let ys := xs.filter z
  let zs := xs.filter (fun i => !z i)
  have p : (ys ++ zs).Perm xs := List.filter_append_perm z xs
  have w := walk_perm hd p.symm x h
  have t := walk_first (walk_cut x w)
  rw [show fill x ys = z from fill_filter lo hi] at t
  exact t

#print axioms walk_swap
#print axioms walk_perm
#print axioms walk_fills

def Cube {n : Nat} (F : Bits n → Prop) (a b : Bits n) : Prop :=
  Inc a b ∧ ∀ z, Inc a z → Inc z b → F z

def Prime {n : Nat} (F : Bits n → Prop) (a b : Bits n) : Prop :=
  Cube F a b ∧
    ∀ c d, Inc c a → Inc b d → Cube F c d → c = a ∧ d = b

theorem inc_refl {n : Nat} (x : Bits n) : Inc x x := fun _ h => h

theorem inc_trans {n : Nat} {a b c : Bits n} (h : Inc a b) (t : Inc b c) :
    Inc a c := fun i hi => t i (h i hi)

theorem inc_put {n : Nat} (x : Bits n) (j : Fin n) : Inc x (put x j) := by
  intro i hi
  by_cases h : i = j <;> simp [put,h,hi]

theorem inc_fill {n : Nat} (x : Bits n) (xs : List (Fin n)) :
    Inc x (fill x xs) := fun i hi => (fill_mem x xs i).mpr (Or.inl hi)

theorem cube_from_walk {n : Nat} {F : Bits n → Prop} (hd : Diamond F)
    {a : Bits n} {xs : List (Fin n)} (h : Walk F a xs) :
    Cube F a (fill a xs) := ⟨inc_fill a xs, fun _ l u => walk_fills hd h l u⟩

theorem walk_from_cube {n : Nat} {F : Bits n → Prop} {a : Bits n}
    {xs : List (Fin n)} (hf : Cube F a (fill a xs))
    (nd : xs.Nodup) (fresh : ∀ i ∈ xs, a i = false) : Walk F a xs := by
  induction xs generalizing a with
  | nil => exact hf.2 a (inc_refl a) hf.1
  | cons i l ih =>
    refine ⟨fresh i (by simp),hf.2 a (inc_refl a) hf.1,?_⟩
    have il : i ∉ l := (List.nodup_cons.mp nd).1
    apply ih
    · refine ⟨inc_fill (put a i) l,fun z lp up => ?_⟩
      exact hf.2 z (inc_trans (inc_put a i) lp) up
    · exact (List.nodup_cons.mp nd).2
    · intro j jl
      have h : j ≠ i := fun e => il (e ▸ jl)
      simp [put,h,fresh j (List.mem_cons_of_mem _ jl)]

theorem walk_join {n : Nat} {F : Bits n → Prop} {xs ys : List (Fin n)}
    {x : Bits n} (h : Walk F x xs) (t : Walk F (fill x xs) ys) :
    Walk F x (xs ++ ys) := by
  induction xs generalizing x with
  | nil => exact t
  | cons i xs ih => exact ⟨h.1,h.2.1,ih h.2.2 t⟩

theorem prime_right_gap {n : Nat} {F : Bits n → Prop} (hd : Diamond F)
    {a : Bits n} {xs : List (Fin n)} (hp : Prime F a (fill a xs))
    (nd : xs.Nodup) (fresh : ∀ i ∈ xs, a i = false)
    {j : Fin n} (hj : fill a xs j = false) :
    ¬ F (put (fill a xs) j) := by
  intro h
  have path := walk_from_cube hp.1 nd fresh
  have one : Walk F (fill a xs) [j] := ⟨hj,hp.1.2 _ hp.1.1 (inc_refl _), h⟩
  have c := cube_from_walk hd (walk_join path one)
  rw [fill_append] at c
  have he := (hp.2 a (put (fill a xs) j) (inc_refl a) (inc_put _ _) c).2
  have diff := congrFun he j
  simp [hj] at diff

theorem prime_left_gap {n : Nat} {F : Bits n → Prop} (hd : Diamond F)
    {a : Bits n} {j : Fin n} (hj : a j = false) {xs : List (Fin n)}
    (hp : Prime F (put a j) (fill (put a j) xs))
    (nd : xs.Nodup) (fresh : ∀ i ∈ xs, put a j i = false) :
    ¬ F a := by
  intro h
  have path := walk_from_cube hp.1 nd fresh
  have w : Walk F a (j :: xs) := ⟨hj,h,path⟩
  have c := cube_from_walk hd w
  have eq := (hp.2 a (fill (put a j) xs) (inc_put _ _) (inc_refl _) c).1
  have he := congrFun eq j
  simp [hj] at he

#print axioms cube_from_walk
#print axioms walk_from_cube
#print axioms prime_right_gap
#print axioms prime_left_gap


def bx (a b : Bool) : Bool := a != b
@[simp] theorem bx0 (a : Bool) : bx false a = a := by cases a <;> rfl
@[simp] theorem bx0r (a : Bool) : bx a false = a := by cases a <;> rfl
@[simp] theorem bxself (a : Bool) : bx a a = false := by cases a <;> rfl
theorem bxcomm (a b : Bool) : bx a b = bx b a := by cases a <;> cases b <;> rfl
theorem bxassoc (a b c : Bool) : bx (bx a b) c = bx a (bx b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem bx_eq_false {a b : Bool} : bx a b = false ↔ a = b := by
  cases a <;> cases b <;> decide
theorem bx_unshift (a b c : Bool) (h : bx a b = c) : bx a c = b := by
  rw [←h, ←bxassoc, bxself, bx0]

inductive SignPath {n : Nat} (E : Fin n → Fin n → Bool → Prop) :
    Fin n → Fin n → Bool → Prop
  | nil (i) : SignPath E i i false
  | next {i j k p q} : SignPath E i j p → E j k q → SignPath E i k (bx p q)

theorem signPath_edge {n : Nat} {E : Fin n → Fin n → Bool → Prop}
    {i j : Fin n} {p : Bool} (h : E i j p) : SignPath E i j p := by
  simpa only [bx0] using SignPath.next (SignPath.nil i) h

theorem signPath_join {n : Nat} {E : Fin n → Fin n → Bool → Prop}
    {i j k : Fin n} {p q : Bool} (h : SignPath E i j p) (t : SignPath E j k q) :
    SignPath E i k (bx p q) := by
  induction t with
  | nil => simpa only [bx0r] using h
  | next _ ee ht =>
    rw [←bxassoc]
    exact SignPath.next ht ee

def SymmetricEdges {n : Nat} (E : Fin n → Fin n → Bool → Prop) : Prop :=
  ∀ i j p, E i j p → E j i p

theorem signPath_reverse {n : Nat} {E : Fin n → Fin n → Bool → Prop}
    (es : SymmetricEdges E) {i j : Fin n} {p : Bool} (h : SignPath E i j p) :
    SignPath E j i p := by
  induction h with
  | nil => exact SignPath.nil _
  | next _ ee ih =>
    rw [bxcomm]
    exact signPath_join (signPath_edge (es _ _ _ ee)) ih

def Satisfies {n : Nat} (E : Fin n → Fin n → Bool → Prop) (z : Bits n) : Prop :=
  ∀ i j p, E i j p → bx (z i) (z j) = p

theorem pathOddCancel {a b c : Bool} : bx (bx a b) (bx b c) = bx a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem parity_of_path' {n : Nat} {E : Fin n → Fin n → Bool → Prop}
    {z : Bits n} (h : Satisfies E z) {i j : Fin n} {p : Bool} (w : SignPath E i j p) :
    bx (z i) (z j) = p := by
  induction w with
  | nil => exact bxself _
  | next _ ee ih => rw [←ih, ←h _ _ _ ee, pathOddCancel]

def Reach {n : Nat} (E : Fin n → Fin n → Bool → Prop) (i j : Fin n) : Prop :=
  ∃ p, SignPath E i j p

theorem reach_refl {n : Nat} (E : Fin n → Fin n → Bool → Prop) (i : Fin n) : Reach E i i :=
  ⟨false, SignPath.nil i⟩

theorem reach_trans {n : Nat} {E : Fin n → Fin n → Bool → Prop} {i j k : Fin n}
    (h : Reach E i j) (t : Reach E j k) : Reach E i k := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,t⟩ := t
  exact ⟨_, signPath_join h t⟩

theorem reach_symm {n : Nat} {E : Fin n → Fin n → Bool → Prop} (es : SymmetricEdges E)
    {i j : Fin n} (h : Reach E i j) : Reach E j i := by
  obtain ⟨p,h⟩ := h
  exact ⟨p, signPath_reverse es h⟩

theorem bounded_min {P : Nat → Prop} (k : Nat) :
    (∃ q ≤ k, P q) → ∃ m ≤ k, P m ∧ ∀ q < m, ¬ P q := by
  classical
  induction k with
  | zero =>
    rintro ⟨q,h,p⟩
    obtain rfl : q = 0 := by omega
    exact ⟨0,by omega,p,by omega⟩
  | succ k ih =>
    intro hp
    by_cases t : ∃ q ≤ k, P q
    · obtain ⟨a,h,p,m⟩ := ih t
      exact ⟨a,by omega,p,m⟩
    · obtain ⟨a,h,p⟩ := hp
      have he : a = k + 1 := by
        by_cases c : a = k+1
        · exact c
        · exact False.elim (t ⟨a,by omega,p⟩)
      subst a
      exact ⟨k+1,by omega,p,fun q hq hP => t ⟨q,by omega,hP⟩⟩

theorem minimal_component {n : Nat} {E : Fin n → Fin n → Bool → Prop}
    (i : Fin n) : ∃ r : Fin n, Reach E r i ∧ ∀ k : Fin n, Reach E k i → r.val ≤ k.val := by
  let P (q : Nat) := ∃ g : Fin n, g.val = q ∧ Reach E g i
  obtain ⟨m,_,⟨r,he,hr⟩,hm⟩ := bounded_min (P := P) i.val ⟨i.val,by omega,i,rfl,reach_refl E i⟩
  refine ⟨r,hr,fun k hk => ?_⟩
  by_cases hn : k.val < r.val
  · exact False.elim (hm k.val (by omega) ⟨k,rfl,hk⟩)
  · omega

theorem same_sign_if_no_odd {n : Nat} {E : Fin n → Fin n → Bool → Prop}
    (es : SymmetricEdges E) (no : ∀ i, ¬ SignPath E i i true)
    {i j : Fin n} {p q : Bool} (h : SignPath E i j p) (t : SignPath E i j q) : p=q := by
  have loop := signPath_join h (signPath_reverse es t)
  have hfalse : bx p q = false := by
    cases e : bx p q with
    | false => rfl
    | true => exact (no i (e ▸ loop)).elim
  exact bx_eq_false.mp hfalse

theorem consistent_iff_no_odd_closed_walk {n : Nat} {E : Fin n → Fin n → Bool → Prop}
    (es : SymmetricEdges E) : (∃ z : Bits n, Satisfies E z) ↔ ∀ i, ¬ SignPath E i i true := by
  constructor
  · rintro ⟨z,H⟩ i hp
    have h := parity_of_path' H hp
    simp at h
  · intro no
    classical
    let r (i : Fin n) := Classical.choose (minimal_component (E := E) i)
    have ri (i : Fin n) := (Classical.choose_spec (minimal_component (E := E) i)).1
    have rmin (i k : Fin n) := (Classical.choose_spec (minimal_component (E := E) i)).2 k
    let z : Bits n := fun i => Classical.choose (ri i)
    have zp (i : Fin n) := Classical.choose_spec (ri i)
    refine ⟨z,?_⟩
    intro i j p e
    have w := signPath_edge e
    have ij : Reach E i j := ⟨p,w⟩
    have er : r i = r j := by
      apply Fin.ext
      exact Nat.le_antisymm
        (rmin i (r j) (reach_trans (ri j) (reach_symm es ij)))
        (rmin j (r i) (reach_trans (ri i) ij))
    have zi : SignPath E (r j) j (bx (z i) p) := by
      rw [←er]
      exact SignPath.next (zp i) e
    have he := same_sign_if_no_odd es no zi (zp j)
    exact bx_unshift (z i) p (z j) he

#print axioms parity_of_path'
#print axioms consistent_iff_no_odd_closed_walk


def table4 (u v w x : Bool) (i : Fin 4) : Bool :=
  if i.val = 0 then u else if i.val = 1 then v else if i.val = 2 then w else x

theorem table4_complete (F : Fin 4 → Bool) : F = table4 (F 0) (F 1) (F 2) (F 3) := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have hh : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    exact hh i
  rcases hi with h | h | h | h <;> subst i <;> rfl

def translate2 (p q : Bool) (i : Fin 4) : Fin 4 :=
  ⟨(bx (i.val.testBit 0) p).toNat + 2*(bx (i.val.testBit 1) q).toNat, by
      cases bx (i.val.testBit 0) p <;> cases bx (i.val.testBit 1) q <;> decide⟩

def localOK (F : Fin 4 → Bool) : Bool := !(F 0 && F 3 && bx (F 1) (F 2))

def signedOK (F : Fin 4 → Bool) (p q : Bool) : Bool :=
  (List.finRange 4).all fun m =>
    if !F m && (List.finRange 4).all (fun j => j == m || F j) then
      bx (bx (m.val.testBit 0) (m.val.testBit 1)) (bx p q) == false
    else true

theorem local_oriented_iff_signed (F : Fin 4 → Bool) (p q : Bool) :
    localOK (fun i => F (translate2 p q i)) = signedOK F p q := by
  have h : ∀ a b c d p q : Bool,
      let G := table4 a b c d
      localOK (fun i => G (translate2 p q i)) = signedOK G p q := by decide
  rw [table4_complete F]
  exact h _ _ _ _ _ _

def val (mask x : Nat) : Bool := mask.testBit x
def bitset (x i : Nat) : Nat := x ||| (1 <<< i)
def corners (n : Nat) := List.range (2^n)
def coords (n : Nat) := List.range n

def diamondTest (n mask z : Nat) : Bool :=
  (corners n).all fun a =>
    (coords n).all fun i =>
      (coords n).all fun j =>
        if i < j && !(a.testBit i) && !(a.testBit j) then
          let F := fun x => val mask (x ^^^ z)
          !(F a && F (bitset (bitset a i) j) && bx (F (bitset a i)) (F (bitset a j)))
        else true

def admits (n mask : Nat) : Bool := (corners n).any (diamondTest n mask)
def binateTest (n mask : Nat) : Bool :=
  (coords n).all fun i =>
    (corners n).any (fun x => !x.testBit i && val mask x && !val mask (bitset x i))
    && (corners n).any (fun x => !x.testBit i && !val mask x && val mask (bitset x i))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem binate3_orientable :
   (List.range 256).all (fun f => !(binateTest 3 f) || admits 3 f) = true := by decide

theorem binate4_obstruction : binateTest 4 985 = true ∧ admits 4 985 = false := by decide

theorem binate4_diamond_nonconvex_witness : binateTest 4 6648 = true ∧ diamondTest 4 6648 0 = true
    ∧ val 6648 8 = true ∧ val 6648 9 = false ∧ val 6648 11 = true := by decide

#print axioms local_oriented_iff_signed
#print axioms binate3_orientable
#print axioms binate4_obstruction
#print axioms binate4_diamond_nonconvex_witness


def Cofactor {n : Nat} {A : Type} (F : A → Bits n → Prop) (C : A → Prop) (x : Bits n) : Prop :=
  ∀ v, C v → F v x

theorem cofactor_diamond {n : Nat} {A : Type} (F : A → Bits n → Prop)
    (H : ∀ v, Diamond (F v)) (C : A → Prop) :
    Diamond (Cofactor F C) := by
  intro x i j neq hi hj h₀ h₁ h₂ v hv
  exact H v x i j neq hi hj (h₀ v hv) (h₁ v hv) (h₂ v hv)

def JointPrime {n : Nat} {A : Type} (F : A → Bits n → Prop)
    (Larger : (A → Prop) → Prop) (C : A → Prop) (x y : Bits n) : Prop :=
  Prime (Cofactor F C) x y ∧ ∀ C', Larger C' → ¬ Cube (Cofactor F C') x y

theorem joint_prime_projects {n : Nat} {A : Type} (F : A → Bits n → Prop)
    (H : ∀ v, Diamond (F v)) (Larger : (A → Prop) → Prop) (C : A → Prop)
    {x : Bits n} {xs : List (Fin n)}
    (hp : JointPrime F Larger C x (fill x xs))
    (nd : xs.Nodup) (fresh : ∀ i ∈ xs, x i = false) :
    Walk (Cofactor F C) x xs ∧
    (∀ j, fill x xs j = false → ¬ Cofactor F C (put (fill x xs) j)) ∧
    (∀ a j, a j = false → x = put a j → ¬ Cofactor F C a) ∧
    ∀ C', Larger C' → ¬ Walk (Cofactor F C') x xs := by
  refine ⟨walk_from_cube hp.1.1 nd fresh, ?_, ?_, ?_⟩
  · intro j hj
    exact prime_right_gap (cofactor_diamond F H C) hp.1 nd fresh hj
  · intro a j hj he
    subst x
    exact prime_left_gap (cofactor_diamond F H C) hj hp.1 nd fresh
  · intro C' hC' h
    exact hp.2 C' hC' (cube_from_walk (cofactor_diamond F H C') h)

theorem signed_bulk_balance {m n : Nat} (Embed : Fin m → Fin n)
    (E : Fin n → Fin n → Bool → Prop) (sym : SymmetricEdges E) :
    (∃ z : Bits m, Satisfies (fun i j s => E (Embed i) (Embed j) s) z)
    ↔ ∀ i, ¬ SignPath (fun i j s => E (Embed i) (Embed j) s) i i true := by
  apply consistent_iff_no_odd_closed_walk
  intro i j s h
  exact sym _ _ _ h

#print axioms cofactor_diamond
#print axioms joint_prime_projects
#print axioms signed_bulk_balance

end Diamond109385
