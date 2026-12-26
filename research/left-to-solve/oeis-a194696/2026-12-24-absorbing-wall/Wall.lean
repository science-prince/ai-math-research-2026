import Lean
set_option autoImplicit false
set_option warningAsError true
namespace WideWall
abbrev P := Int × Int
abbrev Graph := P → P → Prop
def U (p : P) : Int := p.1 + p.2
def inside (x u : Int) (p : P) : Prop := x ≤ p.1 ∧ u ≤ U p
def delta (diag : Bool) : Int := if diag then 2 else 1
def a (p q : P) : P := (p.1,q.2)
def b (p q : P) : P := (q.1,p.2)
def axis (p q : P) : Prop :=
  ((q.1 = p.1+1 ∨ q.1=p.1-1) ∧ q.2=p.2) ∨
  (q.1=p.1 ∧ (q.2=p.2+1 ∨ q.2=p.2-1))
def diagonal (p q : P) : Prop :=
  (q.1=p.1+1 ∨ q.1=p.1-1) ∧ (q.2=p.2+1 ∨ q.2=p.2-1)
def unit (d : Bool) (p q : P) : Prop := if d then diagonal p q else axis p q

theorem unit_sym (d : Bool) (p q : P) (h : unit d p q) : unit d q p := by
  cases d <;> simp [unit, axis, diagonal] at * <;> omega

theorem x_span (d : Bool) (p q : P) (h : unit d p q) : p.1-1 ≤ q.1 ∧ q.1 ≤ p.1+1 := by
  cases d <;> simp [unit, axis, diagonal] at h <;> omega

theorem u_span (d : Bool) (p q : P) (h : unit d p q) :
    U p - delta d ≤ U q ∧ U q ≤ U p + delta d := by
  cases d <;> simp [unit, axis, diagonal] at h <;> simp [U, delta] <;> omega

theorem old_endpoints (d : Bool) (x u : Int) (p q : P)
    (h : unit d p q) (new : inside (x+1) (u+delta d) q) :
    inside x u p ∧ inside x u q := by
  have hX := x_span d p q h
  have hU := u_span d p q h
  cases d <;> simp [inside,delta] at * <;> omega

theorem old_cell (x u : Int) (p q : P) (h : unit true p q)
    (new : inside (x+1) (u+2) q) : inside x u (a p q) ∧ inside x u (b p q) := by
  simp [unit,diagonal] at h
  simp [inside, U, a, b] at *
  omega

theorem crossed_diag (p q : P) (h : unit true p q) : unit true (a p q) (b p q) := by
  simp [unit,diagonal,a,b] at *
  omega

structure S where
  g : Graph
  occ : P → Prop
  live : P → P → Prop

def same (x u : Int) (s t : S) : Prop :=
  (∀ p, inside x u p → (s.occ p ↔ t.occ p)) ∧
  (∀ p q, inside x u p → inside x u q → (s.g p q ↔ t.g p q)) ∧
  (∀ p v, inside x u p → (s.live p v ↔ t.live p v))

def shadow (x u : Int) (s : S) : S :=
  ⟨fun p q => inside x u p ∧ inside x u q ∧ s.g p q,
   fun p => inside x u p ∧ s.occ p,
   fun p v => inside x u p ∧ s.live p v⟩

def safe (d : Bool) (s : S) (p q : P) : Prop := ¬s.g p q ∧ (d = true → ¬s.g (a p q) (b p q))

def raw (d : Bool) (turn : P → P → P → Prop) (s : S) (p q : P) : Prop :=
  unit d p q ∧ ∃ v, s.live p v ∧ turn v p q

def free (d : Bool) (turn : P → P → P → Prop) (s : S) (p q : P) : Prop :=
  raw d turn s p q ∧ safe d s p q

def born (d : Bool) (turn : P → P → P → Prop) (s : S) (p q : P) : Prop :=
  free d turn s p q ∧ (d = true → ¬free d turn s (a p q) (b p q) ∧
                                     ¬free d turn s (b p q) (a p q))

def next (d : Bool) (turn : P → P → P → Prop) (s : S) : S :=
  ⟨fun p q => s.g p q ∨ born d turn s p q ∨ born d turn s q p,
   fun p => s.occ p ∨ ∃ q, born d turn s q p,
   fun p v => ¬s.occ p ∧ born d turn s v p ∧ (∀ w, born d turn s w p → w=v)⟩

theorem shadow_same (x u : Int) (s : S) : same x u s (shadow x u s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp [shadow,hp]
  · intro p q hp hq
    simp [shadow,hp,hq]
  · intro p v hp
    simp [shadow,hp]

theorem free_local (d : Bool) (turn : P → P → P → Prop) (x u : Int) (s t : S)
    (h : same x u s t) (p q : P) (hp : inside x u p) (hq : inside x u q)
    (hc : d = true → inside x u (a p q) ∧ inside x u (b p q)) :
    (free d turn s p q ↔ free d turn t p q) := by
  have hg := h.2.1 p q hp hq
  have hv := h.2.2 p
  have ha : (d = true → ¬s.g (a p q) (b p q)) ↔ (d = true → ¬t.g (a p q) (b p q)) := by
    constructor
    · intro l hd z
      exact l hd ((h.2.1 (a p q) (b p q) (hc hd).1 (hc hd).2).mpr z)
    · intro l hd z
      exact l hd ((h.2.1 (a p q) (b p q) (hc hd).1 (hc hd).2).mp z)
  simp only [free,raw,safe,hg,ha]
  constructor <;> (rintro ⟨⟨hu,v,hv',ht⟩,hh⟩)
  · exact ⟨⟨hu,v,(hv v hp).mp hv',ht⟩,hh⟩
  · exact ⟨⟨hu,v,(hv v hp).mpr hv',ht⟩,hh⟩

theorem born_local (d : Bool) (turn : P → P → P → Prop) (x u : Int) (s t : S)
    (h : same x u s t) (p q : P) (hq : inside (x+1) (u+delta d) q) :
    (born d turn s p q ↔ born d turn t p q) := by
  by_cases hu : unit d p q
  · have base := old_endpoints d x u p q hu hq
    have hc : d = true → inside x u (a p q) ∧ inside x u (b p q) := by
      intro eq
      subst d
      exact old_cell x u p q hu hq
    have E := free_local d turn x u s t h p q base.1 base.2 hc
    have C : (d = true → ¬free d turn s (a p q) (b p q) ∧ ¬free d turn s (b p q) (a p q)) ↔
             (d = true → ¬free d turn t (a p q) (b p q) ∧ ¬free d turn t (b p q) (a p q)) := by
      cases d
      · simp
      · have hd := hc rfl
        have ha : a (a p q) (b p q) = p := rfl
        have hb : b (a p q) (b p q) = q := rfl
        have hc' : a (b p q) (a p q) = q := rfl
        have he : b (b p q) (a p q) = p := rfl
        have pair1 := free_local true turn x u s t h (a p q) (b p q) hd.1 hd.2
                          (fun _ => by rw [ha,hb]; exact base)
        have pair2 := free_local true turn x u s t h (b p q) (a p q) hd.2 hd.1
                          (fun _ => by rw [hc',he]; exact base.symm)
        simp [pair1,pair2]
    exact and_congr E C
  · have f (r : S) : ¬born d turn r p q := fun e => hu e.1.1.1
    simp [f]

theorem next_local (d : Bool) (turn : P → P → P → Prop) (x u : Int) (s t : S)
    (h : same x u s t) : same (x+1) (u+delta d) (next d turn s) (next d turn t) := by
  have weaken (p : P) (hp : inside (x+1) (u+delta d) p) : inside x u p := by
    cases d <;> simp [inside,delta] at * <;> omega
  refine ⟨?_,?_,?_⟩
  · intro p hp
    simp only [next,h.1 p (weaken p hp),born_local d turn x u s t h _ p hp]
  · intro p q hp hq
    simp only [next,h.2.1 p q (weaken p hp) (weaken q hq),
      born_local d turn x u s t h p q hq,born_local d turn x u s t h q p hp]
  · intro p v hp
    simp only [next,h.1 p (weaken p hp),born_local d turn x u s t h _ p hp]

theorem shadow_local (d : Bool) (turn : P → P → P → Prop) (x u : Int) (s : S) :
    same (x+1) (u+delta d) (next d turn s) (next d turn (shadow x u s)) :=
  next_local d turn x u s (shadow x u s) (shadow_same x u s)

def run {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => run f n (f a)

theorem run_add {α : Type} (f : α → α) (m n : Nat) (v : α) :
    run f (m+n) v = run f n (run f m v) := by
  induction m generalizing v with
  | zero => simp [run]
  | succ m ih =>
      rw [show m+1+n = (m+n)+1 by omega]
      simp [run,ih]

theorem period_of_return {α : Type} (f : α → α) (p k : Nat) (v : α) (h : run f p v=v) :
    run f (k+p) v = run f k v := by
  rw [Nat.add_comm k p,run_add,h]

def mirror (h : Int) (p : P) : P := (2*h-p.1,p.2)

theorem fixed_axis (h : Int) (p : P) : mirror h p = p ↔ p.1 = h := by
  cases p
  simp [mirror]
  omega

theorem axis_no_singleton (h : Int) (g : Graph) (p q : P) (hp : p.1 = h) (hpq : g p q)
    (inv : ∀ a b, g a b → g (mirror h a) (mirror h b))
    (noAxis : ∀ a b, a.1=h → b.1=h → ¬g a b) :
    ∃ r, g p r ∧ r ≠ q := by
  refine ⟨mirror h q,?_,?_⟩
  · simpa [(fixed_axis h p).mpr hp] using inv p q hpq
  · intro eq
    exact noAxis p q hp ((fixed_axis h q).mp eq) hpq

theorem axis_no_unit_bridge (h : Int) (d : Bool) (p q : P) (hp : p.1<h) (hq : h<q.1) :
    ¬unit d p q := by
  intro h'
  have := (x_span d p q h').2
  omega

#print axioms unit_sym
#print axioms x_span
#print axioms u_span
#print axioms old_endpoints
#print axioms old_cell
#print axioms crossed_diag
#print axioms shadow_same
#print axioms free_local
#print axioms born_local
#print axioms next_local
#print axioms shadow_local
#print axioms run_add
#print axioms period_of_return
#print axioms fixed_axis
#print axioms axis_no_singleton
#print axioms axis_no_unit_bridge
end WideWall

/- Bounded symbolic wall footprint; offset heights are normalized by H.
   This is a certificate for the local candidate table, not an implementation of the full model. -/
namespace Footprint
abbrev I := Int × Int

inductive D | n | ne | e | se | s | sw | w | nw
  deriving DecidableEq, Repr

def dvec : D → I
  | .n => (0,1) | .ne => (1,1) | .e => (1,0) | .se => (1,-1)
  | .s => (0,-1) | .sw => (-1,-1) | .w => (-1,0) | .nw => (-1,1)

def turns : D → D × D
  | .n => (.nw,.ne) | .ne => (.n,.e) | .e => (.ne,.se) | .se => (.e,.s)
  | .s => (.se,.sw) | .sw => (.s,.w) | .w => (.sw,.nw) | .nw => (.w,.n)

def add (p q : I) : I := (p.1+q.1,p.2+q.2)
def cand (p : I) (a : D) : List (I × I) :=
  [(p,add p (dvec (turns a).1)),(p,add p (dvec (turns a).2))]

def spawn (L : List (I × D)) : List (I × I) := L.flatMap fun (p,a) => cand p a
def inHalf (arc : I × I) : Bool := decide (arc.1.1 < 0 ∧ arc.2.1 ≤ 0)
def lost (L : List (I × D)) : List (I × I) := (spawn L).filter (fun a => !inHalf a)
def mid2 (a : I × I) : I := add a.1 a.2

def day1Wall : List (I × D) := [((0,-1),.e),((0,1),.e)]
def day2New : List (I × D) := [((1,-2),.se),((1,2),.ne),((0,-3),.se)]
def interiorTip : I × D := ((-1,-2),.s)

theorem day2lost :
    lost day1Wall =
    [((0,-1),(1,0)),((0,-1),(1,-2)),((0,1),(1,2)),((0,1),(1,0))] := by decide

theorem day2distinct : (lost day1Wall).Nodup := by decide

theorem no_crosses_day2lost : ((lost day1Wall).map mid2).Nodup := by decide

theorem outside_day2_arrivals :
    ((lost day1Wall).map Prod.snd).count (1,0) = 2 ∧
    ((lost day1Wall).map Prod.snd).count (1,-2) = 1 ∧
    ((lost day1Wall).map Prod.snd).count (1,2) = 1 := by decide

theorem isolated_interior_down :
    cand interiorTip.1 interiorTip.2 =
      [((-1,-2),(0,-3)),((-1,-2),(-2,-3))] ∧
    ((cand interiorTip.1 interiorTip.2).filter inHalf).length = 2 := by decide

theorem day3lost :
    lost day2New =
    [((1,-2),(2,-2)),((1,-2),(1,-3)),((1,2),(1,3)),((1,2),(2,2)),
     ((0,-3),(1,-3)),((0,-3),(0,-4))] := by decide

theorem day3distinct : (lost day2New).Nodup := by decide

theorem no_crosses_day3lost : ((lost day2New).map mid2).Nodup := by decide

theorem day2loss : 2*(lost day1Wall).length = 8 := by decide
theorem day3loss : 2*(lost day2New).length = 12 := by decide

/-- Two distinct directed arrivals to a fresh point prevent its activation. -/
theorem two_arrivals_no_live (s : WideWall.S) (d : Bool)
    (turn : I → I → I → Prop) (p v w : I) (neq : v ≠ w)
    (hv : WideWall.born d turn s v p) (hw : WideWall.born d turn s w p)
    (q : I) : ¬ (WideWall.next d turn s).live p q := by
  intro l
  exact neq ((l.2.2 v hv).trans (l.2.2 w hw).symm)

/-- Positions and directions in one four-generation lower runner lap.
    Heights are relative to the initial south-going interior tip. -/
def down0 : List (I × D) := [((-1,0),.s)]
def down1 : List (I × D) := [((-2,-1),.sw)]
def down2 : List (I × D) := [((-3,-1),.w),((-2,-2),.s)]
def down3 : List (I × D) := [((-3,-3),.sw),((-1,-3),.se)]
def down4 : List (I × D) := [((-1,-4),.s)]

def canContinue (L : List (I × D)) (forbidden : List (I × I))
    (occupied : List I) : List (I × I) :=
  (spawn L).filter (fun a => inHalf a && a.2.1 != 0 &&
     !forbidden.contains a && !occupied.contains a.2)

theorem down_lap1 : canContinue down0 [] [] = [((-1,0),(-2,-1))] := by decide
theorem down_lap2 : canContinue down1 [] [] =
    [((-2,-1),(-2,-2)),((-2,-1),(-3,-1))] := by decide
theorem down_lap3 :
    canContinue down2 [((-3,-1),(-4,0)),((-3,-1),(-4,-2))] [] =
    [((-2,-2),(-1,-3)),((-2,-2),(-3,-3))] := by decide
theorem down_lap4 :
    canContinue down3 [] [(-4,-3),(-3,-4)] =
    [((-1,-3),(-1,-4))] := by decide
theorem down_terminal :
    canContinue down1 [] [(-2,-2)] = [((-2,-1),(-3,-1))] ∧
    canContinue [((-3,-1),.w)] [((-3,-1),(-4,0)),((-3,-1),(-4,-2))] [] = [] := by decide

#print axioms down_lap1
#print axioms down_lap2
#print axioms down_lap3
#print axioms down_lap4
#print axioms down_terminal
#print axioms day2lost
#print axioms day2distinct
#print axioms no_crosses_day2lost
#print axioms outside_day2_arrivals
#print axioms isolated_interior_down
#print axioms day3lost
#print axioms day3distinct
#print axioms no_crosses_day3lost
#print axioms day2loss
#print axioms day3loss
#print axioms two_arrivals_no_live
end Footprint
