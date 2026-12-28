import Lean

set_option maxHeartbeats 1300000

namespace NarrowLastSeven

abbrev P := Int × Int
abbrev G := Nat → P → P → Prop

def height (p : P) : Int := p.1 + p.2
def ceiling (t : Nat) : Int := (3 * (t : Int) + 1) / 2
def active (p : P) : Prop :=
  p ≠ (0, 0) ∧ p.1 ≤ 2 * p.2 ∧ p.2 ≤ 2 * p.1
def touched (N : G) (t : Nat) (p : P) : Prop := ∃ u, N t p u
def single (N : G) (t : Nat) (p u : P) : Prop := ∀ w, N t p w ↔ w = u

def turn (u p q : P) : Prop :=
  let dx := p.1 - u.1
  let dy := p.2 - u.2
  let ex := q.1 - p.1
  let ey := q.2 - p.2
  if dx = 0 then ey = dy ∧ (ex = 1 ∨ ex = -1)
  else if dy = 0 then ex = dx ∧ (ey = 1 ∨ ey = -1)
  else (ex = dx ∧ ey = 0) ∨ (ex = 0 ∧ ey = dy)

def allowed (N : G) (t : Nat) (p q : P) : Prop :=
  ¬ N t p q ∧
  ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ N t (p.1, q.2) (q.1, p.2))

def free (N : G) (t : Nat) (u p q : P) : Prop :=
  active p ∧ single N t p u ∧ turn u p q ∧ allowed N t p q

def clean (N : G) (t : Nat) : Prop :=
  ∀ u p q, free N t u p q → height p = ceiling t

def pascal : Nat → Int → Bool
  | 0, j => decide (j = 0)
  | n+1, j => (pascal n j != pascal n (j-1))

def evenTip (m j : Int) : P := (m + j, 2*m-j)
def south (p : P) : P := (p.1, p.2 - 1)
def west (p : P) : P := (p.1 - 1, p.2)
def oddTip (a j : Int) : P := (a+1+j, 2*a+1-j)

structure Flow (N : G) : Prop where
  edgeSym : ∀ t p q, N t p q → N t q p
  heightBound : ∀ t p u, N t p u → height p ≤ ceiling t
  incoming : ∀ t u p q, 1 ≤ t → free N (t+1) u p q → ∃ w, free N t w u p
  newborn : ∀ t u p q, 1 ≤ t → free N (t+1) u p q → ¬ touched N t p
  nextNear : ∀ t p v, 1 ≤ t → (N (t+1) p v ↔
    N t p v ∨ (∃ u, free N t u p v) ∨ (∃ u, free N t u v p))
  oddRow : ∀ (a : Nat) j u, N (2*a+1) (oddTip a j) u ↔
    pascal a j = true ∧ u = west (south (oddTip a j))
  evenRow : ∀ (a : Nat) j u, N (2*a+2) (evenTip (a+1) j) u ↔
    (pascal a j = true ∧ u = south (evenTip (a+1) j)) ∨
    (pascal a (j-1) = true ∧ u = west (evenTip (a+1) j))

theorem ceiling_even (a : Nat) : ceiling (2*a+2) = 3*((a:Int)+1) := by
  simp only [ceiling, Int.natCast_add, Int.natCast_mul]; omega

theorem ceiling_odd (a : Nat) : ceiling (2*a+1) = 3*(a:Int)+2 := by
  simp only [ceiling, Int.natCast_add, Int.natCast_mul]; omega

theorem top_even (m : Int) (p : P) (h : height p = 3*m) :
    p = evenTip m (p.1-m) := by
  rcases p with ⟨x,y⟩
  simp only [height] at h
  simp only [evenTip, Prod.mk.injEq]; omega

theorem top_odd (a : Int) (p : P) (h : height p = 3*a+2) :
    p = oddTip a (p.1-a-1) := by
  rcases p with ⟨x,y⟩
  simp only [height] at h
  simp only [oddTip, Prod.mk.injEq]; omega

theorem evenTip_active {m j : Int} (hp : 0 < m) :
    active (evenTip m j) ↔ 0 ≤ j ∧ j ≤ m := by
  simp only [active, evenTip, ne_eq, Prod.mk.injEq]; omega

theorem pascal_range (n : Nat) (j : Int) (h : pascal n j = true) :
    0 ≤ j ∧ j ≤ n := by
  induction n generalizing j with
  | zero =>
    simp only [pascal, decide_eq_true_eq] at h
    omega
  | succ n ih =>
    simp only [pascal, bne_iff_ne] at h
    cases x : pascal n j <;> cases y : pascal n (j-1) <;>
      rw [x,y] at h <;> simp at h
    · have z := ih _ y; omega
    · have z := ih _ x; omega

theorem pascal_double (n : Nat) (j : Int) :
    pascal (2*n) (2*j) = pascal n j ∧ pascal (2*n) (2*j+1) = false := by
  induction n generalizing j with
  | zero =>
    constructor
    · simp [pascal,show (2*j = 0) ↔ j = 0 by omega]
    · simp [pascal,show 2*j+1 ≠ 0 by omega]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih j
    obtain ⟨c,d⟩ := ih (j-1)
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [pascal]
    have e₁ : 2*j - 1 = 2*(j-1)+1 := by omega
    have e₂ : 2*j - 1 - 1 = 2*(j-1) := by omega
    simp [e₁,show 2*j+1-1=2*j by omega,a,b,c,d]

theorem pascal_double_succ (n : Nat) (j : Int) :
    pascal (2*n+1) (2*j) = pascal n j ∧
    pascal (2*n+1) (2*j+1) = pascal n j := by
  obtain ⟨a,b⟩ := pascal_double n j
  obtain ⟨_,c⟩ := pascal_double n (j-1)
  simp [pascal,show 2*j-1=2*(j-1)+1 by omega,show 2*j+1-1=2*j by omega,
    a,b,c]

theorem pascal_succ_pow (k : Nat) (j : Int) :
    pascal (2^k-1) j = true ↔ 0 ≤ j ∧ j < (2^k : Nat) := by
  induction k generalizing j with
  | zero => simp only [Nat.pow_zero, Nat.sub_self, pascal, decide_eq_true_eq]; omega
  | succ k ih =>
    have h : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,show (2:Nat)^k*2-1 = 2*(2^k-1)+1 by omega]
    have ev : j=2*(j/2) ∨ j=2*(j/2)+1 := by omega
    obtain ⟨a,b⟩ := pascal_double_succ (2^k-1) (j/2)
    rcases ev with ev|ev
    · have eq : pascal (2*(2^k-1)+1) j = pascal (2^k-1) (j/2) :=
        (congrArg (pascal _) ev).trans a
      rw [eq, ih, Int.natCast_mul]
      omega
    · have eq : pascal (2*(2^k-1)+1) j = pascal (2^k-1) (j/2) :=
        (congrArg (pascal _) ev).trans b
      rw [eq, ih, Int.natCast_mul]
      omega


theorem lit_four (k : Nat) (j : Int) :
    pascal (4*(2^k-1)) j = true ↔ 0 ≤ j ∧ j ≤ (4*(2^k-1) : Nat) ∧ j%4=0 := by
  have pos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  rw [show 4*(2^k-1)=2*(2*(2^k-1)) by omega]
  obtain ⟨a,b⟩ := pascal_double (2*(2^k-1)) (j/2)
  obtain ⟨c,d⟩ := pascal_double (2^k-1) (j/4)
  have casej : j=4*(j/4) ∨ j=4*(j/4)+1 ∨ j=4*(j/4)+2 ∨ j=4*(j/4)+3 := by omega
  have cast : ((2*(2*(2^k-1)) : Nat) : Int) = 4*((((2:Nat)^k):Int)-1) := by omega
  rcases casej with e|e|e|e
  · have z : j/2 = 2*(j/4) := by omega
    have p : pascal (2*(2*(2^k-1))) j = pascal (2^k-1) (j/4) := by
      calc
        _ = pascal (2*(2*(2^k-1))) (2*(j/2)) := congrArg _ (by omega)
        _ = pascal (2*(2^k-1)) (2*(j/4)) := a.trans (congrArg _ z)
        _ = _ := c
    rw [p, pascal_succ_pow, cast]
    omega
  · have p : pascal (2*(2*(2^k-1))) j = false :=
      (congrArg (pascal _) (show j=2*(j/2)+1 by omega)).trans b
    rw [p]; simp; omega
  · have z : j/2 = 2*(j/4)+1 := by omega
    have p : pascal (2*(2*(2^k-1))) j = false := by
      calc
        _ = pascal (2*(2*(2^k-1))) (2*(j/2)) := congrArg _ (by omega)
        _ = pascal (2*(2^k-1)) (2*(j/4)+1) := a.trans (congrArg _ z)
        _ = _ := d
    rw [p]; simp; omega
  · have p : pascal (2*(2*(2^k-1))) j = false :=
      (congrArg (pascal _) (show j=2*(j/2)+1 by omega)).trans b
    rw [p]; simp; omega

theorem lit_01 (k : Nat) (j : Int) :
    pascal (4*(2^k-1)+1) j = true ↔
    0 ≤ j ∧ j ≤ (4*(2^k-1)+1 : Nat) ∧ (j%4=0 ∨ j%4=1) := by
  have pos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have pred : ((4*(2^k-1) : Nat) : Int) % 4 = 0 := by omega
  have h := lit_four k j
  have g := lit_four k (j-1)
  unfold pascal
  cases a : pascal (4*(2^k-1)) j <;> cases b : pascal (4*(2^k-1)) (j-1) <;>
    rw [a] at h <;> rw [b] at g <;> simp at h g ⊢ <;> omega

theorem lit_even (k : Nat) (j : Int) :
    pascal (2*(2^k-1)) j = true ↔
    0 ≤ j ∧ j ≤ (2*(2^k-1) : Nat) ∧ j%2=0 := by
  have pos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  obtain ⟨a,b⟩ := pascal_double (2^k-1) (j/2)
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
  · have p : pascal (2*(2^k-1)) j = pascal (2^k-1) (j/2) :=
      (congrArg (pascal _) e).trans a
    rw [p, pascal_succ_pow]
    omega
  · have p : pascal (2*(2^k-1)) j = false := (congrArg (pascal _) e).trans b
    rw [p]; simp; omega


theorem branch_NE (p q : P) :
    turn (west (south p)) p q ↔
      (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2=p.2+1) := by
  have h₁ : p.1-(p.1-1)=1 := by omega
  have h₂ : p.2-(p.2-1)=1 := by omega
  simp only [turn,west,south,h₁,h₂,show (1:Int) ≠ 0 by decide,if_false]
  omega

theorem branch_S (p q : P) :
    turn (south p) p q ↔ q.2=p.2+1 ∧ (q.1=p.1-1 ∨ q.1=p.1+1) := by
  have h : p.2-(p.2-1)=1 := by omega
  simp only [turn,south,Int.sub_self,h,if_true]
  omega

theorem branch_W (p q : P) :
    turn (west p) p q ↔ q.1=p.1+1 ∧ (q.2=p.2-1 ∨ q.2=p.2+1) := by
  have h : p.1-(p.1-1)=1 := by omega
  simp only [turn,west,Int.sub_self,h,show (1:Int) ≠ 0 by decide,if_false,if_true]
  omega

theorem branch_SE (p q : P) :
    turn (p.1-1,p.2+1) p q ↔
      (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2=p.2-1) := by
  have h₁ : p.1-(p.1-1)=1 := by omega
  have h₂ : p.2-(p.2+1) = -1 := by omega
  simp only [turn,h₁,h₂,show (1:Int) ≠ 0 by decide,show (-1:Int) ≠ 0 by decide,if_false]
  omega

theorem branch_NW (p q : P) :
    turn (p.1+1,p.2-1) p q ↔
      (q.1=p.1-1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2=p.2+1) := by
  have h₁ : p.1-(p.1+1) = -1 := by omega
  have h₂ : p.2-(p.2-1)=1 := by omega
  simp only [turn,h₁,h₂,show (1:Int) ≠ 0 by decide,show (-1:Int) ≠ 0 by decide,if_false]
  omega

variable {N : G}

theorem touches {t : Nat} {u p q : P} (o : free N t u p q) : N t p u :=
  (o.2.1 u).mpr rfl

theorem head_odd_step (F : Flow N) (a : Nat) (C : clean N (2*a+1)) :
    clean N (2*a+2) := by
  intro u p q f
  obtain ⟨w,g⟩ := F.incoming (2*a+1) u p q (by omega) (by simpa using f)
  have z := C _ _ _ g
  rw [ceiling_odd] at z
  obtain ⟨j,e⟩ : ∃ j, u = oddTip a j := ⟨_,top_odd a u z⟩
  subst u
  have gu := ((F.oddRow a j w).mp (touches g)).2
  subst w
  have d := (branch_NE _ _).mp g.2.2.1
  rw [ceiling_even]
  simp only [oddTip, height] at d ⊢
  omega

theorem top_even_turns (F : Flow N) {a : Nat} {j : Int} {u q : P}
    (g : free N (2*a+2) u (evenTip (a+1) j) q) :
    q = ((evenTip (a+1) j).1+1, (evenTip (a+1) j).2+1) ∨
    (pascal a j = true ∧ u = south (evenTip (a+1) j) ∧ q = evenTip (a+1) (j-1)) ∨
    (pascal a (j-1) = true ∧ u = west (evenTip (a+1) j) ∧ q = evenTip (a+1) (j+1)) := by
  have d := g.2.2.1
  rcases (F.evenRow a j u).mp (touches g) with ⟨l,rfl⟩|⟨l,rfl⟩
  · have d := (branch_S _ _).mp d
    simp only [evenTip] at d
    rcases d.2 with e|e
    · exact .inr (.inl ⟨l,rfl,Prod.ext (by simp only [evenTip]; omega) (by simp only [evenTip]; omega)⟩)
    · exact .inl (Prod.ext (by simpa [evenTip] using e) (by simpa [evenTip] using d.1))
  · have d := (branch_W _ _).mp d
    simp only [evenTip] at d
    rcases d.2 with e|e
    · exact .inr (.inr ⟨l,rfl,Prod.ext (by simp only [evenTip]; omega) (by simp only [evenTip]; omega)⟩)
    · exact .inl (Prod.ext (by simpa [evenTip] using d.1) (by simpa [evenTip] using e))

theorem row_single_south (F : Flow N) {a : Nat} {j : Int}
    (l : pascal a j = true) (r : pascal a (j-1) = false) :
    single N (2*a+2) (evenTip (a+1) j) (south (evenTip (a+1) j)) := by
  intro w
  rw [F.evenRow]
  simp [l,r]

theorem row_single_west (F : Flow N) {a : Nat} {j : Int}
    (l : pascal a j = false) (r : pascal a (j-1) = true) :
    single N (2*a+2) (evenTip (a+1) j) (west (evenTip (a+1) j)) := by
  intro w
  rw [F.evenRow]
  simp [l,r]

theorem side_free (F : Flow N) {a : Nat} {j : Int} {u : P}
    (A : active (evenTip (a+1) j)) (S : single N (2*a+2) (evenTip (a+1) j) u)
    {l : Int} (L : (l = j-1 ∧ u = south (evenTip (a+1) j)) ∨
      (l = j+1 ∧ u = west (evenTip (a+1) j))) :
    free N (2*a+2) u (evenTip (a+1) j) (evenTip (a+1) l) := by
  refine ⟨A,S,?_,?_,?_⟩
  · rcases L with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [branch_S]; simp only [evenTip]; omega
    · rw [branch_W]; simp only [evenTip]; omega
  · intro n
    have z := (S _).mp n
    rcases L with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [evenTip,south,west,Prod.mk.injEq] at z <;> omega
  · rintro ⟨_,_,b⟩
    rcases L with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have v := F.heightBound _ _ _ b
      rw [ceiling_even] at v
      simp only [height,evenTip] at v
      omega
    · have v := F.heightBound _ _ _ (F.edgeSym _ _ _ b)
      rw [ceiling_even] at v
      simp only [height,evenTip] at v
      omega

theorem axis_free {t : Nat} {u p q : P} (A : active p) (S : single N t p u)
    (T : turn u p q) (E : p.1=q.1 ∨ p.2=q.2) (D : q ≠ u) :
    free N t u p q := by
  exact ⟨A,S,T,fun h => D ((S q).mp h),fun h => E.elim h.1 h.2.1⟩


theorem receive (F : Flow N) {t : Nat} {u p q : P} (H : 1 ≤ t) (g : free N t u p q) :
    N (t+1) q p := (F.nextNear t q p H).mpr (.inr (.inr ⟨u,g⟩))

theorem top_chart {a : Nat} {p : P} (Z : height p = ceiling (2*a+2)) :
    ∃ j, p = evenTip (a+1) j := by
  rw [ceiling_even] at Z
  exact ⟨_,top_even (a+1) p Z⟩

theorem paired_single (F : Flow N) {a : Nat} (C : clean N (2*a+2))
    (A : (a:Int)%4=0)
    (L : ∀ j : Int, pascal a j = true ↔ 0 ≤ j ∧ j ≤ a ∧ j%4=0)
    {i : Int} (I : i%4=2 ∨ i%4=3) (I0 : 0 ≤ i) (I1 : i ≤ (a:Int)+1) :
    single N (2*a+3) (evenTip (a+1) i)
      (evenTip (a+1) (if i%4=2 then i-1 else i+1)) := by
  have dead : ¬touched N (2*a+2) (evenTip (a+1) i) := by
    rintro ⟨v,h⟩
    rcases (F.evenRow a i v).mp h with ⟨l,_⟩|⟨l,_⟩
    · have k := (L _).mp l; omega
    · have k := (L _).mp l; omega
  intro v
  constructor
  · intro n
    have n' : N ((2*a+2)+1) (evenTip (a+1) i) v := by simpa using n
    rcases (F.nextNear (2*a+2) _ _ (by omega)).mp n' with z | ⟨w,z⟩ | ⟨w,z⟩
    · exact False.elim (dead ⟨v,z⟩)
    · exact False.elim (dead ⟨w,touches z⟩)
    · obtain ⟨j,e⟩ := top_chart (C _ _ _ z)
      subst v
      rcases top_even_turns F z with d|⟨l,_,d⟩|⟨l,_,d⟩
      · simp only [evenTip,Prod.mk.injEq] at d
        omega
      · have k := (L _).mp l
        simp only [evenTip,Prod.mk.injEq] at d
        have h : ¬ i%4=2 := by omega
        have e : j=i+1 := by omega
        rw [if_neg h,e]
      · have k := (L _).mp l
        simp only [evenTip,Prod.mk.injEq] at d
        have h : i%4=2 := by omega
        have e : j=i-1 := by omega
        rw [if_pos h,e]
  · intro e
    subst v
    by_cases b : i%4=2
    · rw [if_pos b]
      have lt : pascal a (i-1) = false := by
        cases e : pascal a (i-1) with
        | false => rfl
        | true => have z := (L _).mp e; omega
      have rt : pascal a (i-1-1) = true := (L _).mpr (by omega)
      have act : active (evenTip (a+1) (i-1)) := (evenTip_active (by omega)).mpr (by omega)
      have g := side_free F act (row_single_west F lt rt)
        (l:=i) (.inr ⟨by omega,rfl⟩)
      simpa using receive F (by omega) g
    · rw [if_neg b]
      have lt : pascal a (i+1) = true := (L _).mpr (by omega)
      have rt : pascal a (i+1-1) = false := by
        cases e : pascal a (i+1-1) with
        | false => rfl
        | true => have z := (L _).mp e; omega
      have act : active (evenTip (a+1) (i+1)) := (evenTip_active (by omega)).mpr (by omega)
      have g := side_free F act (row_single_south F lt rt)
        (l:=i) (.inl ⟨by omega,rfl⟩)
      simpa using receive F (by omega) g

theorem pair_odd_kills (F : Flow N) {a : Nat} (C : clean N (2*a+2))
    (A : (a:Int)%4=0)
    (L : ∀ j : Int, pascal a j = true ↔ 0 ≤ j ∧ j ≤ a ∧ j%4=0)
    {i : Int} (I : i%4=2 ∨ i%4=3) (I0 : 0 ≤ i) (I1 : i ≤ (a:Int)+1)
    {u q : P} (f : free N (2*a+3) u (evenTip (a+1) i) q) :
    ∃ v w, v ≠ evenTip (a+1) i ∧ free N (2*a+3) w v q := by
  have E := (paired_single F C A L I I0 I1 u).mp (touches f)
  subst u
  by_cases b : i%4=2
  · have b' : ¬(i+1)%4=2 := by omega
    have adj := paired_single F C A L (i:=i+1) (by omega) (by omega) (by omega)
    rw [if_neg b'] at adj
    have act : active (evenTip (a+1) (i+1)) := (evenTip_active (by omega)).mpr (by omega)
    refine ⟨_,_,?_,axis_free act adj ?_ ?_ ?_⟩
    · simp only [evenTip,ne_eq,Prod.mk.injEq]; omega
    all_goals have d := f.2.2.1
    all_goals rw [if_pos b] at d
    all_goals
      have e : evenTip ((a:Int)+1) (i-1) =
          ((evenTip (a+1) i).1-1,(evenTip (a+1) i).2+1) := by
        simp only [evenTip,Prod.mk.injEq]; omega
      rw [e,branch_SE] at d
    · have e : evenTip ((a:Int)+1) (i+1+1) =
          ((evenTip (a+1) (i+1)).1+1,(evenTip (a+1) (i+1)).2-1) := by
        simp only [evenTip,Prod.mk.injEq]; omega
      rw [e,branch_NW]
      simp only [evenTip] at d ⊢; omega
    · simp only [evenTip] at d ⊢; omega
    · simp only [evenTip,ne_eq,Prod.ext_iff] at d ⊢; omega
  · have b' : (i-1)%4=2 := by omega
    have adj := paired_single F C A L (i:=i-1) (by omega) (by omega) (by omega)
    rw [if_pos b'] at adj
    have act : active (evenTip (a+1) (i-1)) := (evenTip_active (by omega)).mpr (by omega)
    refine ⟨_,_,?_,axis_free act adj ?_ ?_ ?_⟩
    · simp only [evenTip,ne_eq,Prod.mk.injEq]; omega
    all_goals have d := f.2.2.1
    all_goals rw [if_neg b] at d
    all_goals
      have e : evenTip ((a:Int)+1) (i+1) =
          ((evenTip (a+1) i).1+1,(evenTip (a+1) i).2-1) := by
        simp only [evenTip,Prod.mk.injEq]; omega
      rw [e,branch_NW] at d
    · have e : evenTip ((a:Int)+1) (i-1-1) =
          ((evenTip (a+1) (i-1)).1-1,(evenTip (a+1) (i-1)).2+1) := by
        simp only [evenTip,Prod.mk.injEq]; omega
      rw [e,branch_SE]
      simp only [evenTip] at d ⊢; omega
    · simp only [evenTip] at d ⊢; omega
    · simp only [evenTip,ne_eq,Prod.ext_iff] at d ⊢; omega

theorem outward_two_steps (F : Flow N) {a : Nat} (C : clean N (2*a+2))
    (A : (a:Int)%4=0)
    (L : ∀ j : Int, pascal a j = true ↔ 0 ≤ j ∧ j ≤ a ∧ j%4=0) :
    clean N (2*a+4) := by
  intro u p q f
  obtain ⟨v,g⟩ := F.incoming (2*a+3) u p q (by omega) (by simpa using f)
  obtain ⟨w,b⟩ := F.incoming (2*a+2) v u p (by omega) (by simpa using g)
  obtain ⟨j,e⟩ := top_chart (C _ _ _ b)
  subst v
  rcases top_even_turns F b with z|⟨l,_,rfl⟩|⟨l,_,rfl⟩
  · have Z : height u = ceiling (2*(a+1)+1) := by
      rw [z,ceiling_odd]
      simp only [height,evenTip,Int.natCast_add]
      omega
    obtain ⟨i,e⟩ : ∃ i, u=oddTip ((a+1:Nat):Int) i :=
      ⟨_,top_odd ((a+1:Nat):Int) u (Z.trans (ceiling_odd _))⟩
    rw [e] at g
    have n : N (2*(a+1)+1) (oddTip (a+1) i) (evenTip (a+1) j) :=
      by rw [show 2*(a+1)+1=2*a+3 by omega]; exact touches g
    have E := ((F.oddRow (a+1) i _).mp n).2
    have d : turn (west (south (oddTip (a+1) i))) (oddTip (a+1) i) p := E ▸ g.2.2.1
    have h := (branch_NE _ _).mp d
    rw [show 2*a+4=2*(a+1)+2 by omega,ceiling_even]
    simp only [height,oddTip,Int.natCast_add] at h ⊢
    omega
  · have lm := (L _).mp l
    have ia := (evenTip_active (by omega)).mp g.1
    obtain ⟨v,w,ne,ff⟩ := pair_odd_kills F C A L (i:=j-1)
      (.inr (by omega)) ia.1 ia.2 g
    have e := (f.2.1 v).mp (by simpa using receive F (by omega) ff)
    exact False.elim (ne e)
  · have lm := (L _).mp l
    have ia := (evenTip_active (by omega)).mp g.1
    obtain ⟨v,w,ne,ff⟩ := pair_odd_kills F C A L (i:=j+1)
      (.inl (by omega)) ia.1 ia.2 g
    have e := (f.2.1 v).mp (by simpa using receive F (by omega) ff)
    exact False.elim (ne e)


theorem south_ne_west (p : P) : south p ≠ west p := by
  simp only [south,west,ne_eq,Prod.mk.injEq]
  omega

theorem two_top_parents (F : Flow N) {a : Nat} {j : Int} {u : P}
    (S : single N (2*a+2) (evenTip (a+1) j) u)
    (B : pascal a j = true) (D : pascal a (j-1) = true) : False := by
  have b : N (2*a+2) (evenTip (a+1) j) (south (evenTip (a+1) j)) :=
    (F.evenRow a _ _).mpr (.inl ⟨B,rfl⟩)
  have d : N (2*a+2) (evenTip (a+1) j) (west (evenTip (a+1) j)) :=
    (F.evenRow a _ _).mpr (.inr ⟨D,rfl⟩)
  exact south_ne_west _ (((S _).mp b).trans (((S _).mp d).symm))

theorem inward_one_step (F : Flow N) {a : Nat} (C : clean N (2*a+2))
    (A : (a:Int)%4=1)
    (L : ∀ j : Int, pascal a j = true ↔ 0 ≤ j ∧ j ≤ a ∧ (j%4=0 ∨ j%4=1)) :
    clean N (2*a+3) := by
  intro u p q f
  have crowded (i : Int) (I : i%4=3) (I0 : 0 ≤ i) (I1 : i ≤ (a:Int)+1)
      (S : single N (2*a+3) (evenTip (a+1) i) u) : False := by
    have LL : pascal a (i-1) = false := by
      cases e : pascal a (i-1) with
      | false => rfl
      | true => have x := (L _).mp e; omega
    have LR : pascal a (i-1-1) = true := (L _).mpr (by omega)
    have RL : pascal a (i+1) = true := (L _).mpr (by omega)
    have RR : pascal a (i+1-1) = false := by
      cases e : pascal a (i+1-1) with
      | false => rfl
      | true => have x := (L _).mp e; omega
    have la : active (evenTip (a+1) (i-1)) := (evenTip_active (by omega)).mpr (by omega)
    have ra : active (evenTip (a+1) (i+1)) := (evenTip_active (by omega)).mpr (by omega)
    have le := side_free F la (row_single_west F LL LR) (l:=i) (.inr ⟨by omega,rfl⟩)
    have re := side_free F ra (row_single_south F RL RR) (l:=i) (.inl ⟨by omega,rfl⟩)
    have zl := (S _).mp (by simpa using receive F (by omega) le)
    have zr := (S _).mp (by simpa using receive F (by omega) re)
    have e := zl.trans zr.symm
    simp only [evenTip,Prod.mk.injEq] at e
    omega
  obtain ⟨v,g⟩ := F.incoming (2*a+2) u p q (by omega) (by simpa using f)
  obtain ⟨j,e⟩ := top_chart (C _ _ _ g)
  subst u
  rcases top_even_turns F g with z|⟨l,_,rfl⟩|⟨l,_,rfl⟩
  · rw [z,show 2*a+3=2*(a+1)+1 by omega,ceiling_odd]
    simp only [height,evenTip,Int.natCast_add]; omega
  · have li := (L _).mp l
    have j4 : j%4=0 := by
      apply Classical.byContradiction
      intro h
      have lp : pascal a (j-1) = true := (L _).mpr (by omega)
      exact two_top_parents F g.2.1 l lp
    have I := (evenTip_active (by omega)).mp f.1
    exact False.elim (crowded (j-1) (by omega) I.1 I.2 f.2.1)
  · have li := (L _).mp l
    have j4 : (j-1)%4=1 := by
      apply Classical.byContradiction
      intro h
      have lp : pascal a j = true := (L _).mpr (by omega)
      exact two_top_parents F g.2.1 lp l
    have I := (evenTip_active (by omega)).mp f.1
    exact False.elim (crowded (j+1) (by omega) I.1 I.2 f.2.1)

theorem full_wall_step (F : Flow N) {a : Nat} (C : clean N (2*a+2))
    (A : (a:Int)%2=0)
    (L : ∀ j : Int, pascal a j = true ↔ 0 ≤ j ∧ j ≤ a ∧ j%2=0) :
    clean N (2*a+3) := by
  intro u p q f
  have wall (i : Int) (I : active (evenTip (a+1) i)) :
      touched N (2*a+2) (evenTip (a+1) i) := by
    have b := (evenTip_active (by omega)).mp I
    by_cases e : i%2=0
    · exact ⟨_,(F.evenRow a _ _).mpr (.inl ⟨(L _).mpr (by omega),rfl⟩)⟩
    · exact ⟨_,(F.evenRow a _ _).mpr (.inr ⟨(L _).mpr (by omega),rfl⟩)⟩
  obtain ⟨v,g⟩ := F.incoming (2*a+2) u p q (by omega) (by simpa using f)
  obtain ⟨j,e⟩ := top_chart (C _ _ _ g)
  subst u
  rcases top_even_turns F g with z|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · rw [z,show 2*a+3=2*(a+1)+1 by omega,ceiling_odd]
    simp only [height,evenTip,Int.natCast_add]; omega
  · exact False.elim (F.newborn (2*a+2) _ _ _ (by omega) (by simpa using f) (wall _ f.1))
  · exact False.elim (F.newborn (2*a+2) _ _ _ (by omega) (by simpa using f) (wall _ f.1))

theorem last_seven_clean (F : Flow N) (k : Nat)
    (C : clean N (2*(2^(k+2))-7)) : clean N (2*(2^(k+2))) := by
  let b : Nat := 2^k
  let a : Nat := 4*(b-1)
  have B : 0 < b := Nat.pow_pos (by decide)
  have H : (2:Nat)^(k+2) = 4*b := by
    simp only [Nat.pow_succ,b]
    omega
  have A : (a:Int)%4=0 := by unfold a; omega
  have a01 : ((a+1:Nat):Int)%4=1 := by omega
  have a02 : ((a+2:Nat):Int)%2=0 := by omega
  have e1 : a+2 = 2*(2^(k+1)-1) := by
    rw [Nat.pow_succ]
    unfold a b at *
    omega
  have C0 : clean N (2*a+1) := by
    rwa [show 2*a+1=2*(2^(k+2))-7 by rw [H]; unfold a; omega]
  have C1 := head_odd_step F a C0
  have C3 := outward_two_steps F C1 A (lit_four k)
  have C4 := inward_one_step F (a:=a+1) (by simpa [Nat.mul_add,Nat.add_assoc] using C3)
    a01 (lit_01 k)
  have C5 := head_odd_step F (a+2) (by rwa [show 2*(a+2)+1=2*(a+1)+3 by omega])
  have C6 := full_wall_step F (a:=a+2) C5 a02 (fun j => by rw [e1]; exact lit_even (k+1) j)
  have C7 := head_odd_step F (a+3) (by rwa [show 2*(a+3)+1=2*(a+2)+3 by omega])
  simpa only [show 2*(a+3)+2=2*(2^(k+2)) by rw [H]; unfold a; omega] using C7

theorem no_turn_back (u p q : P) (T : turn u p q) : q ≠ u := by
  intro hq
  rw [hq] at T
  unfold turn at T
  by_cases h : p.1-u.1 = 0
  · simp only [h,if_true] at T; omega
  · by_cases h₂ : p.2-u.2 = 0
    · simp only [h,h₂,if_true,if_false] at T; omega
    · simp only [h,h₂,if_false] at T; omega

theorem clean_blocks_nonextreme (F : Flow N) {a : Nat}
    (C : clean N (2*a+2)) (L : ∀ j : Int, pascal a j = true ↔ 0 ≤ j ∧ j ≤ a)
    {u p q : P} (act : active p) (S : single N (2*a+2) p u) (T : turn u p q)
    (left : p ≠ ((a:Int)+1,2*((a:Int)+1))) (right : p ≠ (2*((a:Int)+1),(a:Int)+1)) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ N (2*a+2) (p.1,q.2) (q.1,p.2) := by
  apply Classical.byContradiction
  intro e
  have f : free N (2*a+2) u p q :=
    ⟨act,S,T,(fun g => no_turn_back u p q T ((S q).mp g)),e⟩
  obtain ⟨j,rfl⟩ := top_chart (C _ _ _ f)
  have z := (evenTip_active (by omega)).mp act
  have j0 : j ≠ 0 := by
    rintro rfl
    apply left
    simp [evenTip]
  have ja : j ≠ (a:Int)+1 := by
    intro h
    apply right
    simp only [h,evenTip,Prod.mk.injEq]
    omega
  exact two_top_parents F S ((L _).mpr (by omega)) ((L _).mpr (by omega))

theorem dyadic_blocked_from_clean_cut (F : Flow N) (k : Nat)
    (C : clean N (2*(2^(k+2))-7))
    {u p q : P} (act : active p) (S : single N (2*(2^(k+2))) p u) (T : turn u p q)
    (left : p ≠ (((2^(k+2):Nat):Int),2*((2^(k+2):Nat):Int)))
    (right : p ≠ (2*((2^(k+2):Nat):Int),((2^(k+2):Nat):Int))) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ N (2*(2^(k+2))) (p.1,q.2) (q.1,p.2) := by
  let a : Nat := 2^(k+2)-1
  have po : 0 < (2:Nat)^(k+2) := Nat.pow_pos (by decide)
  have a1 : a+1=2^(k+2) := by unfold a; omega
  have a2 : 2*a+2=2*(2^(k+2)) := by unfold a; omega
  rw [←a2] at S ⊢
  have C0 : clean N (2*a+2) := a2.symm ▸ last_seven_clean F k C
  have L : ∀ j : Int, pascal a j = true ↔ 0 ≤ j ∧ j ≤ a := by
    intro j
    have y := pascal_succ_pow (k+2) j
    change pascal a j = true ↔ _ at y
    rw [y, ←a1]
    omega
  apply clean_blocks_nonextreme F C0 L act S T
  · simpa only [Int.natCast_add, Int.natCast_one] using show p ≠ ((↑(a+1) : Int), 2*(↑(a+1) : Int)) by
      rwa [a1]
  · simpa only [Int.natCast_add, Int.natCast_one] using show p ≠ (2*(↑(a+1) : Int),(↑(a+1) : Int)) by
      rwa [a1]

#print axioms lit_four
#print axioms lit_01
#print axioms lit_even
#print axioms head_odd_step
#print axioms paired_single
#print axioms pair_odd_kills
#print axioms outward_two_steps
#print axioms inward_one_step
#print axioms full_wall_step
#print axioms last_seven_clean
#print axioms dyadic_blocked_from_clean_cut


/-!
# Depth-two transition and dyadic checkpoint
This first section proves the Boolean content of the exact lattice transition. The
geometric derivation is separated so that the three possible incoming edges are
visible and can be checked independently against the official step.
-/

def dxor (p q : Prop) : Prop := ¬ (p ↔ q)

def emit2 (B : Nat → Int → Prop) (a : Nat) (i : Int) (east : Bool) : Prop :=
  0 ≤ i ∧ i ≤ (a:Int)+1 ∧ pascal a i = false ∧ pascal a (i-1) = false ∧
  ((pascal a (i-2) = true ∧ pascal a (i+1) = false ∧ ¬B a (i-1) ∧ east = true) ∨
   (pascal a (i-2) = false ∧ pascal a (i+1) = true ∧ ¬B a (i-1) ∧ east = false) ∨
   (pascal a (i-2) = false ∧ pascal a (i+1) = false ∧ B a (i-1)))

def depthFormula (r : Nat) (j : Int) : Prop :=
  0 ≤ j ∧ j ≤ 2*(r:Int) ∧ j%2=0 ∧ pascal r (j/2) = false ∧
  dxor (pascal r (j/2-1) = true) (pascal r (j/2+1) = true)

structure DepthRecurrence (B : Nat → Int → Prop) : Prop where
  start : ∀ j, ¬B 0 j
  advance : ∀ a j, B (a+1) j ↔
    0 ≤ j ∧ j ≤ (a:Int) ∧ dxor (emit2 B a j true) (emit2 B a (j+1) false)

theorem depth_even_to_odd (B : Nat → Int → Prop) (D : DepthRecurrence B)
    (r : Nat) (Z : ∀ j, ¬B (2*r) j) :
    ∀ j, B (2*r+1) j ↔ depthFormula r j := by
  intro j
  rw [D.advance]
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
  · have lt : pascal (2*r) j = pascal r (j/2) :=
      (congrArg (pascal _) e).trans (pascal_double r (j/2)).1
    have rt : pascal (2*r) (j+1) = false :=
      (congrArg (pascal _) (show j+1=2*(j/2)+1 by omega)).trans (pascal_double r (j/2)).2
    have lm : pascal (2*r) (j-1) = false :=
      (congrArg (pascal _) (show j-1=2*(j/2-1)+1 by omega)).trans (pascal_double r (j/2-1)).2
    have lp : pascal (2*r) (j-2) = pascal r (j/2-1) :=
      (congrArg (pascal _) (show j-2=2*(j/2-1) by omega)).trans (pascal_double r (j/2-1)).1
    have rn : pascal (2*r) (j+1+1) = pascal r (j/2+1) :=
      (congrArg (pascal _) (show j+1+1=2*(j/2+1) by omega)).trans (pascal_double r (j/2+1)).1
    have e' : j%2=0 := by omega
    simp [emit2,depthFormula,dxor,Int.natCast_mul, show j+1-1=j by omega,
      show j+1-2=j-1 by omega, lt,rt,lm,lp,rn,Z,e']
    cases a : pascal r (j/2) <;> cases b : pascal r (j/2-1) <;>
      cases c : pascal r (j/2+1) <;> simp <;> omega
  · have lt : pascal (2*r) (j-2) = false :=
      (congrArg (pascal _) (show j-2=2*(j/2-1)+1 by omega)).trans (pascal_double r (j/2-1)).2
    have rt : pascal (2*r) (j+1+1) = false :=
      (congrArg (pascal _) (show j+1+1=2*(j/2+1)+1 by omega)).trans (pascal_double r (j/2+1)).2
    have e' : j%2 ≠ 0 := by omega
    simp [emit2,depthFormula,dxor,lt,rt,Z,e']

theorem odd_depth_no_emission (B : Nat→Int→Prop) (r : Nat)
    (K : ∀ j, B (2*r+1) j ↔ depthFormula r j) (i : Int) (d : Bool) :
    ¬ emit2 B (2*r+1) i d := by
  rintro ⟨i0,i1,e₁,e₂,g⟩
  have u := pascal_double_succ r (i/2)
  have l := pascal_double_succ r (i/2-1)
  have v := pascal_double_succ r (i/2+1)
  rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with e|e
  · have z1 : pascal (2*r+1) (i-2) = pascal (2*r+1) (i-1) :=
      ((congrArg (pascal _) (show i-2=2*(i/2-1) by omega)).trans l.1).trans
      (((congrArg (pascal _) (show i-1=2*(i/2-1)+1 by omega)).trans l.2).symm)
    have z2 : pascal (2*r+1) (i+1) = pascal (2*r+1) i :=
      ((congrArg (pascal _) (show i+1=2*(i/2)+1 by omega)).trans u.2).trans
      (((congrArg (pascal _) e).trans u.1).symm)
    have z3 : ¬ B (2*r+1) (i-1) := by
      intro h
      have x := (K _).mp h
      have z := x.2.2.1
      omega
    simp [z1,z2,e₁,e₂,z3] at g
  · have p : pascal r (i/2) = false := ((congrArg (pascal _) e).trans u.2).symm.trans e₁
    have A : pascal (2*r+1) (i-2) = pascal r (i/2-1) :=
      (congrArg (pascal _) (show i-2=2*(i/2-1)+1 by omega)).trans l.2
    have C : pascal (2*r+1) (i+1) = pascal r (i/2+1) :=
      (congrArg (pascal _) (show i+1=2*(i/2+1) by omega)).trans v.1
    have k : B (2*r+1) (i-1) ↔
        dxor (pascal r (i/2-1) = true) (pascal r (i/2+1)=true) := by
      rw [K, depthFormula]
      have e₀ : 0 ≤ i-1 := by omega
      have e₁ : i-1 ≤ 2*(r:Int) := by omega
      have e₂ : (i-1)%2=0 := by omega
      have e₃ : (i-1)/2=i/2 := by omega
      simp only [e₀,e₁,e₂,e₃,p,true_and]
    rw [A,C,k] at g
    cases b : pascal r (i/2-1) <;> cases c : pascal r (i/2+1) <;>
      simp [b,c,dxor] at g

theorem exact_depth2_recurrence (B : Nat→Int→Prop) (D : DepthRecurrence B) (r : Nat) :
    (∀ j, ¬B (2*r) j) ∧ (∀ j, B (2*r+1) j ↔ depthFormula r j) := by
  induction r with
  | zero =>
    simp only [Nat.mul_zero]
    exact ⟨D.start,depth_even_to_odd B D 0 D.start⟩
  | succ r ih =>
    have h : ∀ j, ¬B (2*(r+1)) j := by
      intro j
      rw [show 2*(r+1)=2*r+1+1 by omega,D.advance]
      have a := odd_depth_no_emission B r ih.2 j true
      have b := odd_depth_no_emission B r ih.2 (j+1) false
      simp [dxor,a,b]
    exact ⟨h,depth_even_to_odd B D (r+1) h⟩

#print axioms depth_even_to_odd
#print axioms odd_depth_no_emission
#print axioms exact_depth2_recurrence


def axisMove (p q : P) : Prop :=
  ((q.1=p.1+1 ∨ q.1=p.1-1) ∧ q.2=p.2) ∨
  (q.1=p.1 ∧ (q.2=p.2+1 ∨ q.2=p.2-1))

def diagMove (p q : P) : Prop :=
  (q.1=p.1+1 ∨ q.1=p.1-1) ∧ (q.2=p.2+1 ∨ q.2=p.2-1)

structure PhaseRows (N : G) : Prop where
  flow : Flow N
  axis : ∀ a u p q, free N (2*a+1) u p q → axisMove p q
  diag : ∀ a u p q, free N (2*a+2) u p q → diagMove p q
  evenPaint : ∀ a u p q, free N (2*a+2) u p q → (height p - ceiling (2*a+2)) % 2=0
  oddPaint : ∀ a u p q, free N (2*a+1) u p q → (height p - ceiling (2*a+1)) % 2=0
  startGap : ∀ p, height p=1 → ¬touched N 1 p

def depthTip (m j : Int) : P := (m+j,2*m-j-2)
def depthCan (N : G) (a : Nat) (j : Int) : Prop :=
  active (depthTip (a+1) j) ∧ ∃ u, single N (2*a+2) (depthTip (a+1) j) u

theorem depthTip_active {m j : Int} (_M : 1 ≤ m) :
    active (depthTip m j) ↔ 0 ≤ j ∧ j ≤ m-2 := by
  simp only [active,depthTip,ne_eq,Prod.mk.injEq]
  omega

theorem odd_gap_empty (F : PhaseRows N) (a : Nat) {p : P} (h : height p=ceiling (2*a+1)-1) :
    ¬touched N (2*a+1) p := by
  cases a with
  | zero =>
    exact F.startGap _ (by rw [ceiling_odd] at h; omega)
  | succ a =>
    intro z
    obtain ⟨q,z⟩ := z
    rw [show 2*(a+1)+1=(2*a+2)+1 by omega] at z
    rw [ceiling_odd,Int.natCast_add,Int.natCast_one] at h
    rcases (F.flow.nextNear (2*a+2) _ _ (by omega)).mp z with hit|⟨u,hit⟩|⟨u,hit⟩
    · have b := F.flow.heightBound _ _ _ hit
      rw [ceiling_even] at b; omega
    · have b := F.flow.heightBound _ _ _ (touches hit)
      rw [ceiling_even] at b; omega
    · have h₂ := F.evenPaint _ _ _ _ hit
      rw [ceiling_even] at h₂
      have y := F.diag _ _ _ _ hit
      unfold diagMove at y
      unfold height at *
      omega

theorem upper_odd_rises (F : Flow N) {a : Nat} {u p q : P}
    (g : free N (2*a+1) u p q) (h : height p=ceiling (2*a+1)) :
    height q = height p+1 := by
  rw [ceiling_odd] at h
  obtain ⟨j,e⟩ : ∃ j, p=oddTip a j := ⟨_,top_odd a p h⟩
  subst p
  have z := ((F.oddRow a j u).mp (touches g)).2
  subst u
  have m := (branch_NE _ _).mp g.2.2.1
  simp only [height] at *
  omega

theorem side_at_odd_top_impossible (F : Flow N) {a : Nat} {p q : P}
    (H : height p=ceiling (2*a+1)) (Q : height q=height p) :
    ¬N (2*a+1) p q := by
  intro b
  rw [ceiling_odd] at H
  obtain ⟨j,e⟩ : ∃ j, p=oddTip a j := ⟨_,top_odd a p H⟩
  subst p
  have z := ((F.oddRow a j q).mp b).2
  rw [z] at Q
  simp only [height,west,south] at Q
  omega

theorem low_incoming (F : PhaseRows N) {a : Nat} {j : Int} {u : P}
    (n : N (2*a+2) (depthTip (a+1) j) u) :
    (u=south (depthTip (a+1) j) ∨ u=west (depthTip (a+1) j)) ∧
    ∃ w, free N (2*a+1) w u (depthTip (a+1) j) := by
  let p := depthTip ((a:Int)+1) j
  have Z : height p=ceiling (2*a+1)-1 := by
    rw [ceiling_odd]; simp only [p,height,depthTip]; omega
  have old := odd_gap_empty F a Z
  have n' : N ((2*a+1)+1) p u := n
  rcases (F.flow.nextNear (2*a+1) _ _ (by omega)).mp n' with h|⟨w,h⟩|⟨w,h⟩
  · exact False.elim (old ⟨_,h⟩)
  · exact False.elim (old ⟨_,touches h⟩)
  have d := F.axis _ _ _ _ h
  have lower : height u=height p-1 := by
    have z : height u=height p-1 ∨ height u=height p+1 := by
      unfold height axisMove at *; omega
    rcases z with z|z
    · exact z
    · have contradiction := upper_odd_rises F.flow h (by omega)
      omega
  exact ⟨by
    simp only [height,axisMove,p,depthTip] at lower d
    simp only [Prod.ext_iff,south,west,depthTip]
    omega,⟨_,h⟩⟩

theorem clear_rise_at_depth (F : PhaseRows N) (a : Nat) (j : Int) :
    ¬ N (2*a+2) ((depthTip (a+1) j).1,(depthTip (a+1) j).2+1)
      ((depthTip (a+1) j).1+1,(depthTip (a+1) j).2) := by
  intro hit
  let p := ((depthTip ((a:Int)+1) j).1,(depthTip ((a:Int)+1) j).2+1)
  let q := ((depthTip ((a:Int)+1) j).1+1,(depthTip ((a:Int)+1) j).2)
  change N ((2*a+1)+1) p q at hit
  have X : height p=ceiling (2*a+1) := by
    rw [ceiling_odd]; simp only [p,height,depthTip]; omega
  have Y : height q=height p := by simp only [p,q,height]; omega
  rcases (F.flow.nextNear (2*a+1) _ _ (by omega)).mp hit with z|⟨w,z⟩|⟨w,z⟩
  · exact side_at_odd_top_impossible F.flow X Y z
  · have g := (F.axis _ _ _ _ z)
    simp only [p,q,axisMove] at g
    omega
  · have g := (F.axis _ _ _ _ z)
    simp only [p,q,axisMove] at g
    omega

theorem depth_can_rise (F : PhaseRows N) {a : Nat} {j : Int}
    (B : depthCan N a j) :
    ∃ u, free N (2*a+2) u (depthTip (a+1) j) (evenTip (a+1) (j+1)) := by
  obtain ⟨A,u,S⟩ := B
  have E : evenTip ((a:Int)+1) (j+1) =
      ((depthTip (a+1) j).1+1,(depthTip (a+1) j).2+1) := by
    simp only [evenTip,depthTip,Prod.mk.injEq]; omega
  have o := (low_incoming F ((S u).mpr rfl)).1
  have t : turn u (depthTip (a+1) j) (evenTip (a+1) (j+1)) := by
    rcases o with rfl|rfl
    · rw [branch_S,E]; simp
    · rw [branch_W,E]; simp
  refine ⟨u,A,S,t,?_,?_⟩
  · intro m
    exact no_turn_back _ _ _ t ((S _).mp m)
  · rintro ⟨_,_,m⟩
    rw [E] at m
    exact clear_rise_at_depth F _ _ m

def isHole (a : Nat) (i : Int) : Prop := pascal a i=false ∧ pascal a (i-1)=false

theorem hole_exact_parents (F : PhaseRows N) {a : Nat} {i : Int} (H : isHole a i) (p : P) :
    N (2*a+3) (evenTip (a+1) i) p ↔
      (pascal a (i-2)=true ∧ p=evenTip (a+1) (i-1)) ∨
      (pascal a (i+1)=true ∧ p=evenTip (a+1) (i+1)) ∨
      (depthCan N a (i-1) ∧ p=depthTip (a+1) (i-1)) := by
  have Dead : ¬touched N (2*a+2) (evenTip (a+1) i) := by
    rintro ⟨v,z⟩
    have b := (F.flow.evenRow a i v).mp z
    obtain ⟨h,g⟩ := H
    simp [h,g] at b
  constructor
  · intro n
    have n' : N ((2*a+2)+1) (evenTip (a+1) i) p := n
    rcases (F.flow.nextNear (2*a+2) _ _ (by omega)).mp n' with z|⟨u,z⟩|⟨u,z⟩
    · exact False.elim (Dead ⟨_,z⟩)
    · exact False.elim (Dead ⟨_,touches z⟩)
    have d := F.diag _ _ _ _ z
    have cap := F.flow.heightBound _ _ _ (touches z)
    rw [ceiling_even] at cap
    have h : height p=3*((a:Int)+1) ∨ height p=3*((a:Int)+1)-2 := by
      simp only [diagMove,height,evenTip] at d cap ⊢; omega
    rcases h with h|h
    · obtain ⟨j,e⟩ : ∃ j, p=evenTip (a+1) j := ⟨_,top_even (a+1) p h⟩
      subst p
      rcases top_even_turns F.flow z with b|⟨l,_,b⟩|⟨l,_,b⟩ <;> simp only [evenTip,Prod.mk.injEq] at b
      · omega
      · have e : j=i+1 := by omega
        rw [e] at l ⊢
        exact .inr (.inl ⟨l,rfl⟩)
      · have e : j=i-1 := by omega
        rw [e] at l ⊢
        rw [show i-1-1=i-2 by omega] at l
        exact .inl ⟨l,rfl⟩
    · have e : p=depthTip (a+1) (i-1) := by
        simp only [depthTip,evenTip,Prod.ext_iff,height,diagMove] at d h ⊢
        omega
      subst p
      exact .inr (.inr ⟨⟨z.1,_,z.2.1⟩,rfl⟩)
  · rintro (⟨l,rfl⟩|⟨l,rfl⟩|⟨l,rfl⟩)
    · have R := pascal_range a _ l
      have J : active (evenTip (a+1) (i-1)) := (evenTip_active (by omega)).mpr (by omega)
      have L2 : pascal a (i-1-1)=true := by rwa [show i-1-1=i-2 by omega]
      have g := side_free F.flow J (row_single_west F.flow H.2 L2) (l:=i) (.inr ⟨by omega,rfl⟩)
      exact receive F.flow (by omega) g
    · have R := pascal_range a _ l
      have J : active (evenTip (a+1) (i+1)) := (evenTip_active (by omega)).mpr (by omega)
      have R1 : pascal a (i+1-1)=false := by rw [show i+1-1=i by omega]; exact H.1
      have g := side_free F.flow J (row_single_south F.flow l R1) (l:=i) (.inl ⟨by omega,rfl⟩)
      exact receive F.flow (by omega) g
    · obtain ⟨u,h⟩ := depth_can_rise F l
      rw [show i-1+1=i by omega] at h
      exact receive F.flow (by omega) h

#print axioms odd_gap_empty
#print axioms low_incoming
#print axioms clear_rise_at_depth
#print axioms depth_can_rise
#print axioms hole_exact_parents


theorem single_three {N0 : P → Prop} {pa pb pc u : P} {A B C : Prop}
    (eqs : ∀ v, N0 v ↔ (A ∧ v=pa) ∨ (B ∧ v=pb) ∨ (C ∧ v=pc))
    (ab : pa ≠ pb) (ac : pa ≠ pc) (bc : pb ≠ pc) :
    (∀ v, N0 v ↔ v=u) ↔
      (A ∧ ¬B ∧ ¬C ∧ u=pa) ∨ (B ∧ ¬A ∧ ¬C ∧ u=pb) ∨ (C ∧ ¬A ∧ ¬B ∧ u=pc) := by
  constructor
  · intro S
    have H := (eqs u).mp ((S u).mpr rfl)
    have a (b : A) : pa=u := (S pa).mp ((eqs pa).mpr (.inl ⟨b,rfl⟩))
    have b (b : B) : pb=u := (S pb).mp ((eqs pb).mpr (.inr (.inl ⟨b,rfl⟩)))
    have c (b : C) : pc=u := (S pc).mp ((eqs pc).mpr (.inr (.inr ⟨b,rfl⟩)))
    rcases H with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
    · exact .inl ⟨h,fun d=> ab (b d).symm,fun d=>ac (c d).symm,rfl⟩
    · exact .inr (.inl ⟨h,fun d => ab (a d),fun d => bc (c d).symm,rfl⟩)
    · exact .inr (.inr ⟨h,fun d => ac (a d),fun d => bc (b d),rfl⟩)
  · rintro (⟨h,b,c,rfl⟩|⟨h,b,c,rfl⟩|⟨h,b,c,rfl⟩) v <;> rw [eqs] <;> simp [h,b,c]

def axialOut (p : P) (east : Bool) : P :=
  if east then (p.1+1,p.2) else (p.1,p.2+1)

theorem unique_hole_parent (F : PhaseRows N) {a : Nat} {i : Int} (H : isHole a i) (p : P) :
    single N (2*a+3) (evenTip (a+1) i) p ↔
     (pascal a (i-2)=true ∧ pascal a (i+1)=false ∧ ¬depthCan N a (i-1) ∧ p=evenTip (a+1) (i-1)) ∨
     (pascal a (i-2)=false ∧ pascal a (i+1)=true ∧ ¬depthCan N a (i-1) ∧ p=evenTip (a+1) (i+1)) ∨
     (pascal a (i-2)=false ∧ pascal a (i+1)=false ∧ depthCan N a (i-1) ∧ p=depthTip (a+1) (i-1)) := by
  have e := single_three (hole_exact_parents F H) (u:=p)
    (by simp only [evenTip,ne_eq,Prod.mk.injEq]; omega)
    (by simp only [evenTip,depthTip,ne_eq,Prod.mk.injEq]; omega)
    (by simp only [evenTip,depthTip,ne_eq,Prod.mk.injEq]; omega)
  unfold single
  cases L : pascal a (i-2) <;> cases R : pascal a (i+1) <;> simpa [L,R] using e

theorem newborn_is_hole (F : Flow N) {a : Nat} {i : Int} {u q : P}
    (f : free N (2*a+3) u (evenTip (a+1) i) q) : isHole a i := by
  have dead := F.newborn (2*a+2) u (evenTip (a+1) i) q (by omega) f
  constructor
  · cases e : pascal a i with
    | false => rfl
    | true =>
      exact False.elim (dead ⟨_,(F.evenRow a i _).mpr (.inl ⟨e,rfl⟩)⟩)
  · cases e : pascal a (i-1) with
    | false => rfl
    | true =>
      exact False.elim (dead ⟨_,(F.evenRow a i _).mpr (.inr ⟨e,rfl⟩)⟩)

theorem turn_left_equiv (m i : Int) (d : Bool) :
    turn (evenTip m (i-1)) (evenTip m i) (axialOut (evenTip m i) d) ↔ d=true := by
  have x : evenTip m (i-1) = ((evenTip m i).1-1,(evenTip m i).2+1) := by
    simp only [evenTip,Prod.mk.injEq]; omega
  rw [x,branch_SE]
  cases d <;> simp [axialOut,evenTip] <;> omega

theorem turn_right_equiv (m i : Int) (d : Bool) :
    turn (evenTip m (i+1)) (evenTip m i) (axialOut (evenTip m i) d) ↔ d=false := by
  have x : evenTip m (i+1) = ((evenTip m i).1+1,(evenTip m i).2-1) := by
    simp only [evenTip,Prod.mk.injEq]; omega
  rw [x,branch_NW]
  cases d <;> simp [axialOut,evenTip] <;> omega

theorem turn_low_out (m i : Int) (d : Bool) :
    turn (depthTip m (i-1)) (evenTip m i) (axialOut (evenTip m i) d) := by
  have x : depthTip m (i-1) = west (south (evenTip m i)) := by
    simp only [evenTip,depthTip,west,south,Prod.mk.injEq]; omega
  rw [x,branch_NE]
  cases d <;> simp [axialOut]

theorem axis_emits_exact (F : PhaseRows N) (a : Nat) (i : Int) (d : Bool) :
    emit2 (depthCan N) a i d ↔
    ∃ u, free N (2*a+3) u (evenTip (a+1) i) (axialOut (evenTip (a+1) i) d) := by
  constructor
  · rintro ⟨i0,i1,h1,h2,e⟩
    have A : active (evenTip (a+1) i) := (evenTip_active (by omega)).mpr ⟨i0,i1⟩
    have haxis : (evenTip (a+1) i).1 = (axialOut (evenTip (a+1) i) d).1 ∨
        (evenTip (a+1) i).2 = (axialOut (evenTip (a+1) i) d).2 :=
      by cases d <;> simp [axialOut]
    let S := fun u => (unique_hole_parent F ⟨h1,h2⟩ u).mpr
    have run (u) (s : single N (2*a+3) (evenTip (a+1) i) u)
        (t : turn u (evenTip (a+1) i) (axialOut (evenTip (a+1) i) d)) :
        free N (2*a+3) u (evenTip (a+1) i) (axialOut (evenTip (a+1) i) d) :=
      axis_free A s t haxis (no_turn_back _ _ _ t)
    rcases e with ⟨l,r,b,e⟩|⟨l,r,b,e⟩|⟨l,r,b⟩
    · exact ⟨_,run _ (S _ (.inl ⟨l,r,b,rfl⟩)) ((turn_left_equiv _ _ _).mpr e)⟩
    · exact ⟨_,run _ (S _ (.inr (.inl ⟨l,r,b,rfl⟩))) ((turn_right_equiv _ _ _).mpr e)⟩
    · exact ⟨_,run _ (S _ (.inr (.inr ⟨l,r,b,rfl⟩))) (turn_low_out _ _ _)⟩
  · rintro ⟨u,f⟩
    have h := newborn_is_hole F.flow f
    have a := (evenTip_active (by omega)).mp f.1
    refine ⟨a.1,a.2,h.1,h.2,?_⟩
    rcases (unique_hole_parent F h u).mp f.2.1 with ⟨l,r,b,rfl⟩|⟨l,r,b,rfl⟩|⟨l,r,b,rfl⟩
    · exact .inl ⟨l,r,b,(turn_left_equiv _ _ _).mp f.2.2.1⟩
    · exact .inr (.inl ⟨l,r,b,(turn_right_equiv _ _ _).mp f.2.2.1⟩)
    · exact .inr (.inr ⟨l,r,b⟩)

theorem near_step_low (F : PhaseRows N) (a : Nat) (j : Int) (v : P) :
    N (2*(a+1)+2) (depthTip ((a:Int)+2) j) v ↔
    (emit2 (depthCan N) a j true ∧ v=west (depthTip ((a:Int)+2) j)) ∨
    (emit2 (depthCan N) a (j+1) false ∧ v=south (depthTip ((a:Int)+2) j)) := by
  have E : depthTip ((a:Int)+2) j = axialOut (evenTip (a+1) j) true := by
    simp only [depthTip,evenTip,axialOut,if_true,Prod.mk.injEq]; omega
  have N' : depthTip ((a:Int)+2) j = axialOut (evenTip (a+1) (j+1)) false := by
    simp only [depthTip,evenTip,axialOut,Bool.false_eq_true,if_false,Prod.mk.injEq]; omega
  have W : west (depthTip ((a:Int)+2) j) = evenTip (a+1) j := by
    simp only [west,depthTip,evenTip,Prod.mk.injEq]; omega
  have S : south (depthTip ((a:Int)+2) j) = evenTip (a+1) (j+1) := by
    simp only [south,depthTip,evenTip,Prod.mk.injEq]; omega
  constructor
  · intro h
    have h' : N (2*(a+1)+2) (depthTip (((a+1:Nat):Int)+1) j) v := by simpa only [Int.natCast_add,Int.natCast_one,show (a:Int)+1+1=(a:Int)+2 by omega] using h
    obtain ⟨d,⟨w,f⟩⟩ := low_incoming F h'
    rw [show 2*(a+1)+1=2*a+3 by omega] at f
    simp only [Int.natCast_add,Int.natCast_one,show (a:Int)+1+1=(a:Int)+2 by omega] at d f
    rcases d with rfl|rfl
    · refine .inr ⟨(axis_emits_exact F a (j+1) false).mpr ⟨w,?_⟩,rfl⟩
      rw [←N',←S]
      simpa only [show (a:Int)+1+1=(a:Int)+2 by omega] using f
    · refine .inl ⟨(axis_emits_exact F a j true).mpr ⟨w,?_⟩,rfl⟩
      rw [←E,←W]
      simpa only [show (a:Int)+1+1=(a:Int)+2 by omega] using f
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · obtain ⟨w,f⟩ := (axis_emits_exact F a j true).mp h
      rw [←E,←W] at f
      rw [show 2*(a+1)+2=(2*a+3)+1 by omega]
      exact receive F.flow (by omega) f
    · obtain ⟨w,f⟩ := (axis_emits_exact F a (j+1) false).mp h
      rw [←N',←S] at f
      rw [show 2*(a+1)+2=(2*a+3)+1 by omega]
      exact receive F.flow (by omega) f

theorem witness_single_two {N0 : P→Prop} {p q : P} {A B : Prop} (D : p≠q)
    (K : ∀ v, N0 v ↔ (A∧v=p)∨(B∧v=q)) :
    (∃ u, ∀ v, N0 v ↔ v=u) ↔ dxor A B := by
  classical
  by_cases a : A <;> by_cases b : B
  · constructor
    · rintro ⟨u,S⟩
      have x := (S p).mp ((K p).mpr (.inl ⟨a,rfl⟩))
      have y := (S q).mp ((K q).mpr (.inr ⟨b,rfl⟩))
      exact False.elim (D (x.trans y.symm))
    · simp [dxor,a,b]
  · exact ⟨fun _ => by simp [dxor,a,b],fun _ => ⟨p,fun v => by rw [K]; simp [a,b]⟩⟩
  · exact ⟨fun _ => by simp [dxor,a,b],fun _ => ⟨q,fun v => by rw [K]; simp [a,b]⟩⟩
  · constructor
    · rintro ⟨u,S⟩
      have x := (K u).mp ((S u).mpr rfl)
      simp [a,b] at x
    · simp [dxor,a,b]

theorem geometric_recurrence (F : PhaseRows N) : DepthRecurrence (depthCan N) := by
  constructor
  · intro j h
    have x := (depthTip_active (m:=1) (by decide)).mp h.1
    omega
  · intro a j
    change (active (depthTip (((a+1:Nat):Int)+1) j) ∧ ∃u : P, ∀v : P,
      N (2*(a+1)+2) (depthTip (((a+1:Nat):Int)+1) j) v ↔ v=u) ↔ _
    simp only [Int.natCast_add,Int.natCast_one,show ∀ n : Int,n+1+1=n+2 by intro n; omega]
    rw [depthTip_active (by omega)]
    have z := witness_single_two
      (D:=show west (depthTip ((a:Int)+2) j) ≠ south (depthTip ((a:Int)+2) j) from
        (south_ne_west _).symm) (near_step_low F a j)
    rw [z]
    have e : (a:Int)+2-2=(a:Int) := by omega
    rw [e,and_assoc]


theorem no_odd_depth_two_at_even_index (F : PhaseRows N) (r : Nat) {u p q : P}
    (h : height p=ceiling (2*(2*r+2)+1)-2) :
    ¬ free N (2*(2*r+2)+1) u p q := by
  intro f
  let a := 2*r+1
  have B := geometric_recurrence F
  have A : height p=3*((a:Int)+1) := by
    rw [ceiling_odd] at h
    simp only [a,Int.natCast_add,Int.natCast_mul,Int.natCast_one] at h ⊢
    omega
  obtain ⟨i,e⟩ : ∃ i, p=evenTip (a+1) i := ⟨_,top_even (a+1) p A⟩
  subst p
  have z : free N (2*a+3) u (evenTip (a+1) i) q := by
    rw [show 2*a+3=2*(2*r+2)+1 by unfold a; omega]
    exact f
  have H := newborn_is_hole F.flow z
  have I := (evenTip_active (by omega)).mp z.1
  have Q : ∃ j : Bool, emit2 (depthCan N) a i j := by
    rcases (unique_hole_parent F H u).mp z.2.1 with ⟨b,c,d,_⟩|⟨b,c,d,_⟩|⟨b,c,d,_⟩
    · exact ⟨true,I.1,I.2,H.1,H.2,.inl ⟨b,c,d,rfl⟩⟩
    · exact ⟨false,I.1,I.2,H.1,H.2,.inr (.inl ⟨b,c,d,rfl⟩)⟩
    · exact ⟨true,I.1,I.2,H.1,H.2,.inr (.inr ⟨b,c,d⟩)⟩
  obtain ⟨q,ff⟩ := Q
  exact odd_depth_no_emission _ r (exact_depth2_recurrence _ B r).2 i q ff

theorem deep_cut_only (F : PhaseRows N) (k : Nat)
    (strong : ∀ u p q, free N (2*(2^(k+3))-7) u p q →
      ceiling (2*(2^(k+3))-7)-4 < height p) :
    clean N (2*(2^(k+3))-7) := by
  intro u p q f
  let h : Nat := 2^(k+3)
  have h0 : 8 ≤ h := by
    have d : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    unfold h; rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]; omega
  have h2 : h%2=0 := by unfold h; rw [Nat.pow_succ]; omega
  let r : Nat := (h-6)/2
  have T : 2*(2*r+2)+1=2*h-7 := by unfold r; omega
  have f' : free N (2*(2*r+2)+1) u p q := by rw [T]; exact f
  have b := F.flow.heightBound _ _ _ (touches f')
  have d := F.oddPaint _ _ _ _ f'
  have e := strong u p q f
  change ceiling (2*h-7)-4 < height p at e
  rw [←T] at e
  have r1 : height p=ceiling (2*(2*r+2)+1) ∨ height p=ceiling (2*(2*r+2)+1)-2 := by omega
  rcases r1 with x|x
  · rwa [T] at x
  · exact False.elim (no_odd_depth_two_at_even_index F r x f')

#print axioms single_three
#print axioms unique_hole_parent
#print axioms newborn_is_hole
#print axioms axis_emits_exact
#print axioms near_step_low
#print axioms geometric_recurrence
#print axioms no_odd_depth_two_at_even_index
#print axioms deep_cut_only

end NarrowLastSeven
