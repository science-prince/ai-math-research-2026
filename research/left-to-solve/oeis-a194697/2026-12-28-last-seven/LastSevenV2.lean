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

end NarrowLastSeven
