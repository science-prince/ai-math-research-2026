import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
A complete family of finite one-fork decompositions of complete graphs.
An independent restricted-family result related to Erdős 743. No general
bounded-degree tree-packing theorem is asserted. See ForkAll62.tiles,
ForkAll62.arbitraryLabels, ForkAll62.concrete and ForkTree62 below.
-/

namespace Walecki62

/-- Host labels are 0,...,2m. The distinguished label 2m is the hub. -/
abbrev N (m : Nat) := 2*m+1

def same (u v x y : Nat) : Prop := (u=x ∧ v=y) ∨ (u=y ∧ v=x)

/-- The j-th label of Walecki's cycle c, in the order
hub,c,c-1,c+1,c-2,...,c+m (non-hub labels modulo 2m). -/
def pos (m c j : Nat) : Nat :=
  if j=0 then 2*m else if j%2=1 then c+j/2 else
    if j/2 ≤ c then c-j/2 else c+2*m-j/2

/-- Use only for indices strictly below twice the cycle length. -/
def wrap (m j : Nat) := if j < (2*m+1) then j else j-(2*m+1)
def v (m c j : Nat) := pos m c (wrap m j)

variable {m c d j k x y : Nat}

theorem pos_bound (hc : c < m) (hj : j < (2*m+1)) : pos m c j < (2*m+1) := by
  unfold pos
  repeat' first | omega | split

theorem pos_inj (hc : c < m) (hj : j < (2*m+1)) (hk : k < (2*m+1))
    (eq : pos m c j = pos m c k) : j = k := by
  unfold pos at eq
  split at eq <;> split at eq <;> repeat' first | omega | split at eq

theorem wrap_bound (hj : j < 2 * (2*m+1)) : wrap m j < (2*m+1) := by
  unfold wrap
  split <;> omega

theorem wrap_small (hj : j < (2*m+1)) : wrap m j = j := if_pos hj

theorem wrap_step (hj : j+1 < 2 * (2*m+1)) :
    (wrap m j + 1 = wrap m (j+1)) ∨
      (wrap m j + 1 = (2*m+1) ∧ wrap m (j+1) = 0) := by
  unfold wrap
  split <;> split <;> omega

theorem wrap_inj (_hj : j < 2 * (2*m+1)) (_hk : k < 2 * (2*m+1))
    (ha : j < k + (2*m+1)) (hb : k < j + (2*m+1)) (eq : wrap m j = wrap m k) :
    j=k := by
  unfold wrap at eq
  split at eq <;> split at eq <;> omega

theorem v_bound (hc : c < m) (hj : j < 2 * (2*m+1)) : v m c j < (2*m+1) :=
  pos_bound hc (wrap_bound hj)

theorem v_inj (hc : c < m) (hj : j < 2 * (2*m+1)) (hk : k < 2 * (2*m+1))
    (ha : j < k + (2*m+1)) (hb : k < j + (2*m+1))
    (eq : v m c j = v m c k) : j=k :=
  wrap_inj hj hk ha hb (pos_inj hc (wrap_bound hj) (wrap_bound hk) eq)

def own (m c x y : Nat) : Prop :=
  ((x = 2*m ∨ y = 2*m) ∧ (x+y = 2*m+c ∨ x+y = 3*m+c)) ∨
  (x < 2*m ∧ y < 2*m ∧
    (x+y = 2*c ∨ x+y+1 = 2*c ∨ x+y = 2*c+2*m ∨ x+y+1 = 2*c+2*m))

theorem own_inj (hc : c < m) (hd : d < m) (h : own m c x y) (g : own m d x y) : c=d := by
  unfold own at *
  omega

theorem owned (hc : c < m) (hj : j+1 < 2 * (2*m+1)) :
    own m c (v m c j) (v m c (j+1)) := by
  have hw := wrap_step hj
  have h₁ := wrap_bound (m:=m) (j:=j) (by omega)
  have h₂ := wrap_bound hj
  unfold v pos own
  rcases hw with hw|⟨hw, hz⟩
  · by_cases hz : wrap m j = 0
    · simp [hz, show wrap m (j+1) = 1 by omega]
    · right
      repeat' first | omega | split
  · left
    simp [hz]
    split <;> repeat' first | omega | split

theorem owner {i t : Nat} (hc : c < m) (hd : d < m)
    (hi : i+1 < 2*(2*m+1)) (ht : t+1 < 2*(2*m+1))
    (h : same (v m c i) (v m c (i+1)) (v m d t) (v m d (t+1))) : c=d := by
  apply own_inj hc hd (owned hc hi)
  have E := owned hd ht
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]; exact E
  · rw [h₁,h₂]; unfold own at *; omega

theorem slot {i t : Nat} (hc : c < m)
    (hi : i+1 < 2*(2*m+1)) (ht : t+1 < 2*(2*m+1))
    (h : same (v m c i) (v m c (i+1)) (v m c t) (v m c (t+1))) : wrap m i = wrap m t := by
  have a := wrap_bound (m:=m) (j:=i) (by omega)
  have b := wrap_bound (m:=m) (j:=t) (by omega)
  rcases h with ⟨h₁,_⟩|⟨h₁,h₂⟩
  · exact pos_inj hc a b h₁
  · have e := pos_inj hc a (wrap_bound ht) h₁
    have f := pos_inj hc (wrap_bound hi) b h₂
    have g := wrap_step hi
    have h := wrap_step ht
    omega

end Walecki62

namespace Recut62
open Walecki62

/-- A tree of each order 2,...,n is placed in K_n by its own injection.
Collision is forbidden for both orientations of every pair of distinct rows. -/
def Packs (n : Nat) (d : Nat → Nat → Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ l, 1 ≤ l → l < n → ∀ i, i ≤ l → f l i < n) ∧
    (∀ l, 1 ≤ l → l < n → ∀ i j, i ≤ l → j ≤ l → f l i = f l j → i=j) ∧
    (∀ l q, 1 ≤ l → l < n → 1 ≤ q → q < n → ∀ i j, i<l → j<q →
       same (f l (d l i)) (f l (i+1)) (f q (d q j)) (f q (j+1)) → l=q)

theorem flip {a b c d : Nat} (h : same a b c d) : same c d a b := by
  unfold same at *; omega

theorem bridge {a b c d e f : Nat} (h : same a b c d) (g : same c d e f) :
    same a b e f := by
  unfold same at *; omega

end Recut62

namespace Tiling62
open Walecki62 Recut62

/-- Ordered representatives (larger vertex, smaller vertex) of the edges of K_n.
These double as tree/edge slots: (l,i) represents edge i in the order-l+1 tree. -/
def cells : Nat → List (Nat × Nat)
| 0 => []
| n+1 => cells n ++ (List.range n).map (fun j => (n,j))

theorem cell {n : Nat} {p : Nat × Nat} : p ∈ cells n ↔ p.1 < n ∧ p.2 < p.1 := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    rw [cells,List.mem_append,ih,List.mem_map]
    constructor
    · rintro (a|⟨j,h,rfl⟩)
      · omega
      · exact ⟨Nat.lt_succ_self _,List.mem_range.mp h⟩
    · intro e
      by_cases h : p.1 = n
      · right
        exact ⟨p.2,List.mem_range.mpr (by omega),by rw [←h]⟩
      · left; omega

theorem distinct (n : Nat) : (cells n).Nodup := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    rw [cells,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · exact List.Pairwise.map (fun j => (n,j)) (fun a b e h => e (congrArg Prod.snd h))
        List.nodup_range
    · intro a h b t e
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
      subst a
      have := (cell.mp h).1
      exact Nat.lt_irrefl _ this

theorem pigeon {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} {f : α → α}
    (g : xs.Nodup) (lands : ∀ p∈xs, f p ∈ys)
    (inj : ∀ p∈xs, ∀ q∈xs, f p=f q → p=q) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp g
    have a := lands x (by simp)
    have b : xs.length ≤ (ys.erase (f x)).length := by
      refine ih h₂ ?_ (fun p u q v => inj p (List.mem_cons_of_mem _ u) q (List.mem_cons_of_mem _ v))
      intro p hp
      have ne : f p ≠ f x := by
        intro e
        have eq := inj p (List.mem_cons_of_mem _ hp) x (by simp) e
        exact h₁ (eq ▸ hp)
      exact (List.mem_erase_of_ne ne).mpr (lands _ (List.mem_cons_of_mem _ hp))
    rw [List.length_erase_of_mem a] at b
    have := List.length_pos_of_mem a
    rw [List.length_cons]
    omega

theorem onto {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {f : α → α}
    (g : xs.Nodup) (lands : ∀ p∈xs, f p ∈xs)
    (inj : ∀ p∈xs, ∀ q∈xs, f p=f q → p=q) (v : α) (hv : v∈xs) :
    ∃ p∈xs, f p=v := by
  apply Classical.byContradiction
  intro t
  have b := pigeon (f:=f) (ys:=xs.erase v) g
    (fun p e => (List.mem_erase_of_ne (show f p≠v from fun w => t ⟨p,e,w⟩)).mpr (lands p e)) inj
  rw [List.length_erase_of_mem hv] at b
  have := List.length_pos_of_mem hv
  omega

def canon (x y : Nat) := if x<y then (y,x) else (x,y)
def project (A f : Nat → Nat → Nat) (w : Nat × Nat) :=
  canon (f w.1 (A w.1 w.2)) (f w.1 (w.2+1))

theorem canon_eq {u v x y : Nat} : canon u v = canon x y ↔ same u v x y := by
  unfold canon same
  split <;> split <;> simp only [Prod.mk.injEq] <;> omega

def Legal (n : Nat) (A : Nat → Nat → Nat) : Prop :=
  ∀ l i, l<n → i<l → A l i ≤ i

/-- Exact bijection from tree/edge slots to all unordered host edges,
with each tree's vertex map injective. -/
def Tiles (n : Nat) (A : Nat → Nat → Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ l, 1 ≤ l → l < n → ∀ i, i ≤ l → f l i < n) ∧
    (∀ l, 1 ≤ l → l < n → ∀ i j, i ≤ l → j ≤ l → f l i = f l j → i=j) ∧
    (∀ p∈cells n, project A f p ∈ cells n) ∧
    (∀ p∈cells n, ∀ q∈cells n, project A f p = project A f q → p=q) ∧
    (∀ v∈cells n, ∃ p∈cells n, project A f p = v)

theorem complete {n : Nat} {A : Nat → Nat → Nat} (a : Legal n A) (g : Packs n A) :
    Tiles n A := by
  obtain ⟨f,u,v,w⟩ := g
  have b : ∀ p∈cells n, project A f p ∈ cells n := by
    rintro ⟨l,i⟩ e
    have h : l<n ∧ i<l := cell.mp e
    have h₁ := a _ _ h.1 h.2
    have z := u l (by omega) h.1 (A l i) (by omega)
    have y := u l (by omega) h.1 (i+1) (by omega)
    have x : f l (A l i) ≠ f l (i+1) := by
      intro eq
      have := v l (by omega) h.1 _ _ (by omega) (by omega) eq
      omega
    apply cell.mpr
    simp only [project,canon]
    split <;> dsimp only <;> omega
  have c : ∀ p∈cells n, ∀ q∈cells n, project A f p = project A f q → p=q := by
    rintro ⟨l,i⟩ e ⟨t,j⟩ e' eq
    have h : l<n ∧ i<l := cell.mp e
    have h' : t<n ∧ j<t := cell.mp e'
    have y : same (f l (A l i)) (f l (i+1)) (f t (A t j)) (f t (j+1)) := canon_eq.mp eq
    have b₁ := w l t (by omega) h.1 (by omega) h'.1 i j h.2 h'.2 y
    subst t
    have z := v l (by omega) h.1
    have r := a l i h.1 h.2
    have s := a l j h'.1 h'.2
    refine Prod.ext rfl ?_
    show i=j
    rcases y with ⟨_,y⟩|⟨y,y'⟩
    · have := z _ _ (by omega) (by omega) y; omega
    · have p := z _ _ (by omega) (by omega) y
      have q := z _ _ (by omega) (by omega) y'
      omega
  exact ⟨f,u,v,b,c,onto (distinct _) b c⟩

end Tiling62

namespace Labels62
open Walecki62 Recut62 Tiling62

abbrev Graphs := (k : Nat) → Fin k → Fin k → Prop
abbrev Orders (n : Nat) := {k : Nat // 2≤k ∧ k≤n}

/-- Each input label has a unique position in the canonical tree of its own
order. Ordering and relabeling may be chosen independently for every tree. -/
def Shapes (n : Nat) (T : Graphs) (A : Nat → Nat → Nat) : Prop :=
  ∀ k : Orders n, ∃ σ : Fin k.val → Fin k.val,
    (∀ x y, σ x = σ y → x=y) ∧
    (∀ u, ∃ x, σ x=u) ∧
    (∀ x y, T k.val x y ↔ ∃ i, i<k.val-1 ∧
      same (σ x).val (σ y).val (A (k.val-1) i) (i+1))

/-- Vertex injections, disjoint edge images between different tree orders,
and coverage of every unordered host edge. -/
def Realized (n : Nat) (T : Graphs) : Prop :=
  ∃ f : (k : Orders n) → Fin k.val → Fin n,
    (∀ k x y, f k x = f k y → x=y) ∧
    (∀ k q x y a b, T k.val x y → T q.val a b →
      same (f k x).val (f k y).val (f q a).val (f q b).val → k.val=q.val) ∧
    (∀ u v : Fin n, u≠v → ∃ k x y, T k.val x y ∧
      same (f k x).val (f k y).val u.val v.val)

theorem mapSame {u v a b : Nat} (f : Nat → Nat) (e : same u v a b) :
    same (f u) (f v) (f a) (f b) := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem arbitrary {n : Nat} {T : Graphs} {A : Nat → Nat → Nat}
    (a : Legal n A) (g : Tiles n A) (sh : Shapes n T A) : Realized n T := by
  obtain ⟨f,u,v,_,inj,onto⟩ := g
  let σ := fun k => Classical.choose (sh k)
  have spec := fun k => Classical.choose_spec (sh k)
  have low : ∀ k : Orders n, 1≤k.val-1 := fun k => by have := k.property; omega
  have top : ∀ k : Orders n, k.val-1<n := fun k => by have := k.property; omega
  let F := fun (k : Orders n) (x : Fin k.val) =>
    (⟨f (k.val-1) (σ k x).val, u _ (low k) (top k) _ (by omega)⟩ : Fin n)
  refine ⟨F,?_,?_,?_⟩
  · intro k x y eq
    have h := congrArg Fin.val eq
    apply (spec k).1
    exact Fin.ext (v (k.val-1) (low k) (top k) (σ k x).val (σ k y).val (by omega) (by omega) h)
  · intro k q x y b d h h' eq
    obtain ⟨i,t,ei⟩ := ((spec k).2.2 x y).mp h
    obtain ⟨j,r,ej⟩ := ((spec q).2.2 b d).mp h'
    have gk : (k.val-1,i) ∈ cells n := cell.mpr ⟨top k,t⟩
    have gq : (q.val-1,j) ∈ cells n := cell.mpr ⟨top q,r⟩
    have e := inj _ gk _ gq (canon_eq.mpr
      (bridge (flip (mapSame (f (k.val-1)) ei)) (bridge eq (mapSame (f (q.val-1)) ej))))
    have z : k.val-1 = q.val-1 := congrArg Prod.fst e
    have := low k
    have := low q
    omega
  · intro x y ne
    have d : x.val ≠ y.val := fun e => ne (Fin.ext e)
    have z : canon x.val y.val ∈ cells n := by
      apply cell.mpr
      unfold canon
      split <;> dsimp only <;> omega
    obtain ⟨⟨l,i⟩,p,e⟩ := onto _ z
    have h : l<n ∧ i<l := cell.mp p
    let k : Orders n := ⟨l+1,by omega,by omega⟩
    have w := a l i h.1 h.2
    obtain ⟨b,hb⟩ := (spec k).2.1 ⟨A l i,show A l i < l+1 by omega⟩
    obtain ⟨d,hd⟩ := (spec k).2.1 ⟨i+1,show i+1 < l+1 by omega⟩
    have hr : same (σ k b).val (σ k d).val (A l i) (i+1) :=
      Or.inl ⟨congrArg Fin.val hb,congrArg Fin.val hd⟩
    exact ⟨k,b,d,((spec k).2.2 b d).mpr ⟨i,h.2,hr⟩,bridge (mapSame (f l) hr) (canon_eq.mp e)⟩

end Labels62

namespace Brush62
open Walecki62
variable {m c : Nat}

theorem atHub (hc : c<m) : v m c 0 = 2*m ∧ v m c (2*m+1)=2*m ∧
    v m c 1=c ∧ v m c (2*m)=c+m := by
  have a : wrap m (2*m+1) = 0 := by simp [wrap]
  have b : wrap m (2*m) = 2*m := by simp [wrap]
  have d : wrap m 1 = 1 := wrap_small (by omega)
  rw [v,v,v,v,a,b,d]
  simp only [show wrap m 0 = 0 from wrap_small (by omega)]
  unfold pos
  repeat' first | rfl | omega | split

end Brush62

namespace ForkCore62
open Walecki62 Recut62 Tiling62 Labels62

/-- Edge i ends at i+1. A path on l vertices gains a leaf at vertex l−2.
For l=1,2 these are respectively an edge and a two-edge path. -/
def fork (l i : Nat) := if i+1<l then i else l-2
theorem legal (n : Nat) : Legal n fork := by
  intro l i _ hi
  unfold fork
  split <;> omega

/-- Home path c, first spine position a, optional reversal; tip is
the extra host vertex, d and b give the borrowed edge's path and slot. -/
structure Strip where
  c : Nat
  a : Nat
  rev : Bool
  tip : Nat
  d : Nat
  b : Nat

namespace Strip
variable {m n l q i j : Nat} {S R : Strip}
def site (S : Strip) (l : Nat) := S.a + (if S.rev then min 1 (l-1) else l-2)
def atPos (S : Strip) (l i : Nat) := S.a + (if S.rev then l-1-i else i)
def put (m : Nat) (S : Strip) (l i : Nat) :=
  if i<l then v m S.c (S.atPos l i) else S.tip
def home (S : Strip) (l i : Nat) := if i+1<l then S.c else S.d
def tag (S : Strip) (l i : Nat) :=
  if i+1<l then S.a+(if S.rev then l-2-i else i) else S.b

structure Valid (m n l : Nat) (S : Strip) : Prop where
  body : 1≤S.a ∧ S.a+l≤2*m+1 ∧ S.c<m
  outside : ∀ j, S.a≤j → j<S.a+l → v m S.c j ≠ S.tip
  target : S.tip<n
  port : S.d<m ∧ S.b≤2*m
  gift : same (v m S.c (S.site l)) S.tip (v m S.d S.b) (v m S.d (S.b+1))

structure Separate (l q : Nat) (S R : Strip) : Prop where
  ordinary : S.c=R.c → S.a+l≤R.a+1 ∨ R.a+q≤S.a+1 ∨ l=q
  forward : S.c=R.d → R.b<S.a ∨ S.a+l≤R.b+1
  backward : S.d=R.c → S.b<R.a ∨ R.a+q≤S.b+1
  last : S.d=R.d → S.b=R.b → l=q

theorem ring {c : Nat} (hc : c<m) (u : 1≤j) (w : j≤2*m) :
    v m c j < 2*m := by
  unfold v
  rw [wrap_small (by omega)]
  unfold pos
  repeat' first | omega | split

theorem place (hi : i<l) : S.a≤S.atPos l i ∧ S.atPos l i < S.a+l := by
  unfold atPos
  split <;> omega

theorem bound (D : Valid m n l S) (hn : 2*m≤n) : put m S l i < n := by
  unfold put
  by_cases z : i<l
  · rw [if_pos z]
    obtain ⟨u,w,h⟩ := D.body
    have r := place (S:=S) z
    exact Nat.lt_of_lt_of_le (ring h (by omega) (by omega)) hn
  · exact (if_neg z).symm ▸ D.target

theorem inject (D : Valid m n l S) (u : i≤l) (w : j≤l) (eq : put m S l i = put m S l j) :
    i=j := by
  obtain ⟨a,b,c⟩ := D.body
  unfold put at eq
  by_cases z : i<l
  · rw [if_pos z] at eq
    obtain ⟨p,t⟩ := place (S:=S) z
    by_cases y : j<l
    · rw [if_pos y] at eq
      have q' := place (S:=S) y
      have h := v_inj c (j:=S.atPos l i) (k:=S.atPos l j) (by omega) (by omega)
        (by omega) (by omega) eq
      unfold atPos at h
      split at h <;> omega
    · rw [if_neg y] at eq
      exact False.elim (D.outside _ p t eq)
  · rw [if_neg z] at eq
    by_cases y : j<l
    · rw [if_pos y] at eq
      obtain ⟨p,t⟩ := place (S:=S) y
      exact False.elim (D.outside _ p t eq.symm)
    · omega

theorem route (D : Valid m n l S) (u : i<l) :
    S.home l i < m ∧ S.tag l i+1 < 2*(2*m+1) ∧ S.tag l i≤2*m ∧
    same (put m S l (fork l i)) (put m S l (i+1))
      (v m (S.home l i) (S.tag l i)) (v m (S.home l i) (S.tag l i+1)) := by
  obtain ⟨a,b,c⟩ := D.body
  unfold home tag fork put
  by_cases y : i+1<l
  · simp only [if_pos y,if_pos u]
    refine ⟨c,by split <;> omega,by split <;> omega,?_⟩
    unfold atPos
    cases z : S.rev
    · left
      simp [Nat.add_assoc]
    · right
      simp only [if_true]
      rw [show S.a + (l - 1 - i) = S.a + (l - 2 - i) + 1 by omega,
          show l - 1 - (i + 1) = l-2-i by omega]
      exact ⟨rfl,rfl⟩
  · obtain ⟨h,w⟩ := D.port
    simp only [if_neg y,if_pos (show l-2<l by omega)]
    have jt : S.atPos l (l-2) = S.site l := by
      unfold atPos site
      split <;> omega
    rw [jt]
    exact ⟨h,by omega,w,D.gift⟩

theorem avoid (A : Separate l q S R) 
    (x : S.home l i = R.home q j) (y : S.tag l i = R.tag q j) : l=q := by
  unfold home at x
  unfold tag at y
  by_cases z : i+1<l <;> by_cases t : j+1<q <;>
    simp only [z,t,if_true,if_false] at x y
  · have := A.ordinary x
    split at y <;> split at y <;> omega
  · have := A.forward x
    split at y <;> omega
  · have := A.backward x
    split at y <;> omega
  · exact A.last x y

theorem no_clash (D : Valid m n l S) (E : Valid m n q R)
    (A : Separate l q S R) (hi : i<l) (hj : j<q)
    (eq : same (put m S l (fork l i)) (put m S l (i+1))
       (put m R q (fork q j)) (put m R q (j+1))) : l=q := by
  obtain ⟨h,t,u,one⟩ := route D hi
  obtain ⟨g,s,w,two⟩ := route E hj
  have a := bridge (flip one) (bridge eq two)
  have x := owner h g t s a
  rw [← x] at a
  have y := slot h t s a
  rw [wrap_small (by omega),wrap_small (by omega)] at y
  exact avoid A x y

theorem construct (f : Nat → Strip) (hn : 2*m≤n)
    (h : ∀ l, 1≤l → l<n → Valid m n l (f l))
    (g : ∀ l q, 1≤l → l<n → 1≤q → q<n → Separate l q (f l) (f q)) :
    Tiles n fork := by
  apply complete (legal n)
  refine ⟨fun l i => put m (f l) l i,?_,?_,?_⟩
  · intro l lo hi i _
    exact bound (h l lo hi) hn
  · intro l lo hi i j u w eq
    exact inject (h l lo hi) u w eq
  · intro l q lo hi qo qh i j u w eq
    exact no_clash (h l lo hi) (h q qo qh) (g l q lo hi qo qh) u w eq

end Strip
end ForkCore62

namespace ForkEven62
open Walecki62 ForkCore62 ForkCore62.Strip Tiling62 Labels62
variable {m l q c j : Nat}

/-- The two exceptional rows of the terminal 2-cycle trade are the
one-edge tree and order 2m−1. -/
def strip (m l : Nat) : Strip :=
  if l=1 then ⟨1,2*m-1,false,v m 1 (2*m),1,2*m-1⟩
  else if l<m then ⟨l-1,2*m-l,false,v m (l-1) (2*m),l,2*m-1⟩
  else if l=2*m-2 then ⟨m-1,2,false,v m (m-1) (2*m),0,1⟩
  else
    let c := if l=2*m-1 then 0 else 2*m-l-2
    ⟨c,2,true,v m c 1,c+1,1⟩

theorem skip (h : c<m) (gj : 1≤j) (t : j≤2*m)
    (d : 1≤l) (w : l≤2*m) (a : j≠l) : v m c j ≠ v m c l := by
  intro eq
  exact a (v_inj h (by omega) (by omega) (by omega) (by omega) eq)

theorem front (h : c+1<m) :
    same (v m c 3) (v m c 1) (v m (c+1) 1) (v m (c+1) (1+1)) := by
  left
  unfold v
  rw [wrap_small (by omega),wrap_small (by omega),wrap_small (by omega)]
  unfold pos
  repeat' first | omega | split

theorem turn (h : 3≤m) :
    same (v m (m-1) (2*m-2)) (v m (m-1) (2*m)) (v m 0 1) (v m 0 (1+1)) := by
  left
  unfold v
  rw [wrap_small (by omega),wrap_small (by omega),wrap_small (by omega),
      wrap_small (by omega)]
  unfold pos
  repeat' first | omega | split

theorem last (h : c+1<m) :
    same (v m c (2*m-2)) (v m c (2*m)) (v m (c+1) (2*m-1)) (v m (c+1) (2*m-1+1)) := by
  right
  unfold v
  rw [wrap_small (by omega),wrap_small (by omega),wrap_small (by omega),
      wrap_small (by omega)]
  unfold pos
  repeat' first | omega | split

theorem valid (h : 3≤m) (u : 1≤l) (w : l<2*m) : Valid m (2*m) l (strip m l) := by
  constructor
  · unfold strip
    repeat' split
    all_goals dsimp only; omega
  · unfold strip
    repeat' split
    all_goals dsimp only; intro j a b; apply skip <;> omega
  · unfold strip
    repeat' split
    all_goals dsimp only; apply ring <;> omega
  · unfold strip
    repeat' split
    all_goals dsimp only; omega
  · unfold strip
    split
    · rename_i e
      subst l
      simp only [site,Bool.false_eq_true,if_false,Nat.sub_eq_zero_of_le (show 1≤2 by decide),
        Nat.add_zero,show 2*m-1+1=2*m by omega]
      exact Or.inl ⟨rfl,rfl⟩
    · split
      · simp only [site,Bool.false_eq_true,if_false]
        rw [show 2*m-l+(l-2)=2*m-2 by omega,show l=l-1+1 by omega]
        simp only [Nat.add_sub_cancel]
        exact last (by omega)
      · split
        · simp only [site,Bool.false_eq_true,if_false]
          rw [show 2+(l-2)=2*m-2 by omega]
          exact turn h
        · simp only [site,if_true]
          rw [show min 1 (l-1) = 1 by omega]
          apply front
          split <;> omega

theorem apart (h : 3≤m) (u : 1≤l) (w : l<2*m) (p : 1≤q) (t : q<2*m) :
    Separate l q (strip m l) (strip m q) := by
  unfold strip
  repeat' first | (constructor <;> dsimp only <;> omega) | split

theorem tiles (h : 3≤m) : Tiles (2*m) fork :=
  construct (strip m) (by omega) (fun _ => valid h) (fun _ _ => apart h)

theorem labelled {T : Graphs} (h : 3≤m) (sh : Shapes (2*m) T fork) :
    Realized (2*m) T := arbitrary (legal _) (tiles h) sh

end ForkEven62

namespace ForkSeat62
open Walecki62 ForkCore62 ForkCore62.Strip
variable {m l q c d s t : Nat}

def seat (m s : Nat) :=
  let g := m/2
  if s=1 then 0
  else if s=2*g then 1
  else if s=2*g-2 then g+1
  else if s=2 ∧ m=2*g+1 then 2*g
  else if s=m ∧ m=2*g+1 then g+2
  else if s%2=1 then (s+1)/2 else s/2+g+1

def order (m c : Nat) :=
  let g := m/2
  if c=0 then 1
  else if c=1 then 2*g
  else if c≤g then 2*c-1
  else if c=g+1 then 2*g-2
  else if c=2*g then 2
  else if c=g+2 ∧ m=2*g+1 then m
  else 2*(c-g-1)

def Ready (m s c : Nat) : Prop :=
  let g := m/2
  (s=1 ∧ c=0) ∨ (s=2*g ∧ c=1) ∨ (s=2*g-2 ∧ c=g+1) ∨
    (s=2 ∧ c=2*g) ∨ (2≤s ∧ ((2≤c ∧ c≤g) ∨ (g+2≤c ∧ c<2*g)))

theorem ready (h : 6≤m) (u : 1≤s) (w : s≤m) :
    seat m s < m ∧ Ready m s (seat m s) := by
  unfold Ready seat
  dsimp only
  repeat' first | omega | split

theorem invert (h : 6≤m) (u : 1≤s) (w : s≤m) : order m (seat m s)=s := by
  unfold seat
  dsimp only
  repeat' split
  all_goals
    unfold order
    dsimp only
    repeat' first | omega | split

theorem seat_inj (h : 6≤m) (u : 1≤s) (w : s≤m) (p : 1≤t) (z : t≤m)
    (e : seat m s = seat m t) : s=t :=
  (invert h u w).symm.trans ((congrArg (order m) e).trans (invert h p z))

/-- Front edge gifts run around a single cycle of m positions.
Back edge gifts make two cycles of lengths g and g−1, fixing zero
and, when m is odd, also the last position. -/
def front (m c : Nat) := if c=0 then m-1 else c-1
def back (m c : Nat) :=
  let g := m/2
  if c=0 then 0
  else if c=1 then g
  else if c=g+1 then 2*g-1
  else if c=2*g then c else c-1

theorem front_bound (u : c<m) : front m c<m := by unfold front; split <;> omega
theorem back_bound (h : 6≤m) (u : c<m) : back m c<m := by
  unfold back; dsimp only; repeat' first | omega | split
theorem front_inj (u : c<m) (w : d<m) (e : front m c = front m d) : c=d := by
  unfold front at e
  split at e <;> split at e <;> omega
theorem back_inj (h : 6≤m) (u : c<m) (w : d<m) (e : back m c = back m d) : c=d := by
  unfold back at e
  dsimp only at e
  repeat' first | omega | split at e

def aim (m c : Nat) := decide (c=1 ∨ c=m/2+1 ∨ c=2*(m/2))

theorem short (h : 6≤m) (u : 1≤s) (w : s≤m) (v' : c<m) (e : Ready m s c) :
    v m c (2*m+1-s+(if aim m c then min 1 (s-1) else s-2)) = back m c + m := by
  unfold Ready at e
  dsimp only at e
  unfold aim
  simp only [decide_eq_true_eq]
  unfold v
  rw [wrap_small (by split <;> omega)]
  unfold back
  dsimp only
  rcases e with e|e|e|e|e
  all_goals
    split
    all_goals
      first | omega | (unfold pos; repeat' first | omega | split)

theorem long (h : 6≤m) (u : 1≤s) (w : s≤m) (v' : c<m) (e : Ready m s c) :
    v m c (1+(if decide (c≠0) then min 1 (2*m+1-s-1) else 2*m+1-s-2)) = front m c := by
  unfold Ready at e
  dsimp only at e
  simp only [decide_eq_true_eq]
  unfold v
  rw [wrap_small (by split <;> omega)]
  unfold front pos
  repeat' first | omega | split

end ForkSeat62

namespace ForkOdd62
open Walecki62 ForkCore62 ForkCore62.Strip ForkSeat62 Tiling62 Labels62
variable {m l q : Nat}

def strip (m l : Nat) : Strip :=
  if l≤m then
    let c := seat m l
    ⟨c,2*m+1-l,aim m c,2*m,back m c,2*m⟩
  else
    let c := seat m (2*m+1-l)
    ⟨c,1,decide (c≠0),2*m,front m c,0⟩

theorem valid (h : 6≤m) (u : 1≤l) (w : l<2*m+1) : Valid m (2*m+1) l (strip m l) := by
  by_cases z : l≤m
  · obtain ⟨c,e⟩ := ready h u z
    have b := back_bound h c
    simp only [strip,if_pos z]
    constructor
    · exact ⟨by dsimp; omega,by dsimp; omega,c⟩
    · intro j a d
      dsimp only at a d ⊢
      exact Nat.ne_of_lt (ring c (by omega) (by omega))
    · exact Nat.lt_succ_self _
    · exact ⟨b,Nat.le_refl _⟩
    · obtain ⟨_,a,_,d⟩ := Brush62.atHub b
      left
      dsimp only [site]
      rw [short h u z c e,a,d]
      exact ⟨rfl,rfl⟩
  · have p : 1≤2*m+1-l := by omega
    have t : 2*m+1-l≤m := by omega
    obtain ⟨c,e⟩ := ready h p t
    have b := front_bound c
    simp only [strip,if_neg z]
    constructor
    · exact ⟨Nat.le_refl _,by dsimp; omega,c⟩
    · intro j a d
      dsimp only at a d ⊢
      exact Nat.ne_of_lt (ring c (by omega) (by omega))
    · exact Nat.lt_succ_self _
    · exact ⟨b,Nat.zero_le _⟩
    · obtain ⟨a,_,d,_⟩ := Brush62.atHub b
      have x := long h p t c e
      rw [show 2*m+1-(2*m+1-l)=l by omega] at x
      right
      dsimp only [site]
      rw [x,a,d]
      exact ⟨rfl,rfl⟩

theorem apart (h : 6≤m) (u : 1≤l) (w : l<2*m+1) (p : 1≤q) (t : q<2*m+1) :
    Separate l q (strip m l) (strip m q) := by
  by_cases z : l≤m
  · have a := (ready h u z).1
    by_cases y : q≤m
    · have b := (ready h p y).1
      simp only [strip,if_pos z,if_pos y]
      constructor
      · intro e
        exact Or.inr (Or.inr (seat_inj h u z p y e))
      · dsimp only; omega
      · dsimp only; omega
      · intro e _
        exact seat_inj h u z p y (back_inj h a b e)
    · have d : 1≤2*m+1-q := by omega
      have f : 2*m+1-q≤m := by omega
      simp only [strip,if_pos z,if_neg y]
      constructor
      · intro e
        have := seat_inj h u z d f e
        dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
  · have j : 1≤2*m+1-l := by omega
    have k : 2*m+1-l≤m := by omega
    have a := (ready h j k).1
    by_cases y : q≤m
    · simp only [strip,if_neg z,if_pos y]
      constructor
      · intro e
        have := seat_inj h j k p y e
        dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    · have d : 1≤2*m+1-q := by omega
      have f : 2*m+1-q≤m := by omega
      have b := (ready h d f).1
      simp only [strip,if_neg z,if_neg y]
      constructor
      · intro e
        have := seat_inj h j k d f e
        omega
      · dsimp only; omega
      · dsimp only; omega
      · intro e _
        have := seat_inj h j k d f (front_inj a b e)
        omega

theorem tiles (h : 6≤m) : Tiles (2*m+1) fork :=
  construct (strip m) (Nat.le_succ _) (fun _ => valid h) (fun _ _ => apart h)

theorem labelled {T : Graphs} (h : 6≤m) (sh : Shapes (2*m+1) T fork) :
    Realized (2*m+1) T := arbitrary (legal _) (tiles h) sh

end ForkOdd62

namespace ForkSmall62
open Walecki62 ForkCore62 Tiling62

/-- A direct, kernel-evaluated finite test. -/
def check (n : Nat) (f : Nat → Nat → Nat) : Bool :=
  (List.range n).all (fun l =>
    (List.range (l+1)).all (fun i => decide (f l i < n) &&
      (List.range (l+1)).all (fun j => decide (i=j) || decide (f l i ≠ f l j)))) &&
  (cells n).all (fun x => (cells n).all (fun y =>
    decide (x.1=y.1) || decide (project fork f x ≠ project fork f y)))

theorem certify {n : Nat} {f : Nat → Nat → Nat} (e : check n f = true) :
    Tiles n fork := by
  unfold check at e
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq] at e
  obtain ⟨g,z⟩ := e
  apply complete (legal n)
  refine ⟨f,?_,?_,?_⟩
  · intro l _ hi i v
    exact (g l hi i (by omega)).1
  · intro l _ hi i j u w eq
    exact ((g l hi i (by omega)).2 j (by omega)).resolve_right (fun e => e eq)
  · intro l q _ hi _ qh i j u w eq
    have a : (l,i) ∈ cells n := cell.mpr ⟨hi,u⟩
    have b : (q,j) ∈ cells n := cell.mpr ⟨qh,w⟩
    exact (z _ a _ b).resolve_right (fun h => h (canon_eq.mpr eq))

def atRow (rows : List (List Nat)) (l i : Nat) :=
  ((rows[l]?).getD [0])[i]?.getD 0

def tab0 := atRow [[0]]
theorem small0 : Tiles 0 fork := certify (f:=tab0) (by decide)

def tab1 := atRow [[0]]
theorem small1 : Tiles 1 fork := certify (f:=tab1) (by decide)

def tab2 := atRow [[0], [0, 1]]
theorem small2 : Tiles 2 fork := certify (f:=tab2) (by decide)

def tab3 := atRow [[0], [1, 2], [0, 1, 2]]
theorem small3 : Tiles 3 fork := certify (f:=tab3) (by decide)

def tab4 := atRow [[0], [2, 3], [0, 2, 3], [0, 1, 2, 3]]
theorem small4 : Tiles 4 fork := certify (f:=tab4) (by decide)

def tab5 := atRow [[0], [1, 4], [0, 2, 4], [0, 3, 1, 4], [0, 1, 2, 3, 4]]
theorem small5 : Tiles 5 fork := certify (f:=tab5) (by decide)

def tab7 := atRow [[0], [3, 6], [0, 4, 5], [0, 6, 1, 2], [0, 3, 5, 2, 6], [0, 2, 4, 1, 3, 5], [0, 1, 2, 3, 4, 5, 6]]
theorem small7 : Tiles 7 fork := certify (f:=tab7) (by decide)

def tab9 := atRow [[0], [1, 5], [3, 7, 8], [5, 0, 6, 8], [0, 7, 8, 1, 4], [0, 4, 6, 2, 5, 8], [0, 3, 6, 1, 7, 2, 4], [0, 2, 4, 1, 3, 5, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8]]
theorem small9 : Tiles 9 fork := certify (f:=tab9) (by decide)

def tab11 := atRow [[0], [5, 9], [0, 9, 10], [0, 8, 4, 6], [0, 6, 10, 4, 5], [0, 7, 3, 10, 1, 2], [0, 5, 8, 3, 9, 2, 4], [0, 4, 6, 2, 8, 1, 7, 9], [0, 3, 6, 1, 5, 2, 7, 4, 10], [0, 2, 4, 1, 3, 5, 7, 9, 6, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]
theorem small11 : Tiles 11 fork := certify (f:=tab11) (by decide)

end ForkSmall62

namespace ForkAll62
open Walecki62 ForkCore62 ForkSmall62 Tiling62 Labels62

/-- For every n, K_n is tiled by the one-leaf forks of orders 2 through n.
The finite boundary cases are direct certificates, not assumptions. -/
theorem tiles (n : Nat) : Tiles n fork := by
  by_cases h : 12≤n
  · by_cases p : n%2=0
    · have a := ForkEven62.tiles (m:=n/2) (by omega)
      rw [show 2*(n/2)=n by omega] at a
      exact a
    · have a := ForkOdd62.tiles (m:=n/2) (by omega)
      rw [show 2*(n/2)+1=n by omega] at a
      exact a
  · have z : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨
        n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
    rcases z with h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
    · exact small0
    · exact small1
    · exact small2
    · exact small3
    · exact small4
    · exact small5
    · exact ForkEven62.tiles (m:=3) (by decide)
    · exact small7
    · exact ForkEven62.tiles (m:=4) (by decide)
    · exact small9
    · exact ForkEven62.tiles (m:=5) (by decide)
    · exact small11

def family : Graphs := fun k x y =>
  ∃ i, i<k-1 ∧ same x.val y.val (fork (k-1) i) (i+1)

/-- No constraint on input vertex names: each tree can be relabeled independently. -/
theorem arbitraryLabels {n : Nat} {T : Graphs} (h : Shapes n T fork) : Realized n T :=
  arbitrary (legal n) (tiles n) h

theorem concrete (n : Nat) : Realized n family := by
  apply arbitraryLabels
  intro k
  exact ⟨id,fun _ _ e => e,fun x => ⟨x,rfl⟩,fun _ _ => Iff.rfl⟩

end ForkAll62

namespace ForkTree62
open Walecki62 ForkCore62 ForkAll62
variable {k : Nat} {x y z : Fin k}

/-- Edge list ordered from the smaller to the larger endpoint. -/
theorem edge (h : family k x y) :
    (x.val+1=y.val ∧ y.val<k-1) ∨ (y.val+1=x.val ∧ x.val<k-1) ∨
    (x.val=k-3 ∧ y.val=k-1 ∧ 2≤k) ∨ (y.val=k-3 ∧ x.val=k-1 ∧ 2≤k) := by
  obtain ⟨i,a,b⟩ := h
  unfold same fork at b
  split at b <;> omega

theorem simple (h : family k x y) : x ≠ y ∧ family k y x := by
  have e := edge h
  obtain ⟨i,a,b⟩ := h
  refine ⟨by omega,i,a,?_⟩
  unfold same at *
  omega

/-- Connectivity in the closed-set formulation. -/
theorem connected (P : Fin k → Prop) (closed : ∀ x y, family k x y → P x → P y)
    (hx : P x) : P y := by
  have base : 0<k := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have link : ∀ i : Nat, ∀ h : i<k, (P ⟨0,base⟩ ↔ P ⟨i,h⟩) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases d : i=0
      · subst i; exact Iff.rfl
      · have u : fork (k-1) (i-1)<i := by unfold fork; split <;> omega
        let p : Fin k := ⟨fork (k-1) (i-1),by omega⟩
        let q : Fin k := ⟨i,hi⟩
        have h : family k p q := ⟨i-1,by omega,Or.inl ⟨rfl,by dsimp [q]; omega⟩⟩
        exact (ih _ u p.isLt).trans ⟨closed p q h,closed q p (simple h).2⟩
  exact (link y.val y.isLt).mp ((link x.val x.isLt).mpr hx)

theorem maxElem (P : Fin k → Prop) (N : Nat) (h : ∃ x, P x ∧ x.val<N) :
    ∃ x, P x ∧ ∀ y, P y → y.val<N → y.val≤x.val := by
  induction N with
  | zero => obtain ⟨_,_,u⟩ := h; omega
  | succ N ih =>
    by_cases b : ∃ x, P x ∧ x.val=N
    · obtain ⟨x,a,e⟩ := b
      exact ⟨x,a,fun _ _ _ => by omega⟩
    · have t : ∀ x, P x → x.val<N+1 → x.val<N :=
        fun x a e => Nat.lt_of_le_of_ne (by omega) (fun z => b ⟨x,a,z⟩)
      obtain ⟨x,a,e⟩ := h
      obtain ⟨y,u,v⟩ := ih ⟨x,a,t _ a e⟩
      exact ⟨y,u,fun z w f => v z w (t z w f)⟩

/-- Each nonempty vertex subset has a vertex with at most one neighbor
in that subset; in particular no subset supports a cycle. -/
theorem acyclic (P : Fin k → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y z, P y → P z → family k x y → family k x z → y=z := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,u,w⟩ := maxElem P k ⟨x,hx,x.isLt⟩
  refine ⟨a,u,?_⟩
  intro y z b c e f
  have a₁ := w y b y.isLt
  have a₂ := w z c z.isLt
  have e' := edge e
  have f' := edge f
  omega

theorem degreeBound (x : Fin k) : ∃ a b c : Nat, ∀ y, family k x y →
    y.val=a ∨ y.val=b ∨ y.val=c := by
  refine ⟨if x.val=k-1 then k-3 else x.val-1,x.val+1,k-1,?_⟩
  intro y h
  have := edge h
  split <;> omega

theorem degreeThree (h : 4≤k) : ∃ x a b c : Fin k, a≠b ∧ b≠c ∧ a≠c ∧
    family k x a ∧ family k x b ∧ family k x c := by
  refine ⟨⟨k-3,by omega⟩,⟨k-4,by omega⟩,⟨k-2,by omega⟩,⟨k-1,by omega⟩,
    by simp only [ne_eq, Fin.mk.injEq]; omega,by simp only [ne_eq, Fin.mk.injEq]; omega,by simp only [ne_eq, Fin.mk.injEq]; omega,?_,?_,?_⟩
  · refine ⟨k-4,by omega,Or.inr ⟨?_,?_⟩⟩
    · dsimp; omega
    · dsimp only; unfold fork; split <;> omega
  · refine ⟨k-3,by omega,Or.inl ⟨?_,?_⟩⟩
    · dsimp only; unfold fork; split <;> omega
    · dsimp; omega
  · refine ⟨k-2,by omega,Or.inl ⟨?_,?_⟩⟩
    · dsimp only; unfold fork; split <;> omega
    · dsimp; omega

end ForkTree62

#print axioms ForkAll62.tiles
#print axioms ForkAll62.arbitraryLabels
#print axioms ForkAll62.concrete
#print axioms ForkTree62.simple
#print axioms ForkTree62.connected
#print axioms ForkTree62.acyclic
#print axioms ForkTree62.degreeBound
#print axioms ForkTree62.degreeThree
