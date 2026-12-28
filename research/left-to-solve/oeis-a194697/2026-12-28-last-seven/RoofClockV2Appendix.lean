
namespace NarrowLastSeven

def shiftPoint (h : Nat) (p : P) : P := (p.1+h,p.2+h)
def shiftHistory (N : G) (h : Nat) : G := fun n p q =>
  N (2*h+n) (shiftPoint h p) (shiftPoint h q)
def roofPoint (h i : Nat) : P := ((i:Int),(h:Int)+((i:Int)+1)/2)
def onLeftRoof (h : Nat) (p : P) : Prop := p.2=(h:Int)+(p.1+1)/2

theorem pascal_pow_prefix (k m : Nat) (H : m<2^k) :
    pascal ((2:Nat)^k+m) (m:Int)=true := by
  induction k generalizing m with
  | zero =>
    have e : m=0 := by simp at H; omega
    subst m
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at H ⊢
    let b := m/2
    have bsmall : b<2^k := by omega
    have z := ih b bsmall
    rcases show m=2*b ∨ m=2*b+1 by omega with ev|od
    · have e₁ : 2^k*2 + m = 2*(2^k+b) := by omega
      have e₂ : (m:Int)=2*(b:Int) := by omega
      rw [e₁,e₂,(pascal_double _ _).1,z]
    · have e₁ : 2^k*2 + m = 2*(2^k+b)+1 := by omega
      have e₂ : (m:Int)=2*(b:Int)+1 := by omega
      rw [e₁,e₂,(pascal_double_succ _ _).2,z]

theorem edge_stays (F : Flow N) (t n : Nat) {p q : P} (T : 1≤t)
    (start : N t p q) : N (t+n) p q := by
  induction n with
  | zero => exact start
  | succ n ih => exact (F.nextNear (t+n) p q (by omega)).mpr (.inl ih)

theorem edge_stays_le (F : Flow N) {t t' : Nat} {p q : P} (T : 1≤t) (T' : t≤t')
    (start : N t p q) : N t' p q := by
  have e : t'=t+(t'-t) := by omega
  rw [e]
  exact edge_stays F t _ T start

theorem touched_at_roof_birth (F : Flow N) (k i : Nat) (I : i<2*2^k) :
    let h := (2:Nat)^k
    shiftHistory N h (i+1) (roofPoint h i) (roofPoint h (i+1)) := by
  let h := (2:Nat)^k
  change N (2*h+(i+1)) (shiftPoint h (roofPoint h i)) (shiftPoint h (roofPoint h (i+1)))
  change i<2*h at I
  let m := i/2
  have j : m<h := by omega
  have lit : pascal (h+m) (m:Int)=true := pascal_pow_prefix _ _ j
  rcases show i=2*m ∨ i=2*m+1 by omega with iv|iv
  · have t : 2*h+(i+1)=2*(h+m)+1 := by omega
    have p : shiftPoint h (roofPoint h i) = west (south (oddTip (↑(h+m)) (m:Int))) := by
      simp only [shiftPoint,roofPoint,west,south,oddTip,Prod.mk.injEq]
      omega
    have q : shiftPoint h (roofPoint h (i+1)) = oddTip (↑(h+m)) (m:Int) := by
      simp only [shiftPoint,roofPoint,oddTip,Prod.mk.injEq]
      omega
    rw [t,p,q]
    exact F.edgeSym _ _ _ ((F.oddRow _ _ _).mpr ⟨lit,rfl⟩)
  · have t : 2*h+(i+1)=2*(h+m)+2 := by omega
    have p : shiftPoint h (roofPoint h i) = west (evenTip ((↑(h+m):Int)+1) ((m:Int)+1)) := by
      simp only [shiftPoint,roofPoint,west,evenTip,Prod.mk.injEq]
      omega
    have q : shiftPoint h (roofPoint h (i+1)) = evenTip ((↑(h+m):Int)+1) ((m:Int)+1) := by
      simp only [shiftPoint,roofPoint,evenTip,Prod.mk.injEq]
      omega
    have l : pascal (h+m) ((m:Int)+1-1)=true := by simpa using lit
    rw [t,p,q]
    exact F.edgeSym _ _ _ ((F.evenRow _ _ _).mpr (.inr ⟨l,rfl⟩))

theorem roof_as_point {h : Nat} {p : P} (P : onLeftRoof h p) (x : 0≤p.1) :
    p=roofPoint h p.1.toNat := by
  rcases p with ⟨a,b⟩
  apply Prod.ext
  · exact (Int.toNat_of_nonneg x).symm
  · simp only [roofPoint,Int.toNat_of_nonneg x]
    exact P

theorem actual_left_roof_edges (F : Flow N) (k t : Nat) {p q : P}
    (P : onLeftRoof (2^k) p) (Q : onLeftRoof (2^k) q)
    (step : p.1=q.1+1 ∨ p.1=q.1-1) (P0 : 0≤p.1) (Q0 : 0≤q.1)
    (P1 : p.1≤(t:Int)) (Q1 : q.1≤(t:Int)) (T : t≤2*2^k) :
    shiftHistory N (2^k) t p q := by
  let h := (2:Nat)^k
  have hpos : 0<h := Nat.pow_pos (by decide)
  let i := p.1.toNat
  let j := q.1.toNat
  have xi : (i:Int)=p.1 := Int.toNat_of_nonneg P0
  have xj : (j:Int)=q.1 := Int.toNat_of_nonneg Q0
  change t≤2*h at T
  have pEq : p=roofPoint h i := roof_as_point P P0
  have qEq : q=roofPoint h j := roof_as_point Q Q0
  have eq : i=j+1 ∨ j=i+1 := by omega
  rcases eq with eq|eq
  · have a : j<2*h := by omega
    have e := touched_at_roof_birth F k j a
    rw [pEq,qEq,eq]
    exact F.edgeSym _ _ _ (edge_stays_le F (by omega) (by omega) e)
  · have a : i<2*h := by omega
    have e := touched_at_roof_birth F k i a
    rw [pEq,qEq,eq]
    exact edge_stays_le F (by omega) (by omega) e

theorem actual_right_roof_edges (F : Flow N) (S : reflectInvariant N) (k t : Nat) {p q : P}
    (P : onLeftRoof (2^k) (mirrorPoint p)) (Q : onLeftRoof (2^k) (mirrorPoint q))
    (step : p.2=q.2+1 ∨ p.2=q.2-1) (P0 : 0≤p.2) (Q0 : 0≤q.2)
    (P1 : p.2≤(t:Int)) (Q1 : q.2≤(t:Int)) (T : t≤2*2^k) :
    shiftHistory N (2^k) t p q := by
  have e := actual_left_roof_edges F k t P Q step P0 Q0 P1 Q1 T
  exact S _ _ _ e

theorem actual_shifted_no_capped_edge (F : PhaseRows N) (h t : Nat) (H : 1≤h)
    (B : onlyExtreme N h) (R : occupiedRear N h) (E : emptyCapEdges N h)
    {p q : P} (pCap : height p=(h:Int)) (qCap : height q=(h:Int))
    (px : 0≤p.1) (py : 0≤p.2) (qx : 0≤q.1) (qy : 0≤q.2) :
    ¬shiftHistory N h t p q := by
  apply no_interior_cap_edge F h t H B R E
  all_goals unfold height shiftPoint at *; omega

#print axioms pascal_pow_prefix
#print axioms edge_stays
#print axioms touched_at_roof_birth
#print axioms actual_left_roof_edges
#print axioms actual_right_roof_edges
#print axioms actual_shifted_no_capped_edge

end NarrowLastSeven
