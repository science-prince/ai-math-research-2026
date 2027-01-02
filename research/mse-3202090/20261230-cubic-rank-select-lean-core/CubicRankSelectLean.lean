
import Init

namespace CubicRankSelect

open Lean.Grind

def fsum {F : Type} [Semiring F] : (n : Nat) → (Fin n → F) → F
  | 0,_ => 0
  | n+1,f => f 0+fsum n (fun i => f i.succ)

section Algebra

variable {F : Type} [Field F]

theorem fsum_zero_each (n : Nat) : fsum n (fun _ : Fin n => (0:F))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum,ih,Semiring.add_zero]

theorem fsum_sub (n : Nat) (f g : Fin n → F) :
    fsum n (fun i => f i-g i)=fsum n f-fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind only
  | succ n ih =>
    simp only [fsum,ih]
    grind only

theorem fsum_mul_left (n : Nat) (f : Fin n → F) (a : F) :
    fsum n (fun i => a*f i)=a*fsum n f := by
  induction n with
  | zero => simp only [fsum,Semiring.mul_zero]
  | succ n ih =>
    simp only [fsum,ih]
    grind only

theorem fsum_mul_right (n : Nat) (f : Fin n → F) (a : F) :
    fsum n (fun i => f i*a)=fsum n f*a := by
  induction n with
  | zero => simp only [fsum,Semiring.zero_mul]
  | succ n ih =>
    simp only [fsum,ih]
    grind only

def combo {n : Nat} {C : Type} (A : Fin n → C → F) (w : Fin n → F) (j : C) : F :=
  fsum n (fun i => w i * A i j)

def RowsIndependent {n : Nat} {C : Type} (A : Fin n → C → F) : Prop :=
  ∀ w : Fin n → F, (∀ j, combo A w j=0) → ∀ i, w i=0

def tailRows {n : Nat} {C : Type} (A : Fin (n+1) → C → F) : Fin n → C → F :=
  fun i j => A i.succ j

theorem combo_succ {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (w : Fin (n+1) → F) (j : C) :
    combo A w j=w 0 * A 0 j+combo (tailRows A) (fun i => w i.succ) j := rfl

theorem combo_zero_rows {n : Nat} {C : Type} (A : Fin n → C → F)
    (w : Fin n → F) (j : C) (h : ∀ i, A i j=0) : combo A w j=0 := by
  unfold combo
  have e : (fun i => w i*A i j) = fun _ => 0 := by
    funext i
    rw [h i,Semiring.mul_zero]
  rw [e,fsum_zero_each]

theorem combo_zero_coeff {n : Nat} {C : Type} (A : Fin n → C → F)
    (w : Fin n → F) (j : C) (h : ∀ i, w i=0) : combo A w j=0 := by
  unfold combo
  have e : (fun i => w i*A i j) = fun _ => 0 := by
    funext i
    rw [h i,Semiring.zero_mul]
  rw [e,fsum_zero_each]

theorem combo_scale_coeff {n : Nat} {C : Type} (A : Fin n → C → F)
    (w : Fin n → F) (j : C) (a : F) :
    combo A (fun i => a*w i) j=a*combo A w j := by
  unfold combo
  have e : (fun i => (a*w i)*A i j) = fun i => a*(w i*A i j) := by
    funext i
    rw [Semiring.mul_assoc]
  rw [e,fsum_mul_left]

/-- Fraction-free elimination of the first row from the remaining rows. -/
def elimRows {n : Nat} {C : Type} (A : Fin (n+1) → C → F) (pivot : C) : Fin n → C → F :=
  fun i j => A 0 pivot*A i.succ j-A i.succ pivot*A 0 j

theorem elimRows_zero_at_pivot {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (pivot : C) (i : Fin n) : elimRows A pivot i pivot=0 := by
  unfold elimRows
  grind only

theorem elim_combo {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (pivot j : C) (w : Fin n → F) :
    combo (elimRows A pivot) w j =
      A 0 pivot*combo (tailRows A) w j-combo (tailRows A) w pivot*A 0 j := by
  unfold combo elimRows tailRows
  have f : (fun i : Fin n => w i * (A 0 pivot*A i.succ j-A i.succ pivot*A 0 j)) =
      (fun i : Fin n => A 0 pivot*(w i*A i.succ j)-(w i*A i.succ pivot)*A 0 j) := by
    funext i
    grind only
  rw [f,fsum_sub,fsum_mul_left,fsum_mul_right]

theorem exists_pivot_nonzero {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (ha : RowsIndependent A) : ∃ c : C, A 0 c≠0 := by
  apply Classical.byContradiction
  intro h
  have z (j : C) : A 0 j=0 := by
    apply Classical.byContradiction
    intro e
    exact h ⟨j,e⟩
  let w : Fin (n+1) → F := Fin.cases 1 (fun _ => 0)
  have hC (j : C) : combo A w j=0 := by
    rw [combo_succ,z]
    change (1:F)*0+combo (tailRows A) (fun _ => 0) j=0
    rw [combo_zero_coeff _ _ _ (fun _ => rfl),Semiring.mul_zero,Semiring.add_zero]
  have bad := ha w hC 0
  change (1:F)=0 at bad
  exact Field.zero_ne_one bad.symm

theorem elim_rows_independent {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (ha : RowsIndependent A) (pivot : C) (hp : A 0 pivot≠0) :
    RowsIndependent (fun i : Fin n => fun j : {c : C // c≠pivot} => elimRows A pivot i j.1) := by
  intro v hv i
  let L := combo (tailRows A) v pivot
  let w : Fin (n+1)→F := Fin.cases (-L) (fun k => A 0 pivot*v k)
  have h0 (j : C) : combo (elimRows A pivot) v j=0 := by
    by_cases hj : j=pivot
    · subst j
      exact combo_zero_rows _ _ _ (fun k=>elimRows_zero_at_pivot A pivot k)
    · exact hv ⟨j,hj⟩
  have e (j : C) : combo A w j=combo (elimRows A pivot) v j := by
    rw [combo_succ,elim_combo]
    change (-L)*A 0 j+combo (tailRows A) (fun k=>A 0 pivot*v k) j=_
    rw [combo_scale_coeff]
    change (-L)*A 0 j+_ = _-L*A 0 j
    grind only
  have zero := ha w (fun j => (e j).trans (h0 j)) i.succ
  change A 0 pivot*v i=0 at zero
  exact (Field.of_mul_eq_zero zero).resolve_left hp

/-- Independent row combinations over an arbitrary column set admit a
    square injective column restriction. This is the nonzero-minor
    selection step, expressed independently of the determinant API. -/
theorem choose_square_columns (n : Nat) (C : Type) (A : Fin n → C → F)
    (hA : RowsIndependent A) :
    ∃ cols : Fin n → C, Function.Injective cols ∧
        RowsIndependent (fun i : Fin n => fun j : Fin n => A i (cols j)) := by
  induction n generalizing C with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro a
      exact Fin.elim0 a
    · intro w h i
      exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨p,hp⟩ := exists_pivot_nonzero A hA
    let C0 := {c : C // c≠p}
    let E : Fin n → C0 → F := fun i j => elimRows A p i j.1
    have hE : RowsIndependent E := elim_rows_independent A hA p hp
    obtain ⟨tail,htinj,hTail⟩ := ih C0 E hE
    let cols : Fin (n+1)→C := Fin.cases p (fun i=> (tail i).1)
    refine ⟨cols,?_,?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        refine Fin.cases (fun _ => rfl) ?_ j
        intro j e
        change p=(tail j).1 at e
        exact False.elim ((tail j).2 e.symm)
      · intro i j
        refine Fin.cases ?_ ?_ j
        · intro e
          change (tail i).1=p at e
          exact False.elim ((tail i).2 e)
        · intro j e
          change (tail i).1=(tail j).1 at e
          exact congrArg Fin.succ (htinj (Subtype.ext e))
    · intro w hw i
      let v : Fin n → F := fun j => w j.succ
      have hP : combo A w p=0 := hw 0
      have hJ (j : Fin n) : combo A w (tail j).1=0 := hw j.succ
      have hn (j : Fin n) : combo (fun i k => E i (tail k)) v j=0 := by
        change combo (elimRows A p) v (tail j).1=0
        rw [elim_combo]
        have e0 := hP
        have ej := hJ j
        rw [combo_succ] at e0 ej
        change w 0*A 0 p+combo (tailRows A) v p=0 at e0
        change w 0*A 0 (tail j).1+combo (tailRows A) v (tail j).1=0 at ej
        grind only
      have hv : ∀ k, v k=0 := hTail v hn
      have hfirst : w 0=0 := by
        rw [combo_succ] at hP
        change w 0*A 0 p+combo (tailRows A) v p=0 at hP
        rw [combo_zero_coeff (tailRows A) v p hv,Semiring.add_zero] at hP
        exact (Field.of_mul_eq_zero hP).resolve_right hp
      exact Fin.cases hfirst (fun j => hv j) i

end Algebra

theorem affine_grid_injective (m r w rr ww : Nat) (hw : w<m) (hww : ww<m)
    (h : r*m+w=rr*m+ww) : r=rr ∧ w=ww := by
  have hmod := congrArg (fun n : Nat => n%m) h
  change (r*m+w)%m=(rr*m+ww)%m at hmod
  rw [Nat.add_comm (r*m) w,Nat.add_comm (rr*m) ww,Nat.mul_comm r m,
    Nat.mul_comm rr m,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hww] at hmod
  refine ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hw) (by omega),hmod⟩

#print axioms fsum_zero_each
#print axioms fsum_sub
#print axioms fsum_mul_left
#print axioms fsum_mul_right
#print axioms combo_succ
#print axioms combo_zero_rows
#print axioms combo_zero_coeff
#print axioms combo_scale_coeff
#print axioms elimRows_zero_at_pivot
#print axioms elim_combo
#print axioms exists_pivot_nonzero
#print axioms elim_rows_independent
#print axioms choose_square_columns
#print axioms affine_grid_injective

end CubicRankSelect
