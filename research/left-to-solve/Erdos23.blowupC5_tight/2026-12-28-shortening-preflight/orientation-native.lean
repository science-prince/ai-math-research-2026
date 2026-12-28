import Lean
/- Native semantic mirror only: Lean core arithmetic and concrete unordered pairs. -/
namespace Sym2
inductive Rel (α : Type) : α × α → α × α → Prop
  | refl (x y : α) : Rel α (x, y) (x, y)
  | swap (x y : α) : Rel α (x, y) (y, x)

def Rel.setoid (α : Type) : Setoid (α × α) where
  r := Rel α
  iseqv := ⟨fun ⟨x,y⟩ => .refl x y,
    fun h => by cases h <;> constructor,
    fun h k => by cases h <;> cases k <;> constructor⟩

@[simp] theorem rel_iff' {α : Type} {p q : α × α} :
    Rel α p q ↔ p = q ∨ p = q.swap := by
  constructor
  · intro h; cases h <;> simp
  · rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    rintro (h | h) <;> cases h <;> constructor
end Sym2

abbrev Sym2 (α : Type) := Quot (Sym2.Rel α)
protected abbrev Sym2.mk {α : Type} (a b : α) : Sym2 α := Quot.mk (Sym2.Rel α) (a,b)
notation "s(" a ", " b ")" => Sym2.mk a b

@[simp] protected theorem Sym2.eq {α : Type} {a b c d : α} :
    s(a,b) = s(c,d) ↔ Sym2.Rel α (a,b) (c,d) := by
  constructor
  · exact Quotient.exact (s := Sym2.Rel.setoid α)
  · exact Quot.sound

private theorem finAddVal {n} (a b : Fin n) :
    (a+b).val = if a.val+b.val<n then a.val+b.val else a.val+b.val-n := by
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have ha:=a.isLt
    have hb:=b.isLt
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

@[simp] private theorem finAddLeft {n} (a b c : Fin n) :
    a+b=a+c ↔ b=c := by
  constructor
  · intro h
    have hb:=b.isLt
    have hc:=c.isLt
    have hv := congrArg Fin.val h
    rw [finAddVal a b,finAddVal a c] at hv
    apply Fin.ext
    split at hv <;> split at hv <;> omega
  · rintro rfl
    rfl

@[simp] private theorem finAddRight {n} (a b c : Fin n) :
    a+c=b+c ↔ a=b := by
  have comm (x y : Fin n) : x+y=y+x := by
    apply Fin.ext
    simp [Fin.val_add, Nat.add_comm]
  rw [comm a c, comm b c, finAddLeft]

namespace Matrix
def vecEmpty {α : Type} : Fin 0 → α := Fin.elim0
def vecCons {α : Type} {n : Nat} (x : α) (u : Fin n → α) :
    Fin (n+1) → α := Fin.cases x u
syntax "![" term,* "]" : term
macro_rules
  | `(![$term:term, $terms:term,*]) => `(vecCons $term ![$terms,*])
  | `(![$term:term]) => `(vecCons $term ![])
  | `(![]) => `(vecEmpty)
@[simp] theorem vals {α : Type} (a b c d e : α) :
    ![a,b,c,d,e] 0 = a ∧ ![a,b,c,d,e] 1 = b ∧ ![a,b,c,d,e] 2 = c ∧
      ![a,b,c,d,e] 3 = d ∧ ![a,b,c,d,e] 4 = e :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end Matrix

private theorem layerCases (i : Fin 5) : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
macro "fin_cases " a:ident "," b:ident : tactic =>
  `(tactic| (rcases layerCases $a with h|h|h|h|h <;> subst $a) <;>
    (rcases layerCases $b with h|h|h|h|h <;> subst $b))



protected def Sym2.map {α β : Type} (f : α → β) : Sym2 α → Sym2 β :=
  Quot.lift (fun p => s(f p.1,f p.2)) fun _ _ r => by
    cases r
    · rfl
    · exact Quot.sound (.swap _ _)

/-- On any cycle of length ≥3, an unordered neighboring pair determines its starting layer. -/
theorem orientation {m : Nat} {i j : Fin (m+3)} :
    s(i,i+1)=s(j,j+1) → i=j := by
  intro h
  have he := Sym2.eq.1 h
  rw [Sym2.rel_iff'] at he
  rcases he with hp | hp
  · exact congrArg Prod.fst hp
  · have h1 := congrArg Fin.val (show i=j+1 from congrArg Prod.fst hp)
    have h2 := congrArg Fin.val (show i+1=j from congrArg Prod.snd hp)
    rw [Fin.val_add_one] at h1 h2
    split at h1 <;> rename_i hj <;> split at h2 <;> rename_i hi
    all_goals
      simp only [Fin.ext_iff, Fin.val_last] at hi hj
      omega

/-- Projecting the unordered edge first reduces 25 pairs of layer cases to 5 single cases. -/
theorem fiveOriented {n} (p q : Fin n × Fin n) (i j : Fin 5) :
    let v (p : Fin n × Fin n) (i : Fin 5) :=
      (i, ![p.1,p.2,p.1,p.2,p.1+p.2] i)
    s(v q j,v q (j+1))=s(v p i,v p (i+1)) → p=q := by
  dsimp only
  let v (p : Fin n × Fin n) (i : Fin 5) :=
    (i, ![p.1,p.2,p.1,p.2,p.1+p.2] i)
  intro h
  change s(v q j,v q (j+1))=s(v p i,v p (i+1)) at h
  have hl : j=i := orientation (congrArg (Sym2.map Prod.fst) h)
  subst j
  rcases layerCases i with k|k|k|k|k <;> subst i <;>
    ext <;> simp_all [v] <;> cases h <;> simp_all

/-- Two layers are the sharp exception: the forward orientations give the same pair. -/
theorem twoLayersNonUnique :
    s((0 : Fin 2),0+1) = s(1,1+1) ∧ (0 : Fin 2) ≠ 1 :=
  ⟨Quot.sound (.swap _ _), by decide⟩

#print axioms twoLayersNonUnique
#print axioms orientation
#print axioms fiveOriented
