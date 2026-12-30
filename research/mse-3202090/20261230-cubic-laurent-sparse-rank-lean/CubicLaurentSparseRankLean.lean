
import Init

namespace CubicSyntheticRoots

open Lean.Grind

variable {F : Type} [Field F]

/-- Dense coefficients from degree zero upward, evaluated by Horner. -/
def ev (x : F) : List F → F
  | [] => 0
  | a::as => a+x*ev x as

/-- Synthetic quotient by X-r; defined even when the remainder is nonzero. -/
def syq (r : F) : List F → List F
  | [] => []
  | [_] => []
  | _::b::bs => ev r (b::bs) :: syq r (b::bs)

theorem ev_sub_eq (p : List F) (x r : F) :
    ev x p-ev r p=(x-r)*ev x (syq r p) := by
  induction p with
  | nil => simp only [ev,syq,Semiring.mul_zero]; grind only
  | cons a p ih =>
    cases p with
    | nil => simp only [ev,syq,Semiring.mul_zero,Semiring.add_zero]; grind only
    | cons b bs =>
      change (a+x*ev x (b::bs))-(a+r*ev r (b::bs)) =
        (x-r)*(ev r (b::bs)+x*ev x (syq r (b::bs)))
      grind only

theorem syq_length (p : List F) (r : F) : (syq r p).length=p.length-1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b bs =>
      change (syq r (b::bs)).length+1=(b::bs).length+1-1
      rw [ih]
      simp only [List.length_cons]
      omega

theorem syq_last (p : List F) (r : F) (hp : 2≤p.length) :
    (syq r p).getLast?=p.getLast? := by
  induction p with
  | nil => simp at hp
  | cons a p ih =>
    cases p with
    | nil => simp at hp
    | cons b bs =>
      cases bs with
      | nil => simp [syq,ev,Semiring.mul_zero,Semiring.add_zero]
      | cons c cs =>
        have qn : syq r (b::c::cs)≠[] := by
          intro e
          have l := syq_length (b::c::cs) r
          simp [e] at l
        change (ev r (b::c::cs)::syq r (b::c::cs)).getLast?=(a::b::c::cs).getLast?
        rw [List.getLast?_cons_of_ne_nil qn, List.getLast?_cons_cons]
        exact ih (by simp)

def LeadNonzero (p : List F) : Prop := ∃ a, p.getLast?=some a ∧ a≠0

theorem lead_nonzero_nonempty (p : List F) (h : LeadNonzero p) : p≠[] := by
  intro z
  obtain ⟨a,ha,_⟩ := h
  simp [z] at ha

theorem lead_nonzero_one_length (p : List F) (h : LeadNonzero p) (hp : p.length=1) :
    ∀ x, ev x p≠0 := by
  intro x
  cases p with
  | nil => simp at hp
  | cons a p =>
    change p.length+1=1 at hp
    have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    obtain ⟨z,hz,hn⟩ := h
    have ez : a=z := Option.some.inj (by simpa using hz)
    have ha : a≠0 := fun e => hn (ez.symm.trans e)
    simpa [ev,Semiring.mul_zero,Semiring.add_zero] using ha

/-- A polynomial with a nonzero leading coefficient cannot vanish at as
    many distinct points as its number of coefficients. -/
theorem distinct_root_count (p : List F) (roots : List F)
    (hp : LeadNonzero p) (hnd : roots.Nodup) (hr : ∀ r∈roots,ev r p=0) :
    roots.length<p.length := by
  have aux (n : Nat) : ∀ p roots : List F, p.length=n → LeadNonzero p →
      roots.Nodup → (∀ r∈roots,ev r p=0) → roots.length<n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p roots hp hL hnd hr
      have pne := lead_nonzero_nonempty p hL
      have pn : 0<n := by
        by_cases z : n=0
        · exact False.elim (pne (List.length_eq_zero_iff.mp (hp.trans z)))
        · exact Nat.pos_of_ne_zero z
      cases roots with
      | nil => exact pn
      | cons r rs =>
        have len2 : 2≤n := by
          by_cases b : n=1
          · exact False.elim (lead_nonzero_one_length p hL (hp.trans b) r
              (hr r List.mem_cons_self))
          · omega
        let q := syq r p
        have hq : q.length=n-1 := by simp [q,syq_length,hp]
        have sz : q.length<n := by omega
        obtain ⟨a,ha,hane⟩ := hL
        have qLead : LeadNonzero q := ⟨a,(syq_last p r (by omega)).trans ha,hane⟩
        obtain ⟨hrn,hrsd⟩ := List.nodup_cons.mp hnd
        have hqrs : ∀ t∈rs, ev t q=0 := by
          intro t ht
          have e := ev_sub_eq p t r
          rw [hr t (List.mem_cons_of_mem r ht),hr r List.mem_cons_self] at e
          have e0 : (0:F)-0=0 := by grind only
          rw [e0] at e
          have g : (t-r)*ev t q=0 := e.symm
          have ne : t-r≠0 := by
            intro he
            have tr : t=r := by grind only
            exact hrn (tr ▸ ht)
          exact (Field.of_mul_eq_zero g).resolve_left ne
        have b := ih q.length sz q rs rfl qLead hrsd hqrs
        simp only [List.length_cons]
        omega
  exact aux p.length p roots rfl hp hnd hr

theorem exists_non_root_of_many_nodes (p nodes : List F) (hp : LeadNonzero p)
    (hn : nodes.Nodup) (hl : p.length≤nodes.length) :
    ∃ a∈nodes, ev a p≠0 := by
  apply Classical.byContradiction
  intro h
  have all : ∀ a∈nodes, ev a p=0 := by
    intro a ha
    apply Classical.byContradiction
    intro he
    exact h ⟨a,ha,he⟩
  exact Nat.not_lt_of_le hl (distinct_root_count p nodes hp hn all)

#print axioms ev_sub_eq
#print axioms syq_length
#print axioms syq_last
#print axioms lead_nonzero_one_length
#print axioms distinct_root_count
#print axioms exists_non_root_of_many_nodes

def leading (p : List F) : F := p.getLast?.getD 0

def dpadd : List F → List F → List F
  | [],q => q
  | p,[] => p
  | a::as,b::bs => (a+b)::dpadd as bs

def dpscale (c : F) (p : List F) : List F := p.map (fun a=>c*a)

def dpX : List F → List F
  | [] => []
  | a::p => 0::a::p

def dpmul : List F → List F → List F
  | [],_ => []
  | a::p,q => dpadd (dpscale a q) (dpX (dpmul p q))

def dpshift (c : F) : List F → List F
  | [] => []
  | [a] => [a]
  | a::b::bs => dpadd [a] (dpmul [c,1] (dpshift c (b::bs)))

@[simp] theorem dpadd_nil_rhs (p : List F) : dpadd p []=p := by cases p <;> rfl

theorem leading_cons_of_tail (a : F) (p : List F) (h : p≠[]) :
    leading (a::p)=leading p := by
  simp only [leading,List.getLast?_cons_of_ne_nil h]

theorem len_dpadd (p q : List F) : (dpadd p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [dpadd]
  | cons a p ih =>
    cases q with
    | nil => simp [dpadd]
    | cons b q =>
      simp only [dpadd,List.length_cons,ih,Nat.succ_max_succ]

theorem leading_dpadd_equal (p q : List F) (h : p.length=q.length) :
    leading (dpadd p q)=leading p+leading q := by
  induction p generalizing q with
  | nil =>
    have q0 : q=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [q0,leading,dpadd,Semiring.add_zero]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have hpq : p.length=q.length := by simp at h; omega
      have e : leading (dpadd p q)=leading p+leading q := ih q hpq
      by_cases pn : p=[]
      · have qn : q=[] := List.length_eq_zero_iff.mp (by simpa [pn] using hpq.symm)
        simp [pn,qn,dpadd,leading]
      · have qn : q≠[] := by
          intro z
          exact pn (List.length_eq_zero_iff.mp (by simpa [z] using hpq))
        have dn : dpadd p q≠[] := by
          intro z
          have hz := len_dpadd p q
          rw [z,List.length_nil] at hz
          exact pn (List.length_eq_zero_iff.mp (by omega))
        rw [dpadd,leading_cons_of_tail _ _ dn,leading_cons_of_tail _ _ pn,
          leading_cons_of_tail _ _ qn]
        exact e

theorem leading_dpadd_right (p q : List F) (h : p.length<q.length) :
    leading (dpadd p q)=leading q := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have h' : p.length<q.length := by simp at h; omega
      have qn : q≠[] := by intro e; simp [e] at h'
      have dn : dpadd p q≠[] := by
        intro e
        have hz := len_dpadd p q
        rw [e,List.length_nil] at hz
        omega
      rw [dpadd,leading_cons_of_tail _ _ dn,leading_cons_of_tail _ _ qn]
      exact ih q h'

theorem ev_dpadd (p q : List F) (x : F) :
    ev x (dpadd p q)=ev x p+ev x q := by
  induction p generalizing q with
  | nil => simp only [ev,dpadd]; grind only
  | cons a p ih =>
    cases q with
    | nil => simp only [dpadd,ev,Semiring.add_zero]
    | cons b q =>
      simp only [dpadd,ev,ih]
      grind only

theorem ev_dpscale (a x : F) (p : List F) :
    ev x (dpscale a p)=a*ev x p := by
  induction p with
  | nil => simp only [dpscale,List.map_nil,ev,Semiring.mul_zero]
  | cons b p ih =>
    change a*b+x*ev x (dpscale a p)=a*(b+x*ev x p)
    rw [ih]
    grind only

theorem leading_dpscale (a : F) (p : List F) :
    leading (dpscale a p)=a*leading p := by
  unfold dpscale leading
  rw [List.getLast?_map]
  cases p.getLast? with
  | none => simp [Semiring.mul_zero]
  | some b => rfl

theorem ev_dpX (p : List F) (x : F) : ev x (dpX p)=x*ev x p := by
  cases p with
  | nil => simp only [dpX,ev,Semiring.mul_zero]
  | cons a p => simp only [dpX,ev]; grind only

theorem dpX_len (p : List F) (hp : p≠[]) : (dpX p).length=p.length+1 := by
  cases p with
  | nil => contradiction
  | cons a p => rfl

theorem dpX_leading (p : List F) (hp : p≠[]) : leading (dpX p)=leading p := by
  cases p with
  | nil => contradiction
  | cons a p => exact leading_cons_of_tail 0 _ hp

theorem ev_dpmul (p q : List F) (x : F) : ev x (dpmul p q)=ev x p*ev x q := by
  induction p with
  | nil => simp only [ev,dpmul,Semiring.zero_mul]
  | cons a p ih =>
    simp only [dpmul,ev_dpadd,ev_dpscale,ev_dpX,ih,ev]
    grind only

theorem len_dpmul (p q : List F) (hp : p≠[]) (hq : q≠[]) :
    (dpmul p q).length=p.length+q.length-1 := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    by_cases z : p=[]
    · subst p
      simp [dpmul,dpX,dpscale]
    · have l := ih z
      have qpos : 0<q.length := by
        exact Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hq)
      have ppos : 0<p.length := by
        exact Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp z)
      have nz : dpmul p q≠[] := by
        intro e
        rw [e,List.length_nil] at l
        omega
      rw [dpmul,len_dpadd,dpX_len _ nz,l]
      simp only [dpscale,List.length_map,List.length_cons]
      omega

theorem leading_dpmul (p q : List F) (hp : p≠[]) (hq : q≠[]) :
    leading (dpmul p q)=leading p*leading q := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    by_cases z : p=[]
    · subst p
      change leading (dpadd (dpscale a q) [])=leading [a]*leading q
      rw [dpadd_nil_rhs,leading_dpscale]
      rfl
    · have l := len_dpmul p q z hq
      have qpos : 0<q.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hq)
      have ppos : 0<p.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp z)
      have nz : dpmul p q≠[] := by
        intro e
        rw [e,List.length_nil] at l
        omega
      have small : (dpscale a q).length<(dpX (dpmul p q)).length := by
        rw [dpX_len _ nz,l]
        simp only [dpscale,List.length_map]
        omega
      rw [dpmul,leading_dpadd_right _ _ small,dpX_leading _ nz,ih z,leading_cons_of_tail _ _ z]

theorem len_dpshift (p : List F) (a : F) : (dpshift a p).length=p.length := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons c cs =>
      have nz : dpshift a (c::cs)≠[] := by
        intro e
        simp [e] at ih
      rw [dpshift,len_dpadd,len_dpmul [a,1] _ (by simp) nz,ih]
      simp only [List.length_cons,List.length_nil]
      omega

theorem leading_dpshift (p : List F) (a : F) : leading (dpshift a p)=leading p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons c cs =>
      have l := len_dpshift (c::cs) a
      have nz : dpshift a (c::cs)≠[] := by
        intro e
        simp [e] at l
      have small : ([b]:List F).length<(dpmul [a,1] (dpshift a (c::cs))).length := by
        rw [len_dpmul [a,1] _ (by simp) nz,l]
        simp <;> omega
      rw [dpshift,leading_dpadd_right _ _ small,leading_dpmul [a,1] _ (by simp) nz,ih]
      simp [leading,Semiring.one_mul]

theorem ev_dpshift (p : List F) (a x : F) : ev x (dpshift a p)=ev (x+a) p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases p with
    | nil => simp [dpshift,ev,Semiring.mul_zero]
    | cons c cs =>
      rw [dpshift,ev_dpadd,ev_dpmul,ih]
      simp only [ev,Semiring.mul_zero,Semiring.mul_one,Semiring.add_zero]
      grind only

#print axioms len_dpadd
#print axioms leading_dpadd_equal
#print axioms leading_dpadd_right
#print axioms ev_dpadd
#print axioms ev_dpscale
#print axioms leading_dpscale
#print axioms ev_dpmul
#print axioms len_dpmul
#print axioms leading_dpmul
#print axioms len_dpshift
#print axioms leading_dpshift
#print axioms ev_dpshift

def dpProduct : List (List F) → List F
  | [] => [1]
  | p::ps => dpmul p (dpProduct ps)

def degreeTotal (ps : List (List F)) : Nat := (ps.map (fun p=>p.length-1)).sum

theorem dpProduct_len (ps : List (List F)) (hne : ∀ p∈ps,p≠[]) :
    (dpProduct ps).length=degreeTotal ps+1 := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have hh := ih (fun p hp => hne p (List.mem_cons_of_mem a hp))
    have qpos : dpProduct ps≠[] := by intro z; simp [z] at hh
    have apos := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp (hne a List.mem_cons_self))
    rw [dpProduct,len_dpmul _ _ (hne a List.mem_cons_self) qpos,hh]
    unfold degreeTotal
    simp only [List.map_cons,List.sum_cons]
    omega

theorem dpProduct_ev (ps : List (List F)) (x : F) :
    ev x (dpProduct ps)=(ps.map (ev x)).prod := by
  induction ps with
  | nil => simp only [dpProduct,ev,Semiring.mul_zero,Semiring.add_zero,List.map_nil,List.prod_nil]
  | cons p ps ih => simp only [dpProduct,ev_dpmul,ih,List.map_cons,List.prod_cons]

theorem dpProduct_leading (ps : List (List F)) (hne : ∀ p∈ps,p≠[]) :
    leading (dpProduct ps)=(ps.map leading).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have htail : ∀ a∈ps,a≠[] := fun a ha => hne a (List.mem_cons_of_mem p ha)
    have hh := dpProduct_len ps htail
    have qpos : dpProduct ps≠[] := by intro z; simp [z] at hh
    rw [dpProduct,leading_dpmul _ _ (hne p List.mem_cons_self) qpos,ih htail]
    rfl

def dpSum (len : Nat) : List (List F) → List F
  | [] => List.replicate len 0
  | p::ps => dpadd p (dpSum len ps)

theorem ev_replicate_zero (n : Nat) (x : F) : ev x (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,ev,ih,Semiring.mul_zero,Semiring.add_zero]

theorem leading_replicate_zero (n : Nat) : leading (List.replicate n 0 : List F)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ,leading_cons_of_tail _ _ (by simp),ih]

theorem dpSum_len (n : Nat) (ps : List (List F)) (h : ∀ p∈ps,p.length=n) :
    (dpSum n ps).length=n := by
  induction ps with
  | nil => simp [dpSum]
  | cons p ps ih =>
    rw [dpSum,len_dpadd,h p List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem p ha))]
    simp

theorem dpSum_ev (n : Nat) (ps : List (List F)) (x : F) :
    ev x (dpSum n ps)=(ps.map (ev x)).sum := by
  induction ps with
  | nil => simp only [dpSum,ev_replicate_zero,List.map_nil,List.sum_nil]
  | cons p ps ih => simp only [dpSum,ev_dpadd,ih,List.map_cons,List.sum_cons]

theorem dpSum_leading (n : Nat) (ps : List (List F)) (h : ∀ p∈ps,p.length=n) :
    leading (dpSum n ps)=(ps.map leading).sum := by
  induction ps with
  | nil => simp only [dpSum,leading_replicate_zero,List.map_nil,List.sum_nil]
  | cons p ps ih =>
    have ht : ∀ a∈ps,a.length=n := fun a ha=>h a (List.mem_cons_of_mem p ha)
    have ee : p.length=(dpSum n ps).length := (h p List.mem_cons_self).trans (dpSum_len _ _ ht).symm
    simp only [dpSum,leading_dpadd_equal _ _ ee,ih ht,List.map_cons,List.sum_cons]

structure SignedChoice (F : Type) (n : Nat) where
  reindex : Fin n → Fin n
  sign : F

def width {n : Nat} (cols : Fin n → List F) : Nat :=
  degreeTotal ((List.finRange n).map cols)+1

def shiftTerms {n : Nat} (cols : Fin n → List F)
    (shift : Fin n → F) (wt : Fin n → Fin n → F) (p : SignedChoice F n) : List (List F) :=
  (List.finRange n).map (fun j => dpscale (wt (p.reindex j) j) (dpshift (shift (p.reindex j)) (cols j)))

def shiftTerm {n : Nat} (cols : Fin n → List F)
    (shift : Fin n → F) (wt : Fin n → Fin n → F) (p : SignedChoice F n) : List F :=
  dpscale p.sign (dpProduct (shiftTerms cols shift wt p))

def shiftDetPoly {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (choices : List (SignedChoice F n)) : List F :=
  dpSum (width cols) (choices.map (shiftTerm cols shift wt))

def numericChoice {n : Nat} (A : Fin n → Fin n → F) (p : SignedChoice F n) : F :=
  p.sign*((List.finRange n).map (fun j => A (p.reindex j) j)).prod

def numericDet {n : Nat} (A : Fin n → Fin n → F) (choices : List (SignedChoice F n)) : F :=
  (choices.map (numericChoice A)).sum

theorem prod_map_mul {T : Type} (ps : List T) (f g : T → F) :
    (ps.map (fun t=>f t*g t)).prod=(ps.map f).prod*(ps.map g).prod := by
  induction ps with
  | nil => simp only [List.map_nil,List.prod_nil,Semiring.mul_one]
  | cons t ts ih => simp only [List.map_cons,List.prod_cons,ih]; grind only

theorem sum_map_mul_right {T : Type} (ps : List T) (f : T → F) (a : F) :
    (ps.map (fun t=>f t*a)).sum=(ps.map f).sum*a := by
  induction ps with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.zero_mul]
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem shiftTerms_noempty {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (p : SignedChoice F n) (hc : ∀ j,cols j≠[]) :
    ∀ q∈shiftTerms cols shift wt p, q≠[] := by
  intro q hq z
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  have e := congrArg List.length z
  simp only [dpscale,List.length_map,len_dpshift,List.length_nil] at e
  exact hc j (List.length_eq_zero_iff.mp e)

theorem shiftTerm_len {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (p : SignedChoice F n) (hc : ∀ j,cols j≠[]) :
    (shiftTerm cols shift wt p).length=width cols := by
  simp only [shiftTerm,dpscale,List.length_map]
  rw [dpProduct_len _ (shiftTerms_noempty cols shift wt p hc)]
  simp only [width,degreeTotal,shiftTerms,List.map_map,Function.comp_def,dpscale,List.length_map,len_dpshift]

theorem shiftDet_len {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (hc : ∀ j,cols j≠[]) :
    (shiftDetPoly cols shift wt ps).length=width cols := by
  apply dpSum_len
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact shiftTerm_len cols shift wt p hc

theorem shiftDet_ev {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (x : F) :
    ev x (shiftDetPoly cols shift wt ps) =
      numericDet (fun i j => wt i j*ev (x+shift i) (cols j)) ps := by
  unfold shiftDetPoly numericDet
  rw [dpSum_ev,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def,shiftTerm,ev_dpscale,dpProduct_ev,shiftTerms,List.map_map,
    ev_dpshift,numericChoice]

theorem shiftTerm_leading {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (p : SignedChoice F n) (hc : ∀ j,cols j≠[]) :
    leading (shiftTerm cols shift wt p) =
      numericChoice wt p * ((List.finRange n).map (fun j=>leading (cols j))).prod := by
  unfold shiftTerm
  rw [leading_dpscale,dpProduct_leading _ (shiftTerms_noempty cols shift wt p hc)]
  simp only [shiftTerms,List.map_map,Function.comp_def,leading_dpscale,leading_dpshift,numericChoice,
    prod_map_mul]
  grind only

theorem shiftDet_leading {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (hc : ∀ j,cols j≠[]) :
    leading (shiftDetPoly cols shift wt ps) =
      numericDet wt ps * ((List.finRange n).map (fun j=>leading (cols j))).prod := by
  have hi : ∀ a∈ps.map (shiftTerm cols shift wt), (a : List F).length=width cols := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact shiftTerm_len cols shift wt z hc
  simp only [shiftDetPoly,dpSum_leading _ _ hi,List.map_map,Function.comp_def,
    shiftTerm_leading _ _ _ _ hc,sum_map_mul_right,numericDet]

theorem leading_nonzero_of_LeadNonzero (p : List F) (hp : LeadNonzero p) : leading p≠0 := by
  obtain ⟨z,hz,hn⟩ := hp
  simpa [leading,hz] using hn

theorem leadNonzero_of_leading_nonzero (p : List F) (h : leading p≠0) : LeadNonzero p := by
  cases e : p.getLast? with
  | none => exact False.elim (h (by simp [leading,e]))
  | some z => exact ⟨z,e,by simpa [leading,e] using h⟩

theorem prod_nonzero_of_nonzero_items (ps : List F) (h : ∀ a∈ps,a≠0) : ps.prod≠0 := by
  induction ps with
  | nil => exact fun e=>Field.zero_ne_one e.symm
  | cons a as ih =>
    intro e
    change a*as.prod=0 at e
    rcases Field.of_mul_eq_zero e with q|q
    · exact h a List.mem_cons_self q
    · exact ih (fun p hp=>h p (List.mem_cons_of_mem a hp)) q

/-- Generic translation determinant: if its leading numerical matrix has a
    nonzero determinant sum, it cannot vanish at too many distinct nodes. -/
theorem translated_det_rank_obstruction {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (nodes : List F)
    (hc : ∀ j,LeadNonzero (cols j)) (hwt : numericDet wt ps≠0)
    (hn : nodes.Nodup) (hm : width cols≤nodes.length)
    (hz : ∀ x∈nodes,numericDet (fun i j => wt i j*ev (x+shift i) (cols j)) ps=0) : False := by
  have nonempty (j : Fin n) := lead_nonzero_nonempty (cols j) (hc j)
  let P := shiftDetPoly cols shift wt ps
  have len : P.length=width cols := shiftDet_len cols shift wt ps nonempty
  have leadnz : leading P≠0 := by
    change leading (shiftDetPoly cols shift wt ps)≠0
    rw [shiftDet_leading cols shift wt ps nonempty]
    intro z
    rcases Field.of_mul_eq_zero z with z|z
    · exact hwt z
    · apply prod_nonzero_of_nonzero_items _ ?_ z
      intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact leading_nonzero_of_LeadNonzero (cols j) (hc j)
  have roots (x : F) (hx : x∈nodes) : ev x P=0 :=
    (shiftDet_ev cols shift wt ps x).trans (hz x hx)
  have lt := distinct_root_count P nodes (leadNonzero_of_leading_nonzero P leadnz) hn roots
  omega

#print axioms dpProduct_len
#print axioms dpProduct_ev
#print axioms dpProduct_leading
#print axioms dpSum_len
#print axioms dpSum_ev
#print axioms dpSum_leading
#print axioms shiftDet_len
#print axioms shiftDet_ev
#print axioms shiftTerm_leading
#print axioms shiftDet_leading
#print axioms translated_det_rank_obstruction

section LaurentNodeRange

attribute [local instance] Semiring.natCast

def gridNode (m : Nat) (p : Nat×Nat) : F := ((p.1*m+p.2:Nat):F)

theorem field_pow_mul (a : F) (m n : Nat) : (a^m)^n=a^(m*n) := by
  induction n with
  | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]

theorem laurent_translated_row {d : Nat} (cols : Fin d → List F) (ell : Fin d → Nat)
    (a1 a2 : F) (m R S2 : Nat)
    (h : ∀ r<R,∀ w<S2+d-1,
      ((List.finRange d).map (fun j =>
        ev (gridNode m (r,w)) (cols j)*(a1^r*a2^w)^(ell j))).sum=0)
    (r w : Nat) (hr : r<R) (hw : w<S2) (i : Fin d) :
    ((List.finRange d).map (fun j =>
      (a2^(ell j))^i.val * ev (gridNode m (r,w)+(i.val:F)) (cols j) *
        (a1^r*a2^w)^(ell j))).sum=0 := by
  have hwi : w+i.val<S2+d-1 := by have hi:=i.isLt; omega
  have base := h r hr (w+i.val) hwi
  have hx : gridNode m (r,w+i.val)=(gridNode m (r,w):F)+(i.val:F) := by
    unfold gridNode
    change ((r*m+(w+i.val):Nat):F)=((r*m+w:Nat):F)+(i.val:F)
    rw [←Nat.add_assoc,Semiring.natCast_add]
  rw [hx] at base
  have mapEq :
      (List.finRange d).map (fun j =>
        ev (gridNode m (r,w)+(i.val:F)) (cols j)*(a1^r*a2^(w+i.val))^(ell j)) =
      (List.finRange d).map (fun j =>
        (a2^(ell j))^i.val * ev (gridNode m (r,w)+(i.val:F)) (cols j) *
          (a1^r*a2^w)^(ell j)) := by
    apply List.map_congr_left
    intro j _
    rw [Semiring.pow_add,←Semiring.mul_assoc,CommSemiring.mul_pow,field_pow_mul,field_pow_mul,
      Nat.mul_comm (ell j) i.val]
    grind only
  rw [mapEq] at base
  exact base

theorem laurent_value_vector_nonzero {d : Nat} (j : Fin d)
    (ell : Fin d → Nat) (a1 a2 : F) (h1 : a1≠0) (h2 : a2≠0) (r w : Nat) :
    (a1^r*a2^w)^(ell j)≠0 := by
  intro he
  rcases Field.of_mul_eq_zero (Field.of_pow_eq_zero _ _ he) with h|h
  · exact h1 (Field.of_pow_eq_zero _ _ h)
  · exact h2 (Field.of_pow_eq_zero _ _ h)

theorem laurent_positions_distinct (m : Nat) (ps : List (Nat×Nat))
    (hcast : Function.Injective fun a : Nat => (a:F))
    (hne : ps.Nodup) (hw : ∀ p∈ps,p.2<m) : (ps.map (gridNode m : Nat×Nat→F)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hne)
  intro a b ha hb hne e
  have t : a.1*m+a.2=b.1*m+b.2 := hcast e
  have rem := congrArg (fun x : Nat=>x%m) t
  change (a.1*m+a.2)%m=(b.1*m+b.2)%m at rem
  rw [Nat.add_comm (a.1*m) a.2,Nat.add_comm (b.1*m) b.2,Nat.mul_comm a.1 m,Nat.mul_comm b.1 m,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hw a ha),
    Nat.mod_eq_of_lt (hw b hb)] at rem
  have k : a.1=b.1 := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hw a ha)) (by omega)
  exact hne (Prod.ext k rem)

/-- Actual Laurent shift of a purported row relation. The two standard
    determinant inputs are a nonzero Vandermonde signed sum and the
    zero-determinant rule for a nonzero right null vector. -/
theorem laurent_grid_rank_obstruction {d : Nat} (j0 : Fin d)
    (cols : Fin d → List F) (ell : Fin d → Nat) (a1 a2 : F)
    (m R S2 : Nat) (ps : List (Nat×Nat)) (choices : List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠0) (h2 : a2≠0) (hc : ∀ j, LeadNonzero (cols j))
    (hps : ps.Nodup) (hms : S2≤m) (hsize : width cols≤ps.length)
    (hb : ∀ p∈ps,p.1<R ∧ p.2<S2)
    (hV : numericDet (fun i j : Fin d => (a2^(ell j))^i.val) choices≠0)
    (hker : ∀ (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) → numericDet A choices=0)
    (h : ∀ r<R,∀ w<S2+d-1,
      ((List.finRange d).map (fun j => ev (gridNode m (r,w)) (cols j)*
        (a1^r*a2^w)^(ell j))).sum=0) : False := by
  let nds := ps.map (gridNode m : Nat×Nat → F)
  have nd : nds.Nodup := laurent_positions_distinct m ps hnat hps
    (fun p pp => Nat.lt_of_lt_of_le (hb p pp).2 hms)
  have hl : width cols≤nds.length := by simpa [nds] using hsize
  apply translated_det_rank_obstruction cols (fun i:Fin d=>(i.val:F))
    (fun i j : Fin d => (a2^(ell j))^i.val) choices nds hc hV nd hl
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have ⟨hp1,hp2⟩ := hb p hp
  apply hker _ (fun j => (a1^p.1*a2^p.2)^(ell j))
  · exact ⟨j0,laurent_value_vector_nonzero j0 ell a1 a2 h1 h2 p.1 p.2⟩
  · intro i
    exact laurent_translated_row cols ell a1 a2 m R S2 h p.1 p.2 hp1 hp2 i

end LaurentNodeRange

#print axioms field_pow_mul
#print axioms laurent_translated_row
#print axioms laurent_value_vector_nonzero
#print axioms laurent_positions_distinct
#print axioms laurent_grid_rank_obstruction

section VandermondeKernel

def dpTrim [DecidableEq F] : List F → List F
  | [] => []
  | a::p => if dpTrim p=[] ∧ a=0 then [] else a::dpTrim p

theorem dpTrim_ev [DecidableEq F] (p : List F) (x : F) : ev x (dpTrim p)=ev x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : dpTrim p=[] ∧ a=0
    · rw [dpTrim,if_pos h]
      have e : ev x p=0 := ih.symm.trans (h.1 ▸ rfl)
      simp only [ev,h.2,e,Semiring.mul_zero,Semiring.add_zero]
    · simp only [dpTrim,if_neg h,ev,ih]

theorem dpTrim_len [DecidableEq F] (p : List F) : (dpTrim p).length≤p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    by_cases h : dpTrim p=[] ∧ a=0
    · simp [dpTrim,h]
    · simp only [dpTrim,if_neg h,List.length_cons]
      omega

theorem dpTrim_empty_means_zero [DecidableEq F] (p : List F) (h : dpTrim p=[]) :
    ∀ a∈p,a=0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    by_cases z : dpTrim p=[] ∧ a=0
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact z.2
      · exact ih z.1 b hb
    · simp [dpTrim,z] at h

theorem dpTrim_lead [DecidableEq F] (p : List F) (h : dpTrim p≠[]) :
    LeadNonzero (dpTrim p) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    have z : ¬(dpTrim p=[] ∧ a=0) := by
      intro e
      exact h (by simp [dpTrim,e])
    rw [dpTrim,if_neg z]
    by_cases e : dpTrim p=[]
    · have a0 : a≠0 := fun ha=>z ⟨e,ha⟩
      exact ⟨a,by simp [e],a0⟩
    · obtain ⟨b,hb,b0⟩ := ih e
      exact ⟨b,(List.getLast?_cons_of_ne_nil e).trans hb,b0⟩

theorem many_zero_evals_force_all_coeff_zero (p nodes : List F)
    (hn : nodes.Nodup) (hl : p.length≤nodes.length)
    (h : ∀ x∈nodes,ev x p=0) : ∀ a∈p,a=0 := by
  classical
  by_cases z : dpTrim p=[]
  · exact dpTrim_empty_means_zero p z
  · have e (x : F) (hx : x∈nodes) : ev x (dpTrim p)=0 := (dpTrim_ev p x).trans (h x hx)
    intro a _
    have lt := distinct_root_count (dpTrim p) nodes (dpTrim_lead p z) hn e
    have le := dpTrim_len p
    omega

theorem ev_finRange (n : Nat) (f : Fin n → F) (x : F) :
    ev x ((List.finRange n).map f)=((List.finRange n).map (fun i => f i*x^i.val)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ]
    simp only [List.map_cons,List.map_map,Function.comp_def,ev,List.sum_cons,Fin.val_zero,
      Semiring.pow_zero,Semiring.mul_one,ih]
    have e : (fun i : Fin n => f i.succ*x^i.succ.val)=(fun i=> (f i.succ*x^i.val)*x) := by
      funext i
      change _=_
      rw [Fin.val_succ,Semiring.pow_succ,Semiring.mul_assoc]
    rw [e,sum_map_mul_right]
    grind only

/-- Literal Vandermonde row combinations are injective at distinct nodes. -/
theorem vandermonde_left_injective {n : Nat} (b f : Fin n → F)
    (hb : Function.Injective b)
    (h : ∀ j,((List.finRange n).map (fun i => f i*(b j)^i.val)).sum=0) :
    ∀ i,f i=0 := by
  let p := (List.finRange n).map f
  let nodes := (List.finRange n).map b
  have nd : nodes.Nodup := by
    unfold nodes
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp
      (fun h h' => h (hb h'))
  have len : p.length≤nodes.length := by simp [p,nodes]
  have hroots (z : F) (hz : z∈nodes) : ev z p=0 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact (ev_finRange n f (b j)).trans (h j)
  have all := many_zero_evals_force_all_coeff_zero p nodes nd len hroots
  intro i
  exact all (f i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

end VandermondeKernel

#print axioms dpTrim_ev
#print axioms dpTrim_len
#print axioms dpTrim_lead
#print axioms many_zero_evals_force_all_coeff_zero
#print axioms ev_finRange
#print axioms vandermonde_left_injective

section SparseLaurent

attribute [local instance] Semiring.natCast

theorem sum_filter_zeros {A : Type} (ps : List A) (p : A → Bool) (f : A → F)
    (h : ∀ a∈ps, p a=false → f a=0) :
    ((ps.filter p).map f).sum=(ps.map f).sum := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    cases e : p a with
    | false =>
      simp only [List.filter_cons,e,List.map_cons,List.sum_cons,
        h a List.mem_cons_self e]
      grind only
    | true => simp only [List.filter_cons,e,if_true,List.map_cons,List.sum_cons,ht]

omit [Field F] in
theorem degreeTotal_le (ps : List (List F)) (K : Nat) (h : ∀ p∈ps,p.length≤K) :
    degreeTotal ps≤ps.length*(K-1) := by
  induction ps with
  | nil => simp [degreeTotal]
  | cons p ps ih =>
    have b := h p List.mem_cons_self
    have ht := ih (fun q hq=>h q (List.mem_cons_of_mem p hq))
    change (p.length-1)+degreeTotal ps≤(ps.length+1)*(K-1)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem finRange_get (ps : List α) :
    ((List.finRange ps.length).map (fun i => ps[i.val]))=ps := by
  simp [List.finRange,Function.comp_def]

/-- Actual active-column support of a Laurent row relation, allowing zero
    polynomial columns. Both determinant laws are stated for the supplied
    complete family of signed permutation sums. -/
theorem sparse_laurent_grid_rank {L : Nat}
    (Q : Fin L → List F) (a1 a2 : F) (m K R S2 : Nat)
    (pos : List (Nat×Nat)) (choices : (d : Nat) → List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠0) (h2 : a2≠0)
    (hdeg : ∀ j,(Q j).length≤K) (hpowers : Function.Injective fun j : Fin L => a2^j.val)
    (hpos : pos.Nodup) (hms : S2≤m) (hcard : (K-1)*L<pos.length)
    (hb : ∀ t∈pos,t.1<R ∧ t.2<S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) → numericDet A (choices d)=0)
    (h : ∀ r<R,∀ w<S2+L-1,
      ((List.finRange L).map (fun j =>
        ev (gridNode m (r,w)) (Q j)*(a1^r*a2^w)^j.val)).sum=0) :
    ∀ j,∀ a∈Q j,a=0 := by
  classical
  let keep := fun j : Fin L => decide (dpTrim (Q j)≠[])
  let act := (List.finRange L).filter keep
  by_cases e : act=[]
  · intro j
    apply dpTrim_empty_means_zero
    apply Classical.byContradiction
    intro hn
    have b : keep j=true := decide_eq_true hn
    have p : j∈act := List.mem_filter.mpr ⟨List.mem_finRange j,b⟩
    simp [e] at p
  let d := act.length
  have dPos : 0<d := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp e)
  have dLe : d≤L := by
    simpa [d,act] using List.length_filter_le keep (List.finRange L)
  let pick := fun i : Fin d => act[i.val]
  let ell := fun i : Fin d => (pick i).val
  let col := fun i : Fin d => dpTrim (Q (pick i))
  have pm (i : Fin d) : pick i∈act := List.getElem_mem _
  have on (i : Fin d) : col i≠[] := of_decide_eq_true (List.mem_filter.mp (pm i)).2
  have nc (i : Fin d) : LeadNonzero (col i) := dpTrim_lead (Q (pick i)) (on i)
  have ad : act.Nodup := (List.filter_sublist (p:=keep)).nodup (List.nodup_finRange L)
  have pickInj : Function.Injective pick := by
    intro i j he
    apply Fin.ext
    apply (List.getElem?_inj i.isLt ad).mp
    have hi : some (pick i)=act[i.val]? :=
      (List.some_getElem_eq_getElem?_iff i.isLt).mpr True.intro
    have hj : some (pick j)=act[j.val]? :=
      (List.some_getElem_eq_getElem?_iff j.isLt).mpr True.intro
    exact hi.symm.trans ((congrArg Option.some he).trans hj)
  have hnV : Function.Injective fun i : Fin d => a2^(ell i) := by
    intro i j eq
    exact pickInj (hpowers eq)
  have hw0 : numericDet (fun i j : Fin d => (a2^(ell j))^i.val) (choices d)≠0 := by
    intro equiv
    obtain ⟨v,⟨j,hj⟩,hv⟩ := hleft d _ equiv
    exact hj (vandermonde_left_injective (fun j=>a2^(ell j)) v hnV hv j)
  have wh : width col≤pos.length := by
    have bound : degreeTotal ((List.finRange d).map col)≤
        ((List.finRange d).map col).length*(K-1) := by
      apply degreeTotal_le
      intro q hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      exact Nat.le_trans (dpTrim_len (Q (pick i))) (hdeg (pick i))
    simp only [List.length_map,List.length_finRange] at bound
    have dl := Nat.mul_le_mul_right (K-1) dLe
    unfold width
    rw [Nat.mul_comm (K-1) L] at hcard
    omega
  have newH : ∀ r<R,∀ w<S2+d-1,
      ((List.finRange d).map (fun j =>
        ev (gridNode m (r,w)) (col j)*(a1^r*a2^w)^(ell j))).sum=0 := by
    intro r hr w hw
    let f := fun j : Fin L => ev (gridNode m (r,w)) (Q j)*(a1^r*a2^w)^j.val
    have zero : ∀ a∈List.finRange L, keep a=false → f a=0 := by
      intro a _ hk
      have z : dpTrim (Q a)=[] := by
        apply Classical.byContradiction
        intro uz
        have c : keep a=true := decide_eq_true uz
        rw [c] at hk
        contradiction
      have e : ev (gridNode m (r,w)) (Q a)=0 := by
        rw [←dpTrim_ev (Q a) _,z,ev]
      simp [f,e,Semiring.zero_mul]
    have filt := sum_filter_zeros (List.finRange L) keep f zero
    have step : ((List.finRange d).map (fun j =>
        ev (gridNode m (r,w)) (col j)*(a1^r*a2^w)^(ell j))).sum=(act.map f).sum := by
      have nil : ((List.finRange d).map pick)=act := finRange_get act
      rw [←nil,List.map_map]
      simp only [Function.comp_def,col,ell,f,dpTrim_ev]
    rw [step]
    exact filt.trans (h r hr w (by omega))
  have contra := laurent_grid_rank_obstruction (⟨0,dPos⟩ : Fin d) col ell a1 a2 m R S2 pos
      (choices d) hnat h1 h2 nc hpos hms wh hb hw0 (hker d) newH
  exact False.elim contra

end SparseLaurent

#print axioms sum_filter_zeros
#print axioms degreeTotal_le
#print axioms finRange_get
#print axioms sparse_laurent_grid_rank

end CubicSyntheticRoots
