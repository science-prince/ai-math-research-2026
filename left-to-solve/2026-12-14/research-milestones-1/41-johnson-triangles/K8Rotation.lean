/-
  A triangular orientable map of J(8,2) = L(K_8) at the Euler bound.
  Self-contained base-eight dart encoding. See the accompanying note for
  its interpretation and for the general construction.
-/
import Init
namespace Tri41
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
/-- A dart is coded by a base-eight triple i,j,k of distinct digits.
It runs from {i,j} to {i,k}. -/
def code (i j k : Nat) := 64*i+8*j+k
def a (d : Nat) := d/64
def b (d : Nat) := d/8%8
def c (d : Nat) := d%8
abbrev Valid (d : Nat) :=
  d<512 ∧ a d ≠ b d ∧ b d ≠ c d ∧ c d ≠ a d
abbrev Same (d e : Nat) :=
  (a d=a e ∧ b d=b e) ∨ (a d=b e ∧ b d=a e)
def rev (d : Nat) := code (a d) (c d) (b d)
def darts := (List.range 512).filter (fun d => decide (Valid d))
def verts := (List.range 64).filter (fun v => decide (v/8<v%8))

theorem mem {d : Nat} : d ∈ darts ↔ Valid d := by
  simp [darts,Valid]

theorem decode (d : Nat) : code (a d) (b d) (c d)=d := by
  unfold code a b c;omega

theorem proj {i j k : Nat} (pa : i<8) (pb : j<8) (pc : k<8) :
    a (code i j k)=i ∧ b (code i j k)=j ∧ c (code i j k)=k ∧ code i j k<512 := by
  unfold a b c code;omega

theorem back {d : Nat} (h : Valid d) :
    Valid (rev d) ∧ rev (rev d)=d ∧ ¬Same d (rev d) := by
  have pa : a d<8 := by have h1:=h.1;unfold a;omega
  have pb : b d<8 := by unfold b;omega
  have pc : c d<8 := by unfold c;omega
  obtain ⟨u,v,w,s⟩ := proj pa pc pb
  unfold rev Valid Same
  rw [u,v,w,decode]
  unfold Valid at h
  omega

theorem unique {d e : Nat} (hd : Valid d) (he : Valid e)
    (h : Same d e) (k : Same (rev d) (rev e)) : d=e := by
  have proj' {t : Nat} (v : Valid t) :
      a (rev t)=a t ∧ b (rev t)=c t := by
    have u := proj (by have h1:=v.1;unfold a;omega : a t<8)
      (by unfold c;omega : c t<8) (by unfold b;omega : b t<8)
    exact ⟨u.1,u.2.1⟩
  have x:=proj' hd
  have y:=proj' he
  unfold Same at h k
  unfold Valid at hd he
  have z : a d=a e ∧ b d=b e ∧ c d=c e := by omega
  exact (decode d).symm.trans (by rw [z.1,z.2.1,z.2.2,decode])

def walk (r : Nat → Nat) (d : Nat) : Nat → Nat
| 0 => d
| k+1 => r (walk r d k)

def face (r : Nat → Nat) (d : Nat) := r (rev d)

/-- At every vertex, the outgoing darts form exactly one cycle. -/
def Rotation (r : Nat → Nat) :=
  ∀ d, Valid d → Valid (r d) ∧ Same d (r d) ∧
   ∀ e, Valid e → Same d e → ∃ j, walk r d j=e

abbrev Root := Nat × Nat
def run (r : Nat → Nat) (u : Root) :=
  (List.range u.2).map (walk (face r) u.1)

/-- Each root records a dart and positive walk length.  Requiring an exact
partition by the recorded closed walks rules out repeats or omitted darts. -/
def Cellular (r : Nat → Nat) (fs : List Root) :=
  Rotation r ∧
    (∀ u ∈ fs, Valid u.1 ∧ 0<u.2 ∧ walk (face r) u.1 u.2=u.1) ∧
    (fs.flatMap (run r)).Perm darts

def Realizes (g : Nat) :=
  ∃ r fs, Cellular r fs ∧ 2+darts.length/2=2*g+verts.length+fs.length

theorem nD : darts.length=336 := by decide +kernel
theorem nV : verts.length=28 := by decide +kernel

theorem noFixed {r : Nat → Nat} (rot : Rotation r) (d : Nat) (h : Valid d) : r d≠d := by
  let z := code (b d) (a d) (c d)
  have hz : Valid z ∧ Same d z ∧ z≠d := by
    have lt:=h.1
    obtain ⟨u,v,w,p⟩ := proj (by unfold b;omega : b d<8)
      (by unfold a;omega : a d<8) (by unfold c;omega : c d<8)
    unfold z Valid Same
    unfold Valid at h
    refine ⟨by omega,by omega,?_⟩
    intro eq
    rw [eq] at u; omega
  obtain ⟨j,hj⟩ := (rot d h).2.2 z hz.1 hz.2.1
  intro e
  have id (n : Nat) : walk r d n=d := by
    induction n with
    | zero => rfl
    | succ n ih => rw [walk,ih,e]
  exact hz.2.2 (hj.symm.trans (id j))

theorem faceMin {r : Nat → Nat} (rot : Rotation r)
    (d n : Nat) (hd : Valid d) (hn : 0<n) (cl : walk (face r) d n=d) :
    3≤n := by
  have vr := (back hd).1
  have vd := (rot (rev d) vr).1
  have sd := (rot (rev d) vr).2.1
  by_cases e : n=1
  · subst n
    change r (rev d)=d at cl
    rw [cl] at sd
    exact False.elim ((back hd).2.2 (by unfold Same at sd ⊢; omega))
  by_cases f : n=2
  · subst n
    change r (rev (r (rev d)))=d at cl
    have se := (rot (rev (r (rev d))) (back vd).1).2.1
    rw [cl] at se
    have eq := unique vr vd sd (by
      rw [(back hd).2.1];unfold Same at se ⊢;omega)
    exact False.elim (noFixed rot _ vr eq.symm)
  omega

theorem lower {g : Nat} (h : Realizes g) : 15≤g := by
  obtain ⟨r,fs,⟨rot,cl,perm⟩,e⟩ := h
  have length (l : List Root) (sub : l ⊆ fs) : 3*l.length≤(l.flatMap (run r)).length := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have tail := ih (fun {_} x => sub (List.mem_cons_of_mem u x))
      obtain ⟨v,pos,q⟩ := cl u (sub List.mem_cons_self)
      have len := faceMin rot _ _ v pos q
      have eq : (run r u).length=u.2 := by simp [run]
      rw [List.length_cons,List.flatMap_cons,List.length_append,eq]
      omega
  have w := length fs (fun {_} h => h)
  rw [perm.length_eq,nD] at w
  rw [nD,nV] at e
  omega

#print axioms lower
end Tri41
namespace Tri41
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Reciprocal in the binary field with modulus T³+T+1, extended by inv 0=0. -/
def inv (i : Nat) := [0,1,5,6,7,2,3,4][i]?.getD 0
/-- Bit b of row a is one precisely when b/a is T, T² or T⁴.
The zero row and zero column are zero. -/
def row (i : Nat) := [0,84,152,194,104,14,164,50][i]?.getD 0
def star (d : Nat) := Nat.testBit (row (a d ^^^ b d)) (a d ^^^ c d)
def other (i j k : Nat) := i ^^^ inv (inv (i ^^^ j) ^^^ inv (i ^^^ k))
def tri (d : Nat) :=
  if star d then code (a d) (c d) (other (a d) (b d) (c d))
  else code (c d) (a d) (b d)
def R (d : Nat) := tri (rev d)

def orbit (d : Nat) := (List.range 12).map (walk R d)
def CoversAt (d i : Nat) : Prop :=
  i ≠ a d → i ≠ b d →
    code (a d) (b d) i ∈ orbit d ∧ code (b d) (a d) i ∈ orbit d
def coversB (d i : Nat) : Bool :=
  (i==a d) || (i==b d) ||
  ((orbit d).contains (code (a d) (b d) i) &&
   (orbit d).contains (code (b d) (a d) i))
def vertexB (d : Nat) :=
  decide (Valid (R d) ∧ Same d (R d)) &&
  (List.range 8).all (coversB d)

theorem allVertex : darts.all vertexB=true := by decide +kernel

theorem rotations : Rotation R := by
  intro d hd
  have c0 := List.all_eq_true.mp allVertex d (mem.mpr hd)
  obtain ⟨s0,s1⟩ := Bool.and_eq_true_iff.mp c0
  have e0 : Valid (R d) ∧ Same d (R d) := of_decide_eq_true s0
  refine ⟨e0.1,e0.2,?_⟩
  intro e he same
  have lt : c e<8 := by unfold c; omega
  have z := List.all_eq_true.mp s1 (c e) (List.mem_range.mpr lt)
  simp only [coversB,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.contains_iff_mem] at z
  have q : e ∈ orbit d := by
    unfold Same at same
    unfold Valid at he
    have w := (z.resolve_left (by omega))
    rcases same with ⟨u,v⟩|⟨u,v⟩
    · have x:=w.1
      rwa [u,v,decode] at x
    · have x:=w.2
      rwa [u,v,decode] at x
  obtain ⟨j,_,hj⟩ := List.mem_map.mp q
  exact ⟨j,hj⟩

def startB (d : Nat) := decide (d<tri d ∧ d<tri (tri d))
def seeds := (darts.filter startB).map (fun d => (d,3))
def faceB (u : Root) := decide (Valid u.1 ∧ 0<u.2 ∧ walk (face R) u.1 u.2=u.1)
theorem allFace : seeds.all faceB=true := by decide +kernel
theorem cardFace : seeds.length=112 := by decide +kernel

def low (n x : Nat) : Bool := !(Nat.testBit x n)
def radix : Nat → List Nat → List Nat
| 0,l => l
| n+1,l => radix n (l.filter (low n)) ++ radix n (l.filter (fun x => !(low n x)))

theorem permRadix (n : Nat) (l : List Nat) : (radix n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [radix]
    exact ((ih _).append (ih _)).trans (List.filter_append_perm (low n) l)

theorem sorted : (radix 9 (seeds.flatMap (run R)) == darts)=true := by decide +kernel

theorem upper : Realizes 15 := by
  refine ⟨R,seeds,⟨rotations,?_,?_⟩,?_⟩
  · intro u hu
    exact of_decide_eq_true (List.all_eq_true.mp allFace u hu)
  · have e := (permRadix 9 (seeds.flatMap (run R))).symm
    rwa [eq_of_beq sorted] at e
  · rw [nD,nV,cardFace]

theorem minimum : Realizes 15 ∧ ∀ g, Realizes g → 15≤g :=
  ⟨upper,fun _ h => lower h⟩

#print axioms minimum
end Tri41
namespace Tri41

/-- The checks do not merely verify visits; the chosen rotation has a
two-sided inverse on precisely the valid darts. -/
def leftR (d : Nat) := rev (tri (tri d))
def invB (d : Nat) :=
  decide (Valid (leftR d) ∧ leftR (R d) = d ∧ R (leftR d) = d)

theorem inverse : ∀ d, Valid d → Valid (leftR d) ∧ leftR (R d)=d ∧ R (leftR d)=d := by
  have h : darts.all invB = true := by decide +kernel
  exact fun d hd => of_decide_eq_true (List.all_eq_true.mp h d (mem.mpr hd))

def lb (n : Nat) := ((n+1)*(n-3)*(n-4)+11)/12
def residues (n : Nat) := n%12=0 ∨ n%12=3 ∨ n%12=4 ∨ n%12=7

theorem eight : (Realizes (lb 8) ∧ ∀ g, Realizes g → lb 8 ≤ g) ∧ ¬residues 8 :=
  ⟨minimum, by unfold residues; decide⟩

#print axioms inverse
#print axioms eight
end Tri41
