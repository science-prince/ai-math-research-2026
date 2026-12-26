import Lean

set_option autoImplicit false
set_option warningAsError true
namespace DiskAngular

abbrev Mat (n : Nat) := Fin n → Fin n → Int
def Closed {n : Nat} (D : Mat n) : Prop :=
  (∀ i, D i i = 0) ∧ (∀ i j k, D i j + D j k ≤ D i k)

def Fits {n : Nat} (D : Mat n) (v : Fin n → Int) : Prop :=
  ∀ i j, D i j ≤ v j - v i

def Incoming {n : Nat} (D : Mat n) (a b : Fin n → Int)
  (v : Fin n → Int) (x : Int) : Prop :=
  Fits D v ∧ (∀ i, a i ≤ x - v i) ∧ (∀ i, b i ≤ v i - x)

def finMax {n : Nat} (o : Fin n) (f : Fin n → Int) : Int :=
  ((List.finRange n).map f).max (by
    have hh : f o ∈ (List.finRange n).map f := List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩
    intro he
    simp [he] at hh)

theorem finMax_lower {n : Nat} (o : Fin n) (f : Fin n → Int) (i : Fin n) :
    f i ≤ finMax o f := by
  exact List.le_max_of_mem (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem finMax_attains {n : Nat} (o : Fin n) (f : Fin n → Int) :
    ∃ i, f i = finMax o f := by
  unfold finMax
  have hh : f o ∈ (List.finRange n).map f := List.mem_map.mpr ⟨o, List.mem_finRange o, rfl⟩
  have hn : (List.finRange n).map f ≠ [] := by
    intro h
    simp [h] at hh
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (List.max_mem hn)
  exact ⟨i,hi⟩

def forward {n : Nat} (o : Fin n) (D : Mat n) (a : Fin n → Int) (i : Fin n) : Int :=
  finMax o (fun j => D i j + a j)
def backward {n : Nat} (o : Fin n) (D : Mat n) (b : Fin n → Int) (i : Fin n) : Int :=
  finMax o (fun j => b j + D j i)

theorem loop_necessary {n : Nat} (D : Mat n) (a b : Fin n → Int)
    (v : Fin n → Int) (x : Int) (h : Incoming D a b v x) :
    ∀ i j, b i + D i j + a j ≤ 0 := by
  intro i j
  have h1 := h.1 i j
  have h2 := h.2.1 j
  have h3 := h.2.2 i
  omega

theorem forward_closed {n : Nat} (o : Fin n) (D : Mat n) (a : Fin n → Int)
    (h : Closed D) (i j : Fin n) : D i j + forward o D a j ≤ forward o D a i := by
  obtain ⟨k,hk⟩ := finMax_attains o (fun k => D j k + a k)
  have hl := finMax_lower o (fun k => D i k + a k) k
  have ht := h.2 i j k
  unfold forward
  omega

theorem backward_closed {n : Nat} (o : Fin n) (D : Mat n) (b : Fin n → Int)
    (h : Closed D) (i j : Fin n) : backward o D b i + D i j ≤ backward o D b j := by
  obtain ⟨k,hk⟩ := finMax_attains o (fun k => b k + D k i)
  have hl := finMax_lower o (fun k => b k + D k j) k
  have ht := h.2 k i j
  unfold backward
  omega

theorem forward_primitive {n : Nat} (o : Fin n) (D : Mat n) (a : Fin n → Int)
    (h : Closed D) (i : Fin n) : a i ≤ forward o D a i := by
  have q := finMax_lower o (fun j => D i j + a j) i
  have z := h.1 i
  dsimp [forward]
  omega

theorem backward_primitive {n : Nat} (o : Fin n) (D : Mat n) (b : Fin n → Int)
    (h : Closed D) (i : Fin n) : b i ≤ backward o D b i := by
  have q := finMax_lower o (fun j => b j + D j i) i
  have z := h.1 i
  dsimp [backward]
  omega

theorem loops_iff_diagonal {n : Nat} (o : Fin n) (D : Mat n) (a b : Fin n → Int)
    (h : Closed D) :
    (∀ i j, b i + D i j + a j ≤ 0) ↔
    (∀ i, forward o D a i + backward o D b i ≤ 0) := by
  constructor
  · intro hh i
    obtain ⟨j,hj⟩ := finMax_attains o (fun j => D i j+a j)
    obtain ⟨k,hk⟩ := finMax_attains o (fun k => b k+D k i)
    have ht := h.2 k i j
    have hb := hh k j
    unfold forward backward
    omega
  · intro hh i j
    have hf := finMax_lower o (fun j => D i j+a j) j
    have hb := backward_primitive o D b h i
    have g := hh i
    unfold forward backward at g hb
    omega

theorem insertion_iff {n : Nat} (o : Fin n) (D : Mat n) (a b : Fin n → Int)
    (h : Closed D) :
    (∃ v x, Incoming D a b v x) ↔
    (∀ i j, b i + D i j + a j ≤ 0) := by
  constructor
  · rintro ⟨v,x,hv⟩
    exact loop_necessary D a b v x hv
  · intro hh
    refine ⟨backward o D b, 0, ?_, ?_, ?_⟩
    · intro i j
      have t := backward_closed o D b h i j
      omega
    · intro i
      have t := (loops_iff_diagonal o D a b h).mp hh i
      have p := forward_primitive o D a h i
      omega
    · intro i
      simpa using backward_primitive o D b h i

def enlarge {n : Nat} (o : Fin n) (D : Mat n) (a b : Fin n → Int) : Mat n :=
  fun i j => max (D i j) (forward o D a i + backward o D b j)

theorem enlarge_closed {n : Nat} (o : Fin n) (D : Mat n) (a b : Fin n → Int)
    (h : Closed D) (hf : ∀ i, forward o D a i + backward o D b i ≤ 0) :
    Closed (enlarge o D a b) := by
  refine ⟨?_, ?_⟩
  · intro i
    have hz := h.1 i
    have hp := hf i
    unfold enlarge
    omega
  · intro i j k
    have t := h.2 i j k
    have u := forward_closed o D a h i j
    have v := backward_closed o D b h j k
    have p := hf j
    unfold enlarge
    omega

theorem enlarge_same_solutions {n : Nat} (o : Fin n) (D : Mat n)
    (a b : Fin n → Int) (v : Fin n → Int) (x : Int) :
    Incoming D a b v x ↔ Incoming (enlarge o D a b) a b v x := by
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro i j
    obtain ⟨p,hp⟩ := finMax_attains o (fun p => D i p + a p)
    obtain ⟨q,hq⟩ := finMax_attains o (fun q => b q + D q j)
    have h1 := h.1 i j
    have h2 := h.1 i p
    have h3 := h.1 q j
    have h4 := h.2.1 p
    have h5 := h.2.2 q
    unfold enlarge forward backward
    omega
  · intro h
    refine ⟨?_, h.2⟩
    intro i j
    have hh := h.1 i j
    unfold enlarge at hh
    omega

def cutLower (C a : Int) (i g : Nat) : Int := if i < g then a else a-C
def cutBack (C a : Int) (i g : Nat) : Int := if i < g then a-C else a

theorem low_pair_conflict (C w a b : Int) (i j g : Nat) (hij : i < j)
    (hw : w + a + b ≤ C) :
    0 < cutBack C b j g + w + cutLower C a i g ↔
    (0 < w+a+b ∧ i < g ∧ g ≤ j) := by
  unfold cutBack cutLower
  split <;> split <;> omega

theorem high_pair_conflict (C w a b : Int) (i j g : Nat) (hij : i < j)
    (hw : w+a+b ≤ 2*C) :
    0 < cutBack C a i g + w + cutLower C b j g ↔
    (C < w+a+b ∧ ¬(i < g ∧ g ≤ j)) := by
  unfold cutBack cutLower
  split <;> split <;> omega

theorem self_pair_no_conflict (C a : Int) (i g : Nat) (ha : 2*a ≤ C) :
    cutBack C a i g + cutLower C a i g ≤ 0 := by
  by_cases hh : i<g <;> simp [cutBack,cutLower,hh] <;> omega

theorem both_pair_cases (C wneg wpos a b : Int) (i j g : Nat) (hij : i<j)
    (hneg : wneg≤0) (hpos : wpos≤C) (ha : 2*a≤C) (hb : 2*b≤C) :
    (cutBack C b j g + wneg + cutLower C a i g ≤ 0 ∧
     cutBack C a i g + wpos + cutLower C b j g ≤ 0) ↔
    (¬(0<wneg+a+b ∧ i<g ∧ g≤j) ∧
     (C<wpos+a+b → i<g ∧ g≤j)) := by
  have h1 := low_pair_conflict C wneg a b i j g hij (by omega)
  have h2 := high_pair_conflict C wpos a b i j g hij (by omega)
  constructor <;> intro h
  · refine ⟨?_, ?_⟩
    · intro g1
      have hz := h1.mpr g1
      omega
    · intro hp
      by_cases hmid : i<g ∧ g≤j
      · exact hmid
      have hz := h2.mpr ⟨hp,hmid⟩
      omega
  · refine ⟨?_, ?_⟩
    · by_cases hh : cutBack C b j g + wneg + cutLower C a i g ≤ 0
      · exact hh
      have hz := h1.mp (by omega)
      exact False.elim (h.1 hz)
    · by_cases hh : cutBack C a i g + wpos + cutLower C b j g ≤ 0
      · exact hh
      have hz := h2.mp (by omega)
      exact False.elim (hz.2 (h.2 hz.1))

theorem divided_gap_case (M A D Q ell q : Int) (he : 0 ≤ ell)
    (he' : ell ≤ D) :
    min (M-ell*Q) (A+Q*D-ell*(Q+1)) ≤ max M (A+(q-1)*D)-ell*q := by
  by_cases h : q ≤ Q
  · have e : ell*q ≤ ell*Q := Int.mul_le_mul_of_nonneg_left h he
    have t : M ≤ max M (A+(q-1)*D) := Int.le_max_left _ _
    omega
  · have diff : 0 ≤ (D-ell)*(q-(Q+1)) := Int.mul_nonneg (by omega) (by omega)
    have t : A+(q-1)*D ≤ max M (A+(q-1)*D) := Int.le_max_right _ _
    have eqn : (D-ell)*(q-(Q+1)) =
        (A+(q-1)*D-ell*q) - (A+Q*D-ell*(Q+1)) := by grind
    omega

#print axioms DiskAngular.finMax_lower
#print axioms DiskAngular.finMax_attains
#print axioms DiskAngular.loop_necessary
#print axioms DiskAngular.forward_closed
#print axioms DiskAngular.backward_closed
#print axioms DiskAngular.forward_primitive
#print axioms DiskAngular.backward_primitive
#print axioms DiskAngular.loops_iff_diagonal
#print axioms DiskAngular.insertion_iff
#print axioms DiskAngular.enlarge_closed
#print axioms DiskAngular.enlarge_same_solutions
#print axioms DiskAngular.low_pair_conflict
#print axioms DiskAngular.high_pair_conflict
#print axioms DiskAngular.self_pair_no_conflict
#print axioms DiskAngular.both_pair_cases
#print axioms DiskAngular.divided_gap_case

def walk {α : Type} (D : α → α → Int) : α → List α → Int
  | _, [] => 0
  | a, b :: bs => D a b + walk D b bs

def final {α : Type} : α → List α → α
  | a, [] => a
  | _, b :: bs => final b bs

theorem walk_bound {α : Type} (D : α → α → Int) (v : α → Int)
    (h : ∀ a b, D a b ≤ v b-v a) (a : α) (path : List α) :
    walk D a path ≤ v (final a path) - v a := by
  induction path generalizing a with
  | nil => simp [walk,final]
  | cons b bs ih =>
    have x := h a b
    have y := ih b
    simp only [walk, final]
    omega

theorem positive_cycle_infeasible {α : Type} (D : α → α → Int)
    (a : α) (path : List α) (hc : final a path = a) (hb : 0 < walk D a path) :
    ¬∃ v : α → Int, ∀ a b, D a b ≤ v b-v a := by
  rintro ⟨v,h⟩
  have z := walk_bound D v h a path
  rw [hc] at z
  omega

theorem slot_counts (q first last : Nat) (h0 : 1≤q)
    (hl : 1≤first) (hh : last ≤ 2*q) (hg : first+2*(q-1)≤last) :
    (first=1 ∨ first=2) ∧ (last=2*q-1 ∨ last=2*q) := by
  omega

theorem slot_by_rank (q i s : Nat) (hi : i<q)
    (hfirst : 2*i+1 ≤ s) (hlast : s+2*(q-1-i) ≤ 2*q) :
    s = 2*i+1 ∨ s=2*i+2 := by
  omega

theorem slot_switch (i j x y : Nat) (hij : i<j)
    (h : (2*i+1+x)+2*(j-i) ≤ 2*j+1+y) : x≤y := by
  omega

theorem path_independent_bound (q first last cap : Nat) (h0 : 1≤q)
    (hl : 1≤first) (hh : last ≤ cap) (hg : first+2*(q-1)≤last) :
    q ≤ (cap+1)/2 := by
  omega

theorem residual_budget (d delta g a B : Int)
    (valid : 2*a ≤ g) (rest : B ≤ delta+d-g) :
    B ≤ delta+d-2*a := by
  omega

-- The archived rational angle table certifies these lower integer
-- turns; the assertions here verify every arithmetic margin used.
def strongRows : List (Int × Int × Int × Int × Int × Int) :=
  [(92971,50544,199113,192068,19426,25092),
   (97244,50544,199113,190089,10880,25092),
   (101082,50544,202332,188719,3204,10836)]
def weakRows : List (Int × Int × Int × Int × Int × Int) :=
  [(97244,36243,199113,190089,10880,25092),
   (101082,36243,202332,188719,3204,10836)]

def rowOK (v : Int × Int × Int × Int × Int × Int) (strong : Bool) : Bool :=
 let (ah, am, cm, ca, e, wc) := v
 decide (e=77180+128188-2*ah ∧ 0≤e ∧ e<wc ∧
   cm+2*am>2*128188+e ∧ ca+ah+am>128188+77180 ∧
   (strong=true → ca+ah+am>2*128188+77180))

theorem strong_rows : strongRows.all (fun r => rowOK r true) = true := by decide
theorem weak_rows : weakRows.all (fun r => rowOK r false) = true := by decide

#print axioms DiskAngular.walk_bound
#print axioms DiskAngular.positive_cycle_infeasible
#print axioms DiskAngular.slot_counts
#print axioms DiskAngular.slot_by_rank
#print axioms DiskAngular.slot_switch
#print axioms DiskAngular.path_independent_bound
#print axioms DiskAngular.residual_budget
#print axioms DiskAngular.strong_rows
#print axioms DiskAngular.weak_rows

end DiskAngular
