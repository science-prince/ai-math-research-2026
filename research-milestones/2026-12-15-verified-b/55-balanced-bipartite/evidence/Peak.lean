import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped Classical
namespace Cuts

variable {V W : Type}

def sel (L : List V) (P : V → Prop) : List V := L.filter (fun i => decide (P i))

@[simp] theorem memSel {L : List V} {P : V → Prop} {i : V} :
    i ∈ sel L P ↔ i ∈ L ∧ P i := by simp [sel]

theorem selNd {L : List V} (d : L.Nodup) (P : V → Prop) :
    (sel L P).Nodup := List.Pairwise.filter _ d

def card (L : List V) (P : V → Prop) := (sel L P).length

theorem cNil (P : V → Prop) : card [] P = 0 := rfl

theorem cCons (i : V) (L : List V) (P : V → Prop) :
    card (i::L) P = (if P i then 1 else 0) + card L P := by
  by_cases h : P i <;> simp [card,sel,h,Nat.add_comm]

theorem cAdd (L : List V) (P : V → Prop) :
    card L P + card L (fun i => ¬ P i) = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [cCons,cCons,List.length_cons]; split <;> omega

theorem cSub {L : List V} {P Q : V → Prop} (h : ∀ i ∈ L, P i → Q i) :
    card L P ≤ card L Q := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    have a := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have r := h i (List.mem_cons_self)
    rw [cCons,cCons]
    grind

theorem cEx {L : List V} {P : V → Prop} (h : 0 < card L P) : ∃ x ∈ L, P x := by
  unfold card at h
  cases e : sel L P with
  | nil => rw [e] at h; contradiction
  | cons a as => exact ⟨a,memSel.mp (by rw [e]; exact List.mem_cons_self)⟩

theorem cOne {L : List V} {P : V → Prop} (d : L.Nodup)
    (h : ∀ x ∈ L, P x → ∀ y ∈ L, P y → x = y) : card L P ≤ 1 := by
  by_cases v : 0 < card L P
  · obtain ⟨x,hx,a⟩ := cEx v
    show (sel L P).length ≤ [x].length
    apply (selNd d P).length_le_of_subset
    intro y hy
    obtain ⟨hy,b⟩ := memSel.mp hy
    rw [h y hy b x hx a]
    exact List.mem_cons_self
  · omega

theorem cDelete {L : List V} (d : L.Nodup) {P : V → Prop} {x : V}
    (hx : x ∈ L) (p : P x) :
    card L (fun i => P i ∧ i ≠ x)+1 = card L P := by
  let K := (sel L P).erase x
  have m : x ∈ sel L P := memSel.mpr ⟨hx,p⟩
  have e : ∀ i, i ∈ sel L (fun i => P i ∧ i ≠ x) ↔ i ∈ K := by
    intro i
    simp only [K,(selNd d P).mem_erase_iff,memSel]
    grind
  have s := (selNd d (fun i => P i ∧ i ≠ x)).length_le_of_subset
      (show sel L (fun i => P i ∧ i ≠ x) ⊆ K from fun i h => (e i).mp h)
  have t := ((selNd d P).erase x).length_le_of_subset
      (show K ⊆ sel L (fun i => P i ∧ i ≠ x) from fun i h => (e i).mpr h)
  have r : K.length = (sel L P).length-1 := List.length_erase_of_mem m
  have g : (sel L P).length > 0 := List.length_pos_of_mem m
  unfold card K at *
  omega

def tot (L : List V) (f : V → Nat) := (L.map f).sum

theorem totCons (i : V) (L : List V) (f : V → Nat) :
    tot (i::L) f = f i + tot L f := by simp [tot]
theorem totAdd (L : List V) (f g : V → Nat) :
    tot L (fun i => f i + g i) = tot L f + tot L g := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [totCons,totCons,totCons,ih]; omega

theorem totMul (L : List V) (a : Nat) (f : V → Nat) :
    tot L (fun i => a * f i) = a * tot L f := by
  induction L with
  | nil => exact (Nat.mul_zero _).symm
  | cons i L ih => rw [totCons,totCons,ih,Nat.mul_add]

theorem totLower (L : List V) (a : Nat) (f : V → Nat)
    (h : ∀ i ∈ L, a ≤ f i) : L.length*a ≤ tot L f := by
  induction L with
  | nil => simp [tot]
  | cons i L ih =>
    have r := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have s := h i List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul,totCons]; omega

theorem totUpper (L : List V) (a : Nat) (f : V → Nat)
    (h : ∀ i ∈ L, f i ≤ a) : tot L f ≤ L.length*a := by
  induction L with
  | nil => simp [tot]
  | cons i L ih =>
    have r := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have s := h i List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul,totCons]; omega

theorem totalCard (L : List V) (P : V → Prop) :
    tot L (fun i => if P i then 1 else 0) = card L P := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [totCons,cCons,ih]

theorem exchange (L : List V) (K : List W) (r : V → W → Prop) :
    tot L (fun i => card K (r i)) = tot K (fun j => card L (fun i => r i j)) := by
  induction L with
  | nil =>
    have h := totUpper K 0 (fun _ => 0) (fun _ _ => Nat.le_refl _)
    change 0 = tot K (fun _ => 0)
    rw [Nat.mul_zero] at h; omega
  | cons i L ih =>
    rw [totCons,ih]
    simp only [cCons]
    rw [totAdd,totalCard]

theorem doubleBound (L : List V) (K : List W) (r : V → W → Prop) (a b p : Nat)
    (h : ∀ i ∈ L, a ≤ p * card K (r i))
    (g : ∀ j ∈ K, card L (fun i => r i j) ≤ b) :
    L.length*a ≤ p*(K.length*b) := by
  have t := totLower L a _ h
  rw [totMul,exchange] at t
  exact Nat.le_trans t (Nat.mul_le_mul_left _ (totUpper K b _ g))

theorem mapNd {L : List V} (d : L.Nodup) (f : V → W)
    (h : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun a b e w => e (h _ a _ b w)) d

theorem bijCount {L : List V} {K : List W} (d : L.Nodup) (e : K.Nodup) (f : V → W)
    (inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (onto : ∀ y, y ∈ K ↔ ∃ x ∈ L, f x = y) : K.length = L.length := by
  have h : ∀ y, y ∈ K ↔ y ∈ L.map f := fun y => (onto y).trans List.mem_map.symm
  rw [← List.length_map (f := f) (as := L)]
  exact Nat.le_antisymm (e.length_le_of_subset fun i hi => (h i).mp hi)
    ((mapNd d f inj).length_le_of_subset fun i hi => (h i).mpr hi)

def write (x : V) (y : W) (f : V → W) (i : V) := if i = x then y else f i

def charts (z : W) (C : List W) : List V → List (V → W)
 | [] => [fun _ => z]
 | x::L => C.flatMap fun y => (charts z C L).map (write x y)

theorem chartLength (z : W) (C : List W) (L : List V) :
    (charts z C L).length = C.length^L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [charts,List.length_flatMap,List.length_cons,Nat.pow_succ,Nat.mul_comm,← ih]
    clear ih
    generalize charts z C L = K
    induction C with
    | nil => simp
    | cons y C ih =>
      rw [List.map_cons,List.sum_cons,List.length_map,List.length_cons,Nat.succ_mul,ih,Nat.add_comm]

theorem chartsMem {z : W} {C : List W} {L : List V} (d : L.Nodup) (f : V → W) :
    f ∈ charts z C L ↔ (∀ i ∈ L, f i ∈ C) ∧ ∀ i, i ∉ L → f i = z := by
  induction L generalizing f with
  | nil =>
    simp only [charts,List.mem_singleton,List.not_mem_nil,forall_const,not_false_eq_true,
      false_implies]
    exact ⟨fun h => ⟨fun _ => trivial, fun i => congrFun h i⟩,fun h => funext h.2⟩
  | cons x L ih =>
    obtain ⟨hx,d⟩ := List.nodup_cons.mp d
    rw [charts,List.mem_flatMap]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      obtain ⟨h1,h2⟩ := (ih d g).mp hg
      simp only [write,List.mem_cons]
      constructor
      · intro i hi
        by_cases h : i=x
        · rw [if_pos h]; exact hy
        · rw [if_neg h]; exact h1 i (hi.resolve_left h)
      · intro i hi
        rw [if_neg (fun h => hi (.inl h))]
        exact h2 i (fun h => hi (.inr h))
    · rintro ⟨h1,h2⟩
      refine ⟨f x,h1 x List.mem_cons_self,List.mem_map.mpr ⟨write x z f,?_,?_⟩⟩
      · apply (ih d _).mpr
        constructor
        · intro i hi
          have e : i ≠ x := fun e => hx (e ▸ hi)
          simp only [write,if_neg e]
          exact h1 i (List.mem_cons_of_mem x hi)
        · intro i hi
          unfold write
          split
          · rfl
          · exact h2 i (by simp only [List.mem_cons]; grind)
      · funext i; unfold write; split <;> grind

theorem blockNd {L : List V} (d : L.Nodup) (f : V → List W)
    (h : ∀ i ∈ L, (f i).Nodup)
    (p : ∀ i ∈ L, ∀ j ∈ L, ∀ w ∈ f i, w ∈ f j → i = j) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x L ih =>
    obtain ⟨hx,d⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨h x List.mem_cons_self,ih d (fun i hi => h i (List.mem_cons_of_mem x hi))
      (fun i hi j hj => p i (List.mem_cons_of_mem x hi) j (List.mem_cons_of_mem x hj)),?_⟩
    rintro v hv w hw rfl
    obtain ⟨y,hy,hv'⟩ := List.mem_flatMap.mp hw
    have e := p x List.mem_cons_self y (List.mem_cons_of_mem _ hy) _ hv hv'
    exact hx (e.symm ▸ hy)

theorem chartsNd (z : W) {C : List W} {L : List V} (e : C.Nodup) (d : L.Nodup) :
    (charts z C L).Nodup := by
  induction L with
  | nil => simp [charts]
  | cons x L ih =>
    obtain ⟨hx,d⟩ := List.nodup_cons.mp d
    rw [charts]
    apply blockNd e
    · intro y _
      apply mapNd (ih d)
      intro u hu v hv huv
      have ha := ((chartsMem d u).mp hu).2 x hx
      have hb := ((chartsMem d v).mp hv).2 x hx
      funext i
      have t := congrFun huv i
      by_cases r : i = x
      · rw [r,ha,hb]
      · simpa [write,r] using t
    · intro i _ j _ v hi hj
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨w,_,hw⟩ := List.mem_map.mp hj
      simpa [write] using congrFun hw.symm x

def colors (L : List V) := charts False [False,True] L

theorem colorNd {L : List V} (d : L.Nodup) : (colors L).Nodup :=
  chartsNd _ (by simp) d

theorem colorLength (L : List V) : (colors L).length = 2^L.length :=
  chartLength _ _ _

theorem colorMem {L : List V} (d : L.Nodup) (A : V → Prop) :
    A ∈ colors L ↔ ∀ i, A i → i ∈ L := by
  rw [colors,chartsMem d]
  simp only [List.mem_cons,List.not_mem_nil]
  grind

structure Frame (V : Type) where
  v : List V
  nd : v.Nodup
  all : ∀ i, i ∈ v

namespace Frame

variable (F : Frame V)

abbrev sets := colors F.v
abbrev rels := charts (fun _ => False) F.sets F.v
theorem setMem (A : V → Prop) : A ∈ F.sets :=
  (colorMem F.nd A).mpr fun i _ => F.all i
theorem relMem (G : V → V → Prop) : G ∈ F.rels :=
  (chartsMem F.nd G).mpr ⟨fun _ _ => F.setMem _,fun i hi => (hi (F.all i)).elim⟩
theorem setNd : F.sets.Nodup := colorNd F.nd
theorem relNd : F.rels.Nodup := chartsNd _ F.setNd F.nd

abbrev wt (A : V → Prop) := card F.v A
def neg (A : V → Prop) := fun i => ¬ A i
theorem wtComp (A : V → Prop) : F.wt A + F.wt (neg A) = F.v.length := cAdd _ _

def cut (A : V → Prop) (G : V → V → Prop) : Prop :=
  (∀ i j, G i j → G j i) ∧ ∀ i j, G i j → A i ≠ A j

theorem flip {A : V → Prop} {G : V → V → Prop} (h : cut A G) :
    cut (neg A) G := by
  refine ⟨h.1,fun i j e => ?_⟩
  have := h.2 i j e
  unfold neg
  grind

def encode (A : V → Prop) (G : V → V → Prop) := fun j i => A i ∧ ¬ A j ∧ G i j
def decode (M : V → V → Prop) := fun i j => M j i ∨ M i j

theorem recCut {A : V → Prop} {G : V → V → Prop} (h : cut A G) :
    decode (encode A G) = G := by
  funext i j
  obtain ⟨s,t⟩ := h
  unfold decode encode
  grind

theorem recCol {A : V → Prop} {M : V → V → Prop}
    (h : ∀ i j, M j i → A i ∧ ¬ A j) :
    cut A (decode M) ∧ encode A (decode M) = M := by
  constructor
  · unfold cut decode; grind
  · funext i j; unfold encode decode; grind

def vertical (A : V → Prop) (C : List (V → Prop)) :=
  charts (fun _ => False) C (sel F.v (neg A))

theorem support (A : V → Prop) {C : List (V → Prop)}
    (hc : ∀ Q ∈ C, ∀ i, Q i → A i) {M : V → V → Prop} (hm : M ∈ F.vertical A C) :
    ∀ i j, M j i → A i ∧ ¬ A j := by
  obtain ⟨a,b⟩ := (chartsMem (selNd F.nd _) M).mp hm
  intro i j he
  by_cases h : A j
  · rw [b j (fun hh => (memSel.mp hh).2 h)] at he
    contradiction
  · exact ⟨hc _ (a j (memSel.mpr ⟨F.all j,h⟩)) i he,h⟩

def family (A : V → Prop) (C : List (V → Prop)) (G : V → V → Prop) :=
  cut A G ∧ ∀ j, ¬ A j → encode A G j ∈ C

theorem familySize (A : V → Prop) {C : List (V → Prop)} (d : C.Nodup)
    (hc : ∀ Q ∈ C, ∀ i, Q i → A i) :
    card F.rels (family A C) = C.length^F.wt (neg A) := by
  have nd := selNd F.nd (neg A)
  have m : (F.vertical A C).length = C.length^F.wt (neg A) := chartLength _ _ _
  rw [← m]
  apply bijCount (chartsNd _ d nd) (selNd F.relNd (family A C)) decode
  · intro M hm N hn e
    have h1 := (recCol (F.support A hc hm)).2
    have h2 := (recCol (F.support A hc hn)).2
    rw [← h1,e,h2]
  · intro G
    rw [memSel]
    constructor
    · rintro ⟨_,a,b⟩
      refine ⟨encode A G,(chartsMem nd _).mpr ⟨?_,?_⟩,recCut a⟩
      · intro j hj; exact b j (memSel.mp hj).2
      · intro j hj
        have h : ¬ ¬ A j := fun e => hj (memSel.mpr ⟨F.all j,e⟩)
        funext i
        unfold encode
        grind
    · rintro ⟨M,hm,rfl⟩
      obtain ⟨a,b⟩ := recCol (F.support A hc hm)
      refine ⟨F.relMem _,a,fun j hj => ?_⟩
      rw [b]
      exact ((chartsMem nd _).mp hm).1 j (memSel.mpr ⟨F.all j,hj⟩)

def cols (A : V → Prop) := colors (sel F.v A)

theorem colMem (A Q : V → Prop) : Q ∈ F.cols A ↔ ∀ i, Q i → A i := by
  rw [cols,colorMem (selNd F.nd _)]
  exact ⟨fun h i hi => (memSel.mp (h i hi)).2,fun h i hi => memSel.mpr ⟨F.all _,h i hi⟩⟩

theorem total (A : V → Prop) :
    card F.rels (cut A) = 2^(F.wt A * F.wt (neg A)) := by
  have e : cut A = family A (F.cols A) := by
    funext G
    exact propext ⟨fun h => ⟨h,fun _ _ => (F.colMem A _).mpr (fun _ hi => hi.1)⟩,And.left⟩
  rw [e, F.familySize A (C := F.cols A) (colorNd (selNd F.nd _)) (fun Q h => (F.colMem A Q).mp h),
    cols,colorLength,Nat.pow_mul]
  rfl


private theorem rate (k : Nat) (hk : 28 ≤ k) : 15000 * (k+6) * 5^k ≤ 8^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 28 ≤ k
    · rw [Nat.pow_succ,Nat.pow_succ]
      apply Nat.le_trans _ (Nat.mul_le_mul_right 8 (ih h))
      rw [← Nat.mul_assoc, Nat.mul_right_comm _ (5^k) 5, Nat.mul_right_comm _ (5^k) 8]
      exact Nat.mul_le_mul_right _ (by omega)
    · have : k = 27 := by omega
      subst k
      decide

private theorem price {a b c : Nat} (ha : a ≤ b+6) (hb : 28 ≤ b) (hc : 8*c ≤ 5*2^a) :
    15000 * a * c^b ≤ 2^(a*b) := by
  apply Nat.le_of_mul_le_mul_left (c := 8^b) _ (Nat.pow_pos (by decide))
  calc
    _ = 15000 * a * (8 * c)^b := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 15000 * (b+6) * (5 * 2^a)^b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hc _)
    _ ≤ _ := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (rate b hb)

theorem shrink (A : V → Prop) {x : V} (hx : A x) :
    F.wt (fun i => A i ∧ i ≠ x)+1 = F.wt A := cDelete F.nd (F.all x) hx

-- Forbid having x together with either y or z in a column.
def avoid (A : V → Prop) (x y z : V) :=
  sel (F.cols A) (fun Q => ¬ (Q x ∧ (Q y ∨ Q z)))

theorem avoidBound {A : V → Prop} {x y z : V} (hx : A x) (hy : A y) (hz : A z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    8*(F.avoid A x y z).length ≤ 5*2^(F.wt A) := by
  let R := fun i => A i ∧ i ≠ x
  let S := fun i => R i ∧ i ≠ y
  let T := fun i => S i ∧ i ≠ z
  let put := fun (P : V → Prop) i => P i ∨ i = x
  have cover : F.avoid A x y z ⊆ F.cols R ++ (F.cols T).map put := by
    intro P h
    obtain ⟨p,b⟩ := memSel.mp h
    have a := (F.colMem A P).mp p
    rw [List.mem_append]
    by_cases e : P x
    · right
      refine List.mem_map.mpr ⟨fun i => P i ∧ i ≠ x,(F.colMem T _).mpr ?_,?_⟩
      · intro i hi
        unfold T S R
        grind
      · funext i; unfold put; grind
    · left
      apply (F.colMem R P).mpr
      intro i hi; unfold R; grind
  have d : (F.avoid A x y z).Nodup := selNd (colorNd (selNd F.nd _)) _
  have c := d.length_le_of_subset cover
  have len (X : V → Prop) : (F.cols X).length = 2^F.wt X := colorLength _
  rw [List.length_append,List.length_map,len,len] at c
  have a : F.wt R+1 = F.wt A := F.shrink _ hx
  have b : F.wt S+1 = F.wt R := F.shrink R ⟨hy,Ne.symm xy⟩
  have g : F.wt T+1 = F.wt S := F.shrink S ⟨⟨hz,Ne.symm xz⟩,Ne.symm yz⟩
  rw [← a,← b,← g,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  rw [← b,← g,Nat.pow_succ,Nat.pow_succ] at c
  omega

private theorem agree {V : Type} {A D : V → Prop} (hp : ∃ i, D i)
    (hs : ¬ ∀ i, ¬ A i → D i)
    (ha : ¬ ∃ i, A i ∧ ∃ j, A j ∧ D i ≠ D j)
    (hb : ¬ ∃ i, ¬ A i ∧ ∃ j, ¬ A j ∧ D i ≠ D j) :
    ∀ i, D i ↔ A i := by
  grind

def conflict (A : V → Prop) (G : V → V → Prop) :=
  ∃ D, cut D G ∧ ∃ i, A i ∧ ∃ j, A j ∧ D i ≠ D j

def bad (A : V → Prop) (G : V → V → Prop) := cut A G ∧ conflict A G


def left (u v i : V) := if i = u then v else u
def right (u v w i : V) := if i = u ∨ i = v then w else v

theorem twice {A D : V → Prop} (h : ∃ i, A i ∧ ∃ j, A j ∧ D i ≠ D j)
    {u v w : V} (hu : A u) (hv : A v) (hw : A w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    ∃ i, A i ∧ D i ≠ D (left u v i) ∧ D i ≠ D (right u v w i) := by
  by_cases a : D u = D v
  · by_cases b : D u = D w
    · obtain ⟨x,hx,y,hy,e⟩ := h
      have t : ∃ i, A i ∧ D i ≠ D u := by grind
      obtain ⟨i,hi,ne⟩ := t
      refine ⟨i,hi,?_⟩
      unfold left right
      grind
    · exact ⟨w,hw,by unfold left right; grind⟩
  · by_cases b : D v = D w
    · exact ⟨u,hu,by unfold left right; grind⟩
    · exact ⟨v,hv,by unfold left right; grind⟩
theorem badBound (A : V → Prop) (h : 3 ≤ F.wt A)
    (ha : F.wt A ≤ F.wt (neg A)+6) (hb : 28 ≤ F.wt (neg A)) :
    15000 * card F.rels (bad A) ≤ 2^(F.wt A * F.wt (neg A)) := by
  obtain ⟨u,_,hu⟩ := cEx (show 0 < F.wt A by omega)
  have d1 := F.shrink A hu
  obtain ⟨v,_,hv,vu⟩ := cEx (show 0 < F.wt (fun i => A i ∧ i ≠ u) by omega)
  have d2 := F.shrink (fun i => A i ∧ i ≠ u) (show A v ∧ v ≠ u from ⟨hv,vu⟩)
  obtain ⟨w,_,⟨hw,wu⟩,wv⟩ := cEx (show 0 < F.wt (fun i => (A i ∧ i ≠ u) ∧ i ≠ v) by omega)
  let K := sel F.v A
  let r := fun x => family A (F.avoid A x (left u v x) (right u v w x))
  have upper : ∀ x ∈ K, 15000 * F.wt A * card F.rels (r x) ≤ 2^(F.wt A * F.wt (neg A)) := by
    intro x hx
    have d : (F.avoid A x (left u v x) (right u v w x)).Nodup := selNd (colorNd (selNd F.nd _)) _
    have hc : ∀ Q ∈ F.avoid A x (left u v x) (right u v w x), ∀ i, Q i → A i :=
      fun Q hQ => (F.colMem A Q).mp (memSel.mp hQ).1
    unfold r
    rw [F.familySize A d hc]
    refine price ha hb (F.avoidBound (memSel.mp hx).2 ?_ ?_ ?_ ?_ ?_)
    all_goals grind [left,right]
  have hit : card F.rels (bad A) ≤ tot K (fun i => card F.rels (r i)) := by
    rw [exchange,← totalCard]
    have each : ∀ G ∈ F.rels, (if bad A G then 1 else 0) ≤ card K (fun i => r i G) := by
      intro G _
      split
      · rename_i hG
        obtain ⟨hg,D,hd,hm⟩ := hG
        obtain ⟨i,hi,y,z⟩ := twice hm hu hv hw (Ne.symm vu) (Ne.symm wu) (Ne.symm wv)
        have hi' : i ∈ K := memSel.mpr ⟨F.all i,hi⟩
        have g : r i G := by
          refine ⟨hg,fun j _ => memSel.mpr ⟨(F.colMem A _).mpr (fun _ h => h.1),?_⟩⟩
          rintro ⟨hi,h⟩
          have a := hd.2 i j hi.2.2
          rcases h with h | h
          · have b := hd.2 (left u v i) j h.2.2
            grind
          · have b := hd.2 (right u v w i) j h.2.2
            grind
        exact List.length_pos_of_mem (memSel.mpr ⟨hi',g⟩)
      · exact Nat.zero_le _
    generalize F.rels = L at *
    clear upper
    induction L with
    | nil => exact Nat.le_refl _
    | cons x L ih =>
      rw [totCons,totCons]
      exact Nat.add_le_add (each x List.mem_cons_self) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))
  have z := totUpper K _ _ upper
  rw [totMul] at z
  have y := Nat.le_trans (Nat.mul_le_mul_left _ hit) z
  rw [Nat.mul_comm 15000 (F.wt A),Nat.mul_assoc] at y
  exact Nat.le_of_mul_le_mul_left y (by omega)

def special (A : V → Prop) (G : V → V → Prop) :=
  cut A G ∧ ¬ conflict A G ∧ ¬ conflict (neg A) G

theorem uniqueSide {A D : V → Prop} {G : V → V → Prop} (s : special A G)
    (d : cut D G) (hp : 0 < F.wt D) (hs : F.wt D < F.wt (neg A)) : D = A := by
  obtain ⟨x,_,hx⟩ := cEx hp
  apply funext
  intro i
  apply propext
  exact agree ⟨x,hx⟩ (fun h => Nat.not_le_of_lt hs (cSub fun i _ => h i))
    (fun h => s.2.1 ⟨D,d,h⟩) (fun h => s.2.2 ⟨D,d,h⟩) i

theorem pay (A : V → Prop) :
    card F.rels (cut A) ≤ card F.rels (special A) +
      card F.rels (bad A) + card F.rels (bad (neg A)) := by
  generalize F.rels = L
  induction L with
  | nil => exact Nat.le_refl _
  | cons G L ih =>
    rw [cCons,cCons,cCons,cCons]
    have e : cut A G → special A G ∨ bad A G ∨ bad (neg A) G := by
      intro h
      have h' := flip h
      unfold special bad
      grind
    grind

theorem many {n : Nat} (hn : 30 ≤ n) (hv : F.v.length = 2*n)
    {k : Nat} (hk : n-3 ≤ k) (hu : k ≤ n) (h0 : 28 ≤ k)
    (A : V → Prop) (ha : F.wt A = k) :
    7499 * 2^(k*(2*n-k)) ≤ 7500 * card F.rels (special A) := by
  have h := F.wtComp A
  have c : F.wt (neg A) = 2*n-k := by omega
  have e : neg (neg A) = A := by funext i; unfold neg; grind
  have a := F.badBound A (by omega) (by omega) (by omega)
  have b := F.badBound (neg A) (by omega) (by rw [e]; omega) (by rw [e]; omega)
  have p := F.pay A
  rw [e,Nat.mul_comm (F.wt (neg A))] at b
  rw [F.total] at p
  rw [ha,c] at a b p
  omega


def layer (n : Nat) := sel F.sets (fun A => F.wt A = n)

theorem inLayer {n : Nat} {A : V → Prop} : A ∈ F.layer n ↔ F.wt A = n :=
  ⟨fun h => (memSel.mp h).2,fun h => memSel.mpr ⟨F.setMem _,h⟩⟩

theorem layerNd (n : Nat) : (F.layer n).Nodup := selNd F.setNd _

def erase (A : V → Prop) (x : V) := fun i => A i ∧ i ≠ x
def add (D : V → Prop) (x : V) := fun i => D i ∨ i = x
def incident (A D : V → Prop) := ∃ x, A x ∧ erase A x = D

theorem incidentIff {A D : V → Prop} :
    incident A D ↔ ∃ x, ¬ D x ∧ add D x = A := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x,fun h => h.2 rfl,?_⟩
    funext i; unfold add erase; grind
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x,.inr rfl,?_⟩
    funext i; unfold add erase; grind

theorem down {n : Nat} {A : V → Prop} (ha : F.wt A = n) :
    card (F.layer (n-1)) (incident A) = n := by
  calc
    _ = (sel F.v A).length := by
      apply bijCount (selNd F.nd A) (selNd (F.layerNd (n-1)) (incident A)) (erase A)
      · intro x hx y hy e
        have z := congrFun e x
        have a := (memSel.mp hx).2
        unfold erase at z
        grind
      · intro D
        rw [memSel,F.inLayer]
        constructor
        · rintro ⟨_,x,hx,e⟩
          exact ⟨x,memSel.mpr ⟨F.all _,hx⟩,e⟩
        · rintro ⟨x,hx,rfl⟩
          have ax := (memSel.mp hx).2
          have a : F.wt (erase A x)+1 = F.wt A := cDelete F.nd (F.all x) ax
          exact ⟨by omega,x,ax,rfl⟩
    _ = n := ha

theorem up {k n : Nat} (hn : 0 < k) (hv : F.v.length = 2*n)
    {D : V → Prop} (hd : F.wt D = k-1) :
    card (F.layer k) (fun A => incident A D) = 2*n-(k-1) := by
  calc
    _ = (sel F.v (neg D)).length := by
      apply bijCount (selNd F.nd (neg D)) (selNd (F.layerNd k) _) (add D)
      · intro x hx y hy e
        have z := congrFun e x
        have a : ¬ D x := (memSel.mp hx).2
        unfold add at z
        grind
      · intro A
        rw [memSel,F.inLayer,incidentIff]
        constructor
        · rintro ⟨_,x,hx,e⟩
          exact ⟨x,memSel.mpr ⟨F.all _,hx⟩,e⟩
        · rintro ⟨x,hx,rfl⟩
          have dx : ¬ D x := (memSel.mp hx).2
          have e : erase (add D x) x = D := by funext i; unfold add erase; grind
          have a : F.wt (erase (add D x) x)+1 = F.wt (add D x) :=
            cDelete F.nd (F.all x) (show add D x x from .inr rfl)
          rw [e] at a
          exact ⟨by omega,x,dx,rfl⟩
    _ = 2*n-(k-1) := by change F.wt (neg D) = 2*n-(k-1); have := F.wtComp D; omega

def isBalanced (n : Nat) (G : V → V → Prop) := ∃ A, F.wt A = n ∧ cut A G
def isBipartite (G : V → V → Prop) := ∃ A, cut A G

def B (n : Nat) := sel F.rels (F.isBalanced n)
def U (n : Nat) := sel F.rels (fun G => isBipartite G ∧ ¬ F.isBalanced n G)

theorem bal {n : Nat} (hn : 0 < n) (hv : F.v.length = 2*n) :
    (F.B n).length*2 ≤ (F.layer n).length * 2^(n*n) := by
  have low : ∀ G ∈ F.B n, 2 ≤ 1*card (F.layer n) (fun A => cut A G) := by
    intro G hG
    obtain ⟨A,ha,h⟩ := (memSel.mp hG).2
    have wt := F.wtComp A
    have hc : F.wt (neg A) = n := by omega
    have ne : A ≠ neg A := by
      obtain ⟨x,_,hx⟩ := cEx (show 0 < F.wt A from ha.symm ▸ hn)
      intro e
      have z : ¬ A x := Eq.mp (congrFun e x) hx
      exact z hx
    rw [Nat.one_mul]
    have d : [A,neg A].Nodup := by simp [ne]
    apply d.length_le_of_subset
    intro D hD
    simp only [List.mem_cons,List.not_mem_nil] at hD
    rcases hD with rfl | rfl | e
    · exact memSel.mpr ⟨F.inLayer.mpr ha,h⟩
    · exact memSel.mpr ⟨F.inLayer.mpr hc,flip h⟩
    · contradiction
  have high : ∀ A ∈ F.layer n, card (F.B n) (cut A) ≤ 2^(n*n) := by
    intro A hA
    have a := F.inLayer.mp hA
    have c := F.wtComp A
    have t := F.total A
    rw [a,show F.wt (neg A) = n by omega] at t
    rw [← t]
    apply (selNd (selNd F.relNd (F.isBalanced n)) (cut A)).length_le_of_subset
    intro G hg
    exact memSel.mpr ⟨F.relMem _,(memSel.mp hg).2⟩
  have g := doubleBound (F.B n) (F.layer n) (fun G A => cut A G) 2 (2^(n*n)) 1 low high
  rwa [Nat.one_mul] at g



def mass (n k : Nat) := tot (F.U n) (fun G => card (F.layer k) (fun A => special A G))

theorem massLower {n : Nat} (hn : 31 ≤ n) (hv : F.v.length = 2*n)
    {k : Nat} (hk : n-3 ≤ k) (hu : k < n) :
    (F.layer k).length * (7499*2^(k*(2*n-k))) ≤ 7500*(F.mass n k) := by
  have low : ∀ A ∈ F.layer k, 7499*2^(k*(2*n-k)) ≤ 7500*card (F.U n) (special A) := by
    intro A hA
    have a := F.inLayer.mp hA
    have c := F.wtComp A
    apply Nat.le_trans (F.many (by omega) hv hk (by omega) (by omega) A a)
    apply Nat.mul_le_mul_left
    apply (selNd F.relNd (special A)).length_le_of_subset
    intro G hG
    have s := (memSel.mp hG).2
    refine memSel.mpr ⟨memSel.mpr ⟨F.relMem _,⟨A,s.1⟩,?_⟩,s⟩
    rintro ⟨D,hd,d⟩
    rw [F.uniqueSide s d (by omega) (by omega)] at hd
    omega
  have g := totLower (F.layer k) _ _ low
  rw [totMul,exchange] at g
  exact g

theorem cAppend (L K : List V) (P : V → Prop) :
    card (L++K) P = card L P + card K P := by simp [card,sel]

theorem massUpper {n : Nat} (hn : 31 ≤ n) (hv : F.v.length = 2*n) :
    F.mass n (n-1) + F.mass n (n-2) + F.mass n (n-3) ≤ (F.U n).length := by
  let K := (F.layer (n-1) ++ F.layer (n-2)) ++ F.layer (n-3)
  have d : K.Nodup := by
    unfold K
    rw [List.nodup_append,List.nodup_append]
    refine ⟨⟨F.layerNd _,F.layerNd _,?_⟩,F.layerNd _,?_⟩
    · intro A ha B hb e
      subst B
      rw [F.inLayer] at ha hb
      omega
    · intro A ha B hb e
      subst B
      rw [List.mem_append,F.inLayer,F.inLayer] at ha
      rw [F.inLayer] at hb
      omega
  have u : ∀ G ∈ F.U n, card K (fun A => special A G) ≤ 1 := by
    intro G _
    apply cOne d
    intro A hA s D hD t
    simp only [K,List.mem_append,F.inLayer] at hA hD
    have c := F.wtComp A
    exact (F.uniqueSide s t.1 (by omega) (by omega)).symm
  have t := totUpper (F.U n) 1 _ u
  simp only [K,cAppend,totAdd,Nat.mul_one] at t
  exact t

-- Deleting one vertex gives k * N_k = (2n-k+1) * N_{k-1}.
theorem adjacent {n k : Nat} (hp : 0 < k) (hv : F.v.length = 2*n) :
    (F.layer k).length*k = (F.layer (k-1)).length*(2*n-(k-1)) := by
  have d : ∀ A ∈ F.layer k, card (F.layer (k-1)) (incident A) = k :=
    fun _ ha => F.down (F.inLayer.mp ha)
  have u : ∀ D ∈ F.layer (k-1), card (F.layer k) (fun A => incident A D) = 2*n-(k-1) :=
    fun _ hd => F.up hp hv (F.inLayer.mp hd)
  have a := doubleBound (F.layer k) (F.layer (k-1)) incident k (2*n-(k-1)) 1
    (fun i hi => by rw [Nat.one_mul,d i hi]; exact Nat.le_refl _)
    (fun j hj => Nat.le_of_eq (u j hj))
  have b := doubleBound (F.layer (k-1)) (F.layer k) (fun D A => incident A D) (2*n-(k-1)) k 1
    (fun i hi => by rw [Nat.one_mul,u i hi]; exact Nat.le_refl _)
    (fun j hj => Nat.le_of_eq (d j hj))
  rw [Nat.one_mul] at a b
  exact Nat.le_antisymm a b

theorem subEq {A D : V → Prop} (sub : ∀ i, A i → D i)
    (h : F.wt A = F.wt D) : A = D := by
  funext i
  apply propext
  refine ⟨sub i,fun z => ?_⟩
  apply Classical.byContradiction
  intro e
  have a := F.shrink D z
  have b : F.wt A ≤ F.wt (fun x => D x ∧ x ≠ i) :=
    cSub fun x _ hx => ⟨sub x hx,fun w => e (w ▸ hx)⟩
  omega

theorem pairSide {A D : V → Prop} {G : V → V → Prop} (s : special A G)
    (d : cut D G) (hp : 0 < F.wt D) (hs : F.wt D = F.wt (neg A)) :
    D = A ∨ D = neg A := by
  by_cases w : ∀ i, neg A i → D i
  · exact .inr (F.subEq w hs.symm).symm
  obtain ⟨x,_,hx⟩ := cEx hp
  left
  apply funext
  intro i
  apply propext
  exact agree ⟨x,hx⟩ w (fun h => s.2.1 ⟨D,d,h⟩) (fun h => s.2.2 ⟨D,d,h⟩) i

theorem balancedLower (hv : F.v.length = 60) :
    (F.layer 30).length * (7499*2^(30*(2*30-30))) ≤ 7500*((F.B 30).length*2) := by
  apply doubleBound _ _ special
  · intro A hA
    have a := F.inLayer.mp hA
    apply Nat.le_trans (F.many (n := 30) (by decide) hv (k := 30) (by decide) (by decide) (by decide) A a)
    apply Nat.mul_le_mul_left
    apply (selNd F.relNd (special A)).length_le_of_subset
    intro G hg
    have s := (memSel.mp hg).2
    exact memSel.mpr ⟨memSel.mpr ⟨F.relMem _,A,a,s.1⟩,s⟩
  · intro G _
    by_cases ex : 0 < card (F.layer 30) (fun A => special A G)
    · obtain ⟨A,hA,s⟩ := cEx ex
      have a := F.inLayer.mp hA
      have c := F.wtComp A
      show (sel (F.layer 30) (fun D => special D G)).length ≤ [A,neg A].length
      apply (selNd (F.layerNd _) _).length_le_of_subset
      intro D hd
      obtain ⟨hD,t⟩ := memSel.mp hd
      have b := F.inLayer.mp hD
      have e := F.pairSide s (D := D) t.1 (by omega) (by omega)
      simp only [List.mem_cons,List.not_mem_nil]
      grind
    · omega

def bin : Nat → Nat
  | 0 => 1
  | k+1 => bin k * (60-k) / (k+1)

def volume : Nat → Nat
  | 0 => 0
  | k+1 => volume k + bin k * 2^(k*(60-k))

-- All arithmetic is reduced by the kernel, including the exact divisions.
theorem numerical :
    15000*1201*volume 30 < 1299*(bin 30*(7499*2^(30*(2*30-30)))) := by decide +kernel

theorem zeroSide (A : V → Prop) (h : F.wt A = 0) : A = fun _ => False := by
  funext i
  apply propext
  refine ⟨fun hi => ?_,False.elim⟩
  have := F.shrink A hi
  omega

theorem layerSize (hv : F.v.length = 60) (k : Nat) : (F.layer k).length = bin k := by
  induction k with
  | zero =>
    have h : (F.layer 0).length ≤ 1 := by
      apply cOne F.setNd
      intro A _ ha D _ hd
      exact (F.zeroSide A ha).trans (F.zeroSide D hd).symm
    have m : (fun _ => False) ∈ F.layer 0 := by
      apply F.inLayer.mpr
      simp [wt,card,sel]
    have := List.length_pos_of_mem m
    rw [bin]; omega
  | succ k ih =>
    have r := F.adjacent (n := 30) (k := k+1) (by omega) hv
    rw [Nat.add_sub_cancel,ih] at r
    rw [bin]
    exact (Nat.div_eq_of_eq_mul_left (Nat.succ_pos _) r.symm).symm

theorem sumSmall (hv : F.v.length = 60) (k : Nat) :
    tot (sel F.sets (fun A => F.wt A < k)) (fun A => card F.rels (cut A)) = volume k := by
  induction k with
  | zero =>
    have e : sel F.sets (fun A => F.wt A < 0) = [] := by
      exact List.eq_nil_iff_forall_not_mem.mpr fun _ h => Nat.not_lt_zero _ (memSel.mp h).2
    rw [e]; rfl
  | succ k ih =>
    let g := fun A => card F.rels (cut A)
    have step (L : List (V → Prop)) :
        tot (sel L (fun A => F.wt A < k+1)) g =
        tot (sel L (fun A => F.wt A < k)) g +
          (sel L (fun A => F.wt A = k)).length * 2^(k*(60-k)) := by
      induction L with
      | nil => simp [tot,sel]
      | cons A L a =>
        have c := F.wtComp A
        by_cases t : F.wt A < k
        · have e : F.wt A ≠ k := by omega
          have p : F.wt A < k+1 := by omega
          simp only [sel,List.filter_cons,decide_eq_true_eq,t,p,e,if_true,if_false,totCons] at a ⊢
          omega
        · by_cases e : F.wt A = k
          · have w : g A = 2^(k*(60-k)) := by
              unfold g
              rw [F.total,e,show F.wt (neg A) = 60-k by omega]
            simp only [sel,List.filter_cons,decide_eq_true_eq,e,Nat.lt_succ_self,Nat.lt_irrefl,if_true,if_false,
              List.length_cons,totCons,Nat.succ_mul,w] at a ⊢
            omega
          · have p : ¬ F.wt A < k+1 := by omega
            simp only [sel,List.filter_cons,decide_eq_true_eq,t,p,e,if_false] at a ⊢
            exact a
    have r := step F.sets
    change tot _ g = tot _ g + (F.layer k).length * 2^(k*(60-k)) at r
    rw [F.layerSize hv] at r
    rw [volume,← ih]
    exact r

theorem totMono (L : List V) (f g : V → Nat) (h : ∀ i ∈ L, f i ≤ g i) :
    tot L f ≤ tot L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    rw [totCons,totCons]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem unbalancedUpper (hv : F.v.length = 60) :
    (F.U 30).length ≤ volume 30 := by
  let K := sel F.sets (fun A => F.wt A < 30)
  have low : ∀ G ∈ F.U 30, 1 ≤ card K (fun A => cut A G) := by
    intro G hg
    obtain ⟨⟨A,h⟩,b⟩ := (memSel.mp hg).2
    have c := F.wtComp A
    have ne : F.wt A ≠ 30 := fun e => b ⟨A,e,h⟩
    by_cases a : F.wt A < 30
    · exact List.length_pos_of_mem (memSel.mpr
        ⟨show A ∈ K from memSel.mpr ⟨F.setMem _,a⟩,h⟩)
    · exact List.length_pos_of_mem (memSel.mpr
        ⟨show neg A ∈ K from memSel.mpr ⟨F.setMem _,by omega⟩,flip h⟩)
  have t := totLower (F.U 30) 1 (fun G => card K (fun A => cut A G)) low
  rw [Nat.mul_one,exchange] at t
  apply Nat.le_trans t
  rw [← F.sumSmall hv 30]
  apply totMono
  intro A _
  apply (selNd (selNd F.relNd _) (cut A)).length_le_of_subset
  intro G hg
  exact memSel.mpr ⟨F.relMem _,(memSel.mp hg).2⟩

private theorem combineLower {b u t a z : Nat}
    (h : a ≤ 7500*(b*2)) (g : u ≤ z) (r : 15000*1201*z < 1299*a)
    (p : t ≤ b+u) : 1201*t < 2500*b := by omega

theorem lower30 (hv : F.v.length = 60) :
    1201*card F.rels isBipartite < 2500*card F.rels (F.isBalanced 30) := by
  have a := F.balancedLower hv
  rw [F.layerSize hv] at a
  apply combineLower a (F.unbalancedUpper hv) numerical
  clear a
  change card F.rels isBipartite ≤ card F.rels (F.isBalanced 30) +
    card F.rels (fun G => isBipartite G ∧ ¬ F.isBalanced 30 G)
  generalize F.rels = L
  induction L with
  | nil => exact Nat.le_refl _
  | cons G L ih =>
    rw [cCons,cCons,cCons]
    grind

private theorem ratioFloor {p q m j k : Nat} (hm : 0 < m) (hk : k ≤ m)
    (rel : p*m = q*(m+j)) : p*k ≤ q*(k+j) := by
  apply Nat.le_of_mul_le_mul_right (c := m) _ hm
  rw [Nat.mul_right_comm p,rel,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm m]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _

private theorem gapSquare (n i : Nat) (hi : i ≤ n) :
    (n-i)*(2*n-(n-i)) + i*i = n*n := by
  have e : 2*n-(n-i) = n+i := by omega
  rw [e]
  have h := Nat.sub_add_cancel hi
  generalize n-i = d at *
  rw [← h]
  grind

private theorem finalCount {n p q r s b u v w x t : Nat} (hn : 31 ≤ n)
    (pq : p*n = q*(n+1)) (qr : q*(n-1) = r*(n+2)) (rs : r*(n-2) = s*(n+3))
    (hb : b*2 ≤ p*2^(n*n))
    (hu : q*(7499*2^((n-1)*(2*n-(n-1)))) ≤ 7500*u)
    (hv : r*(7499*2^((n-2)*(2*n-(n-2)))) ≤ 7500*v)
    (hw : s*(7499*2^((n-3)*(2*n-(n-3)))) ≤ 7500*w)
    (hx : u+v+w ≤ x) (ht : b+x ≤ t) : 2500*b ≤ 1201*t := by
  have l₁ := ratioFloor (k := 31) (by omega) hn pq
  rw [show n+2 = n-1+3 by omega] at qr
  rw [show n+3 = n-2+5 by omega] at rs
  have l₂ := ratioFloor (k := 30) (by omega) (by omega) qr
  have l₃ := ratioFloor (k := 29) (by omega) (by omega) rs
  let a := (n-3)*(2*n-(n-3))
  have d := gapSquare n 3 (by omega)
  have d₁ := gapSquare n 1 (by omega)
  have d₂ := gapSquare n 2 (by omega)
  have h0 : n*n = a+9 := by unfold a; omega
  have h1 : (n-1)*(2*n-(n-1)) = a+8 := by unfold a; omega
  have h2 : (n-2)*(2*n-(n-2)) = a+5 := by unfold a; omega
  rw [h0,Nat.pow_add,←Nat.mul_assoc] at hb
  rw [h1,Nat.pow_add,Nat.mul_left_comm q,←Nat.mul_assoc q] at hu
  rw [h2,Nat.pow_add,Nat.mul_left_comm r,←Nat.mul_assoc r] at hv
  rw [Nat.mul_left_comm s] at hw
  change 7499*(s*2^a) ≤ 7500*w at hw
  have t₁ := Nat.mul_le_mul_right (2^a) l₁
  have t₂ := Nat.mul_le_mul_right (2^a) l₂
  have t₃ := Nat.mul_le_mul_right (2^a) l₃
  rw [Nat.mul_right_comm p,Nat.mul_right_comm q] at t₁
  rw [Nat.mul_right_comm q,Nat.mul_right_comm r] at t₂
  rw [Nat.mul_right_comm r,Nat.mul_right_comm s] at t₃
  omega

theorem ratio {n : Nat} (hn : 31 ≤ n) (hv : F.v.length = 2*n) :
    2500*card F.rels (F.isBalanced n) ≤ 1201*card F.rels isBipartite := by
  have pq := F.adjacent (k := n) (by omega) hv
  have qr := F.adjacent (k := n-1) (by omega) hv
  have rs := F.adjacent (k := n-2) (by omega) hv
  rw [show 2*n-(n-1) = n+1 by omega] at pq
  rw [show n-1-1 = n-2 by omega,show 2*n-(n-2) = n+2 by omega] at qr
  rw [show n-2-1 = n-3 by omega,show 2*n-(n-3) = n+3 by omega] at rs
  apply finalCount hn pq qr rs (F.bal (by omega) hv)
    (F.massLower hn hv (k := n-1) (by omega) (by omega))
    (F.massLower hn hv (k := n-2) (by omega) (by omega))
    (F.massLower hn hv (k := n-3) (by omega) (by omega))
    (F.massUpper hn hv)
  change card F.rels (F.isBalanced n) +
    card F.rels (fun G => isBipartite G ∧ ¬ F.isBalanced n G) ≤ card F.rels isBipartite
  generalize F.rels = L
  induction L with
  | nil => exact Nat.le_refl _
  | cons G L ih =>
    have r : F.isBalanced n G → isBipartite G := by
      rintro ⟨A,_,h⟩
      exact ⟨A,h⟩
    rw [cCons,cCons,cCons]
    grind

end Frame

def labeled (m : Nat) : Frame (Fin m) :=
  ⟨List.finRange m,List.nodup_finRange _,List.mem_finRange⟩

theorem labeledRatio (n : Nat) (hn : 31 ≤ n) :
    2500 * card (labeled (2*n)).rels ((labeled (2*n)).isBalanced n) ≤
    1201 * card (labeled (2*n)).rels Frame.isBipartite :=
  (labeled (2*n)).ratio hn (List.length_finRange)

theorem lower :
    1201 * card (labeled 60).rels Frame.isBipartite <
    2500 * card (labeled 60).rels ((labeled 60).isBalanced 30) :=
  (labeled 60).lower30 List.length_finRange

theorem positive (n : Nat) : 0 < card (labeled (2*n)).rels Frame.isBipartite := by
  let F := labeled (2*n)
  let E := fun (_ _ : Fin (2*n)) => False
  have e : Frame.isBipartite E := ⟨fun _ => False,
    (fun _ _ h => False.elim h),fun _ _ h => False.elim h⟩
  exact List.length_pos_of_mem (memSel.mpr ⟨F.relMem E,e⟩)

private theorem cross {a b c d : Nat} (p : 0 < d) (h : 1201*b < 2500*a)
    (g : 2500*c ≤ 1201*d) : c*b < a*d := by
  have e := Nat.mul_le_mul_right b g
  have f := Nat.mul_lt_mul_of_pos_right h p
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm d] at e
  rw [Nat.mul_assoc,Nat.mul_assoc] at f
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt e f)

-- Among all n≥30 the balanced fraction is strictly largest at n=30.
theorem peak (n : Nat) (hn : 31 ≤ n) :
    card (labeled (2*n)).rels ((labeled (2*n)).isBalanced n) *
      card (labeled 60).rels Frame.isBipartite <
    card (labeled 60).rels ((labeled 60).isBalanced 30) *
      card (labeled (2*n)).rels Frame.isBipartite :=
  cross (positive n) lower (labeledRatio n hn)

#print axioms lower
#print axioms labeledRatio
#print axioms peak

end Cuts
end

