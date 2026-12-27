import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A259544SevenK4V1

def layer : List Nat → Nat → Nat → Nat
  | [],k,_ => if k==0 then 1 else 0
  | _::_,0,_ => 1
  | x::a,k+1,d => layer a (k+1) d ||| (layer a k d <<< (x*d))
def band (a : List Nat) (r s i : Nat) : Nat :=
  let q := 12/(i+r)
  if i+r ≤ 4 then layer a i q <<< (s*q) else 0
def clear5 (a b c d e:Nat) : Bool :=
  let y:=d|||e
  let z:=c|||y
  let t:=b|||z
  (a&&&t)==0 && (b&&&z)==0 && (c&&&y)==0 && (d&&&e)==0
def block (a : List Nat) (r s : Nat) : Nat :=
  let m := if r==0 then 0 else (1<<<(s*(12/r)))
  let n := band a r s 1
  let p := band a r s 2
  let q := band a r s 3
  let t := if r==3 then 0 else band a r s 4
  if clear5 m n p q t then m|||n|||p|||q|||t else 0
def alone (a : List Nat) (x:Nat) : Bool :=
  let m:=block a 1 x
  m != 0 && (m &&& block a 0 0)==0
def edge (a : List Nat) (x y : Nat) : Bool :=
  let m:=block a 1 x
  let n:=block a 1 y
  let p:=block a 2 (x+y)
  (m&&&n)==0 && p != 0 && (p&&&(m|||n|||block a 0 0))==0
def tri (a : List Nat) (x y z : Nat) : Bool :=
  let i:=block a 2 (x+y)
  let j:=block a 2 (x+z)
  let k:=block a 2 (y+z)
  let p:=block a 3 (x+y+z)
  let m:=block a 1 x ||| block a 1 y ||| block a 1 z ||| block a 0 0
  p != 0 && clear5 m i j k p
def ap (g : Nat→Nat→Bool) : List Nat → Bool
  | []=>true
  | h::t=>t.all (g h) && ap g t
def exception (a : List Nat) (x y z : Nat) : Bool :=
  (a == [0,1,4,12]) && (x == 25) && (y == 54) && (z == 60)
def graph (a : List Nat) (d : Nat) : List Nat→Bool
  | [] => true
  | x::t =>
    let ys:=t.filter (edge a x)
    ap (fun y z => z<2*d || !edge a y z || !tri a x y z || exception a x y z) ys && graph a d t
def anchor (d b c : Nat) :=
  let a:=[0,b,c,d]
  b+c==d || block a 0 0==0 || graph a d ((List.range' (d+1) (62-d)).filter (alone a))
def bandGraph (d b : Nat) : Bool :=
  (List.range' (b+1) (d-b-1)).all fun c => anchor d b c

def batch (d : Nat) : Bool := (List.range' 1 (d-2)).all (bandGraph d)

/-- A strictly increasing enumeration has no two distinct nonempty
    sublists with equal means. -/
def Good (s : List Nat) :=
  ∀ u v : List Nat, u.Sublist s → v.Sublist s → 0 < u.length → 0 < v.length →
    u.sum * v.length = v.sum * u.length → u = v

theorem layerHit {a : List Nat} {k d j : Nat} (h : (layer a k d).testBit j = true) :
    ∃ b : List Nat, b.Sublist a ∧ b.length = k ∧ j = b.sum * d := by
  have one {j : Nat} (h : Nat.testBit 1 j = true) : j = 0 := by
    have v := Nat.testBit_two_pow (n:=0) (m:=j)
    rw [Nat.pow_zero,h] at v
    exact (of_decide_eq_true v.symm).symm
  induction a generalizing k j with
  | nil =>
    cases k with
    | zero =>
      rw [layer,if_pos (by decide)] at h
      exact ⟨[],List.Sublist.refl _,rfl,by rw [List.sum_nil,Nat.zero_mul];exact one h⟩
    | succ k =>
      rw [layer,if_neg (by simp),Nat.zero_testBit] at h
      contradiction
  | cons x a ih =>
    cases k with
    | zero =>
      rw [layer] at h
      exact ⟨[],List.nil_sublist _,rfl,by rw [List.sum_nil,Nat.zero_mul];exact one h⟩
    | succ k =>
      rw [layer,Nat.testBit_or,Nat.testBit_shiftLeft] at h
      rcases Bool.or_eq_true_iff.mp h with l|r
      · obtain ⟨b,u,v,w⟩ := ih l
        exact ⟨b,List.Sublist.cons x u,v,w⟩
      obtain ⟨w,g⟩ := Bool.and_eq_true_iff.mp r
      obtain ⟨b,u,v,e⟩ := ih g
      have l := of_decide_eq_true w
      exact ⟨x::b,List.Sublist.cons_cons x u,by rw [List.length_cons,v],
        by rw [List.sum_cons,Nat.add_mul];omega⟩

def Mark (a e : List Nat) (k j : Nat) :=
  ∃ b : List Nat, b.Sublist a ∧ b.length = k ∧ 0 < (b++e).length ∧
    j * (b++e).length = (b++e).sum * 12

def Shows (a e : List Nat) (k u : Nat) :=
  ∀ j : Nat, u.testBit j = true → Mark a e k j

theorem bandShows (a e : List Nat) (i : Nat)
    (lo : 1 ≤ i + e.length) (_hi : i + e.length ≤ 6) :
    Shows a e i (band a e.length e.sum i) := by
  intro j h
  by_cases keep : i + e.length ≤ 4
  · rw [band,if_pos keep,Nat.testBit_shiftLeft] at h
    obtain ⟨w,g⟩ := Bool.and_eq_true_iff.mp h
    have l := of_decide_eq_true w
    obtain ⟨b,u,v,r⟩ := layerHit g
    have dvs : i + e.length ∣ 12 := by
      have t : ∀ k : Fin 5, 1 ≤ k.val → k.val ∣ 12 := by decide
      exact t ⟨i + e.length,by omega⟩ lo
    have z : j = (b.sum + e.sum) * (12 / (i + e.length)) := by rw [Nat.add_mul];omega
    exact ⟨b,u,v,by rw [List.length_append,v];exact lo,by
      rw [z,List.sum_append,List.length_append,v,Nat.mul_assoc,Nat.div_mul_cancel dvs]⟩
  · rw [band,if_neg keep,Nat.zero_testBit] at h
    contradiction

theorem mergeMarks {a t e f : List Nat} {k l j : Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (u : e.Sublist t) (v : f.Sublist t)
    (h : Mark a e k j) (g : Mark a f l j) : e = f ∧ k = l := by
  obtain ⟨b,b1,b2,b3,b4⟩ := h
  obtain ⟨c,c1,c2,c3,c4⟩ := g
  have eq : b++e = c++f := by
    apply good _ _ (b1.append u) (c1.append v) b3 c3
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 12)
    rw [Nat.mul_right_comm,←b4,Nat.mul_right_comm (List.sum _),←c4,Nat.mul_right_comm j]
  have off (w z : List Nat) (wa : w.Sublist a) (zt : z.Sublist t) :
      (w++z).filter (fun i => decide (i ∈ t)) = z := by
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (by
      intro i wi h
      exact Nat.lt_irrefl i ((List.pairwise_append.mp ord).2.2 i (wa.subset wi) i
        (of_decide_eq_true h))),List.nil_append]
    exact List.filter_eq_self.mpr (fun _ d => decide_eq_true (zt.subset d))
  have ef := (off _ _ b1 u).symm.trans ((congrArg (List.filter (fun i => decide (i ∈ t))) eq).trans
    (off _ _ c1 v))
  have e1 := congrArg List.length eq
  rw [List.length_append,List.length_append,ef,b2,c2] at e1
  exact ⟨ef,by omega⟩

theorem disjoint {x y : Nat} (h : ∀ i, x.testBit i = true → y.testBit i = true → False) :
    (x&&&y) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases hx : x.testBit i <;> cases hy : y.testBit i
  all_goals first | rfl | exact (h i hx hy).elim

theorem clear5ok {a b c d e : Nat}
    (ab : (a&&&b) = 0) (ac : (a&&&c) = 0) (ad : (a&&&d) = 0) (ae : (a&&&e) = 0)
    (bc : (b&&&c) = 0) (bd : (b&&&d) = 0) (be : (b&&&e) = 0)
    (cd : (c&&&d) = 0) (ce : (c&&&e) = 0) (de : (d&&&e) = 0) :
    clear5 a b c d e = true := by
  simp only [clear5,Nat.and_or_distrib_left,ab,ac,ad,ae,bc,bd,be,cd,ce,de]
  decide

theorem compatible {a e t : List Nat} {k l m n : Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (u : e.Sublist t)
    (x : Shows a e k m) (y : Shows a e l n) (ne : k ≠ l) : (m&&&n) = 0 :=
  disjoint fun i h g => ne (mergeMarks ord good u u (x i h) (y i g)).2

theorem aggregate {a e t : List Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (u : e.Sublist t) (he : e.length ≤ 3) :
    block a e.length e.sum =
      ((if e.length==0 then 0 else 1<<<(e.sum * (12 / e.length))) |||
       band a e.length e.sum 1 ||| band a e.length e.sum 2 ||| band a e.length e.sum 3 |||
       (if e.length==3 then 0 else band a e.length e.sum 4)) := by
  have b0 : Shows a e 0 (if e.length==0 then 0 else 1<<<(e.sum * (12 / e.length))) := by
    by_cases z : e.length = 0
    · intro j;rw [if_pos (beq_iff_eq.mpr z),Nat.zero_testBit];simp
    have g := bandShows a e 0 (by omega) (by omega)
    have t0 : layer a 0 (12 / (0 + e.length)) = 1 := by cases a <;>rfl
    rw [if_neg (by simp [z])]
    rw [band,if_pos (by omega),t0,Nat.zero_add] at g
    exact g
  have b1 := bandShows a e 1 (by omega) (by omega)
  have b2 := bandShows a e 2 (by omega) (by omega)
  have b3 := bandShows a e 3 (by omega) (by omega)
  have b4 : Shows a e 4 (if e.length==3 then 0 else band a e.length e.sum 4) := by
    by_cases z : e.length = 3
    · intro j;rw [if_pos (beq_iff_eq.mpr z),Nat.zero_testBit];simp
    rw [if_neg (by simp [z])]
    exact bandShows a e 4 (by omega) (by omega)
  rw [block,if_pos (clear5ok
    (compatible ord good u b0 b1 (by decide)) (compatible ord good u b0 b2 (by decide))
    (compatible ord good u b0 b3 (by decide)) (compatible ord good u b0 b4 (by decide))
    (compatible ord good u b1 b2 (by decide)) (compatible ord good u b1 b3 (by decide))
    (compatible ord good u b1 b4 (by decide)) (compatible ord good u b2 b3 (by decide))
    (compatible ord good u b2 b4 (by decide)) (compatible ord good u b3 b4 (by decide)))]


theorem decode {a e t : List Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (u : e.Sublist t) (he : e.length ≤ 3) {j : Nat}
    (h : (block a e.length e.sum).testBit j = true) : ∃ k, Mark a e k j := by
  rw [aggregate ord good u he] at h
  simp only [Nat.testBit_or,Bool.or_eq_true_iff] at h
  rcases h with (((h|h)|h)|h)|h
  · by_cases z : e.length = 0
    · rw [if_pos (beq_iff_eq.mpr z),Nat.zero_testBit] at h;contradiction
    rw [if_neg (by simp [z])] at h
    refine ⟨0,bandShows a e 0 (by omega) (by omega) j ?_⟩
    rw [band,if_pos (by omega),Nat.zero_add,show layer a 0 (12 / e.length) = 1 by cases a <;>rfl]
    exact h
  · exact ⟨1,bandShows a e 1 (by omega) (by omega) j h⟩
  · exact ⟨2,bandShows a e 2 (by omega) (by omega) j h⟩
  · exact ⟨3,bandShows a e 3 (by omega) (by omega) j h⟩
  · by_cases z : e.length = 3
    · rw [if_pos (beq_iff_eq.mpr z),Nat.zero_testBit] at h;contradiction
    rw [if_neg (by simp [z])] at h
    exact ⟨4,bandShows a e 4 (by omega) (by omega) j h⟩

theorem repel {a e f t : List Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (l : t.length ≤ 3) (u : e.Sublist t) (v : f.Sublist t)
    (ne : e ≠ f) : (block a e.length e.sum &&& block a f.length f.sum) = 0 := by
  apply disjoint
  intro i h g
  obtain ⟨_,x⟩ := decode ord good u (Nat.le_trans u.length_le l) h
  obtain ⟨_,y⟩ := decode ord good v (Nat.le_trans v.length_le l) g
  exact ne (mergeMarks ord good u v x y).1

theorem nonzero {a e t : List Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (l : t.length ≤ 3) (u : e.Sublist t) (nz : e ≠ []) :
    block a e.length e.sum ≠ 0 := by
  have h := Nat.le_trans u.length_le l
  have z : e.length ≠ 0 := fun m => nz (List.length_eq_zero_iff.mp m)
  rw [aggregate ord good u h,if_neg (by simp [z])]
  intro eq
  have ht := congrArg (fun m : Nat => m.testBit (e.sum * (12 / e.length))) eq
  simp [Nat.testBit_or,Nat.one_shiftLeft] at ht

theorem first {b c d : Nat} {t : List Nat}
    (ord : ([0,b,c,d]++t).Pairwise (· < ·)) (good : Good ([0,b,c,d]++t)) :
    block [0,b,c,d] 0 0 ≠ 0 := by
  change block [0,b,c,d] ([]:List Nat).length ([]:List Nat).sum ≠ 0
  rw [aggregate ord good (List.nil_sublist _) (by decide)]
  intro eq
  have ht := congrArg (fun m : Nat => m.testBit 0) eq
  simp only [Nat.testBit_or,Nat.zero_testBit] at ht
  have h : (band [0,b,c,d] 0 0 1).testBit 0 = true := by
    rw [band,if_pos (by decide),Nat.testBit_shiftLeft,layer,Nat.testBit_or,Nat.testBit_shiftLeft]
    simp [layer]
  simp [h] at ht

theorem aloneOK {a t : List Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (l : t.length ≤ 3) {x : Nat} (u : [x].Sublist t) :
    alone a x = true := by
  have m := nonzero ord good l u (by simp)
  have v := repel ord good l u (List.nil_sublist _) (by simp)
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at m v
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr m,beq_iff_eq.mpr v⟩

theorem edgeOK {a t : List Nat} (ord : (a++t).Pairwise (· < ·))
    (good : Good (a++t)) (l : t.length ≤ 3) {x y : Nat} (ne : x ≠ y)
    (u : [x].Sublist t) (v : [y].Sublist t) (uv : [x,y].Sublist t) :
    edge a x y = true := by
  have o := nonzero ord good l uv (by simp)
  have g := repel ord good l u v (by simp [ne])
  have h := repel ord good l uv u (by simp)
  have j := repel ord good l uv v (by simp)
  have k := repel ord good l uv (List.nil_sublist _) (by simp)
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at o g h j k
  simp only [edge,Nat.and_or_distrib_left,g,h,j,k,bne_iff_ne,beq_iff_eq,Bool.and_eq_true]
  exact ⟨⟨trivial,o⟩,rfl⟩

theorem triOK {a : List Nat} {x y z : Nat} (ord : (a++[x,y,z]).Pairwise (· < ·))
    (good : Good (a++[x,y,z])) (xy : x < y) (yz : y < z) :
    tri a x y z = true := by
  have l : [x,y,z].length ≤ 3 := by simp
  have r := List.Sublist.refl [x,y,z]
  have ux : [x].Sublist [x,y,z] := List.Sublist.cons_cons x (List.nil_sublist _)
  have uy : [y].Sublist [x,y,z] := List.Sublist.cons _ (List.Sublist.cons_cons y (List.nil_sublist _))
  have uz : [z].Sublist [x,y,z] := List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))
  have i : [x,y].Sublist [x,y,z] := List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _))
  have j : [x,z].Sublist [x,y,z] := List.Sublist.cons_cons _
    (List.Sublist.cons _ (List.Sublist.refl _))
  have k : [y,z].Sublist [x,y,z] := List.Sublist.cons _ (List.Sublist.refl _)
  have a1 {e : List Nat} (h : e.Sublist [x,y,z]) (m : 1 < e.length) :
      ((block a 1 x ||| block a 1 y ||| block a 1 z ||| block a 0 0)
        &&& block a e.length e.sum) = 0 := by
    have q {b : List Nat} (q1 : b.Sublist [x,y,z]) (q2 : b.length ≤ 1) :=
      repel ord good l q1 h (fun t => by rw [t] at q2;omega)
    have w := q ux (by simp)
    have g := q uy (by simp)
    have p := q uz (by simp)
    have t := q (List.nil_sublist _) (by simp)
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at w g p t
    simp only [Nat.and_or_distrib_right,w,g,p,t];rfl
  have a2 := repel ord good l i j (by simp [Nat.ne_of_lt yz])
  have a3 := repel ord good l i k (by simp [Nat.ne_of_lt xy])
  have a4 := repel ord good l i r (by simp)
  have a5 := repel ord good l j k (by simp [Nat.ne_of_lt xy])
  have a6 := repel ord good l j r (by simp)
  have a7 := repel ord good l k r (by simp)
  have g := clear5ok (a1 i (by simp)) (a1 j (by simp)) (a1 k (by simp)) (a1 r (by simp))
    a2 a3 a4 a5 a6 a7
  have o := nonzero ord good l r (by simp)
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.add_assoc] at g o
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr o,g⟩

theorem apOK {L : List Nat} {x y : Nat} (xy : x < y) (ord : L.Pairwise (· < ·))
    (u : x ∈ L) (v : y ∈ L) {g : Nat→Nat→Bool} (ok : ap g L = true) : g x y = true := by
  induction L with
  | nil => exact (List.not_mem_nil u).elim
  | cons a t ih =>
    rw [ap,Bool.and_eq_true_iff] at ok
    obtain ⟨f,w⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp u with rfl|m
    · exact List.all_eq_true.mp ok.1 y ((List.mem_cons.mp v).resolve_left (by omega))
    have := f x m
    exact ih w m ((List.mem_cons.mp v).resolve_left (by omega)) ok.2

theorem graphOK {L a : List Nat} {d x y z : Nat} (xy : x < y) (yz : y < z) (zd : 2 * d ≤ z)
    (ord : L.Pairwise (· < ·)) (u : x ∈ L) (v : y ∈ L) (w : z ∈ L)
    (ab : edge a x y = true) (ac : edge a x z = true) (bc : edge a y z = true)
    (tr : tri a x y z = true) (ne : exception a x y z = false) (check : graph a d L = true) : False := by
  induction L with
  | nil => exact (List.not_mem_nil u).elim
  | cons b s ih =>
    rw [graph] at check
    have h := Bool.and_eq_true_iff.mp check
    obtain ⟨f,o⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp u with rfl|m
    · have yy : y ∈ s.filter (edge a x) :=
        List.mem_filter.mpr ⟨(List.mem_cons.mp v).resolve_left (by omega),ab⟩
      have zz : z ∈ s.filter (edge a x) :=
        List.mem_filter.mpr ⟨(List.mem_cons.mp w).resolve_left (by omega),ac⟩
      have e := apOK yz (o.filter _) yy zz h.1
      simp [Nat.not_lt.mpr zd,bc,tr,ne] at e
    have := f x m
    exact ih o m ((List.mem_cons.mp v).resolve_left (by omega))
      ((List.mem_cons.mp w).resolve_left (by omega)) h.2

theorem orderedRange (p n : Nat) : (List.range' p n).Pairwise (· < ·) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_,ih _⟩
    intro a ha
    obtain ⟨i,_,e⟩ := List.mem_range'.mp ha
    omega

theorem oriented {b c d x y z : Nat} (ord : [0,b,c,d,x,y,z].Pairwise (· < ·))
    (good : Good [0,b,c,d,x,y,z]) (zd : 2 * d ≤ z) (top : z ≤ 62) (ok : batch d = true) : False := by
  have h := ord
  simp at h
  have xy : x < y := by omega
  have yz : y < z := by omega
  have bb : b ∈ List.range' 1 (d - 2) := List.mem_range'.mpr ⟨b - 1,by omega,by omega⟩
  have cc : c ∈ List.range' (b + 1) (d - b - 1) := List.mem_range'.mpr ⟨c - b - 1,by omega,by omega⟩
  have v := List.all_eq_true.mp (List.all_eq_true.mp ok b bb) c cc
  have ne : b + c ≠ d := by
    intro e
    have l : [0,d].Sublist [0,b,c,d,x,y,z] :=
      List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _
        (List.Sublist.cons_cons _ (List.nil_sublist _))))
    have r : [b,c].Sublist [0,b,c,d,x,y,z] :=
      List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))
    have f := good _ _ l r (by simp) (by simp) (by simp [e])
    have := List.cons.inj f
    omega
  let a := [0,b,c,d]
  let t := [x,y,z]
  change (a++t).Pairwise (· < ·) at ord
  change Good (a++t) at good
  change anchor d b c = true at v
  have bn := first ord good
  rw [anchor] at v
  simp only [beq_iff_eq,Bool.or_eq_true_iff] at v
  have vs := v.resolve_left (fun f => f.elim ne bn)
  have l : t.length ≤ 3 := by simp [t]
  have ux : [x].Sublist t := List.Sublist.cons_cons _ (List.nil_sublist _)
  have uy : [y].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  have uz : [z].Sublist t := List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))
  have i : [x,y].Sublist t := List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _))
  have j : [x,z].Sublist t := List.Sublist.cons_cons _
    (List.Sublist.cons _ (List.Sublist.refl _))
  have k : [y,z].Sublist t := List.Sublist.cons _ (List.Sublist.refl _)
  have point (q : Nat) (s : [q].Sublist t) (bl : d < q) (bo : q ≤ 62) :
      q ∈ (List.range' (d + 1) (62 - d)).filter (alone a) :=
    List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨q - d - 1,by omega,by omega⟩,
      aloneOK ord good l s⟩
  have exc : exception a x y z = false := by
    cases he : exception a x y z with
    | false => rfl
    | true =>
      have qe : ((a = [0,1,4,12] ∧ x = 25) ∧ y = 54) ∧ z = 60 := by
        simpa only [exception, Bool.and_eq_true, beq_iff_eq] using he
      have coeff : b = 1 ∧ c = 4 ∧ d = 12 := by simpa [a] using qe.1.1.1
      rcases coeff with ⟨rfl,rfl,rfl⟩
      rcases qe with ⟨⟨⟨_,rfl⟩,rfl⟩,rfl⟩
      have hh : Good [0,1,4,12,25,54,60] := good
      have hs : [0,4,12,25,54].Sublist [0,1,4,12,25,54,60] :=
        .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))
      have ht : [0,4,12,60].Sublist [0,1,4,12,25,54,60] :=
        .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ (List.nil_sublist _)))))))
      have contra := hh _ _ hs ht (by decide) (by decide) (by decide)
      exact False.elim ((by decide : ([0,4,12,25,54] : List Nat) ≠ [0,4,12,60]) contra)
  exact graphOK xy yz zd ((orderedRange _ _).filter (alone a))
    (point x ux (by omega) (by omega)) (point y uy (by omega) (by omega))
    (point z uz (by omega) (by omega))
    (edgeOK ord good l (by omega) ux uy i)
    (edgeOK ord good l (by omega) ux uz j)
    (edgeOK ord good l (by omega) uy uz k)
    (triOK ord good xy yz) exc vs

end A259544SevenK4V1
namespace A259544SevenK4V1

def TriangleProof : Prop :=
  ∀ b c d x y z : Nat, [0,b,c,d,x,y,z].Pairwise (· < ·) →
    2 * d ≤ z → z ≤ 62 → ¬ Good [0,b,c,d,x,y,z]

theorem triangle_of_cover
    (cover : ∀ d : Nat, 3 ≤ d → d ≤ 31 → batch d = true) : TriangleProof := by
  intro b c d x y z ord med hi good
  have h := ord
  simp at h
  exact oriented ord good med hi (cover d (by omega) (by omega))

theorem shift (s : List Nat) (a : Nat) (lo : ∀ x ∈ s, a ≤ x) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    (∀ u v : List Nat, u.Sublist (s.map (fun x => x - a)) → v.Sublist (s.map (fun x => x - a)) →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  have eq (v : List Nat) (u : ∀ x ∈ v, a ≤ x) :
      (v.map (fun x => x - a)).sum + a * v.length = v.sum := by
    induction v with
    | nil => simp
    | cons y t ih =>
      have b := u y List.mem_cons_self
      have l := ih (fun x hx => u x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.sum_cons]
      omega
  intro u v hu hv lu lv e
  obtain ⟨i,f,rfl⟩ := List.sublist_map_iff.mp hu
  obtain ⟨j,g,rfl⟩ := List.sublist_map_iff.mp hv
  rw [List.length_map] at lu lv
  rw [List.length_map,List.length_map] at e
  apply congrArg _
  apply h _ _ f g lu lv
  rw [←eq i (fun x hx => lo x (f.subset hx)),←eq j (fun x hx => lo x (g.subset hx)),
    Nat.add_mul,Nat.add_mul,e,Nat.mul_assoc a i.length j.length,
    Nat.mul_assoc a j.length i.length,Nat.mul_comm j.length i.length]

theorem reflect (s : List Nat) (a : Nat) (up : ∀ x ∈ s, x ≤ a) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    (∀ u v : List Nat, u.Sublist (s.reverse.map (fun x => a - x)) → v.Sublist (s.reverse.map (fun x => a - x)) →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  have eq (v : List Nat) (u : ∀ x ∈ v, x ≤ a) :
      (v.map (fun x => a - x)).sum + v.sum = a * v.length := by
    induction v with
    | nil => simp
    | cons y t ih =>
      have b := u y List.mem_cons_self
      have l := ih (fun x hx => u x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.sum_cons]
      omega
  intro u v hu hv lu lv e
  obtain ⟨i,f,rfl⟩ := List.sublist_map_iff.mp hu
  obtain ⟨j,g,rfl⟩ := List.sublist_map_iff.mp hv
  rw [List.length_map] at lu lv
  rw [List.length_map,List.length_map] at e
  have L := congrArg (fun q => q * j.length) (eq i (fun x hx =>
    up x (List.mem_reverse.mp (f.subset hx))))
  have R := congrArg (fun q => q * i.length) (eq j (fun x hx =>
    up x (List.mem_reverse.mp (g.subset hx))))
  rw [Nat.add_mul,Nat.mul_assoc a i.length j.length,e] at L
  rw [Nat.add_mul,Nat.mul_assoc a j.length i.length,Nat.mul_comm j.length i.length] at R
  have rev : i.reverse = j.reverse := by
    apply h _ _ (List.sublist_reverse_iff.mp f) (List.sublist_reverse_iff.mp g)
    · rwa [List.length_reverse]
    · rwa [List.length_reverse]
    · rw [List.length_reverse,List.length_reverse,List.sum_reverse,List.sum_reverse]
      omega
  have := congrArg List.reverse rev
  rw [List.reverse_reverse,List.reverse_reverse] at this
  rw [this]

theorem restrict {s t : List Nat} (f : t.Sublist s) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) : (∀ u v : List Nat, u.Sublist t → v.Sublist t →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) :=
  fun u v i j => h u v (i.trans f) (j.trans f)

set_option maxHeartbeats 800000 in
theorem diameter7 (triangle : TriangleProof) {a b c d x y z : Nat}
    (ord : [a,b,c,d,x,y,z].Pairwise (· < ·)) (good : (∀ u v : List Nat, u.Sublist [a,b,c,d,x,y,z] → v.Sublist [a,b,c,d,x,y,z] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) : a + 63 ≤ z := by
  simp at ord
  by_cases high : a + 63 ≤ z
  · exact high
  by_cases left : 2 * d ≤ a + z
  · have h := shift _ a (show ∀ i ∈ [a,b,c,d,x,y,z], a ≤ i by simp;omega) good
    change (∀ u v : List Nat, u.Sublist [a - a,b - a,c - a,d - a,x - a,y - a,z - a] → v.Sublist [a - a,b - a,c - a,d - a,x - a,y - a,z - a] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) at h
    rw [Nat.sub_self] at h
    exact (triangle _ _ _ _ _ _ (by simp;omega) (by omega) (by omega) h).elim
  · have h := reflect _ z (show ∀ i ∈ [a,b,c,d,x,y,z], i ≤ z by simp;omega) good
    change (∀ u v : List Nat, u.Sublist [z - z,z - y,z - x,z - d,z - c,z - b,z - a] → v.Sublist [z - z,z - y,z - x,z - d,z - c,z - b,z - a] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) at h
    rw [Nat.sub_self] at h
    exact (triangle _ _ _ _ _ _ (by simp;omega) (by omega) (by omega) h).elim

theorem integer_key_iff (a b k l u v c : Nat) (hc : 0<c)
    (hu : k*u=c) (hv : l*v=c) :
    a*u=b*v ↔ a*l=b*k := by
  have hk : 0<k := by
    by_cases h : k=0
    · simp [h] at hu
      omega
    · omega
  have hl : 0<l := by
    by_cases h : l=0
    · simp [h] at hv
      omega
    · omega
  have h1 : (a*u)*(k*l) = (a*l)*c := by rw [← hu]; ac_rfl
  have h2 : (b*v)*(k*l) = (b*k)*c := by rw [← hv]; ac_rfl
  constructor
  · intro he
    apply Nat.eq_of_mul_eq_mul_right hc
    rw [← h1, ← h2, he]
  · intro he
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hk hl)
    rw [h1, h2, he]

def allParts : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let tail := allParts xs; tail ++ tail.map (fun ys => x :: ys)

theorem mem_allParts_iff (xs ys : List Nat) :
    ys ∈ allParts xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [allParts, List.sublist_nil]
  | cons x xs ih =>
    rw [allParts, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    simp only [ih, eq_comm, and_comm]

def nonemptyParts (xs : List Nat) : List (List Nat) :=
  (allParts xs).filter (fun ys => !(ys.isEmpty))

def meanKey (xs : List Nat) : Nat := xs.sum * (840 / xs.length)

theorem small_dvd_840 (k : Nat) (hp : 0<k) (hk : k≤8) :
    k*(840/k) = 840 := by
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem meanFree_of_keys (xs : List Nat) (h8 : xs.length ≤ 8)
    (h : ((nonemptyParts xs).map meanKey).Nodup) : Good xs := by
  intro u v hu hv un vn hsame
  apply Classical.byContradiction
  intro hne
  have hpart : ∀ ys, ys.Sublist xs → ys ≠ [] → ys ∈ nonemptyParts xs := by
    intro ys hy hn
    apply List.mem_filter.mpr
    exact ⟨(mem_allParts_iff xs ys).mpr hy, by cases ys <;> simp_all⟩
  have up := List.getElem_of_mem (hpart u hu (List.length_pos_iff.mp un))
  have vp := List.getElem_of_mem (hpart v hv (List.length_pos_iff.mp vn))
  obtain ⟨i, hi, hix⟩ := up
  obtain ⟨j, hj, hjx⟩ := vp
  have he : meanKey u = meanKey v :=
    (integer_key_iff u.sum v.sum u.length v.length (840/u.length) (840/v.length) 840
      (by decide)
      (small_dvd_840 u.length un (Nat.le_trans hu.length_le h8))
      (small_dvd_840 v.length vn (Nat.le_trans hv.length_le h8))).mpr hsame
  have hpair : List.Pairwise (fun a b => meanKey a ≠ meanKey b) (nonemptyParts xs) :=
    List.pairwise_map.mp h
  have hp := List.pairwise_iff_getElem.mp hpair
  rcases Nat.lt_trichotomy i j with hl | hEq | hr
  · exact (hp i j hi hj hl) (by rw [hix, hjx, he])
  · subst j
    exact hne (hix.symm.trans hjx)
  · exact (hp j i hj hi hr) (by rw [hix, hjx, he])



set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
theorem available7 : Good [1,3,13,16,51,71,75] := by
  apply meanFree_of_keys _ (by decide)
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
theorem available8 : Good [1,2,8,31,77,143,154,169] := by
  apply meanFree_of_keys _ (by decide)
  decide +kernel
theorem uncons {s : List Nat} {n : Nat} (h : s.length = n + 1) :
    ∃ a t, s = a::t ∧ t.length = n := by
  cases s with
  | nil => simp at h
  | cons a t => exact ⟨a,t,rfl,Nat.succ.inj h⟩

theorem lower7 (hyp : TriangleProof) {s : List Nat} {m : Nat} (len : s.length = 7)
    (ord : s.Pairwise (· < ·)) (good : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) (bd : ∀ x ∈ s, 0 < x ∧ x ≤ m) :
    64 ≤ m := by
  obtain ⟨a,s1,rfl,len1⟩ := uncons len
  obtain ⟨b,s2,rfl,len2⟩ := uncons len1
  obtain ⟨c,s3,rfl,len3⟩ := uncons len2
  obtain ⟨d,s4,rfl,len4⟩ := uncons len3
  obtain ⟨x,s5,rfl,len5⟩ := uncons len4
  obtain ⟨y,s6,rfl,len6⟩ := uncons len5
  obtain ⟨z,s7,rfl,len7⟩ := uncons len6
  have emp := List.eq_nil_of_length_eq_zero len7
  subst s7
  have wide := diameter7 hyp ord good
  have lo := (bd _ List.mem_cons_self).1
  have hi := (bd z (by simp)).2
  omega


theorem lower_of_cover
    (cover : ∀ d : Nat, 3 ≤ d → d ≤ 31 → batch d = true)
    {s : List Nat} {m : Nat} (len : s.length = 7) (ord : s.Pairwise (· < ·))
    (good : Good s) (bd : ∀ x ∈ s, 0 < x ∧ x ≤ m) : 64 ≤ m :=
  lower7 (triangle_of_cover cover) len ord good bd

end A259544SevenK4V1
#print axioms A259544SevenK4V1.triangle_of_cover
#print axioms A259544SevenK4V1.diameter7
#print axioms A259544SevenK4V1.lower_of_cover
#print axioms A259544SevenK4V1.available7
#print axioms A259544SevenK4V1.available8

