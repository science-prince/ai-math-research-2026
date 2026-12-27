import ThinFourAnchorV2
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
def batch (d : Nat) := (List.range' 1 (d-2)).all fun b =>
  (List.range' (b+1) (d-b-1)).all fun c => anchor d b c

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


end A259544SevenK4V1

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace A259544K4SurvivorsV1

/-- Distinct means among all nonempty sublists, with cross-products. -/
def Good (s : List Nat) : Prop :=
  ∀ u v : List Nat, u.Sublist s → v.Sublist s → 0 < u.length → 0 < v.length →
    u.sum * v.length = v.sum * u.length → u = v

def select : List Nat → Nat → List Nat
  | [], _ => []
  | x::xs, mask =>
    let tail := select xs (mask/2)
    bif mask % 2 == 0 then tail else x::tail

theorem select_sublist (s : List Nat) (m : Nat) : (select s m).Sublist s := by
  induction s generalizing m with
  | nil => simp [select]
  | cons x xs ih =>
    simp only [select]
    cases hm : (m % 2 == 0)
    · simp only [cond_false]
      exact .cons_cons _ (ih _)
    · simp only [cond_true]
      exact .cons _ (ih _)

structure Ticket where
  support : List Nat
  left : Nat
  right : Nat

def certified (r : Ticket) : Bool :=
  let a := select r.support r.left
  let b := select r.support r.right
  decide (0 < a.length ∧ 0 < b.length ∧ a.length ≤ 6 ∧ b.length ≤ 6 ∧
    a ≠ b ∧ a.sum * b.length = b.sum * a.length)

theorem valid_collision (r : Ticket) (h : certified r = true) :
    ∃ u v : List Nat, u.Sublist r.support ∧ v.Sublist r.support ∧
      0 < u.length ∧ 0 < v.length ∧ u.length ≤ 6 ∧ v.length ≤ 6 ∧
      u ≠ v ∧ u.sum*v.length = v.sum*u.length :=
  ⟨_, _, select_sublist _ _, select_sublist _ _, of_decide_eq_true h⟩

theorem bad_of_certified {r : Ticket} (h : certified r = true) : ¬ Good r.support := by
  obtain ⟨u,v,hu,hv,hul,hvl,_,_,ne,ce⟩ := valid_collision r h
  exact fun g => ne (g u v hu hv hul hvl ce)

/-- Explicit collisions for the 24 survivors found by the separate bounded K4 scan.
    This declaration makes no claim about completeness of the scan. -/
def tickets : List Ticket := [
  ⟨[0,5,6,27,47,101,111,119], 34, 117⟩,
  ⟨[0,3,15,64,96,106,112,120], 110, 129⟩,
  ⟨[0,6,49,96,97,109,112,120], 94, 137⟩,
  ⟨[0,3,13,19,39,51,115,120], 40, 151⟩,
  ⟨[0,3,15,68,96,110,116,120], 8, 118⟩,
  ⟨[0,1,10,41,95,97,115,121], 73, 171⟩,
  ⟨[0,2,6,26,54,107,119,122], 98, 236⟩,
  ⟨[0,4,10,24,52,108,111,123], 36, 121⟩,
  ⟨[0,2,9,78,92,93,119,123], 44, 94⟩,
  ⟨[0,6,10,45,48,107,112,124], 65, 110⟩,
  ⟨[0,1,11,42,58,102,120,124], 72, 242⟩,
  ⟨[0,1,63,90,100,108,120,124], 4, 155⟩,
  ⟨[0,3,19,81,92,118,120,124], 61, 129⟩,
  ⟨[0,2,12,32,80,96,101,125], 33, 199⟩,
  ⟨[0,5,12,29,45,93,111,125], 34, 109⟩,
  ⟨[0,6,11,35,45,105,113,125], 8, 87⟩,
  ⟨[0,8,15,47,83,99,113,125], 8, 103⟩,
  ⟨[0,8,26,36,56,111,116,125], 16, 171⟩,
  ⟨[0,2,18,32,60,116,119,125], 36, 186⟩,
  ⟨[0,3,65,93,107,119,120,125], 65, 151⟩,
  ⟨[0,2,6,24,41,92,101,126], 34, 199⟩,
  ⟨[0,3,15,22,76,82,106,126], 24, 173⟩,
  ⟨[0,6,22,42,43,115,118,126], 129, 214⟩,
  ⟨[0,2,9,79,94,112,122,126], 107, 129⟩
 ]

set_option maxRecDepth 4096 in
theorem all_tickets_certified : tickets.all certified = true := by decide +kernel

theorem listed_not_good {s : List Nat}
    (h : s ∈ tickets.map Ticket.support) : ¬ Good s := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact bad_of_certified (List.all_eq_true.mp all_tickets_certified r hr)

theorem ticket_count : tickets.length = 24 := by decide +kernel

theorem supports_ordered : (tickets.map Ticket.support).Nodup := by decide +kernel

end A259544K4SurvivorsV1


namespace A259544K4OuterV1
def code12 (s k : Nat) : Nat := s * (12/k)

def retained (_s k : Nat) : Prop := 0 < k ∧ k ≤ 4

def retainedB (_s k : Nat) : Bool := decide (0 < k ∧ k ≤ 4)

theorem retainedB_spec (s k : Nat) : retainedB s k = true ↔ retained s k := by
  simp [retainedB,retained]

private theorem divides12 {k : Nat} (h : 0 < k ∧ k ≤ 4) : k*(12/k) = 12 := by
  have e : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> decide

theorem code12_eq_iff {s t k l : Nat}
    (hk : retained s k) (hl : retained t l) :
    code12 s k = code12 t l ↔ s*l = t*k := by
  have a : (s*(12/k))*(k*l) = (s*l)*12 := calc
    _ = (s*l)*(k*(12/k)) := by ac_rfl
    _ = _ := by rw [divides12 hk]
  have b : (t*(12/l))*(k*l) = (t*k)*12 := calc
    _ = (t*k)*(l*(12/l)) := by ac_rfl
    _ = _ := by rw [divides12 hl]
  unfold code12
  constructor
  · intro e
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 12)
    rw [←a,←b,e]
  · intro e
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hk.1 hl.1)
    rw [a,b,e]
open PackedOuterEightV1 (Good parts subparts mem_subparts subparts_nodup parts_eq disjoint_single clear clear_yes)

def keys (r u : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (k,s)::xs =>
    bif retainedB (u+s) (r+k) then code12 (u+s) (r+k) :: keys r u xs else keys r u xs

def paint (r u : Nat) : List (Nat × Nat) → Nat → Nat
  | [], m => m
  | (k,s)::xs, m =>
    bif retainedB (u+s) (r+k) then
      let j := code12 (u+s) (r+k)
      let bit := 1 <<< j
      bif (m &&& bit) == 0 then paint r u xs (m ||| bit) else 0
    else paint r u xs m

def block (p : List (Nat × Nat)) (r u : Nat) : Nat := paint r u p 0

private theorem markBit (i j : Nat) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem paint_exact (r u : Nat) (p : List (Nat × Nat)) (m : Nat)
    (nd : (keys r u p).Nodup)
    (fresh : ∀ j ∈ keys r u p, m.testBit j = false) (i : Nat) :
    (paint r u p m).testBit i = (m.testBit i || decide (i ∈ keys r u p)) := by
  induction p generalizing m with
  | nil => simp [paint, keys]
  | cons x p ih =>
    obtain ⟨k,s⟩ := x
    cases hz : retainedB (u+s) (r+k)
    · have R : keys r u ((k,s)::p) = keys r u p := by
        simp only [keys,hz,cond_false]
      rw [R] at nd fresh ⊢
      rw [show paint r u ((k,s)::p) m = paint r u p m by simp only [paint,hz,cond_false]]
      exact ih m nd fresh
    · let j := code12 (u+s) (r+k)
      have R : keys r u ((k,s)::p) = j :: keys r u p := by simp only [keys,hz,cond_true,j]
      rw [R] at nd fresh ⊢
      have a := List.nodup_cons.mp nd
      have hm : m.testBit j = false := fresh j (by simp)
      have dis := disjoint_single hm
      have P : paint r u ((k,s)::p) m = paint r u p (m ||| (1 <<< j)) := by
        rw [paint,hz,cond_true]
        change (bif (m &&& (1 <<< j)) == 0 then paint r u p (m ||| (1 <<< j)) else 0) = _
        simp [dis]
      have new : ∀ x ∈ keys r u p, (m ||| (1 <<< j)).testBit x = false := by
        intro x hx
        have xj : j ≠ x := by
          intro e
          exact a.1 (e.symm ▸ hx)
        rw [Nat.testBit_or, markBit, fresh x (by simp [hx])]
        simp [xj]
      rw [P, ih _ a.2 new, Nat.testBit_or, markBit]
      by_cases e : i = j
      · subst i
        simp
      · simp [e,Ne.symm e]

theorem block_exact (r u : Nat) (p : List (Nat × Nat))
    (nd : (keys r u p).Nodup) (i : Nat) :
    (block p r u).testBit i = decide (i ∈ keys r u p) := by
  unfold block
  rw [paint_exact r u p 0 nd (by simp), Nat.zero_testBit, Bool.false_or]

theorem block_ne_zero (r u : Nat) (p : List (Nat × Nat))
    (nd : (keys r u p).Nodup) (i : Nat) (hi : i ∈ keys r u p) :
    block p r u ≠ 0 := by
  intro z
  have h := block_exact r u p nd i
  rw [z, Nat.zero_testBit, decide_eq_true hi] at h
  contradiction


private theorem keys_map (ss : List (List Nat)) (r u : Nat) :
    keys r u (ss.map fun s => (s.length,s.sum)) =
      (ss.filter fun s => retainedB (u+s.sum) (r+s.length)).map
        (fun s => code12 (u+s.sum) (r+s.length)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hz : retainedB (u+s.sum) (r+s.length)
    · have hb : ¬ (retainedB (u+s.sum) (r+s.length) : Bool) := by rw [hz]; decide
      have F : (s::ss).filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) =
          ss.filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) := by
        rw [List.filter_cons]
        exact if_neg hb
      rw [List.map_cons,keys,hz,cond_false,F,ih]
    · have F : (s::ss).filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) =
          s :: ss.filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) := by
        rw [List.filter_cons]
        exact if_pos hz
      rw [List.map_cons,keys,hz,cond_true,F,List.map_cons,ih]

theorem keys_subparts (a : List Nat) (r u : Nat) :
    keys r u (parts a) =
      ((subparts a).filter fun s => retainedB (u+s.sum) (r+s.length)).map
        (fun s => code12 (u+s.sum) (r+s.length)) := by
  rw [parts_eq,keys_map]

theorem keys_nodup_of_good {a t e : List Nat} (ha : a.Nodup)
    (good : Good (a++t)) (he : e.Sublist t) :
    (keys e.length e.sum (parts a)).Nodup := by
  rw [keys_subparts]
  apply List.pairwise_map.mpr
  have H : ((subparts a).filter fun s => retainedB (e.sum+s.sum) (e.length+s.length)).Nodup :=
    List.Nodup.sublist List.filter_sublist (subparts_nodup ha)
  apply List.Pairwise.imp_of_mem (p := H)
  intro x y hx hy n same
  have hx' := List.mem_filter.mp hx
  have hy' := List.mem_filter.mp hy
  have sx := ((mem_subparts _ _).mp hx'.1).append he
  have sy := ((mem_subparts _ _).mp hy'.1).append he
  have rx : retained (x++e).sum (x++e).length := by
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using
      (retainedB_spec _ _).mp hx'.2
  have ry : retained (y++e).sum (y++e).length := by
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using
      (retainedB_spec _ _).mp hy'.2
  have ke : code12 (x++e).sum (x++e).length = code12 (y++e).sum (y++e).length := by
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using same
  have same' := (code12_eq_iff rx ry).mp ke
  exact n (List.append_inj_left' (good _ _ sx sy rx.1 ry.1 same') rfl)

theorem block_marks {a t e : List Nat}
    (ha : a.Nodup) (good : Good (a++t)) (he : e.Sublist t) (i : Nat) :
    (block (parts a) e.length e.sum).testBit i = true ↔
      ∃ s : List Nat, s.Sublist a ∧ retained (s++e).sum (s++e).length ∧
        code12 (s++e).sum (s++e).length = i := by
  rw [block_exact _ _ _ (keys_nodup_of_good ha good he),decide_eq_true_eq,
    keys_subparts,List.mem_map]
  constructor
  · rintro ⟨s,hs,eq⟩
    have hm := List.mem_filter.mp hs
    have r := (retainedB_spec _ _).mp hm.2
    refine ⟨s,(mem_subparts _ _).mp hm.1,?_,?_⟩
    · simpa only [List.sum_append,List.length_append,Nat.add_comm] using r
    · simpa only [List.sum_append,List.length_append,Nat.add_comm] using eq
  · rintro ⟨s,hs,r,eq⟩
    have r' : retained (e.sum+s.sum) (e.length+s.length) := by
      simpa only [List.sum_append,List.length_append,Nat.add_comm] using r
    refine ⟨s,List.mem_filter.mpr ⟨(mem_subparts _ _).mpr hs,(retainedB_spec _ _).mpr r'⟩,?_⟩
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using eq

private theorem recover_extra {a t s e : List Nat}
    (hd : (a++t).Nodup) (hs : s.Sublist a) (he : e.Sublist t) :
    (s++e).filter (fun i => decide (i∈t)) = e := by
  have h := List.nodup_append.mp hd
  have ea : s.filter (fun i => decide (i∈t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have n : x ∉ t := fun hy => h.2.2 x (hs.subset hx) x hy rfl
    simp [n]
  have ee : e.filter (fun i => decide (i∈t)) = e :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (he.subset hx))
  rw [List.filter_append,ea,ee,List.nil_append]


theorem blocks_disjoint {a t e f : List Nat}
    (hd : (a++t).Nodup) (good : Good (a++t))
    (he : e.Sublist t) (hf : f.Sublist t) (n : e ≠ f) :
    (block (parts a) e.length e.sum &&& block (parts a) f.length f.sum) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases A : (block (parts a) e.length e.sum).testBit i <;>
    cases B : (block (parts a) f.length f.sum).testBit i
  all_goals first | rfl | skip
  have nd := (List.nodup_append.mp hd).1
  obtain ⟨s,hs,ls,es⟩ := (block_marks nd good he i).mp A
  obtain ⟨t',ht,lt,et⟩ := (block_marks nd good hf i).mp B
  have rel := (code12_eq_iff ls lt).mp (es.trans et.symm)
  have eq := good _ _ (hs.append he) (ht.append hf) ls.1 lt.1 rel
  have ce := congrArg (fun ys : List Nat => ys.filter (fun j => decide (j∈t))) eq
  rw [recover_extra hd hs he,recover_extra hd ht hf] at ce
  exact (n ce).elim

theorem block_nonzero_of_good {a t e : List Nat} {x : Nat}
    (ha : a.Nodup) (good : Good (a++t)) (he : e.Sublist t) (hx : [x].Sublist a)
    (h4 : e.length≤4) : block (parts a) e.length e.sum ≠ 0 := by
  by_cases z : e.length = 0
  · have p : retained ([x]++e).sum ([x]++e).length := by
      unfold retained
      simp [z]
    have h := (block_marks ha good he (code12 ([x]++e).sum ([x]++e).length)).mpr ⟨[x],hx,p,rfl⟩
    intro c
    rw [c,Nat.zero_testBit] at h
    contradiction
  · have p : retained ([]++e).sum ([]++e).length := by
      unfold retained
      simp only [List.nil_append]
      exact ⟨by omega, h4⟩
    have h := (block_marks ha good he (code12 ([]++e).sum ([]++e).length)).mpr
      ⟨[],List.nil_sublist _,p,rfl⟩
    intro c
    rw [c,Nat.zero_testBit] at h
    contradiction

def cached (p : List (Nat × Nat)) (r u : Nat) : Nat :=
  bif r == 1 then (PackedOuterEightV1.Memo.make 7 (block p 1)).get u else
  bif r == 2 then (PackedOuterEightV1.Memo.make 8 (block p 2)).get u else
  bif r == 3 then (PackedOuterEightV1.Memo.make 9 (block p 3)).get u else block p r u

theorem cached_eq {p : List (Nat × Nat)} {r u : Nat}
    (hr : 0 < r) (h4 : r ≤ 4) (hu : u ≤ r*126) : cached p r u = block p r u := by
  have casesR : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases casesR with rfl | rfl | rfl | rfl
  · exact PackedOuterEightV1.Memo.get_make 7 u (by change u < 128; omega) (block p 1)
  · exact PackedOuterEightV1.Memo.get_make 8 u (by change u < 256; omega) (block p 2)
  · exact PackedOuterEightV1.Memo.get_make 9 u (by change u < 512; omega) (block p 3)
  · rfl

private theorem sum_bound (l : List Nat) (W : Nat) (h : ∀ x ∈ l, x ≤ W) :
    l.sum ≤ l.length * W := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ha := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def selected (R : List Nat) : List (List Nat) :=
  (subparts R).filter (fun e => e.length != 0)

def attach (p : List (Nat × Nat)) (v : Nat) (R : List Nat) : Bool :=
  clear ((selected R).map (fun e => cached p e.length e.sum)) v

theorem attach_of_good {a t R : List Nat} {x : Nat}
    (hd : (a++t).Nodup) (good : Good (a++t))
    (hx : [x].Sublist a) (hR : R.Sublist t) (hR4 : R.length ≤ 4)
    (hT : ∀ x ∈ t, x ≤ 126) :
    attach (parts a) (block (parts a) 0 0) R = true := by
  have hnd := List.nodup_append.mp hd
  have desc : ∀ e ∈ selected R, e.Sublist t ∧ 0 < e.length ∧ e.length ≤ 4 ∧ e.sum ≤ e.length*126 := by
    intro e j
    have hm := List.mem_filter.mp j
    have eo := (mem_subparts _ _).mp hm.1
    have et := eo.trans hR
    have ep := bne_iff_ne.mp hm.2
    exact ⟨et,by omega,Nat.le_trans eo.length_le hR4,sum_bound _ _ (fun x hx => hT x (et.subset hx))⟩
  have mg : (selected R).map (fun e => cached (parts a) e.length e.sum) =
      (selected R).map (fun e => block (parts a) e.length e.sum) :=
    List.map_inj_left.mpr (fun e he =>
      cached_eq (desc e he).2.1 (desc e he).2.2.1 (desc e he).2.2.2)
  unfold attach
  rw [mg]
  apply clear_yes
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact block_nonzero_of_good hnd.1 good (desc e he).1 hx (desc e he).2.2.1
  · apply List.pairwise_map.mpr
    have nd : (selected R).Nodup :=
      List.Nodup.sublist List.filter_sublist (subparts_nodup (List.Nodup.sublist hR hnd.2.1))
    exact List.Pairwise.imp_of_mem
      (fun hu hv ne => blocks_disjoint hd good (desc _ hv).1 (desc _ hu).1 (Ne.symm ne)) nd
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    have ne : e ≠ [] := fun h => by
      have k := (desc e he).2.1
      rw [h] at k
      simp at k
    exact blocks_disjoint hd good (desc e he).1 (List.nil_sublist _) ne


private theorem orderedRange (p n : Nat) : (List.range' p n).Pairwise (· < ·) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_,ih _⟩
    intro a h
    obtain ⟨i,_,e⟩ := List.mem_range'.mp h
    omega

def listed (s : List Nat) : Bool :=
  decide (s ∈ A259544K4SurvivorsV1.tickets.map A259544K4SurvivorsV1.Ticket.support)

def rowCertified (w h b : Nat) : Bool :=
  let z := w-h
  let p := parts [0,b,z,w]
  let v := block p 0 0
  let E (c d : Nat) := attach p v [c,d]
  let T (c d x : Nat) := attach p v [c,d,x]
  let Bad (c d x y : Nat) := !(E x y) || !(T c x y) || !(T d x y) || !(attach p v [c,d,x,y]) || listed [0,b,c,d,x,y,z,w]
  bif v == 0 then true else
    OuterQuadSkeletonV1.graph E T Bad
      ((List.range' (b+1) (z-b-1)).filter (fun x => attach p v [x]))

set_option maxHeartbeats 3000000 in
theorem row_sound {w b c d x y z : Nat}
    (hs : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (hw : w ≤ 126)
    (g0 : Good [0,b,c,d,x,y,z,w])
    (hr : rowCertified w (w-z) b = true) : False := by
  have ns : ([0,b,c,d,x,y,z,w] : List Nat).Nodup := by simp; omega
  have g : Good ([0,b,z,w]++[c,d,x,y]) := MeanGoodPermutationV1.good_move_anchor ns g0
  let a := [0,b,z,w]
  let t := [c,d,x,y]
  let p := parts a
  let v := block p 0 0
  let E (c d : Nat) := attach p v [c,d]
  let T (c d x : Nat) := attach p v [c,d,x]
  let Bad (c d x y : Nat) := !(E x y) || !(T c x y) || !(T d x y) || !(attach p v [c,d,x,y]) || listed [0,b,c,d,x,y,z,w]
  let V := (List.range' (b+1) (z-b-1)).filter (fun x => attach p v [x])
  have hd : (a++t).Nodup := by simp [a,t]; omega
  have h0 : [0].Sublist a := List.Sublist.cons_cons _ (List.nil_sublist _)
  have hT : ∀ j ∈ t, j ≤ 126 := by
    intro j h
    simp only [t,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have base : v ≠ 0 :=
    block_nonzero_of_good (List.nodup_append.mp hd).1 g (List.nil_sublist t) h0 (by simp)
  have single (j : Nat) (hj : [j].Sublist t) (hlo : b < j) (hhi : j < z) : j ∈ V :=
    List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨j-(b+1),by omega,by omega⟩,
      attach_of_good hd g h0 hj (by change 1 ≤ 4; decide) hT⟩
  have sc : [c].Sublist t := List.Sublist.cons_cons _ (List.nil_sublist _)
  have sd : [d].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  have sx : [x].Sublist t := List.Sublist.cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have sy : [y].Sublist t := List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have scd : [c,d].Sublist t := List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _))
  have scx : [c,x].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have scy : [c,y].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons _
    (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have sdx : [d,x].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have sdy : [d,y].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have sxy : [x,y].Sublist t := List.Sublist.cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have scdx : [c,d,x].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have scdy : [c,d,y].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have scxy : [c,x,y].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have sdxy : [d,x,y].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have pcd : E c d = true := attach_of_good hd g h0 scd (by change 2 ≤ 4; decide) hT
  have pcx : E c x = true := attach_of_good hd g h0 scx (by change 2 ≤ 4; decide) hT
  have pcy : E c y = true := attach_of_good hd g h0 scy (by change 2 ≤ 4; decide) hT
  have pdx : E d x = true := attach_of_good hd g h0 sdx (by change 2 ≤ 4; decide) hT
  have pdy : E d y = true := attach_of_good hd g h0 sdy (by change 2 ≤ 4; decide) hT
  have pxy : E x y = true := attach_of_good hd g h0 sxy (by change 2 ≤ 4; decide) hT
  have qcdx : T c d x = true := attach_of_good hd g h0 scdx (by change 3 ≤ 4; decide) hT
  have qcdy : T c d y = true := attach_of_good hd g h0 scdy (by change 3 ≤ 4; decide) hT
  have qcxy : T c x y = true := attach_of_good hd g h0 scxy (by change 3 ≤ 4; decide) hT
  have qdxy : T d x y = true := attach_of_good hd g h0 sdxy (by change 3 ≤ 4; decide) hT
  have ALL : attach p v [c,d,x,y] = true :=
    attach_of_good hd g h0 (List.Sublist.refl _) (by change 4 ≤ 4; decide) hT
  have nl : listed [0,b,c,d,x,y,z,w] = false := by
    have neq : ¬ ([0,b,c,d,x,y,z,w] ∈
        A259544K4SurvivorsV1.tickets.map A259544K4SurvivorsV1.Ticket.support) := by
      intro h
      exact A259544K4SurvivorsV1.listed_not_good h g0
    simp [listed,neq]
  have BAD : Bad c d x y = false := by simp [Bad,pxy,qcxy,qdxy,ALL,nl]
  have graph : OuterQuadSkeletonV1.graph E T Bad V = true := by
    rw [rowCertified, show w - (w-z) = z by omega] at hr
    change (bif v == 0 then true else OuterQuadSkeletonV1.graph E T Bad V) = true at hr
    have hbeq : (v == 0) = false := by
      cases e : (v == 0)
      · rfl
      · exact (base (beq_iff_eq.mp e)).elim
    rwa [hbeq,cond_false] at hr
  exact OuterQuadSkeletonV1.graph_no_four ((orderedRange _ _).filter _)
    hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
    (single c sc (by omega) (by omega)) (single d sd (by omega) (by omega))
    (single x sx (by omega) (by omega)) (single y sy (by omega) (by omega))
    pcd pcx pcy pdx pdy qcdx qcdy graph BAD


end A259544K4OuterV1

#print axioms A259544K4OuterV1.paint_exact
#print axioms A259544K4OuterV1.block_marks
#print axioms A259544K4OuterV1.blocks_disjoint
#print axioms A259544K4OuterV1.block_nonzero_of_good
#print axioms A259544K4OuterV1.cached_eq
#print axioms A259544K4OuterV1.attach_of_good
#print axioms A259544K4OuterV1.row_sound


namespace A259544K4OuterV1

open PackedOuterEightV1 (Good)

/-- Strictly between the outer endpoints, the six-point subsystem is also good. -/
def MidSixLower : Prop :=
  ∀ b c d x y z : Nat, [b,c,d,x,y,z].Pairwise (· < ·) →
    Good [b,c,d,x,y,z] → b+31 ≤ z

/-- Exactly the 39,064 canonical triples used by the bounded replay.
    This is still a hypothesis; the JS census does not instantiate it. -/
def CanonicalCover : Prop :=
  ∀ w h b : Nat, 65 ≤ w → w ≤ 126 → 0 < b → b < h → h ≤ w →
    63 ≤ w-h → b+31 ≤ w-h → rowCertified w h b = true

private theorem canonical_8_false (seven : A259544SevenK4V1.TriangleProof)
    (six : MidSixLower) (cover : CanonicalCover) {b c d x y z w : Nat}
    (ord : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (hi : w ≤ 126) (ori : b+z < w) (g : Good [0,b,c,d,x,y,z,w]) : False := by
  have p : [0,b,c,d,x,y,z].Sublist [0,b,c,d,x,y,z,w] :=
    List.sublist_append_left [0,b,c,d,x,y,z] [w]
  have q : [b,c,d,x,y,z].Sublist [0,b,c,d,x,y,z,w] :=
    List.Sublist.cons 0 (List.sublist_append_left [b,c,d,x,y,z] [w])
  have se := A259544SevenK4V1.diameter7 seven (a:=0) (b:=b) (c:=c) (d:=d)
    (x:=x) (y:=y) (z:=z) (by simp; omega)
    (A259544SevenK4V1.restrict p g)
  have si := six b c d x y z (by simp; omega) (A259544SevenK4V1.restrict q g)
  have r := cover w (w-z) b (by omega) hi ord.1 (by omega) (by omega)
      (by omega) (by omega)
  exact row_sound ord hi g r

theorem canonical_cover_normalized (seven : A259544SevenK4V1.TriangleProof)
    (six : MidSixLower) (cover : CanonicalCover) {b c d x y z w : Nat}
    (ord : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (hi : w ≤ 126) (g : Good [0,b,c,d,x,y,z,w]) : False := by
  by_cases left : b+z<w
  · exact canonical_8_false seven six cover ord hi left g
  by_cases tie : b+z=w
  · let s := [0,b,c,d,x,y,z,w]
    have p : [0,w].Sublist s :=
      List.Sublist.cons_cons _ (List.singleton_sublist.mpr (by simp))
    have q : [b,z].Sublist s :=
      List.Sublist.cons _ (List.Sublist.cons_cons _ (List.singleton_sublist.mpr (by simp)))
    have e := g _ _ p q (by simp) (by simp) (by simp [tie])
    have e0 := (List.cons.inj e).1
    omega
  · have flip := A259544SevenK4V1.reflect [0,b,c,d,x,y,z,w] w (by
      intro u h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) g
    change Good [w-w,w-z,w-y,w-x,w-d,w-c,w-b,w-0] at flip
    rw [Nat.sub_self,Nat.sub_zero] at flip
    have o : 0 < w-z ∧ w-z < w-y ∧ w-y < w-x ∧ w-x < w-d ∧
      w-d < w-c ∧ w-c < w-b ∧ w-b < w :=
      ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    exact canonical_8_false seven six cover o hi (by omega) flip

theorem lowerEightOfCanonicalCover (seven : A259544SevenK4V1.TriangleProof)
    (six : MidSixLower) (cover : CanonicalCover)
    {s : List Nat} {m : Nat} (len : s.length = 8) (ord : s.Pairwise (· < ·))
    (good : Good s) (bd : ∀ x ∈ s, 0 < x ∧ x ≤ m) : 128 ≤ m := by
  obtain ⟨a,s1,rfl,n1⟩ := A259544SevenK4V1.uncons len
  obtain ⟨b,s2,rfl,n2⟩ := A259544SevenK4V1.uncons n1
  obtain ⟨c,s3,rfl,n3⟩ := A259544SevenK4V1.uncons n2
  obtain ⟨d,s4,rfl,n4⟩ := A259544SevenK4V1.uncons n3
  obtain ⟨x,s5,rfl,n5⟩ := A259544SevenK4V1.uncons n4
  obtain ⟨y,s6,rfl,n6⟩ := A259544SevenK4V1.uncons n5
  obtain ⟨z,s7,rfl,n7⟩ := A259544SevenK4V1.uncons n6
  obtain ⟨w,s8,rfl,n8⟩ := A259544SevenK4V1.uncons n7
  have q := List.eq_nil_of_length_eq_zero n8
  subst s8
  apply Nat.le_of_not_gt
  intro hm
  have lo := (bd _ List.mem_cons_self).1
  have hi := (bd w (by simp)).2
  simp at ord
  have s := A259544SevenK4V1.shift [a,b,c,d,x,y,z,w] a
    (by intro i h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) good
  change Good [a-a,b-a,c-a,d-a,x-a,y-a,z-a,w-a] at s
  rw [Nat.sub_self] at s
  exact canonical_cover_normalized seven six cover
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩ (by omega) s

#print axioms canonical_cover_normalized
#print axioms lowerEightOfCanonicalCover
end A259544K4OuterV1


namespace A259544K4BucketV1
open PackedOuterEightV1 (Good parts)
open A259544SevenK4V1 (layer layerHit)
open A259544K4OuterV1 (code12 retained block block_marks)

private theorem maskBit (i j : Nat) : (1 <<< i).testBit j = decide (i=j) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

private theorem layer_mark {a t : List Nat} {q : Nat} (st : t.Sublist a) :
    (layer a t.length q).testBit (t.sum*q) = true := by
  induction st with
  | slnil => simp [layer]
  | cons x t ih =>
    rename_i s a
    cases s with
    | nil => simp [layer]
    | cons k s =>
      rw [List.length_cons,layer,Nat.testBit_or]
      exact Bool.or_eq_true_iff.mpr (Or.inl ih)
  | cons_cons x t ih =>
    rw [List.length_cons,List.sum_cons,layer,Nat.add_mul,Nat.testBit_or]
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    rw [Nat.testBit_shiftLeft]
    simp [ih]

/-- Bitset of the means in exactly total cardinality k, in scale 12. -/
def bucket (a : List Nat) (r u k : Nat) : Nat :=
  bif r≤k then (layer a (k-r) (12/k)) <<< (u*(12/k)) else 0

theorem bucket_hit {a e : List Nat} {k i : Nat}
    (_hk : 0<k ∧ k≤4) (m : (bucket a e.length e.sum k).testBit i = true) :
    ∃ s : List Nat, s.Sublist a ∧ (s++e).length=k ∧ code12 (s++e).sum (s++e).length=i := by
  have rk : e.length≤k := by
    by_cases q : e.length≤k
    · exact q
    · simp [bucket,q] at m
  have hor : (bucket a e.length e.sum k).testBit i = true := m
  rw [bucket,decide_eq_true rk,cond_true,Nat.testBit_shiftLeft] at hor
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp hor
  have L := of_decide_eq_true lo
  obtain ⟨s,hs,len,bit⟩ := layerHit hi
  have sum : (s++e).length=k := by simp [len]; omega
  refine ⟨s,hs,sum,?_⟩
  rw [code12,sum,List.sum_append,Nat.add_mul]
  omega

theorem bucket_marks {a e s : List Nat} {k : Nat} (hs : s.Sublist a)
    (len : (s++e).length=k) :
    (bucket a e.length e.sum k).testBit (code12 (s++e).sum (s++e).length) = true := by
  simp only [List.length_append] at len
  have rk : e.length≤k := by omega
  have ksub : k-e.length=s.length := by omega
  have L := layer_mark (q:=12/k) hs
  rw [bucket,decide_eq_true rk,cond_true,Nat.testBit_shiftLeft,ksub]
  simp only [code12,List.length_append,len,List.sum_append,Nat.add_mul]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),by
    simpa only [Nat.add_sub_cancel] using L⟩

theorem buckets_disjoint {a t e : List Nat} (g : Good (a++t)) (he : e.Sublist t)
    {k l : Nat} (hk : 0<k∧k≤4) (hl : 0<l∧l≤4) (different : k≠l) :
    bucket a e.length e.sum k &&& bucket a e.length e.sum l = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases c : (bucket a e.length e.sum k).testBit i <;>
    cases d : (bucket a e.length e.sum l).testBit i
  all_goals first | rfl | skip
  obtain ⟨v,hv,kv,ev⟩ := bucket_hit hk c
  obtain ⟨w,hw,lw,ew⟩ := bucket_hit hl d
  have kvp : retained (v++e).sum (v++e).length := by simpa only [retained,kv] using hk
  have lwp : retained (w++e).sum (w++e).length := by simpa only [retained,lw] using hl
  have same := g _ _ (hv.append he) (hw.append he) kvp.1 lwp.1
     ((A259544K4OuterV1.code12_eq_iff kvp lwp).mp (ev.trans ew.symm))
  exact (different (kv.symm.trans ((congrArg List.length same).trans lw))).elim

def packed4 (p q r s : Nat) : Nat :=
  let u:=r|||s
  let v:=q|||u
  bif ((r&&&s)|||(q&&&u)|||(p&&&v)) == 0 then p|||v else 0

def fastBlock (a : List Nat) (r u : Nat) : Nat :=
  packed4 (bucket a r u 1) (bucket a r u 2) (bucket a r u 3) (bucket a r u 4)

private theorem packed4_ok {p q r s : Nat} (pq : p&&&q=0) (pr : p&&&r=0) (ps : p&&&s=0)
    (qr : q&&&r=0) (qs : q&&&s=0) (rs : r&&&s=0) :
    packed4 p q r s = p ||| (q ||| (r ||| s)) := by
  simp only [packed4,Nat.and_or_distrib_left,pq,pr,ps,qr,qs,rs,Nat.zero_or,beq_self_eq_true,cond_true]

theorem fastBlock_eq (a t e : List Nat) (ah : a.Nodup)
    (g : Good (a++t)) (he : e.Sublist t) :
    fastBlock a e.length e.sum = block (parts a) e.length e.sum := by
  have dis : ∀ k l : Nat, 0<k∧k≤4 → 0<l∧l≤4 → k≠l →
      bucket a e.length e.sum k &&& bucket a e.length e.sum l = 0 :=
    fun _ _ hk hl dd => buckets_disjoint g he hk hl dd
  rw [fastBlock,packed4_ok (dis _ _ (by decide) (by decide) (by decide))
    (dis _ _ (by decide) (by decide) (by decide)) (dis _ _ (by decide) (by decide) (by decide))
    (dis _ _ (by decide) (by decide) (by decide)) (dis _ _ (by decide) (by decide) (by decide))
    (dis _ _ (by decide) (by decide) (by decide))]
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,Bool.or_eq_true_iff,block_marks ah g he]
  constructor
  · rintro (p|p|p|p)
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
  · rintro ⟨s,hs,h0,code⟩
    have rr : 0 < (s++e).length ∧ (s++e).length≤4 := h0
    have key := bucket_marks (e:=e) hs (rfl : (s++e).length=(s++e).length)
    rw [code] at key
    have tt : (s++e).length=1 ∨ (s++e).length=2 ∨ (s++e).length=3 ∨ (s++e).length=4 := by omega
    rcases tt with t|t|t|t <;> rw [t] at key
    · exact Or.inl key
    · exact Or.inr (Or.inl key)
    · exact Or.inr (Or.inr (Or.inl key))
    · exact Or.inr (Or.inr (Or.inr key))

end A259544K4BucketV1
#print axioms A259544K4BucketV1.bucket_hit
#print axioms A259544K4BucketV1.bucket_marks
#print axioms A259544K4BucketV1.buckets_disjoint
#print axioms A259544K4BucketV1.fastBlock_eq


namespace A259544K4PlanV1

open PackedOuterEightV1 (Good parts subparts subparts_nodup mem_subparts)
open A259544SevenK4V1 (layer)
open A259544K4BucketV1 (bucket packed4 fastBlock fastBlock_eq)
open A259544K4OuterV1 (block blocks_disjoint block_nonzero_of_good)

def bit (q x : Nat) : Nat := 1 <<< (q*x)

structure Plan where
  base : Nat
  aa : Nat
  ab : Nat
  ac : Nat
  ba : Nat
  bb : Nat
  ca : Nat

def make (a : List Nat) : Plan :=
  ⟨fastBlock a 0 0, layer a 1 6, layer a 2 4, layer a 3 3, layer a 1 4,
    layer a 2 3, layer a 1 3⟩

def one (p : Plan) (u : Nat) : Nat :=
  packed4 (bit 12 u) (p.aa <<< (u*6)) (p.ab <<< (u*4)) (p.ac <<< (u*3))

def two (p : Plan) (u : Nat) : Nat :=
  packed4 0 (bit 6 u) (p.ba <<< (u*4)) (p.bb <<< (u*3))

def three (p : Plan) (u : Nat) : Nat :=
  packed4 0 0 (bit 4 u) (p.ca <<< (u*3))

def four (_p : Plan) (u : Nat) : Nat := bit 3 u

private theorem zlayer (a : List Nat) (q : Nat) : layer a 0 q = 1 := by
  cases a <;> rfl

theorem one_fast (a : List Nat) (u : Nat) : one (make a) u = fastBlock a 1 u := by
  simp [one,make,bit,fastBlock,bucket,zlayer,Nat.mul_comm]

theorem two_fast (a : List Nat) (u : Nat) : two (make a) u = fastBlock a 2 u := by
  simp [two,make,bit,fastBlock,bucket,zlayer,Nat.mul_comm]

theorem three_fast (a : List Nat) (u : Nat) : three (make a) u = fastBlock a 3 u := by
  simp [three,make,bit,fastBlock,bucket,zlayer,Nat.mul_comm]

theorem four_fast (a : List Nat) (u : Nat) : four (make a) u = fastBlock a 4 u := by
  simp [four,bit,fastBlock,bucket,zlayer,packed4,Nat.mul_comm]

def pick (c d x y : Nat) (k : Fin 16) : List Nat :=
  (subparts [c,d,x,y])[k.val]'(by change k.val<16; exact k.isLt)

def M (a : List Nat) (c d x y : Nat) (k : Fin 16) : Nat :=
  let e := pick c d x y k
  fastBlock a e.length e.sum

private theorem pick_sub (c d x y : Nat) (k : Fin 16) :
    (pick c d x y k).Sublist [c,d,x,y] :=
  (mem_subparts _ _).mp (List.getElem_mem _)

private theorem picked_inj {c d x y : Nat} (nd : ([c,d,x,y] : List Nat).Nodup)
    {i j : Fin 16} (eq : pick c d x y i = pick c d x y j) : i=j := by
  exact Fin.ext ((List.getElem_inj (subparts_nodup nd)).mp eq)

theorem M_valid {a : List Nat} {c d x y : Nat} {z : Nat}
    (nd : (a++[c,d,x,y]).Nodup) (g : Good (a++[c,d,x,y])) (hz : [z].Sublist a) :
    (∀ k : Fin 16, M a c d x y k ≠ 0) ∧
    ∀ i j : Fin 16, i≠j → M a c d x y i &&& M a c d x y j = 0 := by
  have nds := List.nodup_append.mp nd
  have M_eq (k : Fin 16) : M a c d x y k =
      block (parts a) (pick c d x y k).length (pick c d x y k).sum :=
    fastBlock_eq a [c,d,x,y] _ nds.1 g (pick_sub c d x y k)
  refine ⟨?_,?_⟩
  · intro k
    rw [M_eq]
    exact block_nonzero_of_good nds.1 g (pick_sub _ _ _ _ _) hz
      (Nat.le_trans (pick_sub _ _ _ _ _).length_le (by change (4 : Nat) ≤ 4; decide))
  · intro i j ne
    rw [M_eq,M_eq]
    exact blocks_disjoint nd g (pick_sub _ _ _ _ _) (pick_sub _ _ _ _ _) (fun e => ne (picked_inj nds.2.1 e))

def blend (M : Fin 16 → Nat) : List (Fin 16) → Nat
  | [] => 0
  | a::t => M a ||| blend M t

theorem blend_indep (M : Fin 16 → Nat)
    (h : ∀ i j, i≠j → M i &&& M j = 0) (p q : List (Fin 16))
    (sep : ∀ i ∈ p, ∀ j ∈ q, i ≠ j) : blend M p &&& blend M q = 0 := by
  induction p with
  | nil => simp [blend]
  | cons i p ih =>
    rw [blend,Nat.and_or_distrib_right,ih (fun a ha b hb => sep _ (List.mem_cons_of_mem _ ha) _ hb),Nat.or_zero]
    have nei : ∀ j∈q, i≠j := fun j hj => sep i List.mem_cons_self j hj
    clear ih sep
    induction q with
    | nil => simp [blend]
    | cons j q ih =>
      rw [blend,Nat.and_or_distrib_left,h i j (nei _ List.mem_cons_self),
        ih (fun a ha => nei _ (List.mem_cons_of_mem _ ha)),Nat.zero_or]

def cmp (m u : Nat) : Bool := u != 0 && m&&&u == 0

theorem cmp_yes {m u : Nat} (hn : u≠0) (hd : m&&&u=0) : cmp m u = true := by
  simp [cmp,hn,hd]

theorem blend_vs (M : Fin 16 → Nat) (nz : ∀ i, M i ≠ 0)
    (d : ∀ i j, i ≠ j → M i &&& M j = 0) (xs : List (Fin 16)) (j : Fin 16)
    (hn : j ∉ xs) : cmp (blend M xs) (M j) = true := by
  apply cmp_yes (nz j)
  have e := blend_indep M d xs [j] (by
    intro i hi k hk
    have t : k=j := by simpa using hk
    exact fun v => hn ((v.trans t) ▸ hi))
  simpa [blend] using e

end A259544K4PlanV1

#print axioms A259544K4PlanV1.one_fast
#print axioms A259544K4PlanV1.two_fast
#print axioms A259544K4PlanV1.three_fast
#print axioms A259544K4PlanV1.four_fast
#print axioms A259544K4PlanV1.M_valid
#print axioms A259544K4PlanV1.blend_indep
#print axioms A259544K4PlanV1.blend_vs

namespace A259544K4RowsFastV1
open A259544K4PlanV1 (Plan make one two three four M blend cmp cmp_yes blend_indep blend_vs M_valid
  one_fast two_fast three_fast four_fast)

structure Mark where
  coord : Nat
  bits : Nat

def vp (p : Plan) (x : Nat) : Mark := ⟨x,one p x⟩
def np (p : Plan) (c d : Nat) : Mark := ⟨d,one p d ||| two p (c+d)⟩
def tp (p : Plan) (c d x : Nat) : Mark :=
  ⟨x,one p x ||| two p (c+x) ||| two p (d+x) ||| three p (c+d+x)⟩
def mp1 (p : Plan) (c : Nat) : Nat := p.base ||| one p c
def mp2 (p : Plan) (c d : Nat) : Nat := mp1 p c ||| (np p c d).bits

def vertex (p : Plan) (x : Nat) : Option Mark :=
  let u:=one p x
  bif cmp p.base u then some ⟨x,u⟩ else none

def neighbor (p : Plan) (a : Mark) (m0 : Nat) (b : Mark) : Option Mark :=
  let v := m0|||b.bits
  bif m0&&&b.bits != 0 then none else
  let u := two p (a.coord+b.coord)
  bif cmp v u then some ⟨b.coord,b.bits|||u⟩ else none

def wedge (p : Plan) (a b : Mark) (m0 : Nat) (c : Mark) : Option Mark :=
  bif m0&&&c.bits != 0 then none else
  let u:=two p (b.coord+c.coord)
  let v:=m0|||c.bits
  bif !(cmp v u) then none else
  let t:=three p (a.coord+b.coord+c.coord)
  bif cmp (v|||u) t then some ⟨c.coord,c.bits|||u|||t⟩ else none

def bad (p : Plan) (a b : Mark) (m0 : Nat)
    (skip : Nat→Nat→Nat→Nat→Bool) (c d : Mark) : Bool :=
  bif c.bits&&&d.bits != 0 then true else
  let v:=m0|||c.bits|||d.bits
  let u:=two p (c.coord+d.coord)
  bif !(cmp v u) then true else
  let r:=three p (a.coord+c.coord+d.coord)
  let v:=v|||u
  bif !(cmp v r) then true else
  let s:=three p (b.coord+c.coord+d.coord)
  let v:=v|||r
  bif !(cmp v s) then true else
  let t:=four p (a.coord+b.coord+c.coord+d.coord)
  !(cmp (v|||s) t) || skip a.coord b.coord c.coord d.coord

def allAfter (f : Mark → List Mark → Bool) : List Mark → Bool
  | [] => true
  | a::t => f a t && allAfter f t

def row (w h b : Nat) (skip : Nat→Nat→Nat→Nat→Bool) : Bool :=
  let z := w-h
  let p := make [0,b,z,w]
  bif p.base==0 then true else
  let verts := (List.range' (b+1) (z-b-1)).filterMap (vertex p)
  allAfter (fun a as =>
    let m0:=p.base|||a.bits
    let ns:=as.filterMap (neighbor p a m0)
    allAfter (fun d ds =>
      let md:=m0|||d.bits
      let ts:=ds.filterMap (wedge p a d md)
      allAfter (fun x xs => xs.all (bad p a d md skip x)) ts) ns) verts

open PackedOuterEightV1 (Good)

theorem survive_core (p : Plan) (c d x y : Nat) (m : Fin 16 → Nat)
    (nz : ∀ i, m i ≠ 0) (dj : ∀ i j, i≠j → m i &&& m j = 0)
    (base : p.base = m 0)
    (sc : one p c = m 8) (sd : one p d = m 4) (sx : one p x = m 2) (sy : one p y = m 1)
    (ecd : two p (c+d) = m 12) (ecx : two p (c+x) = m 10) (ecy : two p (c+y) = m 9)
    (edx : two p (d+x) = m 6) (edy : two p (d+y) = m 5) (exy : two p (x+y) = m 3)
    (tcdx : three p (c+d+x) = m 14) (tcdy : three p (c+d+y) = m 13)
    (tcxy : three p (c+x+y) = m 11) (tdxy : three p (d+x+y) = m 7)
    (quad : four p (c+d+x+y) = m 15) (skip : Nat→Nat→Nat→Nat→Bool) :
    vertex p c = some (vp p c) ∧ vertex p d = some (vp p d) ∧
    vertex p x = some (vp p x) ∧ vertex p y = some (vp p y) ∧
    neighbor p (vp p c) (mp1 p c) (vp p d) = some (np p c d) ∧
    neighbor p (vp p c) (mp1 p c) (vp p x) = some (np p c x) ∧
    neighbor p (vp p c) (mp1 p c) (vp p y) = some (np p c y) ∧
    wedge p (vp p c) (np p c d) (mp2 p c d) (np p c x) = some (tp p c d x) ∧
    wedge p (vp p c) (np p c d) (mp2 p c d) (np p c y) = some (tp p c d y) ∧
    bad p (vp p c) (np p c d) (mp2 p c d) skip (tp p c d x) (tp p c d y) =
      skip c d x y := by
  have vc : cmp (m 0) (m 8) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0] 8 (by decide)
  have vd : cmp (m 0) (m 4) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0] 4 (by decide)
  have vx : cmp (m 0) (m 2) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0] 2 (by decide)
  have vy : cmp (m 0) (m 1) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0] 1 (by decide)
  have nc : cmp (m 0 ||| (m 8 ||| m 4)) (m 12) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4] 12 (by decide)
  have nx : cmp (m 0 ||| (m 8 ||| m 2)) (m 10) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,2] 10 (by decide)
  have ny : cmp (m 0 ||| (m 8 ||| m 1)) (m 9) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,1] 9 (by decide)
  have wc : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 2 ||| m 10))))) (m 6) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,2,10] 6 (by decide)
  have wd : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 2 ||| (m 10 ||| m 6)))))) (m 14) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,2,10,6] 14 (by decide)
  have we : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 1 ||| m 9))))) (m 5) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,1,9] 5 (by decide)
  have wf : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 1 ||| (m 9 ||| m 5)))))) (m 13) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,1,9,5] 13 (by decide)
  have bc : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 2 ||| (m 10 ||| (m 6 ||| (m 14 ||| (m 1 ||| (m 9 ||| (m 5 ||| m 13))))))))))) (m 3) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,2,10,6,14,1,9,5,13] 3 (by decide)
  have bd : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 2 ||| (m 10 ||| (m 6 ||| (m 14 ||| (m 1 ||| (m 9 ||| (m 5 ||| (m 13 ||| m 3)))))))))))) (m 11) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,2,10,6,14,1,9,5,13,3] 11 (by decide)
  have be : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 2 ||| (m 10 ||| (m 6 ||| (m 14 ||| (m 1 ||| (m 9 ||| (m 5 ||| (m 13 ||| (m 3 ||| m 11))))))))))))) (m 7) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,2,10,6,14,1,9,5,13,3,11] 7 (by decide)
  have bf : cmp (m 0 ||| (m 8 ||| (m 4 ||| (m 12 ||| (m 2 ||| (m 10 ||| (m 6 ||| (m 14 ||| (m 1 ||| (m 9 ||| (m 5 ||| (m 13 ||| (m 3 ||| (m 11 ||| m 7)))))))))))))) (m 15) = true := by
    simpa only [blend,Nat.or_zero] using blend_vs m nz dj [0,8,4,12,2,10,6,14,1,9,5,13,3,11,7] 15 (by decide)
  have ia : (m 0 ||| m 8) &&& (m 4) = 0 := by
    simpa only [blend,Nat.or_zero] using blend_indep m dj [0,8] [4] (by decide)
  have ib : (m 0 ||| m 8) &&& (m 2) = 0 := by
    simpa only [blend,Nat.or_zero] using blend_indep m dj [0,8] [2] (by decide)
  have ic : (m 0 ||| m 8) &&& (m 1) = 0 := by
    simpa only [blend,Nat.or_zero] using blend_indep m dj [0,8] [1] (by decide)
  have id : (m 0 ||| (m 8 ||| (m 4 ||| m 12))) &&& (m 2 ||| m 10) = 0 := by
    simpa only [blend,Nat.or_zero] using blend_indep m dj [0,8,4,12] [2,10] (by decide)
  have ie : (m 0 ||| (m 8 ||| (m 4 ||| m 12))) &&& (m 1 ||| m 9) = 0 := by
    simpa only [blend,Nat.or_zero] using blend_indep m dj [0,8,4,12] [1,9] (by decide)
  have ig : (m 2 ||| (m 10 ||| (m 6 ||| m 14))) &&& (m 1 ||| (m 9 ||| (m 5 ||| m 13))) = 0 := by
    simpa only [blend,Nat.or_zero] using blend_indep m dj [2,10,6,14] [1,9,5,13] (by decide)

  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [cond_true,vertex,vp,base,sc,vc]
  · simp only [cond_true,vertex,vp,base,sd,vd]
  · simp only [cond_true,vertex,vp,base,sx,vx]
  · simp only [cond_true,vertex,vp,base,sy,vy]

  · simp only [cond_true,cond_false,Nat.or_assoc,neighbor,vp,np,mp1,sc,base,sd,ecd,ia,nc,bne_self_eq_false]
  · simp only [cond_true,cond_false,Nat.or_assoc,neighbor,vp,np,mp1,sc,base,sx,ecx,ib,nx,bne_self_eq_false]
  · simp only [cond_true,cond_false,Nat.or_assoc,neighbor,vp,np,mp1,sc,base,sy,ecy,ic,ny,bne_self_eq_false]

  · simp only [cond_true,cond_false,Nat.or_assoc,wedge,vp,np,tp,mp1,mp2,sc,sd,sx,base,ecd,ecx,edx,tcdx,id,wc,wd,bne_self_eq_false,Bool.not_true]

  · simp only [cond_true,cond_false,Nat.or_assoc,wedge,vp,np,tp,mp1,mp2,sc,sd,sy,base,ecd,ecy,edy,tcdy,ie,we,wf,bne_self_eq_false,Bool.not_true]

  · simp only [cond_false,Nat.or_assoc,bad,vp,np,tp,mp1,mp2,sc,sd,sx,sy,base,ecd,ecx,ecy,edx,edy,exy,tcdx,tcdy,tcxy,tdxy,quad,ig,bc,bd,be,bf,bne_self_eq_false,Bool.not_true,Bool.false_or]

end A259544K4RowsFastV1

#print axioms A259544K4RowsFastV1.survive_core

namespace A259544K4SmallV1
open PackedOuterEightV1 (subparts subparts_nodup mem_subparts)
open A259544K4BucketV1 (bucket bucket_hit bucket_marks packed4 fastBlock)
open A259544K4OuterV1 (retained code12 code12_eq_iff)
open A259544K4PlanV1 (pick M)

def SmallGood (s : List Nat) : Prop :=
  ∀ u v : List Nat, u.Sublist s → v.Sublist s → 0 < u.length → 0 < v.length →
    u.length ≤ 4 → v.length ≤ 4 → u.sum*v.length = v.sum*u.length → u=v

theorem small_perm {s t : List Nat} (ps : s.Perm t) (nd : s.Nodup) (g : SmallGood s) :
    SmallGood t := by
  intro u v hu hv u0 v0 u4 v4 cross
  have nt := ps.nodup_iff.mp nd
  obtain ⟨p,pu,hp⟩ := List.exists_perm_sublist hu ps.symm
  obtain ⟨q,qv,hq⟩ := List.exists_perm_sublist hv ps.symm
  have h : p = q := g _ _ hp hq (by rwa [pu.length_eq]) (by rwa [qv.length_eq])
    (by rwa [pu.length_eq]) (by rwa [qv.length_eq])
    (by rwa [pu.sum_nat,qv.sum_nat,pu.length_eq,qv.length_eq])
  apply MeanGoodPermutationV1.sublists_eq nt hu hv
  intro j
  calc
    j∈u ↔ j∈p := pu.mem_iff.symm
    _ ↔ j∈q := by rw [h]
    _ ↔ j∈v := qv.mem_iff

theorem small_move_anchor {b c d x y z w : Nat}
    (nd : ([0,b,c,d,x,y,z,w] : List Nat).Nodup)
    (g : SmallGood [0,b,c,d,x,y,z,w]) :
    SmallGood ([0,b,z,w]++[c,d,x,y]) := by
  let p : List Nat := [0,b]
  let i : List Nat := [c,d,x,y]
  let t : List Nat := [z,w]
  have h : (p++(i++t)).Perm (p++(t++i)) := List.Perm.append_left _ List.perm_append_comm
  exact small_perm h nd g

theorem small_buckets_disjoint {a t e : List Nat} (g : SmallGood (a++t)) (he : e.Sublist t)
    {k l : Nat} (hk : 0<k∧k≤4) (hl : 0<l∧l≤4) (different : k≠l) :
    bucket a e.length e.sum k &&& bucket a e.length e.sum l = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases c : (bucket a e.length e.sum k).testBit i <;>
    cases d : (bucket a e.length e.sum l).testBit i
  all_goals first | rfl | skip
  obtain ⟨v,hv,kv,ev⟩ := bucket_hit hk c
  obtain ⟨w,hw,lw,ew⟩ := bucket_hit hl d
  have kvp : retained (v++e).sum (v++e).length := by simpa only [retained,kv] using hk
  have lwp : retained (w++e).sum (w++e).length := by simpa only [retained,lw] using hl
  have same := g _ _ (hv.append he) (hw.append he) kvp.1 lwp.1 kvp.2 lwp.2
     ((A259544K4OuterV1.code12_eq_iff kvp lwp).mp (ev.trans ew.symm))
  exact (different (kv.symm.trans ((congrArg List.length same).trans lw))).elim


private theorem packed4_ok {p q r s : Nat} (pq : p&&&q=0) (pr : p&&&r=0) (ps : p&&&s=0)
    (qr : q&&&r=0) (qs : q&&&s=0) (rs : r&&&s=0) :
    packed4 p q r s = p ||| (q ||| (r ||| s)) := by
  simp only [packed4,Nat.and_or_distrib_left,pq,pr,ps,qr,qs,rs,Nat.zero_or,beq_self_eq_true,cond_true]


theorem mask_marks {a t e : List Nat} (g : SmallGood (a++t)) (he : e.Sublist t) (i : Nat) :
    (fastBlock a e.length e.sum).testBit i = true ↔
    ∃ s : List Nat, s.Sublist a ∧ retained (s++e).sum (s++e).length ∧
       code12 (s++e).sum (s++e).length=i := by
  have dis : ∀ k l : Nat, 0<k∧k≤4 → 0<l∧l≤4 → k≠l →
      bucket a e.length e.sum k &&& bucket a e.length e.sum l = 0 :=
    fun _ _ hk hl dd => small_buckets_disjoint g he hk hl dd
  rw [fastBlock,packed4_ok (dis _ _ (by decide) (by decide) (by decide))
    (dis _ _ (by decide) (by decide) (by decide)) (dis _ _ (by decide) (by decide) (by decide))
    (dis _ _ (by decide) (by decide) (by decide)) (dis _ _ (by decide) (by decide) (by decide))
    (dis _ _ (by decide) (by decide) (by decide))]
  simp only [Nat.testBit_or,Bool.or_eq_true_iff]
  constructor
  · rintro (p|p|p|p)
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
    · obtain ⟨s,hs,len,b⟩ := bucket_hit (by decide) p
      exact ⟨s,hs,by simp [retained,len],b⟩
  · rintro ⟨s,hs,h0,code⟩
    have rr : 0 < (s++e).length ∧ (s++e).length≤4 := h0
    have key := bucket_marks (e:=e) hs (rfl : (s++e).length=(s++e).length)
    rw [code] at key
    have tt : (s++e).length=1 ∨ (s++e).length=2 ∨ (s++e).length=3 ∨ (s++e).length=4 := by omega
    rcases tt with t|t|t|t <;> rw [t] at key
    · exact Or.inl key
    · exact Or.inr (Or.inl key)
    · exact Or.inr (Or.inr (Or.inl key))
    · exact Or.inr (Or.inr (Or.inr key))


private theorem recover_extra {a t s e : List Nat}
    (hd : (a++t).Nodup) (hs : s.Sublist a) (he : e.Sublist t) :
    (s++e).filter (fun i => decide (i∈t)) = e := by
  have h := List.nodup_append.mp hd
  have ea : s.filter (fun i => decide (i∈t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have n : x ∉ t := fun hy => h.2.2 x (hs.subset hx) x hy rfl
    simp [n]
  have ee : e.filter (fun i => decide (i∈t)) = e :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (he.subset hx))
  rw [List.filter_append,ea,ee,List.nil_append]


theorem small_masks_disjoint {a t e f : List Nat}
    (hd : (a++t).Nodup) (good : SmallGood (a++t))
    (he : e.Sublist t) (hf : f.Sublist t) (n : e ≠ f) :
    (fastBlock a e.length e.sum &&& fastBlock a f.length f.sum) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases A : (fastBlock a e.length e.sum).testBit i <;>
    cases B : (fastBlock a f.length f.sum).testBit i
  all_goals first | rfl | skip
  obtain ⟨s,hs,ls,es⟩ := (mask_marks good he i).mp A
  obtain ⟨t',ht,lt,et⟩ := (mask_marks good hf i).mp B
  have rel := (code12_eq_iff ls lt).mp (es.trans et.symm)
  have eq := good _ _ (hs.append he) (ht.append hf) ls.1 lt.1 ls.2 lt.2 rel
  have ce := congrArg (fun ys : List Nat => ys.filter (fun j => decide (j∈t))) eq
  rw [recover_extra hd hs he,recover_extra hd ht hf] at ce
  exact (n ce).elim

theorem small_mask_nonzero {a t e : List Nat} {x : Nat}
    (good : SmallGood (a++t)) (he : e.Sublist t) (hx : [x].Sublist a)
    (h4 : e.length≤4) : fastBlock a e.length e.sum ≠ 0 := by
  by_cases z : e.length = 0
  · have p : retained ([x]++e).sum ([x]++e).length := by
      unfold retained
      simp [z]
    have h := (mask_marks good he (code12 ([x]++e).sum ([x]++e).length)).mpr ⟨[x],hx,p,rfl⟩
    intro c
    rw [c,Nat.zero_testBit] at h
    contradiction
  · have p : retained ([]++e).sum ([]++e).length := by
      unfold retained
      simp only [List.nil_append]
      exact ⟨by omega, h4⟩
    have h := (mask_marks good he (code12 ([]++e).sum ([]++e).length)).mpr
      ⟨[],List.nil_sublist _,p,rfl⟩
    intro c
    rw [c,Nat.zero_testBit] at h
    contradiction

theorem small_M_valid {a : List Nat} {c d x y : Nat} {z : Nat}
    (nd : (a++[c,d,x,y]).Nodup) (g : SmallGood (a++[c,d,x,y])) (hz : [z].Sublist a) :
    (∀ k : Fin 16, M a c d x y k ≠ 0) ∧
    ∀ i j : Fin 16, i≠j → M a c d x y i &&& M a c d x y j = 0 := by
  have nds := List.nodup_append.mp nd
  have ps (k : Fin 16) : (pick c d x y k).Sublist [c,d,x,y] :=
    (mem_subparts _ _).mp (List.getElem_mem _)
  refine ⟨?_,?_⟩
  · intro k
    exact small_mask_nonzero g (ps k) hz
      (Nat.le_trans (ps k).length_le (by change (4 : Nat) ≤ 4; decide))
  · intro i j ne
    apply small_masks_disjoint nd g (ps i) (ps j)
    intro e
    exact ne (Fin.ext ((List.getElem_inj (subparts_nodup nds.2.1)).mp e))

end A259544K4SmallV1

#print axioms A259544K4SmallV1.small_perm
#print axioms A259544K4SmallV1.small_move_anchor
#print axioms A259544K4SmallV1.mask_marks
#print axioms A259544K4SmallV1.small_masks_disjoint
#print axioms A259544K4SmallV1.small_mask_nonzero
#print axioms A259544K4SmallV1.small_M_valid

namespace A259544K4RowsFastV1
open A259544K4PlanV1 (Plan make one two three four M cmp one_fast two_fast three_fast four_fast)
open A259544K4SmallV1 (SmallGood small_M_valid small_move_anchor)

def Survives (p : Plan) (c d x y : Nat) (skip : Nat→Nat→Nat→Nat→Bool) : Prop :=
    vertex p c = some (vp p c) ∧ vertex p d = some (vp p d) ∧
    vertex p x = some (vp p x) ∧ vertex p y = some (vp p y) ∧
    neighbor p (vp p c) (mp1 p c) (vp p d) = some (np p c d) ∧
    neighbor p (vp p c) (mp1 p c) (vp p x) = some (np p c x) ∧
    neighbor p (vp p c) (mp1 p c) (vp p y) = some (np p c y) ∧
    wedge p (vp p c) (np p c d) (mp2 p c d) (np p c x) = some (tp p c d x) ∧
    wedge p (vp p c) (np p c d) (mp2 p c d) (np p c y) = some (tp p c d y) ∧
    bad p (vp p c) (np p c d) (mp2 p c d) skip (tp p c d x) (tp p c d y) =
      skip c d x y

theorem surviveSmall {a : List Nat} {c d x y t : Nat}
    (nd : (a++[c,d,x,y]).Nodup) (g : SmallGood (a++[c,d,x,y]))
    (ht : [t].Sublist a) (skip : Nat→Nat→Nat→Nat→Bool) :
    Survives (make a) c d x y skip := by
  obtain ⟨nz,dj⟩ := small_M_valid nd g ht
  exact survive_core (make a) c d x y (M a c d x y) nz dj
    rfl
    (by rw [one_fast] <;> rfl)
    (by rw [one_fast] <;> rfl)
    (by rw [one_fast] <;> rfl)
    (by rw [one_fast] <;> rfl)
    (by rw [two_fast] <;> rfl)
    (by rw [two_fast] <;> rfl)
    (by rw [two_fast] <;> rfl)
    (by rw [two_fast] <;> rfl)
    (by rw [two_fast] <;> rfl)
    (by rw [two_fast] <;> rfl)
    (by simp only [three_fast,Nat.add_assoc] <;> rfl)
    (by simp only [three_fast,Nat.add_assoc] <;> rfl)
    (by simp only [three_fast,Nat.add_assoc] <;> rfl)
    (by simp only [three_fast,Nat.add_assoc] <;> rfl)
    (by simp only [four_fast,Nat.add_assoc] <;> rfl) skip

private theorem vertex_coord {p : Plan} {a : Nat} {b : Mark} (ok : vertex p a = some b) :
    b.coord = a := by
  cases h : cmp p.base (one p a) with
  | false => simp only [vertex,h,cond_false] at ok; contradiction
  | true =>
    rw [vertex,h,cond_true] at ok
    cases ok
    rfl

private theorem neighbor_coord {p : Plan} {a c b : Mark} {m : Nat}
    (ok : neighbor p a m c = some b) : b.coord = c.coord := by
  cases h : (m&&&c.bits != 0) with
  | true => simp only [neighbor,h,cond_true] at ok; contradiction
  | false =>
    cases h' : cmp (m|||c.bits) (two p (a.coord+c.coord)) with
    | false => simp only [neighbor,h,cond_false,h'] at ok; contradiction
    | true =>
      simp only [neighbor,h,cond_false,h',cond_true] at ok
      cases ok
      rfl

private theorem wedge_coord {p : Plan} {a d c b : Mark} {m : Nat}
    (ok : wedge p a d m c = some b) : b.coord = c.coord := by
  cases h : (m&&&c.bits != 0) with
  | true => simp only [wedge,h,cond_true] at ok; contradiction
  | false =>
    cases h' : cmp (m|||c.bits) (two p (d.coord+c.coord)) with
    | false => simp only [wedge,h,h',cond_false,Bool.not_false,cond_true] at ok; contradiction
    | true =>
      cases h'' : cmp (m|||c.bits|||two p (d.coord+c.coord)) (three p (a.coord+d.coord+c.coord)) with
      | false => simp only [wedge,h,h',h'',Bool.not_true,cond_false] at ok; contradiction
      | true =>
        simp only [wedge,h,h',h'',Bool.not_true,cond_false,cond_true] at ok
        cases ok
        rfl

private theorem ordered_range (a n : Nat) : (List.range' a n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_,ih _⟩
    intro u hu
    obtain ⟨j,_,e⟩ := List.mem_range'.mp hu
    omega

private theorem ordered_map {α : Type} (l : List α) (key : α→Nat) (f : α→Option Mark)
    (ho : l.Pairwise (fun a b => key a < key b))
    (eq : ∀ a m, f a = some m → m.coord=key a) :
    (l.filterMap f).Pairwise (fun a b => a.coord < b.coord) := by
  exact List.pairwise_filterMap.mpr (ho.imp (by
    intro a b lt ma qa mb qb
    rwa [eq a ma qa,eq b mb qb]))

private theorem suffix {f : Mark → List Mark → Bool} {l : List Mark} {a : Mark}
    (ord : l.Pairwise (fun c d => c.coord<d.coord)) (ha : a∈l)
    (ok : allAfter f l = true) : ∃ t : List Mark, f a t = true ∧
    t.Pairwise (fun c d => c.coord<d.coord) ∧
    ∀ b∈l, a.coord<b.coord → b∈t := by
  induction l with
  | nil => simp at ha
  | cons h l ih =>
    have idx := List.pairwise_cons.mp ord
    have cases' : f h l = true ∧ allAfter f l = true := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp ha with eq | inside
    · subst a
      refine ⟨l,cases'.1,idx.2,?_⟩
      intro b hb lt
      rcases List.mem_cons.mp hb with eq | hb
      · subst b
        omega
      · exact hb
    · obtain ⟨t,step,pair,tail⟩ := ih idx.2 inside cases'.2
      refine ⟨t,step,pair,?_⟩
      intro b hb lt
      rcases List.mem_cons.mp hb with eq | hb
      · subst b
        have opposite := idx.1 _ inside
        omega
      · exact tail b hb lt

set_option maxHeartbeats 4000000 in
theorem row_sound_small {w b c d x y z : Nat}
    (ord : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (g0 : SmallGood [0,b,c,d,x,y,z,w]) (skip : Nat → Nat → Nat → Nat → Bool)
    (ok : row w (w-z) b skip = true) : skip c d x y = true := by
  rcases ord with ⟨hb,hbc,hcd,hdx,hxy,hyz,hzw⟩
  have ns : ([0,b,c,d,x,y,z,w] : List Nat).Nodup := by simp; omega
  let a := [0,b,z,w]
  let p := make a
  have nd : (a++[c,d,x,y]).Nodup := by simp [a]; omega
  have gs := small_move_anchor ns g0
  have za : [0].Sublist a := List.Sublist.cons_cons _ (List.nil_sublist _)
  have base : p.base ≠ 0 := (small_M_valid nd gs za).1 0
  have hbeq : (p.base==0)=false := by simp [base]
  have sv : Survives p c d x y skip := surviveSmall nd gs za skip
  rcases sv with ⟨checkC,checkD,checkX,checkY,neD,neX,neY,weX,weY,atEnd⟩
  let V := (List.range' (b+1) (z-b-1)).filterMap (vertex p)
  let C := vp p c
  let D := vp p d
  let X := vp p x
  let Y := vp p y
  have vmem (j : Nat) (hlo : b < j) (hhi : j < z) (jok : vertex p j = some (vp p j)) :
      vp p j∈V :=
    List.mem_filterMap.mpr ⟨j,List.mem_range'.mpr ⟨j-(b+1),by omega,by omega⟩,jok⟩
  have oc : V.Pairwise (fun j k => j.coord<k.coord) :=
    ordered_map _ id _ (ordered_range _ _) (fun _ _ => vertex_coord)
  rw [row, show w-(w-z)=z by omega] at ok
  change (bif p.base==0 then true else allAfter _ V) = true at ok
  rw [hbeq,cond_false] at ok
  obtain ⟨ca,ck,pca,tca⟩ := suffix oc (vmem c hbc (by omega) checkC) ok
  have cd : D∈ca := tca D (vmem d (by omega) (by omega) checkD) hcd
  have cx : X∈ca := tca X (vmem x (by omega) (by omega) checkX) (show C.coord<X.coord from by change c<x; omega)
  have cy : Y∈ca := tca Y (vmem y (by omega) hyz checkY) (show C.coord<Y.coord from by change c<y; omega)
  let N := ca.filterMap (neighbor p C (mp1 p c))
  let Dn := np p c d
  let Xn := np p c x
  let Yn := np p c y
  change allAfter _ N = true at ck
  have od : N.Pairwise (fun j k => j.coord<k.coord) :=
    ordered_map _ Mark.coord _ pca (fun _ _ => neighbor_coord)
  have ndm : Dn∈N := List.mem_filterMap.mpr ⟨D,cd,neD⟩
  have nxm : Xn∈N := List.mem_filterMap.mpr ⟨X,cx,neX⟩
  have nym : Yn∈N := List.mem_filterMap.mpr ⟨Y,cy,neY⟩
  obtain ⟨da,dk,pda,tda⟩ := suffix od ndm ck
  have dx : Xn∈da := tda Xn nxm hdx
  have dy : Yn∈da := tda Yn nym (show Dn.coord<Yn.coord from by change d<y; omega)
  let W := da.filterMap (wedge p C Dn (mp2 p c d))
  let Xw := tp p c d x
  let Yw := tp p c d y
  change allAfter _ W = true at dk
  have ow : W.Pairwise (fun j k => j.coord<k.coord) :=
    ordered_map _ Mark.coord _ pda (fun _ _ => wedge_coord)
  have wxm : Xw∈W := List.mem_filterMap.mpr ⟨Xn,dx,weX⟩
  have wym : Yw∈W := List.mem_filterMap.mpr ⟨Yn,dy,weY⟩
  obtain ⟨xa,xk,_,txa⟩ := suffix ow wxm dk
  have yx : Yw∈xa := txa Yw wym hxy
  have chk := List.all_eq_true.mp xk Yw yx
  change bad p C Dn (mp2 p c d) skip Xw Yw = true at chk
  exact atEnd ▸ chk

end A259544K4RowsFastV1

#print axioms A259544K4RowsFastV1.surviveSmall
#print axioms A259544K4RowsFastV1.row_sound_small

namespace A259544K4RowsFastV1
open A259544K4PlanV1 (Plan make M)
open A259544K4SmallV1 (SmallGood small_M_valid small_move_anchor)

def rowCut (w h b : Nat) (keepC keepD : Nat→Bool) (skip : Nat→Nat→Nat→Nat→Bool) : Bool :=
  let z := w-h
  let p := make [0,b,z,w]
  bif p.base==0 then true else
  let verts := (List.range' (b+1) (z-b-1)).filterMap (vertex p)
  allAfter (fun a as =>
    bif keepC a.coord then
    let m0:=p.base|||a.bits
    let ns:=as.filterMap (neighbor p a m0)
    allAfter (fun d ds =>
      bif keepD d.coord then
      let md:=m0|||d.bits
      let ts:=ds.filterMap (wedge p a d md)
      allAfter (fun x xs => xs.all (bad p a d md skip x)) ts else true) ns else true) verts


set_option maxHeartbeats 4000000 in
theorem row_cut_sound_small {w b c d x y z : Nat}
    (ord : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (g0 : SmallGood [0,b,c,d,x,y,z,w]) (keepC keepD : Nat → Bool)
    (hc0 : keepC c=true) (hd0 : keepD d=true) (skip : Nat → Nat → Nat → Nat → Bool)
    (ok : rowCut w (w-z) b keepC keepD skip = true) : skip c d x y = true := by
  rcases ord with ⟨hb,hbc,hcd,hdx,hxy,hyz,hzw⟩
  have ns : ([0,b,c,d,x,y,z,w] : List Nat).Nodup := by simp; omega
  let a := [0,b,z,w]
  let p := make a
  have nd : (a++[c,d,x,y]).Nodup := by simp [a]; omega
  have gs := small_move_anchor ns g0
  have za : [0].Sublist a := List.Sublist.cons_cons _ (List.nil_sublist _)
  have base : p.base ≠ 0 := (small_M_valid nd gs za).1 0
  have hbeq : (p.base==0)=false := by simp [base]
  have sv : Survives p c d x y skip := surviveSmall nd gs za skip
  rcases sv with ⟨checkC,checkD,checkX,checkY,neD,neX,neY,weX,weY,atEnd⟩
  let V := (List.range' (b+1) (z-b-1)).filterMap (vertex p)
  let C := vp p c
  let D := vp p d
  let X := vp p x
  let Y := vp p y
  have vmem (j : Nat) (hlo : b < j) (hhi : j < z) (jok : vertex p j = some (vp p j)) :
      vp p j∈V :=
    List.mem_filterMap.mpr ⟨j,List.mem_range'.mpr ⟨j-(b+1),by omega,by omega⟩,jok⟩
  have oc : V.Pairwise (fun j k => j.coord<k.coord) :=
    ordered_map _ id _ (ordered_range _ _) (fun _ _ => vertex_coord)
  rw [rowCut, show w-(w-z)=z by omega] at ok
  change (bif p.base==0 then true else allAfter _ V) = true at ok
  rw [hbeq,cond_false] at ok
  obtain ⟨ca,ck,pca,tca⟩ := suffix oc (vmem c hbc (by omega) checkC) ok
  have cd : D∈ca := tca D (vmem d (by omega) (by omega) checkD) hcd
  have cx : X∈ca := tca X (vmem x (by omega) (by omega) checkX) (show C.coord<X.coord from by change c<x; omega)
  have cy : Y∈ca := tca Y (vmem y (by omega) hyz checkY) (show C.coord<Y.coord from by change c<y; omega)
  let N := ca.filterMap (neighbor p C (mp1 p c))
  let Dn := np p c d
  let Xn := np p c x
  let Yn := np p c y
  simp only [show (vp p c).coord=c from rfl,hc0,cond_true] at ck
  change allAfter _ N = true at ck
  have od : N.Pairwise (fun j k => j.coord<k.coord) :=
    ordered_map _ Mark.coord _ pca (fun _ _ => neighbor_coord)
  have ndm : Dn∈N := List.mem_filterMap.mpr ⟨D,cd,neD⟩
  have nxm : Xn∈N := List.mem_filterMap.mpr ⟨X,cx,neX⟩
  have nym : Yn∈N := List.mem_filterMap.mpr ⟨Y,cy,neY⟩
  obtain ⟨da,dk,pda,tda⟩ := suffix od ndm ck
  have dx : Xn∈da := tda Xn nxm hdx
  have dy : Yn∈da := tda Yn nym (show Dn.coord<Yn.coord from by change d<y; omega)
  let W := da.filterMap (wedge p C Dn (mp2 p c d))
  let Xw := tp p c d x
  let Yw := tp p c d y
  simp only [show Dn.coord=d from rfl,hd0,cond_true] at dk
  change allAfter _ W = true at dk
  have ow : W.Pairwise (fun j k => j.coord<k.coord) :=
    ordered_map _ Mark.coord _ pda (fun _ _ => wedge_coord)
  have wxm : Xw∈W := List.mem_filterMap.mpr ⟨Xn,dx,weX⟩
  have wym : Yw∈W := List.mem_filterMap.mpr ⟨Yn,dy,weY⟩
  obtain ⟨xa,xk,_,txa⟩ := suffix ow wxm dk
  have yx : Yw∈xa := txa Yw wym hxy
  have chk := List.all_eq_true.mp xk Yw yx
  change bad p C Dn (mp2 p c d) skip Xw Yw = true at chk
  exact atEnd ▸ chk


end A259544K4RowsFastV1
#print axioms A259544K4RowsFastV1.row_cut_sound_small

namespace A259544K4RowsFastV1

open A259544K4SmallV1 (SmallGood)
def lowerBand (w h : Nat) : Bool :=
  (List.range' 1 (min (h-1) (w-h-31))).all (fun b => row w h b (fun _ _ _ _ => false))
def width (w : Nat) : Bool :=
  (List.range' 2 (w-64)).all (lowerBand w)


theorem row_from_width {w b z : Nat}
    (b0 : 0<b) (ori : b+z<w) (lower : 63≤z) (middle : b+31≤z)
    (cert : width w=true) :
    row w (w-z) b (fun _ _ _ _ => false)=true := by
  let h := w-z
  have hr : h∈List.range' 2 (w-64) :=
    List.mem_range'.mpr ⟨h-2,by dsimp [h]; omega,by dsimp [h]; omega⟩
  have bc : b≤min (h-1) (w-h-31) :=
    Nat.le_min.mpr ⟨by dsimp [h]; omega,by dsimp [h]; omega⟩
  have br : b ∈ List.range' 1 (min (h-1) (w-h-31)) :=
    List.mem_range'.mpr ⟨b-1,by omega,by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp cert h hr) b br

theorem h2_interval {cap : Nat} (cert : ∀ w : Nat, 65≤w → w≤cap → width w = true)
    {w b c d x y z : Nat}
    (ord : 0<b ∧ b<c ∧ c<d ∧ d<x ∧ x<y ∧ y<z ∧ z<w)
    (ori : b+z<w) (lower : 63≤z) (middle : b+31≤z) (ub : w≤cap)
    (good : SmallGood [0,b,c,d,x,y,z,w]) : False := by
  have cw := cert w (by omega) ub
  have row := row_from_width ord.1 ori lower middle cw
  exact Bool.false_ne_true (row_sound_small ord good _ row)

set_option maxRecDepth 8192
set_option maxHeartbeats 60000000

theorem w65 : width 65=true := by decide +kernel
theorem w66 : width 66=true := by decide +kernel
theorem w67 : width 67=true := by decide +kernel
theorem w68 : width 68=true := by decide +kernel

theorem h2_low_window {w b c d x y z : Nat}
    (ord : 0<b ∧ b<c ∧ c<d ∧ d<x ∧ x<y ∧ y<z ∧ z<w)
    (ori : b+z<w) (lower : 63≤z) (middle : b+31≤z) (ub : w≤68)
    (good : SmallGood [0,b,c,d,x,y,z,w]) : False := by
  apply h2_interval (cap:=68) _ ord ori lower middle ub good
  intro w lo hi
  have e : w=65 ∨ w=66 ∨ w=67 ∨ w=68 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact w65
  · exact w66
  · exact w67
  · exact w68

end A259544K4RowsFastV1
#print axioms A259544K4RowsFastV1.row_from_width
#print axioms A259544K4RowsFastV1.h2_interval
#print axioms A259544K4RowsFastV1.w65
#print axioms A259544K4RowsFastV1.w66
#print axioms A259544K4RowsFastV1.w67
#print axioms A259544K4RowsFastV1.w68
#print axioms A259544K4RowsFastV1.h2_low_window

namespace A259544K4RowsFastV1
open A259544K4SmallV1 (SmallGood)

def BandWitnesses (low high : Nat) : Prop :=
  ∀ w h : Nat, low≤w → w≤high → 2≤h → h≤w-63 → lowerBand w h=true

theorem widths_from_shards {lo hi w : Nat} (cert : BandWitnesses lo hi) (wl : lo≤w) (wh : w≤hi) :
    width w=true := by
  apply List.all_eq_true.mpr
  intro h hh
  obtain ⟨k, hk, ek⟩ := List.mem_range'.mp hh
  exact cert w h wl wh (by omega) (by omega)

theorem h2_window76_from_shards (cert : BandWitnesses 69 76)
    {w b c d x y z : Nat}
    (ord : 0<b ∧ b<c ∧ c<d ∧ d<x ∧ x<y ∧ y<z ∧ z<w)
    (ori : b+z<w) (lower : 63≤z) (middle : b+31≤z) (ub : w≤76)
    (good : SmallGood [0,b,c,d,x,y,z,w]) : False := by
  by_cases sh : w≤68
  · exact h2_low_window ord ori lower middle sh good
  · exact Bool.false_ne_true (row_sound_small ord good _ (row_from_width ord.1 ori lower middle
      (widths_from_shards cert (by omega) ub)))

end A259544K4RowsFastV1
#print axioms A259544K4RowsFastV1.widths_from_shards
#print axioms A259544K4RowsFastV1.h2_window76_from_shards

namespace A259544K4JointTicketsV1
open A259544K4SmallV1 (SmallGood)
structure Ticket where
  s : List Nat
  u : List Nat
  v : List Nat

def tickets : List Ticket := [
  ⟨[0,10,16,40,48,51,63,111],[0,111],[48,63]⟩,
  ⟨[0,10,16,40,48,51,63,114],[0,114],[51,63]⟩,
  ⟨[0,15,16,24,51,70,72,112],[0,24,112],[15,51,70]⟩,
  ⟨[0,18,30,38,57,62,78,116],[0,116],[38,78]⟩,
  ⟨[0,26,33,57,63,74,86,113],[0,33,113],[26,57,63]⟩,
  ⟨[0,12,15,31,55,61,72,103],[0,103],[31,72]⟩,
  ⟨[0,23,27,35,51,77,83,108],[0,27,108],[23,35,77]⟩,
  ⟨[0,23,27,35,51,77,83,116],[0,23,116],[27,35,77]⟩,
  ⟨[0,19,25,51,67,75,79,108],[0,108],[19,51,67,79]⟩,
  ⟨[0,19,25,51,67,75,79,114],[0,114],[25,67,79]⟩,
  ⟨[0,19,25,51,67,75,79,116],[0,25,116],[19,75]⟩,
  ⟨[0,21,27,53,69,77,81,104],[0,104],[27,77]⟩,
  ⟨[0,21,27,53,69,77,81,116],[0,116],[21,53,77,81]⟩,
  ⟨[0,21,27,53,69,77,81,118],[0,118],[27,69,81]⟩,
  ⟨[0,25,31,57,73,81,85,114],[0,114],[57]⟩,
  ⟨[0,21,23,30,59,77,81,116],[0,21,23,116],[21,59]⟩,
  ⟨[0,18,19,30,52,76,78,118],[0,118],[30,52,76,78]⟩,
  ⟨[0,15,17,23,27,74,75,102],[0,102],[27,75]⟩]

def Certified (t : Ticket) : Prop :=
  t.u.Sublist t.s ∧ t.v.Sublist t.s ∧
  0 < t.u.length ∧ 0 < t.v.length ∧ t.u.length ≤ 4 ∧ t.v.length ≤ 4 ∧
  t.u.sum*t.v.length = t.v.sum*t.u.length ∧ t.u ≠ t.v

def check (t : Ticket) : Bool :=
  decide (t.u.Sublist t.s ∧ t.v.Sublist t.s ∧
  0 < t.u.length ∧ 0 < t.v.length ∧ t.u.length ≤ 4 ∧ t.v.length ≤ 4 ∧
  t.u.sum*t.v.length = t.v.sum*t.u.length ∧ t.u ≠ t.v)

theorem count18 : tickets.length=18 := rfl

set_option maxRecDepth 4096 in
theorem all_ok : tickets.all check = true := by decide +kernel

theorem excludes {t : Ticket} (mt : t∈tickets) : ¬ SmallGood t.s := by
  have ht := List.all_eq_true.mp all_ok _ mt
  have real : Certified t := by
    unfold Certified
    exact of_decide_eq_true ht
  rintro sg
  rcases real with ⟨su,sv,pu,pv,u4,v4,q,neq⟩
  exact neq (sg _ _ su sv pu pv u4 v4 q)

end A259544K4JointTicketsV1
#print axioms A259544K4JointTicketsV1.count18
#print axioms A259544K4JointTicketsV1.all_ok
#print axioms A259544K4JointTicketsV1.excludes
