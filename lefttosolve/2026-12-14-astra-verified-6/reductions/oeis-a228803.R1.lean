import OMAStatements.S_oeis_a228803

/-!
# A228803: short interval mass and totient-normalized arithmetic variation

These are sufficient estimates, not asserted facts. Both are open here.
The transfer proves a quantitative lower bound before extracting a witness.
-/

namespace OMA.R_oeis_a228803_R1

namespace Continuants

theorem bounds (w : List Nat) (hw : ∀ a ∈ w, a=1 ∨ a=2) :
    0 < (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 ∧ (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2 ≤ (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 ∧ Nat.gcd (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2=1 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have h := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    rw [List.foldr_cons]
    change 0 < a*(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2 ∧ (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 ≤ a*(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2 ∧
      Nat.gcd (a*(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2) (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1=1
    rw [Nat.add_comm (a*(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1) (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2,Nat.gcd_add_mul_right_left,Nat.gcd_comm]
    rcases ha with rfl|rfl <;> omega

theorem join (u v : List Nat) :
    (((u.reverse ++ v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1=(((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2 := by
  induction u generalizing v with
  | nil =>
    change (((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1=1*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+0*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2
    omega
  | cons a u ih =>
    rw [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,ih]
    rw [List.foldr_cons,List.foldr_cons]
    change (((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1*(a*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2) + (((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 =
      (a*(((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2)*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2
    grind only

end Continuants

namespace Continuants

theorem rational (w : List Nat) (hw : ∀ a ∈ w, a=1 ∨ a=2) :
    (((w) : List Nat).foldr (fun (a : Nat) (q : Rat) => (↑a : Rat) + q⁻¹) (0 : Rat)) = Rat.divInt (↑(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1) (↑(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have hv : ∀ b ∈ w, b=1 ∨ b=2 := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have h0 : (↑(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 : Int)≠0 :=
      Int.natCast_ne_zero.mpr (Nat.ne_of_gt (bounds w hv).1)
    have ha : (↑a : Rat) = Rat.divInt ↑a 1 := by
      have h := Rat.num_divInt_den (↑a : Rat)
      rw [Rat.num_natCast,Rat.den_natCast] at h
      exact h.symm
    change (↑a : Rat) + (((w) : List Nat).foldr (fun (a : Nat) (q : Rat) => (↑a : Rat) + q⁻¹) (0 : Rat))⁻¹ = Rat.divInt (↑(a*(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2)) (↑(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1)
    rw [ih hv,ha,Rat.inv_divInt,
      Rat.divInt_add_divInt _ _ (by decide : (1:Int)≠0) h0, Int.mul_one, Int.one_mul,
      Int.natCast_add,Int.natCast_mul]

theorem denominator (w : List Nat) (hw : ∀ a ∈ w, a=1 ∨ a=2) :
    (((1::w) : List Nat).foldr (fun (a : Nat) (q : Rat) => (↑a : Rat) + q⁻¹) (0 : Rat)).den = (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 := by
  have hv : ∀ b ∈ 1::w, b=1 ∨ b=2 := by
    intro b h
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl rfl
    · exact hw b h
  have hg := (bounds (1::w) hv).2.2
  rw [rational (1::w) hv,Rat.den_divInt,Int.natAbs_natCast,Int.gcd_natCast_natCast,Nat.gcd_comm,hg]
  change (if (↑(((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 : Int)=0 then 1 else (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1 / 1) = (((w) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1
  rw [if_neg (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (bounds w hw).1)),Nat.div_one]

theorem joinRat (d : Nat) (u v : List Nat)
    (hu : ∀ a ∈ u, a=1 ∨ a=2) (hv : ∀ a ∈ v, a=1 ∨ a=2)
    (hd : (((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).1+(((u) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2*(((v) : List Nat).foldr (fun (a : Nat) (p : Nat × Nat) => (a*p.1+p.2,p.1)) (1,0)).2=d) :
    ∃ w : List Nat, w≠[] ∧ (∀ a ∈ w, a=1 ∨ a=2) ∧ (((w) : List Nat).foldr (fun (a : Nat) (q : Rat) => (↑a : Rat) + q⁻¹) (0 : Rat)).den=d := by
  have he : ∀ a ∈ u.reverse ++ v, a=1 ∨ a=2 := by
    intro a h
    rcases List.mem_append.mp h with h1|h2
    · exact hu a (List.mem_reverse.mp h1)
    · exact hv a h2
  refine ⟨1::(u.reverse ++ v),List.cons_ne_nil _ _,?_,?_⟩
  · intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl rfl
    · exact he a h
  · rw [denominator _ he, join,hd]

end Continuants

namespace Continuants
theorem block (J d : Nat) (hd : 2^(2*J) ≤ d) :
    ∃ j : Nat, J≤j ∧ 2^(2*j) ≤ d ∧ d < 4*2^(2*j) := by
  have hn : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hd)
  have hi := (Nat.le_log2 hn).mpr hd
  let j := d.log2/2
  refine ⟨j,by unfold j;omega,(Nat.le_log2 hn).mp (by unfold j;omega),?_⟩
  rw [show 4=(2:Nat)^2 by decide,← Nat.pow_add]
  exact (Nat.log2_lt hn).mp (by unfold j;omega)


end Continuants

/-- A short interval with a large total must contain an index of at least its mean. -/
theorem concentrated (H M : Nat) (f : Nat → Nat) (hp : 0 < H)
    (ht : H*M ≤ ((List.range H).map f).sum) :
    ∃ i, i < H ∧ M ≤ f i := by
  apply Classical.byContradiction
  intro h
  have hl : ∀ L : List Nat, (∀ i ∈ L, i < H) →
      (L.map f).sum + L.length ≤ L.length * M := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      intro hb
      have hi : f i < M := Nat.lt_of_not_ge (fun e => h ⟨i,hb i (List.mem_cons_self ..),e⟩)
      have ht' := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha))
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have hx := hl (List.range H) (fun i hi => List.mem_range.mp hi)
  rw [List.length_range] at hx
  omega

theorem singleBound (L : List Nat) (n : Nat) (hn : n ∈ L) : n ≤ L.sum := by
  induction L with
  | nil => simp at hn
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hn with rfl|h
    · omega
    · have := ih h
      omega

/-- The parameters have a strict power margin. No analytic input is used in this step. -/
theorem scale (j : Nat) (hj : 4096 ≤ j) (D : Nat)
    (he : D^256 ≤ 4*2^(2*j)*(2^(j/14))^256) :
    2*2^(j/32)*D < 2^(j/9) := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 256 ≠ 0)).mp
  rw [Nat.mul_pow]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ he)
  rw [show (4:Nat) = 2^2 by decide,
      show (2:Nat)*2^(j/32)=2^(1+j/32) by rw [Nat.pow_add,Nat.pow_one],
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- A positive local mean and small first differences give a pointwise *lower*
bound. The normalized height F can dominate the raw mass R. -/
theorem propagate (H M d : Nat) (hp : 0 < H) (R F : Nat → Nat)
    (mass : H*M ≤ ((List.range H).map (fun i => R (d+i))).sum)
    (dom : ∀ i, i < H → R (d+i) ≤ F (d+i))
    (osc : ∀ i, i < H → 2*H*(F (d+i+1) - F (d+i)) < M) :
    M ≤ 2 * F d := by
  obtain ⟨i,hi,hm⟩ := concentrated H M _ hp mass
  have tel : ∀ t, t ≤ H → 2*H * F (d+t) ≤ 2*H * F d + t*M := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      have step := osc t ht
      rw [Nat.mul_sub] at step
      rw [Nat.succ_mul t M, ← Nat.add_assoc d t 1]
      omega
  have lift := Nat.mul_le_mul_left (2*H) (Nat.le_trans hm (dom i hi))
  have top := Nat.mul_le_mul_right M (Nat.le_of_lt hi)
  have h := Nat.le_trans lift (tel i (Nat.le_of_lt hi))
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_assoc 2 H M, Nat.mul_assoc 2 H (F d)] at h
  rw [Nat.mul_left_comm H 2 (F d)]
  omega

theorem densityTransfer (j d : Nat) (hj : 4096 ≤ j)
    (lo : 2^(2*j) ≤ d) (hi : d < 4*2^(2*j)) (R F : Nat → Nat)
    (mass : 2^(j/32)*2^(j/9) ≤ ((List.range (2^(j/32))).map (fun i => R (d+i))).sum)
    (dom : ∀ m, 0 < m → R m ≤ F m)
    (moment : ((List.range (4*2^(2*j))).map (fun i =>
      let t := 2^(2*j)+i
      ((F (t+1)-F t) + (F t-F (t+1)))^256)).sum ≤ 4*2^(2*j) * (2^(j/14))^256) :
    2^(j/9) ≤ 2*F d := by
  have hn : 0 < 2^(2*j) := Nat.pow_pos (by decide)
  have hH : 2^(j/32) ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  refine propagate _ _ d (Nat.pow_pos (by decide)) R F mass (fun _ _ => dom _ (by omega)) ?_
  intro i hi'
  let D : Nat → Nat := fun t => (F (t+1)-F t) + (F t-F (t+1))
  let f : Nat → Nat := fun t => (D (2^(2*j)+t))^256
  have hm : (D (d+i))^256 ∈ (List.range (4*2^(2*j))).map f := by
    refine List.mem_map.mpr ⟨d+i-2^(2*j),List.mem_range.mpr (by omega),?_⟩
    unfold f
    rw [Nat.add_sub_of_le (show 2^(2*j) ≤ d+i by omega)]
  have hx := Nat.le_trans (singleBound _ _ hm) moment
  have hD : F (d+i+1) - F (d+i) ≤ D (d+i) := Nat.le_add_right _ _
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hD) (scale j hj _ hx)

open scoped Classical

/-- Mesoscopic incidence: every moving window of H consecutive heights in the
bulk has mean multiplicity at least M. The multiset S uses ordered pairs
of distinct-column representatives; its entries need not be distinct. -/
def H1 : Prop :=
  ∃ J : Nat, ∀ j : Nat, J ≤ j →
  let N : Nat := 2^(2*j)
  let B : Nat := 4*2^j
  let V := ((List.range (B+1)).flatMap (fun x =>
    (List.range (x+1)).map (fun y => (x,y)))).filter (fun p => decide (
      N ≤ 2*B*p.1 ∧ ∃ w : List Nat, (∀ a ∈ w, a=1 ∨ a=2) ∧
        w.foldr (fun a (t : Nat × Nat) => (a*t.1+t.2,t.1)) (1,0) = p))
  let S := V.flatMap (fun u => V.map (fun v => u.1*v.1+u.2*v.2))
  let H : Nat := 2^(j/32)
  let M : Nat := 2^(j/9)
  ∀ d : Nat, N ≤ d → d < 4*N →
    H*M ≤ ((List.range H).map (fun i => S.count (d+i))).sum

/-- Arithmetic roughness: a global 256th moment bound for adjacent differences
of the multiplicities after removing the primitive-column local factor φ(m)/m.
No lower bound or nonvanishing of a multiplicity is stipulated here. -/
def H2 : Prop :=
  ∃ J : Nat, ∀ j : Nat, J ≤ j →
  let N : Nat := 2^(2*j)
  let B : Nat := 4*2^j
  let V := ((List.range (B+1)).flatMap (fun x =>
    (List.range (x+1)).map (fun y => (x,y)))).filter (fun p => decide (
      N ≤ 2*B*p.1 ∧ ∃ w : List Nat, (∀ a ∈ w, a=1 ∨ a=2) ∧
        w.foldr (fun a (t : Nat × Nat) => (a*t.1+t.2,t.1)) (1,0) = p))
  let S := V.flatMap (fun u => V.map (fun v => u.1*v.1+u.2*v.2))
  let φ := fun m : Nat => ((List.range m).filter (fun a => Nat.gcd m a == 1)).length
  let F := fun m : Nat => m * S.count m / max 1 (φ m)
  ((List.range (4*N)).map (fun i =>
    let t := N+i
    ((F (t+1)-F t) + (F t-F (t+1)))^256)).sum ≤ 4*N*(2^(j/14))^256

theorem fromColumn (d : Nat) (hd : 0 < d) (u v : List Nat)
    (hu : ∀ a ∈ u, a=1 ∨ a=2) (hv : ∀ a ∈ v, a=1 ∨ a=2)
    (dot :
      let f := fun w : List Nat => w.foldr (fun a (t : Nat × Nat) => (a*t.1+t.2,t.1)) (1,0)
      (f u).1 * (f v).1 + (f u).2 * (f v).2 = d) :
    OMA.S_oeis_a228803.InA228803 d := by
  have cf : ∀ w : List Nat, OMA.S_oeis_a228803.cfValue w =
      w.foldr (fun (a : Nat) (z : Rat) => (↑a : Rat) + z⁻¹) 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      cases w with
      | nil =>
        change (↑a : Rat) = (↑a : Rat) + (0 : Rat)⁻¹
        rw [Rat.inv_zero, Rat.add_zero]
      | cons b w =>
        rw [OMA.S_oeis_a228803.cfValue, List.foldr_cons, ih]
  obtain ⟨w,hw,hw',he⟩ := Continuants.joinRat d u v hu hv dot
  refine ⟨hd,w,⟨hw,hw'⟩,?_⟩
  rw [cf,he]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228803.main := by
  rintro ⟨J,hJ⟩ ⟨K,hK⟩
  refine ⟨2^(2*(J+K+4096)),?_⟩
  intro d hd
  obtain ⟨j,hj,hn,hu⟩ := Continuants.block (J+K+4096) d hd
  let N : Nat := 2^(2*j)
  let B : Nat := 4*2^j
  let V := ((List.range (B+1)).flatMap (fun x =>
    (List.range (x+1)).map (fun y => (x,y)))).filter (fun p => decide (
      N ≤ 2*B*p.1 ∧ ∃ w : List Nat, (∀ a ∈ w, a=1 ∨ a=2) ∧
        w.foldr (fun a (t : Nat × Nat) => (a*t.1+t.2,t.1)) (1,0) = p))
  let S := V.flatMap (fun u => V.map (fun v => u.1*v.1+u.2*v.2))
  let φ := fun m : Nat => ((List.range m).filter (fun a => Nat.gcd m a == 1)).length
  let F := fun m : Nat => m * S.count m / max 1 (φ m)
  have hp : 0 < d := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have dom : ∀ m : Nat, 0 < m → S.count m ≤ F m := by
    intro m hm
    have hφ : φ m ≤ m := by
      have le := List.length_filter_le (fun a => Nat.gcd m a == 1) (List.range m)
      rw [List.length_range] at le
      exact le
    have hlo : 0 < max 1 (φ m) := by omega
    unfold F
    apply (Nat.le_div_iff_mul_le hlo).mpr
    rw [Nat.mul_comm m]
    exact Nat.mul_le_mul_left _ (by omega)
  have strong : 2^(j/9) ≤ 2*F d :=
    densityTransfer j d (by omega) hn hu (fun m => S.count m) F
      (hJ j (by omega) d hn hu) dom (hK j (by omega))
  have hit : 0 < S.count d := by
    have hl : 0 < 2^(j/9) := Nat.pow_pos (by decide)
    apply Nat.pos_of_ne_zero
    intro hz
    unfold F at strong
    rw [hz,Nat.mul_zero,Nat.zero_div,Nat.mul_zero] at strong
    exact Nat.not_lt_of_le strong hl
  obtain ⟨p,hp',hpair⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp hit)
  obtain ⟨q,hq',hprod⟩ := List.mem_map.mp hpair
  obtain ⟨_,u,ha,he⟩ := of_decide_eq_true (List.mem_filter.mp hp').2
  obtain ⟨_,v,hb,hf⟩ := of_decide_eq_true (List.mem_filter.mp hq').2
  apply fromColumn d hp u v ha hb
  rw [← he,← hf] at hprod
  exact hprod

end OMA.R_oeis_a228803_R1
