namespace CubicCyclotomicWheel

def hasRoot (ell r a : Nat) : Bool :=
  (List.range ell).any fun p => (p^3+r)%ell == (p+r^a)%ell

def exactCycle (d ell r : Nat) : Bool :=
  (r^d%ell == 1) &&
    (List.range d).all (fun j => (j == 0) || (r^j%ell != 1))

def guard (d ell r a : Nat) : Bool :=
  decide (1 < ell) && decide (r < ell) &&
  exactCycle d ell r && !(hasRoot ell r a)

def check (d ell : Nat) (rs : List Nat) : Bool :=
  (List.range (d/2)).all fun i =>
    match rs[i]? with
    | none => false
    | some r => guard d ell r (2*i)

theorem residue_pow (q r ell a : Nat) (h : q%ell=r) :
    q^a%ell=r^a%ell := by
  simpa only [h] using Nat.pow_mod q a ell

theorem split_pow (q ell d m : Nat) (hl : 1 < ell) (hd : q^d%ell=1) :
    q^m%ell=q^(m%d)%ell := by
  calc
    q^m%ell = (q^(m%d)*(q^d)^(m/d))%ell := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
    _ = (q^(m%d)%ell*1)%ell := by
      rw [Nat.mul_mod, Nat.pow_mod (q^d) (m/d) ell, hd, Nat.one_pow,
        Nat.mod_eq_of_lt hl]
    _ = _ := by simp

theorem guard_order {d ell r a : Nat} (h : guard d ell r a=true) :
    r^d%ell=1 ∧ ∀ j, 0<j → j<d → r^j%ell≠1 := by
  simp only [guard, exactCycle, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  have H : (r^d%ell=1) ∧
      (List.range d).all (fun j => (j==0) || (r^j%ell != 1))=true := by
    grind
  refine ⟨H.1, ?_⟩
  intro j hj hdj
  have tj := (List.all_eq_true.mp H.2) j (List.mem_range.mpr hdj)
  simp [Nat.ne_of_gt hj] at tj
  exact tj

theorem guard_excludes {d ell r a m p q : Nat}
    (h : guard d ell r a=true) (hm : m%d=a) (hq : q%ell=r) :
    p^3+q ≠ p+q^m := by
  have hpow := (guard_order h).1
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq] at h
  have hl : 1<ell := by grind
  have hn : hasRoot ell r a=false := by grind
  have hqd : q^d%ell=1 := (residue_pow q r ell d hq).trans hpow
  have hqm : q^m%ell=r^a%ell := by
    rw [split_pow q ell d m hl hqd, hm]
    exact residue_pow q r ell a hq
  intro e
  have E := congrArg (fun t : Nat => t%ell) e
  rw [Nat.add_mod, Nat.add_mod p, hq, hqm] at E
  have H : hasRoot ell r a=true := by
    apply List.any_eq_true.mpr
    have lp : p%ell<ell := Nat.mod_lt _ (by omega)
    refine ⟨p%ell,List.mem_range.mpr lp,beq_iff_eq.mpr ?_⟩
    rw [Nat.add_mod, Nat.add_mod (p%ell), Nat.mod_mod,
      Nat.mod_eq_of_lt (show r<ell by grind),
      ← Nat.pow_mod p 3 ell]
    exact E
  simp [hn] at H

theorem check_witness {d ell : Nat} {rs : List Nat}
    (h : check d ell rs=true) (hd0 : 0<d) (hd : d%2=0)
    (m : Nat) (hm : m%2=0) :
    ∃ r, guard d ell r (m%d)=true := by
  have aeven : (m%d)%2=0 := by
    rw [Nat.mod_mod_of_dvd m (Nat.dvd_iff_mod_eq_zero.mpr hd), hm]
  have ali : m%d/2<d/2 := by
    have hh := Nat.mod_lt m hd0
    omega
  have heq : 2*(m%d/2)=m%d := by omega
  unfold check at h
  have g := List.all_eq_true.mp h (m%d/2) (List.mem_range.mpr ali)
  cases f : rs[m%d/2]? with
  | none => simp [f] at g
  | some r =>
    exact ⟨r, by simpa only [f, heq] using g⟩

def tables : List (Nat × Nat × List Nat) := [
  (8, 17, [15, 2, 2, 9]),
  (16, 17, [3, 5, 6, 3, 11, 3, 10, 6]),
  (24, 73, [17, 17, 7, 7, 7, 52, 17, 7, 7, 7, 17, 21]),
  (32, 97, [28, 20, 19, 19, 20, 30, 28, 20, 30, 19, 19, 19, 30, 19, 42, 20]),
  (40, 41, [11, 7, 7, 7, 6, 13, 12, 11, 7, 6, 12, 6, 6, 6, 6, 7, 6, 6, 13, 11]),
  (48, 97, [32, 31, 44, 11, 25, 3, 11, 2, 3, 2, 3, 2, 11, 3, 11, 2, 2, 31, 11, 11, 3, 11, 2, 31]),
  (56, 113, [11, 22, 22, 25, 9, 9, 9, 25, 9, 11, 9, 9, 11, 9, 9, 9, 11, 9, 9, 9, 11, 25, 26, 9, 11, 25, 13, 13]),
  (64, 193, [11, 13, 60, 11, 11, 11, 13, 13, 11, 33, 29, 20, 13, 13, 33, 33, 11, 33, 13, 20, 33, 11, 20, 11, 20, 13, 13, 13, 11, 20, 11, 11]),
  (72, 73, [15, 5, 15, 11, 14, 5, 13, 5, 5, 11, 26, 14, 26, 13, 11, 11, 40, 31, 13, 11, 11, 14, 13, 5, 5, 13, 11, 11, 15, 5, 26, 5, 20, 14, 5, 20]),
  (80, 241, [17, 21, 17, 17, 23, 26, 26, 23, 57, 17, 17, 17, 43, 23, 17, 17, 17, 26, 17, 21, 33, 21, 17, 17, 21, 28, 17, 28, 17, 17, 23, 17, 23, 23, 17, 33, 26, 17, 102, 57]),
  (88, 89, [13, 7, 6, 26, 3, 3, 3, 7, 7, 23, 3, 6, 3, 29, 6, 13, 6, 6, 13, 14, 7, 6, 3, 3, 14, 13, 13, 3, 6, 3, 6, 6, 24, 15, 3, 7, 3, 3, 3, 3, 13, 3, 19, 3]),
  (96, 97, [10, 7, 7, 21, 15, 5, 7, 5, 5, 5, 5, 5, 10, 26, 15, 10, 7, 14, 10, 7, 5, 10, 7, 7, 7, 13, 5, 7, 5, 5, 5, 26, 7, 5, 13, 21, 5, 5, 13, 13, 5, 13, 5, 10, 7, 10, 13, 7])]

def trialPrime (ell : Nat) : Bool :=
  decide (1 < ell) &&
    (List.range ell).all (fun j => decide (j ≤ 1) || (ell%j != 0))

def packetOK (t : Nat × Nat × List Nat) : Bool :=
  decide (0<t.1) && decide (t.1%2=0) && trialPrime t.2.1 &&
  check t.1 t.2.1 t.2.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem all_ok : tables.all packetOK = true := by
  decide +kernel

theorem certified_constraint (t : Nat × Nat × List Nat) (ht : t ∈ tables)
    (p q m : Nat) (hm : m%2=0) (he : p^3+q=p+q^m) :
    trialPrime t.2.1=true ∧
    ∃ r, guard t.1 t.2.1 r (m%t.1)=true ∧ q%t.2.1≠r := by
  have h := List.all_eq_true.mp all_ok t ht
  simp only [packetOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0<t.1 := by grind
  have heven : t.1%2=0 := by grind
  have hp : trialPrime t.2.1=true := by grind
  have hc : check t.1 t.2.1 t.2.2=true := by grind
  obtain ⟨r, hr⟩ := check_witness hc hpos heven m hm
  exact ⟨hp, r, hr, fun eq => guard_excludes hr rfl eq he⟩

#print axioms residue_pow
#print axioms split_pow
#print axioms guard_order
#print axioms guard_excludes
#print axioms check_witness
#print axioms all_ok
#print axioms certified_constraint

end CubicCyclotomicWheel
