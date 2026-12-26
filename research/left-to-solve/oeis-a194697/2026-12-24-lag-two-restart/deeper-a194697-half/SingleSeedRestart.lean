import Lean
open Classical
namespace ToothRestart
abbrev P := Int × Int
abbrev Graph := P → P → Prop
abbrev Act := P → Prop
def ht (p : P) := p.1 + p.2
def Sym (g : Graph) := ∀ ⦃p q⦄, g p q → g q p
def leG (g h : Graph) := ∀ ⦃p q⦄, g p q → h p q
def addG (g h : Graph) : Graph := fun x y => g x y ∨ h x y
def one (g : Graph) (p u : P) : Prop := g p u ∧ ∀ v, g p v → v = u
def htBand (H : Int) (g : Graph) : Prop := ∀ p q, g p q → H-1 ≤ ht p ∧ H-1 ≤ ht q
def unit (p q : P) :=
  (-1 ≤ q.1-p.1 ∧ q.1-p.1 ≤ 1) ∧
  (-1 ≤ q.2-p.2 ∧ q.2-p.2 ≤ 1) ∧ p ≠ q
def unitG (g : Graph) := ∀ p q, g p q → unit p q
def diag (p q : P) := p.1 ≠ q.1 ∧ p.2 ≠ q.2
def crossA (p q : P) : P := (p.1,q.2)
def crossB (p q : P) : P := (q.1,p.2)
def aim (p u q : P) : Prop :=
  if p.1 = u.1 then (q.1-p.1 = 1 ∨ q.1-p.1 = -1) ∧ q.2-p.2 = p.2-u.2
  else if p.2 = u.2 then q.1-p.1 = p.1-u.1 ∧ (q.2-p.2 = 1 ∨ q.2-p.2 = -1)
  else (q.1-p.1 = p.1-u.1 ∧ q.2 = p.2) ∨ (q.2-p.2 = p.2-u.2 ∧ q.1 = p.1)
def out (A : Act) (g : Graph) (p q : P) : Prop := A p ∧ ∃ u, one g p u ∧ aim p u q
def raw (A : Act) (g : Graph) (p q : P) : Prop := out A g p q ∨ out A g q p
def safe (g : Graph) (p q : P) : Prop :=
  ¬g p q ∧ (diag p q → ¬g (crossA p q) (crossB p q))
def free (A : Act) (g : Graph) (p q : P) : Prop := raw A g p q ∧ safe g p q
def born (A : Act) (g : Graph) (p q : P) : Prop :=
  free A g p q ∧ (diag p q → ¬free A g (crossA p q) (crossB p q))
def step (A : Act) (g : Graph) : Graph := addG g (born A g)
def high (A : Act) (H : Int) (p : P) := A p ∧ H < ht p
def start (A Seed : Act) (p : P) := A p ∧ Seed p

theorem unit_flip (p q : P) : unit p q → unit q p := by
  intro hu
  rcases hu with ⟨⟨a,b⟩,⟨c,d⟩,ne⟩
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,Ne.symm ne⟩

theorem turn_unit (p u q : P) (hu : unit p u) (hv : aim p u q) : unit p q := by
  rcases hu with ⟨⟨a,b⟩,⟨c,d⟩,ne⟩
  unfold aim at hv
  unfold unit
  split at hv
  · rcases hv with ⟨(f|f),i⟩ <;>
      exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,fun e => by rw [←e] at f; omega⟩
  · next neq =>
    split at hv
    · rcases hv with ⟨i,(f|f)⟩ <;>
        exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,fun e => by rw [←e] at f; omega⟩
    · next ne2 =>
      rcases hv with ⟨f,i⟩|⟨f,i⟩
      · exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,fun e => by rw [←e] at f; omega⟩
      · exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,fun e => by rw [←e] at f; omega⟩

theorem raw_unit {A : Act} {g : Graph} (ug : unitG g) {p q : P} (hr : raw A g p q) :
    unit p q := by
  rcases hr with ⟨_,u,hu,hv⟩|⟨_,u,hu,hv⟩
  · exact turn_unit p u q (ug p u hu.1) hv
  · exact unit_flip q p (turn_unit q u p (ug q u hu.1) hv)

theorem unit_height (p q : P) : unit p q → ht p-2 ≤ ht q := by
  unfold unit ht
  omega

theorem diag_flip {p q : P} (h : diag p q) : diag q p := ⟨Ne.symm h.1,Ne.symm h.2⟩

theorem safe_flip {g : Graph} (sg : Sym g) {p q : P} (h : safe g p q) : safe g q p := by
  refine ⟨fun e => h.1 (sg e),fun d e => h.2 (diag_flip d) ?_⟩
  exact sg e

theorem free_flip {A : Act} {g : Graph} (sg : Sym g) {p q : P}
    (h : free A g p q) : free A g q p :=
  ⟨Or.symm h.1,safe_flip sg h.2⟩

theorem born_flip {A : Act} {g : Graph} (sg : Sym g) {p q : P}
    (h : born A g p q) : born A g q p := by
  refine ⟨free_flip sg h.1,fun d e => h.2 (diag_flip d) ?_⟩
  exact free_flip sg e

theorem symAdd {g d : Graph} (sg : Sym g) (sd : Sym d) : Sym (addG g d) := by
  intro p q h
  exact h.elim (fun e => Or.inl (sg e)) (fun e => Or.inr (sd e))

theorem unitAdd {g d : Graph} (sg : unitG g) (sd : unitG d) : unitG (addG g d) := by
  intro p q h
  exact h.elim (sg p q) (sd p q)

theorem bandAdd {H : Int} {g d : Graph} (sg : htBand H g) (sd : htBand H d) :
    htBand H (addG g d) := by
  intro p q h
  exact h.elim (sg p q) (sd p q)

theorem onePart {g d : Graph} {p z u : P} (hz : g p z)
  (hu : one (addG g d) p u) : one g p u := by
  have e := hu.2 z (Or.inl hz)
  rw [←e]
  exact ⟨hz,fun y h => (hu.2 y (Or.inl h)).trans e.symm⟩

theorem safe_old_subset {g b : Graph} (sub : leG b g) {p q : P}
  (ss : safe g p q) : safe b p q :=
  ⟨fun e => ss.1 (sub e),fun hd e => ss.2 hd (sub e)⟩

theorem noOld_high (H : Int) {g : Graph}
    (hg : ∀ p q, g p q → ht p ≤ H ∧ ht q ≤ H ∧ ht p + ht q < 2*H)
    {p q : P} (hp : H < ht p) (hu : unit p q) : safe g p q := by
  refine ⟨fun h => by have hl := (hg p q h).1; omega,?_⟩
  intro hd cross
  have aa := (hg (crossA p q) (crossB p q) cross).2.2
  unfold ht crossA crossB at aa
  unfold unit at hu
  unfold ht at hp
  omega

structure Setup (A Seed : Act) (H : Int) (old base : Graph) : Prop where
  symOld : Sym old
  symBase : Sym base
  unitOld : unitG old
  subBase : leG base old
  seedHeight : ∀ p, Seed p → ht p = H
  seedOne : ∀ p u, Seed p → (one old p u ↔ one base p u)
  oldBound : ∀ p q, old p q → ht p ≤ H ∧ ht q ≤ H ∧ ht p + ht q < 2*H
  cover : ∀ p, A p → H-1 ≤ ht p → ht p ≤ H → ∃ u, old p u
  trapped : ∀ p q, ¬Seed p → out A old p q → diag p q ∧ old (crossA p q) (crossB p q)
  initialClear : ∀ p q, Seed p → out A old p q → safe old p q
  initialHeight : ∀ p q, Seed p → out A old p q → H-1 ≤ ht q

section
variable {A Seed : Act} {H : Int} {old base : Graph}
theorem first_out (S : Setup A Seed H old base) {p q : P} (hs : Seed p) :
    out (start A Seed) base p q ↔ out A old p q := by
  constructor
  · rintro ⟨ha,u,hone,d⟩
    exact ⟨ha.1,u,(S.seedOne p u hs).mpr hone,d⟩
  · rintro ⟨ha,u,h₁,h₂⟩
    exact ⟨⟨ha,hs⟩,u,(S.seedOne p u hs).mp h₁,h₂⟩

theorem first_free (S : Setup A Seed H old base) (p q : P) :
    free A old p q ↔ free (start A Seed) base p q := by
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨?_,safe_old_subset S.subBase hs⟩
    rcases hr with a|a
    · by_cases sp : Seed p
      · exact Or.inl ((first_out S sp).mpr a)
      · obtain ⟨hd,hb⟩ := S.trapped p q sp a
        exact (hs.2 hd hb).elim
    · by_cases sq : Seed q
      · exact Or.inr ((first_out S sq).mpr a)
      · obtain ⟨hd,hb⟩ := S.trapped q p sq a
        exact ((safe_flip S.symOld hs).2 hd hb).elim
  · rintro ⟨(a|a), hs⟩
    · have h := (first_out S a.1.2).mp a
      exact ⟨Or.inl h,S.initialClear p q a.1.2 h⟩
    · have h := (first_out S a.1.2).mp a
      exact ⟨Or.inr h,safe_flip S.symOld (S.initialClear q p a.1.2 h)⟩

theorem first_born (S : Setup A Seed H old base) (p q : P) :
    born A old p q ↔ born (start A Seed) base p q := by
  unfold born
  rw [first_free S p q, first_free S (crossA p q) (crossB p q)]

abbrev first (A Seed : Act) (base : Graph) := born (start A Seed) base
def Spent (Seed : Act) (g : Graph) := ∀ p u, Seed p → ¬ one g p u

theorem first_band (S : Setup A Seed H old base) : htBand H (first A Seed base) := by
  intro p q e
  rcases e.1.1 with a|a
  · exact ⟨by have r := S.seedHeight p a.1.2; omega,
      S.initialHeight p q a.1.2 ((first_out S a.1.2).mp a)⟩
  · exact ⟨S.initialHeight q p a.1.2 ((first_out S a.1.2).mp a),
      by have r := S.seedHeight q a.1.2; omega⟩

theorem first_unit (S : Setup A Seed H old base) : unitG (first A Seed base) := by
  intro p q e
  exact raw_unit (fun a b h => S.unitOld a b (S.subBase h)) e.1.1

theorem first_sym (S : Setup A Seed H old base) : Sym (first A Seed base) :=
  fun _ _ e => born_flip S.symBase e

theorem one_above (S : Setup A Seed H old base) (d : Graph) {p u : P}
    (hh : H < ht p) : one (addG old d) p u ↔ one (addG base d) p u := by
  have no (q : P) : ¬old p q := fun e => by have hl := (S.oldBound p q e).1; omega
  have nop (q : P) : ¬base p q := fun e => no q (S.subBase e)
  unfold one addG
  simp [no,nop]

theorem safe_above (S : Setup A Seed H old base) (d : Graph) {p q : P}
    (hh : H < ht p) (hu : unit p q) :
    safe (addG old d) p q ↔ safe (addG base d) p q := by
  have O := noOld_high H S.oldBound hh hu
  have B := safe_old_subset S.subBase O
  constructor
  · intro s
    exact ⟨fun e => s.1 (e.elim (fun x => Or.inl (S.subBase x)) Or.inr),
      fun hd e => s.2 hd (e.elim (fun x => Or.inl (S.subBase x)) Or.inr)⟩
  · intro s
    exact ⟨fun e => s.1 (Or.inr (e.elim (fun f => (O.1 f).elim) id)),
      fun hd e => s.2 hd (Or.inr (e.elim (fun f => (O.2 hd f).elim) id))⟩

theorem spent_later {b d e : Graph} (h : Spent Seed (addG b d)) (m : leG d e)
    (lo : ∀ p, Seed p → ∃ u, b p u) : Spent Seed (addG b e) := by
  intro p u hs oneu
  obtain ⟨z,hz⟩ := lo p hs
  apply h p u hs
  have x := oneu.2 z (Or.inl hz)
  refine ⟨Or.inl (x ▸ hz),?_⟩
  intro v ev
  exact oneu.2 v (ev.elim Or.inl (fun x => Or.inr (m x)))

theorem upper_free (S : Setup A Seed H old base) (D : Graph)
    (symD : Sym D) (unitD : unitG D) (band : htBand H D)
    (spent : Spent Seed (addG old D)) (p q : P) :
    free A (addG old D) p q ↔ free (high A H) (addG base D) p q := by
  have transfer (a b : P) (ho : H < ht a) :
      out A (addG old D) a b ↔ out (high A H) (addG base D) a b := by
    constructor
    · rintro ⟨ha,u,hone,hr⟩
      exact ⟨⟨ha,ho⟩,u,(one_above S D ho).mp hone,hr⟩
    · rintro ⟨⟨ha,_⟩,u,hone,hr⟩
      exact ⟨ha,u,(one_above S D ho).mpr hone,hr⟩
  have upward (a b : P) (o : out A (addG old D) a b) (s : safe (addG old D) a b) :
     H < ht a := by
    apply Int.lt_of_not_ge
    intro hlow
    rcases o with ⟨ha,u,hone,hr⟩
    have oa : ∃ z, old a z := by
      rcases hone.1 with h|h
      · exact ⟨u,h⟩
      · exact S.cover a ha (band a u h).1 hlow
    obtain ⟨z,hz⟩ := oa
    by_cases ss : Seed a
    · exact spent a u ss hone
    · obtain ⟨hd,c⟩ := S.trapped a b ss ⟨ha,u,onePart hz hone,hr⟩
      exact s.2 hd (Or.inl c)
  have tm (a b : P) : (out A (addG old D) a b ∧ safe (addG old D) a b) ↔
      (out (high A H) (addG base D) a b ∧ safe (addG base D) a b) := by
    constructor
    · rintro ⟨o,s⟩
      have hi := upward a b o s
      have uu := raw_unit (unitAdd S.unitOld unitD) (Or.inl o)
      exact ⟨(transfer a b hi).mp o,(safe_above S D hi uu).mp s⟩
    · rintro ⟨o,s⟩
      have hi := o.1.2
      have uu := raw_unit (unitAdd (fun a b h => S.unitOld a b (S.subBase h)) unitD) (Or.inl o)
      exact ⟨(transfer a b hi).mpr o,(safe_above S D hi uu).mpr s⟩
  constructor
  · rintro ⟨(o|o),s⟩
    · obtain ⟨u,v⟩ := (tm p q).mp ⟨o,s⟩
      exact ⟨Or.inl u,v⟩
    · obtain ⟨u,v⟩ := (tm q p).mp ⟨o,safe_flip (symAdd S.symOld symD) s⟩
      exact ⟨Or.inr u,safe_flip (symAdd S.symBase symD) v⟩
  · rintro ⟨(o|o),s⟩
    · obtain ⟨u,v⟩ := (tm p q).mpr ⟨o,s⟩
      exact ⟨Or.inl u,v⟩
    · obtain ⟨u,v⟩ := (tm q p).mpr ⟨o,safe_flip (symAdd S.symBase symD) s⟩
      exact ⟨Or.inr u,safe_flip (symAdd S.symOld symD) v⟩

theorem upper_born (S : Setup A Seed H old base) (D : Graph)
    (symD : Sym D) (unitD : unitG D) (band : htBand H D)
    (spent : Spent Seed (addG old D)) (p q : P) :
    born A (addG old D) p q ↔ born (high A H) (addG base D) p q := by
  unfold born
  rw [upper_free S D symD unitD band spent p q,
    upper_free S D symD unitD band spent (crossA p q) (crossB p q)]

theorem upper_band (S : Setup A Seed H old base) (D : Graph) (uD : unitG D) :
    htBand H (born (high A H) (addG base D)) := by
  intro p q e
  have un := raw_unit (unitAdd (fun a b h => S.unitOld a b (S.subBase h)) uD) e.1.1
  rcases e.1.1 with h|h
  · have hi := h.1.2
    have bd := unit_height p q un
    omega
  · have hi := h.1.2
    have bd := unit_height q p (unit_flip p q un)
    omega

def trail (A Seed : Act) (H : Int) (base : Graph) : Nat → Graph
  | 0 => first A Seed base
  | n+1 =>
    let D := trail A Seed H base n
    addG D (born (high A H) (addG base D))

def steps (A : Act) (base : Graph) : Nat → Graph
  | 0 => base
  | n+1 => step A (steps A base n)

theorem general_restart (S : Setup A Seed H old base)
    (hSpent : Spent Seed (addG old (first A Seed base)))
    (hasParents : ∀ p, Seed p → ∃ u, old p u) (n : Nat) :
    let D := trail A Seed H base n
    (steps A old (n+1) = addG old D) ∧
    (steps (high A H) (step (start A Seed) base) n = addG base D) ∧
    Sym D ∧ unitG D ∧ htBand H D ∧ Spent Seed (addG old D) := by
  induction n with
  | zero =>
    refine ⟨?_,rfl,first_sym S,first_unit S,first_band S,hSpent⟩
    funext p q
    apply propext
    exact or_congr Iff.rfl (first_born S p q)
  | succ n ih =>
    obtain ⟨eqOld,eqBase,sd,ud,bd,sp⟩ := ih
    let D := trail A Seed H base n
    let N := born (high A H) (addG base D)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change step A (steps A old (n+1)) = addG old (addG D N)
      rw [eqOld]
      funext p q
      apply propext
      change ((old p q ∨ D p q) ∨ born A (addG old D) p q) ↔ old p q ∨ (D p q ∨ N p q)
      rw [upper_born S D sd ud bd sp]
      exact or_assoc
    · change step (high A H) (steps (high A H) (step (start A Seed) base) n) =
        addG base (addG D N)
      rw [eqBase]
      funext p q
      exact propext or_assoc
    · exact symAdd sd (fun _ _ e => born_flip (symAdd S.symBase sd) e)
    · exact unitAdd ud (fun a b e => raw_unit (unitAdd (fun p q h => S.unitOld p q (S.subBase h)) ud) e.1.1)
    · exact bandAdd bd (upper_band S D ud)
    · exact spent_later sp (fun _ _ h => Or.inl h) hasParents
end
#print axioms turn_unit
#print axioms noOld_high
#print axioms first_born
#print axioms upper_born
#print axioms general_restart
end ToothRestart
namespace ToothRestartDyn
open ToothRestart
def narrow (p : P) : Prop := p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1
def R (h : Int) : P := (2*h,h)
def L (h : Int) : P := (h,2*h)
def Rm (h : Int) : P := (2*h-1,h)
def Lm (h : Int) : P := (h,2*h-1)
def seeds (h : Int) (p : P) : Prop := p = R h ∨ p = L h
def plus (p : P) : P := (p.1+1,p.2+1)
def pair (a b : P) (p q : P) : Prop := (p=a ∧ q=b) ∨ (p=b ∧ q=a)
def starter (h : Int) (p q : P) : Prop := pair (R h) (Rm h) p q ∨ pair (L h) (Lm h) p q
def trap (h : Int) (g : Graph) : Prop :=
  ∀ p q, ¬seeds h p → out narrow g p q → diag p q ∧ g (crossA p q) (crossB p q)
def reduced (h : Int) (n : Nat) (p q : P) : Prop :=
  steps (high narrow (3*h)) (step (start narrow (seeds h)) (starter h)) n p q

theorem right_active (h : Int) (pos : 0 < h) : narrow (R h) := by
  change _ ∧ 2*h ≤ 2*h ∧ h ≤ 2*(2*h)
  have H (hh : R h = (0,0)) : h=0 := congrArg Prod.snd hh
  exact ⟨fun e => by have q := H e; omega,by omega,by omega⟩
theorem left_active (h : Int) (pos : 0 < h) : narrow (L h) := by
  change _ ∧ h ≤ 2*(2*h) ∧ 2*h ≤ 2*h
  have H (hh : L h = (0,0)) : h=0 := congrArg Prod.fst hh
  exact ⟨fun e => by have q := H e; omega,by omega,by omega⟩

theorem pairSym (u v : P) : Sym (pair u v) := by
  intro p q h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem starter_sym (h : Int) : Sym (starter h) :=
  symAdd (pairSym (R h) (Rm h)) (pairSym (L h) (Lm h))

theorem seedSum {h : Int} {p : P} (han : seeds h p) : ht p = 3*h := by
  rcases han with rfl|rfl <;> simp [ht,R,L] <;> omega

theorem starterRight (h : Int) (pos : 0 < h) : one (starter h) (R h) (Rm h) := by
  have rnr : R h ≠ Rm h := fun he => by have v := congrArg Prod.fst he; simp [R,Rm] at v; omega
  have rnl : R h ≠ L h := fun he => by have v := congrArg Prod.fst he; simp [R,L] at v; omega
  have rnm : R h ≠ Lm h := fun he => by have v := congrArg Prod.fst he; simp [R,Lm] at v; omega
  refine ⟨Or.inl (Or.inl ⟨rfl,rfl⟩),?_⟩
  intro v e
  simpa [starter,pair,rnr,rnl,rnm] using e

theorem starterLeft (h : Int) (pos : 0 < h) : one (starter h) (L h) (Lm h) := by
  have lnl : L h ≠ Lm h := fun he => by have v := congrArg Prod.snd he; simp [L,Lm] at v; omega
  have lnr : L h ≠ R h := fun he => by have v := congrArg Prod.fst he; simp [L,R] at v; omega
  have lnm : L h ≠ Rm h := fun he => by have v := congrArg Prod.snd he; simp [L,Rm] at v; omega
  refine ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
  intro v e
  simpa [starter,pair,lnl,lnr,lnm] using e

theorem determine {G : Graph} {p u w : P} (h₁ : one G p u) (h₂ : one G p w) : w=u :=
  h₁.2 w h₂.1

theorem rightTip (h : Int) {g : Graph} (oh : one g (R h) (Rm h)) {q : P}
    (o : out narrow g (R h) q) : q.1=2*h+1 ∧ (q.2=h+1 ∨ q.2=h-1) := by
  rcases o with ⟨_,u,hu,x⟩
  rw [determine oh hu] at x
  have bad : 2*h ≠ 2*h-1 := by omega
  simp [aim,R,Rm,bad] at x
  omega

theorem leftTip (h : Int) {g : Graph} (oh : one g (L h) (Lm h)) {q : P}
    (o : out narrow g (L h) q) : q.2=2*h+1 ∧ (q.1=h+1 ∨ q.1=h-1) := by
  rcases o with ⟨_,u,hu,x⟩
  rw [determine oh hu] at x
  simp [aim,L,Lm] at x
  omega

structure DyadFacts (h : Int) (G : Graph) : Prop where
  symmetric : Sym G
  unitEdges : unitG G
  right : one G (R h) (Rm h)
  left : one G (L h) (Lm h)
  bound : ∀ p q, G p q → ht p ≤ 3*h ∧ ht q ≤ 3*h ∧ ht p + ht q < 6*h
  cover : ∀ p, narrow p → 3*h-1 ≤ ht p → ht p ≤ 3*h → ∃ u, G p u

theorem construct_setup (h : Int) (hp : 0 < h) {G : Graph} (F : DyadFacts h G)
    (T : trap h G) : Setup narrow (seeds h) (3*h) G (starter h) := by
  have sub : leG (starter h) G := by
    intro p q e
    rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact F.right.1
    · exact F.symmetric F.right.1
    · exact F.left.1
    · exact F.symmetric F.left.1
  have matchOne {p v : P} (og : one G p v) (ob : one (starter h) p v) (u : P) :
       one G p u ↔ one (starter h) p u := by
    constructor
    · intro x; rw [determine og x]; exact ob
    · intro x; rw [determine ob x]; exact og
  refine ⟨F.symmetric,starter_sym h,F.unitEdges,sub,fun _ x => seedSum x,?_,?_,F.cover,T,?_,?_⟩
  · intro p u hs
    rcases hs with rfl|rfl
    · exact matchOne F.right (starterRight h hp) u
    · exact matchOne F.left (starterLeft h hp) u
  · intro p q hpq
    obtain ⟨x,y,z⟩ := F.bound p q hpq
    exact ⟨x,y,by omega⟩
  · intro p q hs o
    rcases hs with rfl|rfl
    · have ⟨x,_⟩ := rightTip h F.right o
      refine ⟨fun e => ?_,fun _ e => ?_⟩
      · have eq := congrArg Prod.fst (F.right.2 q e)
        simp [Rm] at eq
        omega
      · have b := (F.bound (crossA (R h) q) (crossB (R h) q) e).2.1
        simp [ht,crossB,R] at b
        omega
    · have ⟨y,_⟩ := leftTip h F.left o
      refine ⟨fun e => ?_,fun _ e => ?_⟩
      · have eq := congrArg Prod.snd (F.left.2 q e)
        simp [Lm] at eq
        omega
      · have b := (F.bound (crossA (L h) q) (crossB (L h) q) e).1
        simp [ht,crossA,L] at b
        omega
  · intro p q hs o
    rcases hs with rfl|rfl
    · obtain ⟨h₁,h₂⟩ := rightTip h F.right o
      unfold ht
      omega
    · obtain ⟨h₁,h₂⟩ := leftTip h F.left o
      unfold ht
      omega

theorem plus_out (h : Int) (hp : 0<h) {G : Graph} (F : DyadFacts h G) {p : P}
    (sp : seeds h p) : out narrow G p (plus p) := by
  rcases sp with rfl|rfl
  · refine ⟨right_active h hp,Rm h,F.right,?_⟩
    have bad : 2*h ≠ 2*h-1 := by omega
    simp [aim,plus,R,Rm,bad]; omega
  · refine ⟨left_active h hp,Lm h,F.left,?_⟩
    simp [aim,plus,L,Lm]; omega

theorem first_plus (h : Int) (hp : 0<h) {G : Graph} (F : DyadFacts h G) (T : trap h G)
    {p : P} (sp : seeds h p) : first narrow (seeds h) (starter h) p (plus p) := by
  let S := construct_setup h hp F T
  have o := plus_out h hp F sp
  have fr := (first_free S p (plus p)).mp ⟨Or.inl o,S.initialClear p _ sp o⟩
  refine ⟨fr,fun hd ff => ?_⟩
  have htA : ht (crossA p (plus p)) = ht p+1 := by simp [ht,crossA,plus]; omega
  have htB : ht (crossB p (plus p)) = ht p+1 := by simp [ht,crossB,plus]; omega
  have hh := seedSum sp
  rcases ff.1 with oa|ob
  · have ce := seedSum oa.1.2
    omega
  · have ce := seedSum ob.1.2
    omega

theorem first_spent (h : Int) (hp : 0<h) {G : Graph} (F : DyadFacts h G) (T : trap h G) :
    Spent (seeds h) (addG G (first narrow (seeds h) (starter h))) := by
  intro p u sp lone
  have A := lone.2 (plus p) (Or.inr (first_plus h hp F T sp))
  rcases sp with rfl|rfl
  · have B := lone.2 (Rm h) (Or.inl F.right.1)
    have en := congrArg Prod.fst (A.trans B.symm)
    simp [R,Rm,plus] at en; omega
  · have B := lone.2 (Lm h) (Or.inl F.left.1)
    have en := congrArg Prod.snd (A.trans B.symm)
    simp [L,Lm,plus] at en; omega

theorem conditional_reduction (h : Int) (hp : 0<h) {G : Graph} (F : DyadFacts h G)
    (T : trap h G) (n : Nat) :
    trap (2*h) (steps narrow G (n+1)) ↔
    (∀ p q, ¬seeds (2*h) p → out (high narrow (3*h)) (reduced h n) p q →
      diag p q ∧ reduced h n (crossA p q) (crossB p q)) := by
  let S := construct_setup h hp F T
  have Pa : ∀ p, seeds h p → ∃ u, G p u := by
    intro p hs
    rcases hs with rfl|rfl
    · exact ⟨_,F.right.1⟩
    · exact ⟨_,F.left.1⟩
  let D := trail narrow (seeds h) (3*h) (starter h) n
  obtain ⟨eqOld,eqBase,sd,ud,bd,sp⟩ := general_restart S (first_spent h hp F T) Pa n
  have eqR : reduced h n = addG (starter h) D := eqBase
  rw [eqR,eqOld]
  constructor
  · intro H p q no ho
    rcases ho with ⟨⟨active,high⟩,u,oneq,a⟩
    have outOld : out narrow (addG G D) p q :=
      ⟨active,u,(one_above S D high).mpr oneq,a⟩
    obtain ⟨d,ob⟩ := H p q no outOld
    have ut := raw_unit (unitAdd F.unitEdges ud) (Or.inl outOld)
    have cl := noOld_high (3*h) S.oldBound high ut
    exact ⟨d,Or.inr (ob.elim (fun e => (cl.2 d e).elim) id)⟩
  · intro H p q np ho
    rcases ho with ⟨a,u,ou,hr⟩
    by_cases hi : 3*h < ht p
    · have R := H p q np ⟨⟨a,hi⟩,u,(one_above S D hi).mp ou,hr⟩
      exact ⟨R.1,R.2.elim (fun a => Or.inl (S.subBase a)) Or.inr⟩
    · have ex : ∃ w, G p w := by
        rcases ou.1 with h₁|h₁
        · exact ⟨u,h₁⟩
        · exact F.cover p a (bd p u h₁).1 (by omega)
      obtain ⟨w,hw⟩ := ex
      by_cases se : seeds h p
      · exact (sp p u se ou).elim
      · have hh := T p q se ⟨a,u,onePart hw ou,hr⟩
        exact ⟨hh.1,Or.inl hh.2⟩
#print axioms construct_setup
#print axioms first_plus
#print axioms conditional_reduction
end ToothRestartDyn
namespace ToothRestartDyadic
open ToothRestart ToothRestartDyn
def Gstart : Graph := pair (0,0) (1,1)
def forward0 : Graph := addG (pair (1,1) (2,1)) (pair (1,1) (1,2))
def countAt (t : Nat) : Graph := steps narrow Gstart (t-1)
def terminals (k : Nat) : Prop :=
  let h : Int := 2^k
  let n : Nat := 2^(k+1)-1
  ∀ p q, ¬seeds (2*h) p → out (high narrow (3*h)) (reduced h n) p q →
    diag p q ∧ reduced h n (crossA p q) (crossB p q)
def bandH2 (k : Nat) : Prop := DyadFacts ((2:Int)^k) (countAt (2^(k+1)))
def complete (k : Nat) : Prop := trap ((2:Int)^k) (countAt (2^(k+1)))

theorem seed_out (p q : P) : out narrow Gstart p q ↔
   p=(1,1) ∧ (q=(2,1) ∨ q=(1,2)) := by
  constructor
  · rintro ⟨ha,u,hu,z⟩
    rcases hu.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ha.1 rfl).elim
    · simp [aim] at z
      refine ⟨rfl,?_⟩
      rcases z with ⟨a,b⟩|⟨a,b⟩
      · left; cases q; simp_all; omega
      · right; cases q; simp_all; omega
  · rintro ⟨rfl,(rfl|rfl)⟩
    all_goals
      refine ⟨by simp [narrow],(0,0),?_,by simp [aim]⟩
      refine ⟨Or.inr ⟨rfl,rfl⟩,?_⟩
      intro p c
      simpa [Gstart,pair] using c

theorem seed_raw (p q : P) : raw narrow Gstart p q ↔ forward0 p q := by
  simp [raw,seed_out,forward0,pair,addG]
  constructor
  · rintro (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    · exact Or.inl ⟨rfl,Or.inl rfl⟩
    · exact Or.inr ⟨rfl,Or.inl rfl⟩
    · exact Or.inl ⟨rfl,Or.inr rfl⟩
    · exact Or.inr ⟨rfl,Or.inr rfl⟩

theorem seed_born (p q : P) : born narrow Gstart p q ↔ forward0 p q := by
  constructor
  · intro h; exact (seed_raw p q).mp h.1.1
  · intro fo
    have rw := (seed_raw p q).mpr fo
    refine ⟨⟨rw,?_⟩,?_⟩
    · rcases fo with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [safe,diag,Gstart,pair]
    · intro dg
      rcases fo with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact (dg.2 rfl).elim
      · exact (dg.2 rfl).elim
      · exact (dg.1 rfl).elim
      · exact (dg.1 rfl).elim

theorem base_step : countAt 2 = addG Gstart forward0 := by
  funext p q
  apply propext
  change Gstart p q ∨ born narrow Gstart p q ↔ Gstart p q ∨ forward0 p q
  rw [seed_born]

theorem base_ok : complete 0 := by
  change trap 1 (countAt 2)
  rw [base_step]
  intro p q no ho
  obtain ⟨act,u,hu,a⟩ := ho
  exfalso
  have isP : p=(0,0) ∨ p=(1,1) ∨ p=(2,1) ∨ p=(1,2) := by
    rcases hu.1 with (⟨x,_⟩|⟨x,_⟩)|((⟨x,_⟩|⟨x,_⟩)|(⟨x,_⟩|⟨x,_⟩))
    · exact Or.inl x
    · exact Or.inr (Or.inl x)
    · exact Or.inr (Or.inl x)
    · exact Or.inr (Or.inr (Or.inl x))
    · exact Or.inr (Or.inl x)
    · exact Or.inr (Or.inr (Or.inr x))
  rcases isP with rfl|rfl|rfl|rfl
  · exact act.1 rfl
  · have A : (0,0) = u := hu.2 _ (Or.inl (Or.inr ⟨rfl,rfl⟩))
    have B : (2,1) = u := hu.2 _ (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩)))
    have C := congrArg Prod.fst (A.trans B.symm)
    omega
  · exact no (Or.inl rfl)
  · exact no (Or.inr rfl)

theorem steps_add (A : Act) (G : Graph) (m n : Nat) :
    steps A (steps A G m) n = steps A G (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step A (steps A (steps A G m) n) = step A (steps A G (m+n))
    rw [ih]

theorem next_clock (k : Nat) :
    steps narrow (countAt (2^(k+1))) (2^(k+1)-1+1) = countAt (2^(k+1+1)) := by
  unfold countAt
  rw [steps_add, Nat.pow_succ 2 (k+1)]
  congr 1
  have hp : 0 < 2^(k+1) := Nat.pow_pos (by decide)
  omega

theorem all_dyads (HG : ∀ k, bandH2 k) (HR : ∀ k, terminals k) (k : Nat) : complete k := by
  induction k with
  | zero => exact base_ok
  | succ k ih =>
    have f := conditional_reduction ((2:Int)^k) (Int.pow_pos (by decide)) (HG k) ih (2^(k+1)-1)
    have g := f.mpr (HR k)
    rw [next_clock k] at g
    change trap ((2:Int)^(k+1)) (countAt (2^(k+1+1)))
    rw [Int.pow_succ 2 k, Int.mul_comm]
    exact g

theorem all_terminals (HG : ∀ k, bandH2 k) (HC : ∀ k, complete k) (k : Nat) :
    terminals k := by
  have f := conditional_reduction ((2:Int)^k) (Int.pow_pos (by decide)) (HG k) (HC k) (2^(k+1)-1)
  apply f.mp
  rw [next_clock k]
  change trap (2*((2:Int)^k)) (countAt (2^(k+1+1)))
  rw [Int.mul_comm,←Int.pow_succ]
  exact HC (k+1)

theorem exact_reduction (HG : ∀ k, bandH2 k) : (∀ k, complete k) ↔ (∀ k, terminals k) :=
  ⟨all_terminals HG,all_dyads HG⟩
#print axioms seed_born
#print axioms base_ok
#print axioms exact_reduction
end ToothRestartDyadic
namespace ToothPairedArrival
open ToothRestart

theorem paired_exact (p q : P) :
    let e : P := (p.1+1,p.2)
    let s : P := (p.1,p.2-1)
    let w : P := (p.1+1,p.2-1)
    (aim p (p.1-1,p.2+1) q ↔ q=e ∨ q=s) ∧
    (aim w (p.1+2,p.2-2) q ↔ q=e ∨ q=s) := by
  have a : p.1 ≠ p.1-1 := by omega
  have b : p.2 ≠ p.2+1 := by omega
  have c : p.1+1 ≠ p.1+2 := by omega
  have d : p.2-1 ≠ p.2-2 := by omega
  simp only [aim, a,b,c,d, if_false, Prod.ext_iff]
  constructor
  · constructor
    · intro h
      rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl ⟨by omega,h₂⟩
      · exact Or.inr ⟨h₂,by omega⟩
    · intro h
      rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl ⟨by omega,h₂⟩
      · exact Or.inr ⟨by omega,h₁⟩
  · constructor
    · intro h
      rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inr ⟨by omega,h₂⟩
      · exact Or.inl ⟨h₂,by omega⟩
    · intro h
      rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inr ⟨by omega,h₁⟩
      · exact Or.inl ⟨by omega,h₂⟩
#print axioms paired_exact
end ToothPairedArrival
namespace ToothHalf
open Classical ToothRestart ToothRestartDyn
def turn (p : P) : P := (p.2,p.1)
def z (p : P) : Int := p.1-p.2
def touches (p q : P) : Prop := 0 < z p ∨ 0 < z q
def cut (A : Act) (p : P) := A p ∧ 0 < z p
def keep (G : Graph) (p q : P) := touches p q ∧ G p q
def mirrorG (G : Graph) := ∀ p q, G p q ↔ G (turn p) (turn q)
def mirrorA (A : Act) := ∀ p, A p ↔ A (turn p)
def noaxis (G : Graph) := ∀ p q, z p=0 → z q=0 → ¬G p q

@[simp] theorem turn_twice (p : P) : turn (turn p) = p := by cases p; rfl

theorem out_axis {A : Act} {G : Graph} (mg : mirrorG G) (ng : noaxis G)
    {p q : P} (zp : z p=0) : ¬out A G p q := by
  rintro ⟨_,u,ou,_⟩
  have px : turn p = p := by
    unfold z at zp
    simp only [turn,Prod.ext_iff]
    omega
  have both := (mg p u).mp ou.1
  rw [px] at both
  have ux := ou.2 (turn u) both
  have zu : z u=0 := by
    have he := congrArg Prod.fst ux
    unfold z
    simp [turn] at he
    omega
  exact ng p u zp zu ou.1

theorem aim_turn {p u q : P} (n : p≠u) (a : aim p u q) :
    aim (turn p) (turn u) (turn q) := by
  by_cases x : p.1=u.1 <;> by_cases y : p.2=u.2
  · exact (n (Prod.ext x y)).elim
  · simpa [aim,turn,x,y, and_comm] using a
  · simpa [aim,turn,x,y, and_comm] using a
  · simpa [aim,turn,x,y, or_comm, and_comm] using a

theorem out_turn {A : Act} {G : Graph} (ma : mirrorA A) (mg : mirrorG G) (ug : unitG G)
    {p q : P} (s : out A G p q) : out A G (turn p) (turn q) := by
  rcases s with ⟨a,u,ou,br⟩
  refine ⟨(ma p).mp a,turn u,⟨(mg p u).mp ou.1,?_⟩,
    aim_turn (ug p u ou.1).2.2 br⟩
  intro v nv
  have old := (mg (turn p) v).mp nv
  rw [turn_twice] at old
  have ev := congrArg turn (ou.2 (turn v) old)
  simpa using ev

theorem diag_turn {p q : P} (h : diag p q) : diag (turn p) (turn q) := ⟨h.2,h.1⟩
theorem safe_turn {G : Graph} (sg : Sym G) (mg : mirrorG G) {p q : P}
    (s : safe G p q) : safe G (turn p) (turn q) := by
  refine ⟨fun e => s.1 ((mg p q).mpr e),fun a b => s.2 ?_ ?_⟩
  · exact ⟨a.2,a.1⟩
  · change G (turn (crossB p q)) (turn (crossA p q)) at b
    exact sg ((mg _ _).mpr b)

theorem free_turn {A : Act} {G : Graph} (ma : mirrorA A) (sg : Sym G) (mg : mirrorG G)
    (ug : unitG G) {p q : P} (s : free A G p q) : free A G (turn p) (turn q) := by
  exact ⟨s.1.elim (fun e => Or.inl (out_turn ma mg ug e)) (fun e => Or.inr (out_turn ma mg ug e)),
    safe_turn sg mg s.2⟩

theorem born_turn {A : Act} {G : Graph} (ma : mirrorA A) (sg : Sym G) (mg : mirrorG G)
    (ug : unitG G) {p q : P} (s : born A G p q) : born A G (turn p) (turn q) := by
  refine ⟨free_turn ma sg mg ug s.1,fun d f => s.2 ⟨d.2,d.1⟩ ?_⟩
  change free A G (turn (crossB p q)) (turn (crossA p q)) at f
  have b := free_turn ma sg mg ug f
  simpa using free_flip sg b

theorem cross_cut {p q : P} (h : unit p q) (k : touches p q) :
    touches (crossA p q) (crossB p q) ∨ (z (crossA p q)=0 ∧ z (crossB p q)=0) := by
  unfold touches at k ⊢
  unfold crossA crossB at ⊢
  unfold z at k ⊢
  unfold unit at h
  omega

theorem cross_middle {p q : P} (h : unit p q) (pos : 0 < z p) (neg : z q < 0) :
    q = turn p := by
  unfold unit at h
  unfold z at pos neg
  simp only [turn,Prod.ext_iff]
  omega

theorem keep_one {G : Graph} {p u : P} (hp : 0 < z p) :
    one G p u ↔ one (keep G) p u := by
  have same (v : P) : keep G p v ↔ G p v := ⟨And.right,fun h => ⟨Or.inl hp,h⟩⟩
  unfold one
  simp only [same]

theorem keep_out {A : Act} {G : Graph} {p q : P} (hp : 0 < z p) :
    out A G p q ↔ out (cut A) (keep G) p q := by
  constructor
  · rintro ⟨a,u,o,d⟩
    exact ⟨⟨a,hp⟩,u,keep_one hp |>.mp o,d⟩
  · rintro ⟨⟨a,_⟩,u,o,d⟩
    exact ⟨a,u,keep_one hp |>.mpr o,d⟩

theorem keep_raw {A : Act} {G : Graph} (ma : mirrorA A) (mg : mirrorG G) (ug : unitG G)
    (ng : noaxis G) {p q : P} (hp : 0 < z p) :
    raw A G p q ↔ raw (cut A) (keep G) p q := by
  constructor
  · rintro (a|a)
    · exact Or.inl ((keep_out hp).mp a)
    · by_cases hq : 0<z q
      · exact Or.inr ((keep_out hq).mp a)
      · by_cases zq : z q=0
        · exact (out_axis mg ng zq a).elim
        · have un := raw_unit ug (Or.inr a)
          have qm := cross_middle un hp (by omega)
          have b := out_turn ma mg ug a
          rw [qm,turn_twice,←qm] at b
          exact Or.inl ((keep_out hp).mp b)
  · rintro (a|a)
    · exact Or.inl ((keep_out a.1.2).mpr a)
    · exact Or.inr ((keep_out a.1.2).mpr a)

theorem keep_safe {G : Graph} (ng : noaxis G) {p q : P} (un : unit p q) (t : touches p q) :
    safe G p q ↔ safe (keep G) p q := by
  have c : keep G (crossA p q) (crossB p q) ↔ G (crossA p q) (crossB p q) := by
    constructor
    · exact And.right
    · intro e
      rcases cross_cut un t with v|⟨a,b⟩
      · exact ⟨v,e⟩
      · exact (ng _ _ a b e).elim
  unfold safe
  have r : keep G p q ↔ G p q := ⟨And.right,fun x => ⟨t,x⟩⟩
  simp only [r,c]

theorem keep_unit {G : Graph} (u : unitG G) : unitG (keep G) := fun p q e => u p q e.2

theorem keep_free {A : Act} {G : Graph} (ma : mirrorA A) (mg : mirrorG G) (ug : unitG G)
    (ng : noaxis G) {p q : P} (s : touches p q) :
    free A G p q ↔ free (cut A) (keep G) p q := by
  have rr : raw A G p q ↔ raw (cut A) (keep G) p q := by
    rcases s with pz|qz
    · exact keep_raw ma mg ug ng pz
    · rw [show raw A G p q ↔ raw A G q p from or_comm,
        show raw (cut A) (keep G) p q ↔ raw (cut A) (keep G) q p from or_comm]
      exact keep_raw ma mg ug ng qz
  constructor
  · intro fr
    exact ⟨rr.mp fr.1,(keep_safe ng (raw_unit ug fr.1) s).mp fr.2⟩
  · intro fr
    exact ⟨rr.mpr fr.1,(keep_safe ng (raw_unit (keep_unit ug) fr.1) s).mpr fr.2⟩

theorem keep_born {A : Act} {G : Graph} (ma : mirrorA A) (mg : mirrorG G) (ug : unitG G)
    (ng : noaxis G) {p q : P} (s : touches p q) :
    born A G p q ↔ born (cut A) (keep G) p q := by
  have FF := keep_free ma mg ug ng s
  have alter (u : unit p q) : free A G (crossA p q) (crossB p q) ↔
      free (cut A) (keep G) (crossA p q) (crossB p q) := by
    rcases cross_cut u s with t|⟨xa,xb⟩
    · exact keep_free ma mg ug ng t
    · constructor
      · intro t
        rcases t.1 with a|b
        · exact (out_axis mg ng xa a).elim
        · exact (out_axis mg ng xb b).elim
      · intro t
        rcases t.1 with a|b
        · have zz := a.1.2; omega
        · have zz := b.1.2; omega
  constructor
  · intro b
    exact ⟨FF.mp b.1,fun d f => b.2 d ((alter (raw_unit ug b.1.1)).mpr f)⟩
  · intro b
    have bf := FF.mpr b.1
    exact ⟨bf,fun d f => b.2 d ((alter (raw_unit ug bf.1)).mp f)⟩

theorem keep_step {A : Act} {G : Graph} (ma : mirrorA A) (mg : mirrorG G) (ug : unitG G)
    (ng : noaxis G) :
    keep (step A G) = step (cut A) (keep G) := by
  funext p q
  apply propext
  change (touches p q ∧ (G p q ∨ born A G p q)) ↔
     ((touches p q ∧ G p q) ∨ born (cut A) (keep G) p q)
  constructor
  · rintro ⟨s,o|n⟩
    · exact Or.inl ⟨s,o⟩
    · exact Or.inr ((keep_born ma mg ug ng s).mp n)
  · rintro (⟨s,o⟩|n)
    · exact ⟨s,Or.inl o⟩
    · have t : touches p q := n.1.1.elim (fun x => Or.inl x.1.2) (fun x => Or.inr x.1.2)
      exact ⟨t,Or.inr ((keep_born ma mg ug ng t).mpr n)⟩

theorem step_inv {A : Act} {G : Graph} (ma : mirrorA A) (sg : Sym G) (mg : mirrorG G)
    (ug : unitG G) (ng : noaxis G) : Sym (step A G) ∧ mirrorG (step A G) ∧
      unitG (step A G) ∧ noaxis (step A G) := by
  refine ⟨symAdd sg (fun _ _ h => born_flip sg h),?_,?_,?_⟩
  · intro p q
    have f (a b : P) : step A G a b → step A G (turn a) (turn b) :=
      fun h => h.elim (fun e => Or.inl ((mg a b).mp e)) (fun e => Or.inr (born_turn ma sg mg ug e))
    exact ⟨f p q, by intro e; simpa using f (turn p) (turn q) e⟩
  · exact unitAdd ug (fun _ _ h => raw_unit ug h.1.1)
  · intro p q pz qz e
    rcases e with o|n
    · exact ng p q pz qz o
    · rcases n.1.1 with a|b
      · exact out_axis mg ng pz a
      · exact out_axis mg ng qz b

theorem keep_steps {A : Act} {G : Graph} (ma : mirrorA A) (sg : Sym G) (mg : mirrorG G)
    (ug : unitG G) (ng : noaxis G) (n : Nat) :
    keep (steps A G n) = steps (cut A) (keep G) n ∧
      Sym (steps A G n) ∧ mirrorG (steps A G n) ∧ unitG (steps A G n) ∧ noaxis (steps A G n) := by
  induction n with
  | zero => exact ⟨rfl,sg,mg,ug,ng⟩
  | succ n ih =>
    obtain ⟨eq,s,m,u,na⟩ := ih
    refine ⟨?_,step_inv ma s m u na⟩
    change keep (step A (steps A G n)) = step (cut A) (steps (cut A) (keep G) n)
    rw [keep_step ma m u na,eq]
#print axioms out_axis
#print axioms cross_middle
#print axioms keep_steps
end ToothHalf
namespace ToothOneSeed
open Classical ToothRestart ToothRestartDyn ToothHalf
def compact (h : Int) (n : Nat) : Graph :=
  steps (cut (high narrow (3*h)))
    (step (cut (start narrow (seeds h))) (pair (R h) (Rm h))) n

theorem narrow_turn : mirrorA narrow := by
  intro p
  have nz : p ≠ (0,0) ↔ turn p ≠ (0,0) := by
    have eq : turn p=(0,0) ↔ p=(0,0) := by
      constructor
      · intro e
        have e' := congrArg turn e
        rw [turn_twice] at e'
        exact e'
      · rintro rfl; rfl
    exact not_congr eq.symm
  unfold narrow
  simp only [turn] at ⊢
  constructor
  · rintro ⟨n,x,y⟩
    exact ⟨nz.mp n,y,x⟩
  · rintro ⟨n,x,y⟩
    exact ⟨nz.mpr n,y,x⟩

theorem seed_turn (h : Int) : mirrorA (seeds h) := by
  intro p
  have f (q : P) (hq : seeds h q) : seeds h (turn q) := by
    rcases hq with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨f p,by intro c; simpa using f (turn p) c⟩

theorem first_turn (h : Int) : mirrorA (start narrow (seeds h)) := by
  intro p
  unfold start
  rw [←narrow_turn p,←seed_turn h p]

theorem high_turn (h : Int) : mirrorA (high narrow (3*h)) := by
  intro p
  have eq : ht (turn p)=ht p := by simp [ht,turn]; omega
  unfold high
  rw [eq,←narrow_turn p]

theorem starter_turn (h : Int) : mirrorG (starter h) := by
  intro p q
  have f (p q : P) : starter h p q → starter h (turn p) (turn q) := by
    rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl,rfl⟩)
  exact ⟨f p q,by intro e; simpa using f (turn p) (turn q) e⟩

theorem starter_unit (h : Int) : unitG (starter h) := by
  intro p q e
  rcases e with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;>
    simp [unit,R,L,Rm,Lm,Prod.ext_iff] <;> omega

theorem starter_axis (h : Int) (hi : 0 < h) : noaxis (starter h) := by
  intro p q zp zq e
  rcases e with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;>
    simp [z,R,L,Rm,Lm] at zp zq <;> omega

theorem right_part (h : Int) (hi : 0 < h) : keep (starter h) = pair (R h) (Rm h) := by
  funext p q
  apply propext
  constructor
  · rintro ⟨pos,or⟩
    rcases or with w|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact w
    · unfold touches at pos
      simp [z,L,Lm] at pos
      omega
    · unfold touches at pos
      simp [z,L,Lm] at pos
      omega
  · intro u
    refine ⟨?_,Or.inl u⟩
    rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (by simp [z,R]; omega)
    · exact Or.inr (by simp [z,R]; omega)

theorem half_exact (h : Int) (hi : 0 < h) (n : Nat) :
    keep (reduced h n) = compact h n ∧
    Sym (reduced h n) ∧ mirrorG (reduced h n) ∧ unitG (reduced h n) ∧ noaxis (reduced h n) := by
  let st := step (start narrow (seeds h)) (starter h)
  have i := step_inv (first_turn h) (starter_sym h) (starter_turn h) (starter_unit h) (starter_axis h hi)
  have eq0 := keep_step (first_turn h) (starter_turn h) (starter_unit h) (starter_axis h hi)
  have Q := keep_steps (high_turn h) i.1 i.2.1 i.2.2.1 i.2.2.2 n
  refine ⟨?_,Q.2⟩
  change keep (steps (high narrow (3*h)) st n) = compact h n
  rw [Q.1]
  change steps (cut (high narrow (3*h))) (keep (step (start narrow (seeds h)) (starter h))) n = compact h n
  rw [eq0,right_part h hi]
  rfl

theorem terminal_half (h : Int) (hi : 0 < h) (n : Nat) :
    (∀ p q, ¬seeds (2*h) p → out (high narrow (3*h)) (reduced h n) p q →
      diag p q ∧ reduced h n (crossA p q) (crossB p q)) ↔
    (∀ p q, ¬seeds (2*h) p → out (cut (high narrow (3*h))) (compact h n) p q →
      diag p q ∧ compact h n (crossA p q) (crossB p q)) := by
  obtain ⟨eq,sy,mi,un,na⟩ := half_exact h hi n
  rw [←eq]
  constructor
  · intro g p q ns oe
    have pos := oe.1.2
    have o := (keep_out pos).mpr oe
    obtain ⟨d,b⟩ := g p q ns o
    refine ⟨d,?_,b⟩
    rcases cross_cut (raw_unit un (Or.inl o)) (Or.inl pos) with tz|⟨x,y⟩
    · exact tz
    · exact (na _ _ x y b).elim
  · intro g p q ns o
    by_cases pos : 0<z p
    · obtain ⟨d,c⟩ := g p q ns ((keep_out pos).mp o)
      exact ⟨d,c.2⟩
    · by_cases mid : z p=0
      · exact (out_axis mi na mid o).elim
      · have neg : 0<z (turn p) := by simp only [z,turn] at *; omega
        have nsp : ¬seeds (2*h) (turn p) := fun x => ns ((seed_turn (2*h) p).mpr x)
        have of := out_turn (high_turn h) mi un o
        obtain ⟨d,c⟩ := g _ _ nsp ((keep_out neg).mp of)
        have cc : reduced h n (turn (crossB p q)) (turn (crossA p q)) := c.2
        have old := sy ((mi (crossB p q) (crossA p q)).mpr cc)
        exact ⟨⟨d.2,d.1⟩,old⟩
#print axioms half_exact
#print axioms terminal_half
end ToothOneSeed
