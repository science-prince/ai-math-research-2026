import Init
namespace Wider37
variable {α : Type} [DecidableEq α]

def mass (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + mass f xs

omit [DecidableEq α] in
theorem massCong {f g : α → Nat} (e : ∀ x, f x = g x) (V : List α) :
    mass f V = mass g V := by rw [show f = g from funext e]

omit [DecidableEq α] in
theorem massAdd (f g : α → Nat) (V : List α) :
    mass (fun x => f x + g x) V = mass f V + mass g V := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp only [mass, ih]; omega

omit [DecidableEq α] in
theorem massLe (f : α → Nat) {x : α} {V : List α} (h : x ∈ V) :
    f x ≤ mass f V := by
  induction V with
  | nil => simp at h
  | cons y ys ih =>
    rw [mass]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

omit [DecidableEq α] in
theorem massTwo (f : α → Nat) {x y : α} {V : List α} (hx : x ∈ V) (hy : y ∈ V)
    (hne : x ≠ y) : f x + f y ≤ mass f V := by
  induction V with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · have t : y ∈ as := by
        rcases List.mem_cons.mp hy with e | e
        · exact (hne e.symm).elim
        · exact e
      have m := massLe f t
      simp only [mass]; omega
    · rcases List.mem_cons.mp hy with rfl | hy
      · have m := massLe f hxt
        change f x + f y ≤ f y + mass f as
        omega
      · have m := ih hxt hy
        simp only [mass]; omega

theorem massSingle {V : List α} (nd : V.Nodup) (u : α) (n : Nat) :
    mass (fun x => if x = u then n else 0) V = if u ∈ V then n else 0 := by
  induction V with
  | nil => simp [mass]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp nd
    rw [mass, ih hxs]
    by_cases e : x = u
    · subst x; simp [hx]
    · simp [e, Ne.symm e]

def near (V : List α) (G : α → α → Bool) (c : α → Nat) (x : α) :=
  mass (fun y => if G x y then c y else 0) V

def good (V : List α) (G : α → α → Bool) (c : α → Nat) :=
  ∀ x, c x ≤ 1 + near V G c x

def indep (S : α → Bool) (G : α → α → Bool) :=
  ∀ x y, S x = true → S y = true → G x y = false

def star (G : α → α → Bool) (S : α → Bool) (u x : α) : Nat :=
  if x = u ∨ (S x = true ∧ G x u = true) then 1 else 0

def slack (V : List α) (G : α → α → Bool) (c : α → Nat) (x : α) : Nat :=
  1 + near V G c x - c x

omit [DecidableEq α] in
theorem nearLe (V : List α) (G : α → α → Bool) (c : α → Nat) {x y : α}
    (hy : y ∈ V) (e : G x y = true) : c y ≤ near V G c x := by
  simpa [near, e] using (massLe (fun z => if G x z then c z else 0) hy)

omit [DecidableEq α] in
theorem nearTwo (V : List α) (G : α → α → Bool) (c : α → Nat) {x y z : α}
    (hy : y ∈ V) (hz : z ∈ V) (e : G x y = true) (f : G x z = true)
    (hn : y ≠ z) : c y + c z ≤ near V G c x := by
  simpa [near, e, f] using (massTwo (fun t => if G x t then c t else 0) hy hz hn)

omit [DecidableEq α] in
theorem nearAdd (V : List α) (G : α → α → Bool) (c d : α → Nat) (x : α) :
    near V G (fun y => c y + d y) x = near V G c x + near V G d x := by
  unfold near
  rw [←massAdd]
  apply massCong
  intro y
  cases G x y <;> simp

omit [DecidableEq α] in
theorem nearSplit (V : List α) (G : α → α → Bool) {c d s : α → Nat}
    (hf : ∀ x, c x = d x + s x) (x : α) :
    near V G c x = near V G d x + near V G s x := by
  rw [←nearAdd, show c = (fun y => d y + s y) from funext hf]

theorem nearStarSingle (V : List α) (G : α → α → Bool) (S : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) {u x : α}
    (h : ∀ y, S y = true → G y u = true → G x y = false) :
    near V G (star G S u) x = if G x u then 1 else 0 := by
  unfold near
  let a : Nat := if G x u then 1 else 0
  have eq : ∀ y, (if G x y then star G S u y else 0) =
      (if y = u then a else 0) := by
    intro y
    by_cases e : y = u
    · subst y; simp [a,star]
    · by_cases f : S y = true ∧ G y u = true
      · simp [h y f.1 f.2,e]
      · simp [e,f,star]
  rw [massCong eq, massSingle nd u a]
  simp [all u,a]

theorem nearStarPositive (V : List α) (G : α → α → Bool) (S : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (hi : indep S G) {u v : α}
    (hu : S u = false) (hv : S v = true) :
    near V G (star G S u) v = star G S u v := by
  have ne : v ≠ u := by intro e; subst v; simp [hu] at hv
  rw [nearStarSingle V G S nd all (fun y hy _ => hi v y hv hy)]
  simp [star,ne,hv]

theorem nearStarOne (V : List α) (G : α → α → Bool) (S : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x)
    (ir : ∀ x, G x x = false) {u : α} (_hu : S u = false)
    (h : ∀ y z, S y = true → G y u = true → S z = true → G z u = true → y = z) :
    near V G (star G S u) u ≤ 1 := by
  by_cases ex : ∃ y, S y = true ∧ G y u = true
  · obtain ⟨v,hv,ev⟩ := ex
    unfold near
    have eq : ∀ y, (if G u y then star G S u y else 0) =
        (if y = v then 1 else 0) := by
      intro y
      by_cases e : y = v
      · subst y; have hgv : G u v = true := by rw [sym]; exact ev
        simp [hgv,star,hv,ev]
      · by_cases f : y = u
        · subst y; simp [ir u,e]
        · have hn : ¬ (S y = true ∧ G y u = true) := fun ⟨a,b⟩ => e (h y v a b hv ev)
          simp [star,e,f,hn]
    rw [massCong eq, massSingle nd v 1]
    simp [all v]
  · have hn : ∀ y, S y = true → G y u = true → G u y = false := by
      intro y hy ey; exact (ex ⟨y,hy,ey⟩).elim
    rw [nearStarSingle V G S nd all hn,ir u]
    decide

theorem stripStar (V : List α) (G : α → α → Bool) (S : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x)
    (ir : ∀ x, G x x = false) (ind : indep S G)
    {c : α → Nat} {D : Nat} {u : α}
    (hc : good V G c) (hu : S u = false) (big : 2*D+1 ≤ c u)
    (maximal : ∀ x, S x = false → c x ≤ c u)
    (bounded : ∀ x, S x = true → slack V G c x ≤ D) :
    ∃ d : α → Nat, good V G d ∧ (∀ x, c x = d x + star G S u x) ∧
      (∀ x, S x = true → slack V G d x = slack V G c x) := by
  let s := star G S u
  let d := fun x => c x - s x
  have dBound (x : α) (hx : S x = true) : 1 + near V G c x ≤ c x + D := by
    have hs := bounded x hx
    have ht := hc x
    unfold slack at hs
    omega
  have fac : ∀ x, c x = d x + s x := by
    intro x
    unfold d s
    by_cases e : x = u
    · subst x; simp [star]; omega
    · by_cases h : S x = true ∧ G x u = true
      · have hl := nearLe V G c (all u) h.2
        have hb := dBound x h.1
        simp [star,h]; omega
      · simp [star,e,h]
  have spl := nearSplit V G fac
  have posNear (x : α) (hx : S x = true) : near V G s x = s x :=
    nearStarPositive V G S nd all ind hu hx
  refine ⟨d,?_,fac,?_⟩
  · intro x
    have old := hc x
    have eq := fac x
    have hp := spl x
    cases e : S x with
    | true =>
      have eqn := posNear x e
      omega
    | false =>
      by_cases eu : x = u
      · subst x
        have su : s u = 1 := by simp [s,star]
        by_cases two : ∃ y z, y ≠ z ∧ S y = true ∧ G y u = true ∧ S z = true ∧ G z u = true
        · obtain ⟨y,z,nyz,hy,ey,hz,ez⟩ := two
          have sy : s y = 1 := by simp [s,star,hy,ey]
          have sz : s z = 1 := by simp [s,star,hz,ez]
          have fy := fac y
          have fz := fac z
          have byy := dBound y hy
          have byz := dBound z hz
          have ly := nearLe V G c (all u) ey
          have lz := nearLe V G c (all u) ez
          have yy : G u y = true := by rw [sym]; exact ey
          have zz : G u z = true := by rw [sym]; exact ez
          have n := nearTwo V G d (all y) (all z) yy zz nyz
          omega
        · have h := nearStarOne V G S nd all sym ir hu (fun y z hy ey hz ez => by
              by_cases en : y = z
              · exact en
              · exact (two ⟨y,z,en,hy,ey,hz,ez⟩).elim)
          change near V G s u ≤ 1 at h
          omega
      · have sx : s x = 0 := by simp [s,star,eu,e]
        by_cases share : ∃ y, S y = true ∧ G y u = true ∧ G x y = true
        · obtain ⟨y,hy,ey,ex⟩ := share
          have eyx : G y x = true := by rw [sym]; exact ex
          have sy : s y = 1 := by simp [s,star,hy,ey]
          have fy := fac y
          have hyb := dBound y hy
          have n := nearTwo V G c (all x) (all u) eyx ey eu
          have ny := nearLe V G d (all y) ex
          omega
        · have null : ∀ y, S y = true → G y u = true → G x y = false := by
            intro y hy ey
            cases ex : G x y with
            | false => rfl
            | true => exact (share ⟨y,hy,ey,ex⟩).elim
          have ss : near V G s x = if G x u then 1 else 0 :=
            nearStarSingle V G S nd all null
          cases et : G x u with
          | false => simp [et] at ss; omega
          | true =>
            simp [et] at ss
            have lu := nearLe V G d (all u) et
            have mu := maximal x e
            have fu := fac u
            have su : s u = 1 := by simp [s,star]
            omega
  · intro x hx
    have h := posNear x hx
    have a := fac x
    have b := spl x
    unfold slack
    omega


omit [DecidableEq α] in
theorem peak (f : α → Nat) (V : List α) (x : α) :
    ∃ u, f x ≤ f u ∧ ∀ y ∈ V, f y ≤ f u := by
  induction V with
  | nil => exact ⟨x, Nat.le_refl _, by simp⟩
  | cons a as ih =>
    obtain ⟨u, hxu, hmax⟩ := ih
    by_cases e : f a ≤ f u
    · exact ⟨u,hxu,by simpa using And.intro e hmax⟩
    · refine ⟨a,by omega,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyt
      · omega
      · have h := hmax y hyt
        omega

def stars (G : α → α → Bool) (S : α → Bool) : List α → α → Nat
  | [], _ => 0
  | u :: us, x => stars G S us x + star G S u x

theorem stripNormal (V : List α) (G : α → α → Bool) (S A : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x)
    (ir : ∀ x, G x x = false) (ind : indep S G)
    (D H : Nat) (hDH : 2*D ≤ H) (c : α → Nat)
    (hc : good V G c)
    (hs : ∀ x, S x = true → slack V G c x ≤ D)
    (hb : ∀ x, S x = false → A x = false → c x ≤ H) :
    ∃ d : α → Nat, ∃ us : List α, good V G d ∧
      (∀ x, S x = false → d x ≤ H) ∧
      (∀ u ∈ us, A u = true) ∧
      (∀ x, c x = d x + stars G S us x) ∧
      (∀ x, S x = true → slack V G d x = slack V G c x) := by
  by_cases h : ∀ x, S x = false → c x ≤ H
  · exact ⟨c,[],hc,h,by simp,by simp [stars],by simp⟩
  have hex : ∃ x, S x = false ∧ H < c x := by
    apply Classical.byContradiction
    intro no
    apply h
    intro x hx
    exact Nat.le_of_not_gt (fun hi => no ⟨x,hx,hi⟩)
  obtain ⟨v,hv,ev⟩ := hex
  let f := fun x => if S x then 0 else c x
  obtain ⟨u, hu, huMax⟩ := peak f V v
  have hvb : H < f v := by simpa [f,hv] using ev
  have hub : H < f u := by omega
  have hsu : S u = false := by
    cases e : S u with
    | false => rfl
    | true => simp [f,e] at hub
  have huH : H < c u := by simpa [f,hsu] using hub
  have huD : 2*D+1 ≤ c u := by omega
  have hua : A u = true := by
    cases e : A u with
    | true => rfl
    | false => have := hb u hsu e; omega
  have maxU : ∀ x, S x = false → c x ≤ c u := by
    intro x hx
    simpa [f,hx,hsu] using huMax x (all x)
  obtain ⟨d,hd,hfac,hslack⟩ := stripStar V G S nd all sym ir ind hc hsu huD maxU hs
  have dhs : ∀ x, S x = true → slack V G d x ≤ D := by
    intro x hx
    rw [hslack x hx]; exact hs x hx
  have dhb : ∀ x, S x = false → A x = false → d x ≤ H := by
    intro x hx ax
    have a := hb x hx ax
    have b := hfac x
    omega
  have dec : mass d V < mass c V := by
    have ih := massLe (star G S u) (all u)
    have a : star G S u u = 1 := by simp [star]
    have b : mass c V = mass d V + mass (star G S u) V := by
      rw [←massAdd]
      exact massCong hfac V
    omega
  obtain ⟨q, us, hq, hqB, hus, he, hqS⟩ := stripNormal V G S A nd all sym ir ind D H hDH d hd dhs dhb
  refine ⟨q, u :: us, hq, hqB, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hua
    · exact hus x hxt
  · intro x
    rw [hfac x, he x, stars, Nat.add_assoc]
  · intro x hx
    rw [hqS x hx, hslack x hx]
termination_by mass c V
decreasing_by exact dec

theorem starCone (V : List α) (G : α → α → Bool) (S : α → Bool)
    (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x) {u : α}
    (leaf : ∃ y, S y = true ∧ G y u = true) :
    ∀ x, star G S u x ≤ near V G (star G S u) x := by
  intro x
  by_cases e : x = u
  · subst x
    obtain ⟨y,hy,hG⟩ := leaf
    have eu : G u y = true := by rw [sym]; exact hG
    have a := nearLe V G (star G S u) (all y) eu
    simpa [star,hy,hG] using a
  · by_cases l : S x = true ∧ G x u = true
    · have a := nearLe V G (star G S u) (all u) l.2
      simpa [star,e,l] using a
    · simp [star,e,l]

theorem addStar (V : List α) (G : α → α → Bool) (S : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x)
    (ind : indep S G) {d : α → Nat} {u : α}
    (hu : S u = false) (leaf : ∃ y, S y = true ∧ G y u = true)
    (hd : good V G d) :
    let c := fun x => d x + star G S u x
    good V G c ∧ (∀ x, S x = true → slack V G c x = slack V G d x) := by
  dsimp only
  constructor
  · intro x
    change d x + star G S u x ≤ 1 + near V G (fun y => d y + star G S u y) x
    rw [nearAdd]
    have hs := starCone V G S all sym leaf x
    have h := hd x
    omega
  · intro x hx
    unfold slack
    rw [nearAdd,nearStarPositive V G S nd all ind hu hx]
    change 1 + (near V G d x + star G S u x) - (d x + star G S u x) = 1 + near V G d x - d x
    omega


theorem addStars (V : List α) (G : α → α → Bool) (S : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x)
    (ind : indep S G) {d : α → Nat}
    (hd : good V G d) (us : List α)
    (hub : ∀ u ∈ us, S u = false ∧ ∃ y, S y = true ∧ G y u = true) :
    let c := fun x => d x + stars G S us x
    good V G c ∧ (∀ x, S x = true → slack V G c x = slack V G d x) := by
  induction us with
  | nil => simpa [stars] using And.intro hd (show ∀ x, S x = true → slack V G d x = slack V G d x from fun _ _ => rfl)
  | cons u us ih =>
    have hx : ∀ v ∈ us, S v = false ∧ ∃ y, S y = true ∧ G y v = true :=
      fun v hv => hub v (List.mem_cons_of_mem u hv)
    obtain ⟨hg,hs⟩ := ih hx
    obtain ⟨hup,hul⟩ := hub u (by simp)
    obtain ⟨ho,hsl⟩ := addStar V G S nd all sym ind hup hul hg
    have eq : (fun y => d y + stars G S (u::us) y) =
        (fun y => (d y + stars G S us y) + star G S u y) := by
      funext y; simp [stars,Nat.add_assoc]
    refine ⟨?_,?_⟩
    · rw [eq]
      exact ho
    · intro x xx
      rw [eq, hsl x xx, hs x xx]

def stepMass (V : List α) (G : α → α → Bool) (S : α → Bool) : List α → Nat
  | [] => 0
  | u :: us => stepMass V G S us + mass (star G S u) V

theorem massWithStars (V : List α) (G : α → α → Bool) (S : α → Bool)
    (c : α → Nat) (us : List α) :
    mass (fun x => c x + stars G S us x) V = mass c V + stepMass V G S us := by
  induction us with
  | nil => simp [stars,stepMass]
  | cons u us ih =>
    simp only [stars, stepMass, ← Nat.add_assoc]
    rw [massAdd,ih]

def imass (a : α → Int) : List α → Int
  | [] => 0
  | x :: xs => a x + imass a xs

omit [DecidableEq α] in
theorem imassCong {f g : α → Int} (e : ∀ x, f x = g x) (V : List α) :
    imass f V = imass g V := by rw [show f = g from funext e]

omit [DecidableEq α] in
theorem imassZero (V : List α) : imass (fun _ : α => 0) V = 0 := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp [imass,ih]

omit [DecidableEq α] in
theorem imassAdd (f g : α → Int) (V : List α) :
    imass (fun x => f x+g x) V = imass f V + imass g V := by
  induction V with
  | nil => simp [imass]
  | cons x xs ih =>
    simp only [imass,ih]
    omega

omit [DecidableEq α] in
theorem imassSub (f g : α → Int) (V : List α) :
    imass (fun x => f x-g x) V = imass f V - imass g V := by
  induction V with
  | nil => simp [imass]
  | cons x xs ih =>
    simp only [imass,ih]
    omega

omit [DecidableEq α] in
theorem imassNeg (f : α → Int) (V : List α) :
    imass (fun x => -f x) V = -imass f V := by
  induction V with
  | nil => simp [imass]
  | cons x xs ih =>
    simp only [imass,ih]
    omega

omit [DecidableEq α] in
theorem imassMulL (a : Int) (f : α → Int) (V : List α) :
    imass (fun x => a * f x) V = a * imass f V := by
  induction V with
  | nil => simp [imass]
  | cons x xs ih => simp [imass,ih,Int.mul_add]

omit [DecidableEq α] in
theorem imassMulR (a : Int) (f : α → Int) (V : List α) :
    imass (fun x => f x * a) V = imass f V * a := by
  induction V with
  | nil => simp [imass]
  | cons x xs ih => simp [imass,ih,Int.add_mul]

omit [DecidableEq α] in
theorem imassCast (f : α → Nat) (V : List α) :
    (mass f V : Int) = imass (fun x => (f x : Int)) V := by
  induction V with
  | nil => rfl
  | cons x xs ih => simp [mass,imass,ih]

omit [DecidableEq α] in
theorem imassSwap (f : α → α → Int) (V W : List α) :
    imass (fun x => imass (f x) W) V = imass (fun y => imass (fun x => f x y) V) W := by
  induction V with
  | nil => simpa only [imass] using (imassZero W).symm
  | cons x xs ih =>
    simp only [imass]
    rw [imassAdd,ih]

def posPart (S : α → Bool) (a : α → Int) (x : α) :=
    if S x then a x else 0

def negPart (S : α → Bool) (a : α → Int) (x : α) :=
    if S x then 0 else a x

def nbrGain (V : List α) (G : α → α → Bool) (S : α → Bool) (a : α → Int) (x : α) :=
    imass (fun y => if G x y then posPart S a y else 0) V

def hubLoss (V : List α) (G : α → α → Bool) (S : α → Bool) (a : α → Int) (x : α) :=
    -negPart S a x - nbrGain V G S a x

omit [DecidableEq α] in
theorem fluxEq (V : List α) (G : α → α → Bool) (S : α → Bool) (a : α → Int) (c : α → Nat)
    (sym : ∀ x y, G x y = G y x) :
    imass (fun x => posPart S a x * (near V G c x : Int)) V =
    imass (fun x => nbrGain V G S a x * (c x : Int)) V := by
  let f := fun x y => if G x y then posPart S a x * (c y : Int) else 0
  have e (x : α) : posPart S a x * (near V G c x : Int) = imass (f x) V := by
    unfold near
    rw [imassCast, ←imassMulL]
    apply imassCong
    intro y
    cases h : G x y <;> simp [h,f]
  have h (y : α) : nbrGain V G S a y * (c y : Int) = imass (fun x => f x y) V := by
    unfold nbrGain
    rw [←imassMulR]
    apply imassCong
    intro x
    unfold f
    rw [sym x y]
    cases G y x <;> simp
  rw [imassCong e,imassCong h,imassSwap]

omit [DecidableEq α] in
theorem slackIdentity (V : List α) (G : α → α → Bool) (S : α → Bool)
    (a : α → Int) (c : α → Nat) (sym : ∀ x y, G x y = G y x) (hc : good V G c) :
    imass (posPart S a) V - imass (fun x => a x * (c x : Int)) V =
    imass (fun x => posPart S a x * (slack V G c x : Int) +
      hubLoss V G S a x * (c x : Int)) V := by
  let p := posPart S a
  let b := negPart S a
  let g := nbrGain V G S a
  have e1 :
      imass (fun x => p x * (slack V G c x : Int)) V =
      imass p V + imass (fun x => p x * (near V G c x : Int)) V -
      imass (fun x => p x * (c x : Int)) V := by
    rw [←imassAdd,←imassSub]
    apply imassCong
    intro x
    unfold slack
    rw [Int.ofNat_sub (hc x), Int.natCast_add, Int.ofNat_one, Int.mul_sub, Int.mul_add]
    simp
  have e2 :
      imass (fun x => hubLoss V G S a x * (c x : Int)) V =
      -imass (fun x => b x * (c x : Int)) V - imass (fun x => g x * (c x : Int)) V := by
    rw [←imassNeg,←imassSub]
    apply imassCong
    intro x
    change (-b x - g x) * (c x : Int) = -(b x * (c x : Int)) - g x * (c x : Int)
    rw [Int.sub_mul,Int.neg_mul]
  have e3 : imass (fun x => a x * (c x : Int)) V =
      imass (fun x => p x * (c x : Int)) V + imass (fun x => b x * (c x : Int)) V := by
    rw [←imassAdd]
    apply imassCong
    intro x
    cases h : S x <;> simp [p,b,posPart,negPart,h]
  have flux : imass (fun x => p x * (near V G c x : Int)) V =
      imass (fun x => g x * (c x : Int)) V := fluxEq V G S a c sym
  change imass p V - _ = _
  rw [imassAdd, e1, e2, e3, flux]
  omega

omit [DecidableEq α] in
theorem positiveHubLossZero (V : List α) (G : α → α → Bool) (S : α → Bool)
    (a : α → Int) (hi : indep S G) {x : α} (hx : S x = true) :
    hubLoss V G S a x = 0 := by
  unfold hubLoss negPart nbrGain
  have h : ∀ y, (if G x y then posPart S a y else 0) = 0 := by
    intro y
    cases ey : S y with
    | false => simp [posPart,ey]
    | true => simp [hi x y hx ey]
  rw [imassCong h, imassZero]
  simp [hx]

def score (V : List α) (a : α → Int) (c : α → Nat) :=
  imass (fun x => a x * (c x : Int)) V

omit [DecidableEq α] in
theorem scoreAdd (V : List α) (a : α → Int) (c d : α → Nat) :
    score V a (fun x => c x + d x) = score V a c + score V a d := by
  unfold score
  rw [←imassAdd]
  apply imassCong
  intro x
  change a x * ((c x + d x : Nat) : Int) =
      a x * (c x : Int) + a x * (d x : Int)
  rw [Int.natCast_add,Int.mul_add]

theorem scoreWithStars (V : List α) (G : α → α → Bool) (S : α → Bool)
    (a : α → Int) (c : α → Nat) (us : List α)
    (zero : ∀ u ∈ us, score V a (star G S u) = 0) :
    score V a (fun x => c x + stars G S us x) = score V a c := by
  induction us with
  | nil => simp [stars]
  | cons u us ih =>
    have ht := ih (fun v hv => zero v (List.mem_cons_of_mem u hv))
    have hu := zero u (by simp)
    simp only [stars, ← Nat.add_assoc]
    rw [scoreAdd, ht, hu]
    simp

theorem normalScores (V : List α) (G : α → α → Bool) (S A : α → Bool)
    (nd : V.Nodup) (all : ∀ x, x ∈ V) (sym : ∀ x y, G x y = G y x)
    (ir : ∀ x, G x x = false) (ind : indep S G)
    (D H : Nat) (hDH : 2*D ≤ H) (c : α → Nat) (a : α → Int)
    (hc : good V G c)
    (hs : ∀ x, S x = true → slack V G c x ≤ D)
    (hb : ∀ x, S x = false → A x = false → c x ≤ H)
    (zero : ∀ u, A u = true → score V a (star G S u) = 0) :
    ∃ d : α → Nat, ∃ us : List α, good V G d ∧
      (∀ x, S x = false → d x ≤ H) ∧ (∀ u ∈ us, A u = true) ∧
      mass c V = mass d V + stepMass V G S us ∧ score V a c = score V a d := by
  obtain ⟨d,us,hd,db,hubs,eq,_⟩ := stripNormal V G S A nd all sym ir ind D H hDH c hc hs hb
  refine ⟨d,us,hd,db,hubs,?_,?_⟩
  · rw [show c = (fun x => d x + stars G S us x) from funext eq, massWithStars]
  · rw [show c = (fun x => d x + stars G S us x) from funext eq]
    exact scoreWithStars V G S a d us (fun u hu => zero u (hubs u hu))

#print axioms stripStar
#print axioms stripNormal
#print axioms addStar
#print axioms addStars
#print axioms massWithStars
#print axioms slackIdentity
#print axioms positiveHubLossZero
#print axioms normalScores
end Wider37
