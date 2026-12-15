import Init
/- Necessary conditions for the n=7 pair-equality branch of A230563.
   The finite cut is on gaps, with no restriction whatever on base height. -/
namespace Gap7
def Phi (x z : Nat) :=
  7*x^6+21*x^5*z+35*x^4*z^2+35*x^3*z^3+21*x^2*z^4+7*x*z^5+z^6
def D (x g : Nat) := g * Phi x g

theorem binomial (x g : Nat) : (x+g)^7 = x^7 + D x g := by
  unfold D Phi
  grind

theorem scaling (p x g : Nat) : D (p*x) (p*g) = p^7 * D x g := by
  unfold D Phi
  grind

theorem phiMod (x z m : Nat) :
    Phi x z % m = Phi (x%m) (z%m) % m := by
  unfold Phi
  have hp (k t : Nat) : (t%m)^k % m = t^k % m := (Nat.pow_mod t k m).symm
  -- Insert a reduction at each operation.
  have a (u v r s : Nat) (h : u%m=r%m) (k : v%m=s%m) :
      (u+v)%m=(r+s)%m := by rw [Nat.add_mod u, Nat.add_mod r, h, k]
  have b (u v r s : Nat) (h : u%m=r%m) (k : v%m=s%m) :
      u*v%m=r*s%m := by rw [Nat.mul_mod u, Nat.mul_mod r, h, k]
  repeat' first | rfl | exact Nat.pow_mod _ _ _ | exact (Nat.mod_mod _ _).symm | apply a | apply b

abbrev small (p : Nat) := p=2 ∨ p=3 ∨ p=7
def step (p : Nat) := if p=7 then 7 else 1

theorem phiUnit (p x g : Nat) (hp : small p) (h : g%p≠0) :
    Phi x g % p = 1 := by
  rw [phiMod]
  have bound (q : Nat) (hq : small q) :
      (List.range q).all (fun y => (List.range q).all fun z =>
        z == 0 || Phi y z % q == 1) = true := by
    rcases hq with rfl|rfl|rfl <;> decide +kernel
  have v : 0<p := by unfold small at hp; omega
  have u := List.all_eq_true.mp
    (List.all_eq_true.mp (bound p hp) (x%p) (List.mem_range.mpr (Nat.mod_lt _ v)))
    (g%p) (List.mem_range.mpr (Nat.mod_lt _ v))
  simpa [h] using u

theorem phiLead (p x g : Nat) (hp : small p) (hx : x%p≠0) (hg : g%p=0) :
    Phi x g % (p*step p) = step p := by
  rw [phiMod]
  have bound (q : Nat) (hq : small q) :
      (List.range (q*step q)).all (fun y => (List.range (q*step q)).all fun z =>
        y%q == 0 || z%q != 0 || Phi y z % (q*step q) == step q) = true := by
    rcases hq with rfl|rfl|rfl <;> decide +kernel
  have v : 0<p*step p := by rcases hp with rfl|rfl|rfl <;> decide
  have u := List.all_eq_true.mp
    (List.all_eq_true.mp (bound p hp) (x%(p*step p)) (List.mem_range.mpr (Nat.mod_lt _ v)))
    (g%(p*step p)) (List.mem_range.mpr (Nat.mod_lt _ v))
  have e (t : Nat) : t%(p*step p)%p=t%p :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p _)
  simpa [e,hg,hx] using u

abbrev Rule := Nat × Nat
def boost (p : Nat) (u : Rule) : Rule := (p^7*u.1,p^7*u.2)
def digits : Nat → Nat → Nat → List Rule
  | 0, _, _ => [(1,0)]
  | n+1, p, g =>
    if g%p=0 then (g*(p*step p),g*step p) :: (digits n p (g/p)).map (boost p)
    else [(p,g%p)]

theorem digitSound (n p x g : Nat) (hp : small p) :
    ∃ u ∈ digits n p g, D x g % u.1 = u.2 := by
  induction n generalizing x g with
  | zero => exact ⟨(1,0),by simp [digits],Nat.mod_one _⟩
  | succ n ih =>
    rw [digits]
    split
    · next hg =>
      by_cases hx : x%p=0
      · have prior := ih (x/p) (g/p)
        obtain ⟨u,hu,e⟩ := prior
        refine ⟨boost p u,List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨u,hu,rfl⟩)),?_⟩
        have ex : p*(x/p)=x := by have := Nat.mod_add_div x p; omega
        have eg : p*(g/p)=g := by have := Nat.mod_add_div g p; omega
        have eq := scaling p (x/p) (g/p)
        rw [ex,eg] at eq
        change D x g % (p^7*u.1) = p^7*u.2
        rw [eq,Nat.mul_mod_mul_left,e]
      · refine ⟨(g*(p*step p),g*step p),List.mem_cons.mpr (Or.inl rfl),?_⟩
        change g*Phi x g % (g*(p*step p)) = g*step p
        rw [Nat.mul_mod_mul_left,phiLead p x g hp hx hg]
    · next hg =>
      refine ⟨(p,g%p),by simp,?_⟩
      change g*Phi x g % p = g%p
      rw [Nat.mul_mod,phiUnit p x g hp hg,Nat.mul_one,Nat.mod_mod]

def meet (u v : Rule) := u.2 % (Nat.gcd u.1 v.1) == v.2 % (Nat.gcd u.1 v.1)
def test (p g h : Nat) :=
  (digits 8 p g).any fun u => (digits 8 p h).any fun v => meet u v

theorem testSound (p x y g h : Nat) (hp : small p) (eq : D x g = D y h) :
    test p g h = true := by
  obtain ⟨u,hu,e⟩ := digitSound 8 p x g hp
  obtain ⟨v,hv,f⟩ := digitSound 8 p y h hp
  refine List.any_eq_true.mpr ⟨u,hu,List.any_eq_true.mpr ⟨v,hv,?_⟩⟩
  unfold meet
  apply beq_iff_eq.mpr
  rw [← e,← f,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _),eq]

def keys : List (Nat × Nat) :=
  [(5, 3), (11, 3), (13, 7), (17, 7), (19, 13), (23, 19), (31, 13), (37, 31), (41, 23), (47, 33), (53, 15), (59, 25), (61, 43), (67, 19)]
theorem keysOK : keys.all (fun k => 0 < k.1 && (List.range k.1).all fun i =>
    (i^7%k.1)^k.2 % k.1 == i) = true := by decide +kernel

theorem inverse {k : Nat × Nat} (hk : k ∈ keys) (x : Nat) :
    (x^7%k.1)^k.2 % k.1 = x % k.1 := by
  have h := List.all_eq_true.mp keysOK k hk
  have lo : 0<k.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  rw [Nat.pow_mod x 7 k.1]
  exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (x%k.1)
    (List.mem_range.mpr (Nat.mod_lt x lo)))

theorem zeroIff {k : Nat × Nat} (hk : k ∈ keys) (x g : Nat) :
    D x g % k.1 = 0 ↔ g % k.1 = 0 := by
  constructor
  · intro he
    have h : (x+g)^7 % k.1 = x^7 % k.1 := by
      rw [binomial,Nat.add_mod,he,Nat.add_zero,Nat.mod_mod]
    have e : (x+g)%k.1 = x%k.1 := by rw [← inverse hk (x+g),← inverse hk x,h]
    obtain ⟨a,b,hab⟩ := Nat.mod_eq_mod_iff.mp e
    have z : g%k.1=0%k.1 := Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩
    simpa using z
  · intro he
    unfold D
    rw [Nat.mul_mod,he,Nat.zero_mul,Nat.zero_mod]

theorem initial (p x g : Nat) (hp : small p) : D x g % p = g%p := by
  unfold D
  rw [Nat.mul_mod]
  by_cases hg : g%p=0
  · rw [hg,Nat.zero_mul,Nat.zero_mod]
  · rw [phiUnit p x g hp hg,Nat.mul_one,Nat.mod_mod]

def screen (g h : Nat) :=
  g%7 == h%7 && g%3 == h%3 && g%2 == h%2 &&
  (keys.all fun k => (g%k.1==0) == (h%k.1==0)) &&
  test 2 g h && test 3 g h && test 7 g h

theorem screenSound (x y g h : Nat) (eq : D x g = D y h) : screen g h = true := by
  have s (p : Nat) (hp : small p) : g%p = h%p := by
    rw [← initial p x g hp,← initial p y h hp,eq]
  have a := s 2 (by decide +kernel)
  have b := s 3 (by decide +kernel)
  have c := s 7 (by decide +kernel)
  have r : (keys.all fun k => (g%k.1==0) == (h%k.1==0)) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have e : g%k.1=0 ↔ h%k.1=0 := by rw [← zeroIff hk x g,← zeroIff hk y h,eq]
    by_cases l : g%k.1=0
    · simp [l,e.mp l]
    · have m := mt e.mpr l
      simp [beq_eq_false_iff_ne.mpr l,beq_eq_false_iff_ne.mpr m]
  simp only [screen,c,b,a,beq_self_eq_true,r,
             testSound 2 x y g h (by decide +kernel) eq,
             testSound 3 x y g h (by decide +kernel) eq,
             testSound 7 x y g h (by decide +kernel) eq, Bool.and_self]

def survivors : List (Nat × Nat) :=
  [(43,1),(71,29),(86,2),(113,29),(113,71),(127,1),(127,43),(128,2),(128,86)]

set_option maxHeartbeats 5000000 in
theorem scan : (List.range 129).all (fun g => (List.range g).all fun h =>
    h == 0 || !(screen g h) || survivors.contains (g,h)) = true := by
  decide +kernel

theorem necessary (c b g h : Nat) (hh : 0<h) (hlt : h<g) (hg : g≤128)
    (he : (c+g)^7+b^7 = c^7+(b+h)^7) : (g,h) ∈ survivors := by
  have e : D c g = D b h := by
    rw [binomial,binomial] at he
    omega
  have a := List.all_eq_true.mp
    (List.all_eq_true.mp scan g (List.mem_range.mpr (by omega)))
    h (List.mem_range.mpr hlt)
  have hn : h ≠ 0 := by omega
  simpa [hn,screenSound _ _ _ _ e] using a

theorem phiStrict {x y g h : Nat} (a : x<y) (b : g≤h) : Phi x g < Phi y h := by
  unfold Phi
  repeat' apply Nat.add_lt_add_of_lt_of_le
  · exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left a (by decide)) (by decide)
  all_goals
    repeat' first | exact b | exact Nat.le_of_lt a | apply Nat.mul_le_mul |
                   apply Nat.pow_le_pow_left | exact Nat.le_refl _

theorem nested (c a b d : Nat) (hca : c<a) (hab : a≤b) (hbd : b<d)
    (eq : a^7+b^7=c^7+d^7) :
    d-b+42 ≤ a-c ∧ (a-c)%42 = (d-b)%42 ∧ screen (a-c) (d-b) = true ∧
    (a-c ≤ 128 → (a-c,d-b) ∈ survivors) := by
  have e1 : (c+(a-c))^7+b^7 = c^7+(b+(d-b))^7 := by
    rw [Nat.add_sub_of_le (by omega : c ≤ a),Nat.add_sub_of_le (by omega : b ≤ d)]
    exact eq
  have e : D c (a-c) = D b (d-b) := by
    rw [binomial,binomial] at e1
    omega
  have l : d-b<a-c := by
    apply Nat.lt_of_not_ge
    intro t
    have u := phiStrict (x:=c) (y:=b) (by omega) t
    have v := Nat.mul_lt_mul_of_pos_left u (by omega : 0<a-c)
    have w := Nat.mul_le_mul_right (Phi b (d-b)) t
    unfold D at e
    omega
  have m (p : Nat) (hp : small p) : (a-c)%p=(d-b)%p := by
    rw [← initial p c (a-c) hp,← initial p b (d-b) hp,e]
  have m2 := m 2 (by decide)
  have m3 := m 3 (by decide)
  have m7 := m 7 (by decide)
  have m42 : (a-c)%42=(d-b)%42 := by omega
  exact ⟨by omega,m42,screenSound _ _ _ _ e,fun z => necessary c b _ _ (by omega) l z e1⟩

theorem multiple (r c a b d : Nat) (hr : 0<r)
    (hca : c<a) (hab : a≤b) (hbd : b<d)
    (eq : a^(r*7)+b^(r*7)=c^(r*7)+d^(r*7)) :
    d^r-b^r+42 ≤ a^r-c^r ∧ (a^r-c^r)%42 = (d^r-b^r)%42 ∧
    screen (a^r-c^r) (d^r-b^r) = true ∧
    (a^r-c^r ≤ 128 → (a^r-c^r,d^r-b^r) ∈ survivors) := by
  simp only [Nat.pow_mul] at eq
  exact nested _ _ _ _ (Nat.pow_lt_pow_left hca (by omega))
    (Nat.pow_le_pow_left hab r) (Nat.pow_lt_pow_left hbd (by omega)) eq

#print axioms necessary
#print axioms nested
#print axioms multiple
end Gap7
