import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false



namespace ThreeMass

/-- A+B is the common denominator. T>=0 represents the absolute
    linear coefficient and K may have either sign. The two inequalities
    apply at opposite signs of theta, where |theta|=x/y. -/
def openModel (A B T K : Int) :=
  ∀ x y : Int, 0 ≤ x → 4*x < y →
    (A+B+T)*x*y < A*y*y + K*x*x ∧ T*x*y + K*x*x < B*y*y

variable {A B T K D : Int}

theorem positive (h : openModel A B T K) : 0<A ∧ 0<B := by
  simpa using h 0 1 (by decide) (by decide)

private theorem near (D p u c : Int) (d : 0<D) (pD : p ≤ D) (uD : u ≤ 8*D)
    (e : 0 < c*(10*D)*(10*D)+u*(10*D)+p) : 0 ≤ c := by
  by_cases w : 0 ≤ c
  · exact w
  have a := Int.mul_le_mul_of_nonneg_right (show c ≤ -1 by omega)
    (show 0 ≤ 10*D by omega)
  have b := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ 10*D by omega)
  have f := Int.mul_le_mul_of_nonneg_right uD (show 0 ≤ 10*D by omega)
  have g : (-1)*(10*D)*(10*D)+(8*D)*(10*D)= -20*(D*D) := by grind only
  have r := Int.mul_le_mul_of_nonneg_left (show 1 ≤ D by omega) (show 0 ≤ D by omega)
  omega

/-- In particular, no continuity axiom or endpoint membership is assumed.
    Sampling x=10D,y=40D+1 certifies both weak boundary inequalities. -/
theorem endpoints (t : 0 ≤ T) (h : openModel A B T K) (hd : D=A+B) :
    4*(D+T) ≤ 16*A+K ∧ K+4*T ≤ 16*B := by
  obtain ⟨a,b⟩ := positive h
  have d : 0<D := by omega
  obtain ⟨l,r⟩ := h (10*D) (4*(10*D)+1) (by omega) (by omega)
  rw [←hd] at l
  have el : A*(4*(10*D)+1)*(4*(10*D)+1)+K*(10*D)*(10*D)
          -(D+T)*(10*D)*(4*(10*D)+1)
          = (16*A+K-4*(D+T))*(10*D)*(10*D)+(8*A-(D+T))*(10*D)+A := by grind only
  have er : B*(4*(10*D)+1)*(4*(10*D)+1)-(T*(10*D)*(4*(10*D)+1)+K*(10*D)*(10*D))
          = (16*B-(K+4*T))*(10*D)*(10*D)+(8*B-T)*(10*D)+B := by grind only
  have e1 := near D A (8*A-(D+T)) (16*A+K-4*(D+T)) d (by omega) (by omega) (by omega)
  have e2 := near D B (8*B-T) (16*B-(K+4*T)) d (by omega) (by omega) (by omega)
  omega


theorem affineExact (t : 0 ≤ T) :
    openModel A B T 0 ↔ 0<A ∧ 0<B ∧ B+T ≤ 3*A ∧ T ≤ 4*B := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := positive h
    obtain ⟨l,r⟩ := endpoints t h rfl
    omega
  · rintro ⟨a,b,l,r⟩ x y n e
    have p : 0<y := by omega
    have u := Int.mul_lt_mul_of_pos_right
      (Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (show A+B+T ≤ A*4 by omega) n)
         (by rw [Int.mul_assoc]; exact Int.mul_lt_mul_of_pos_left e a : A*4*x < A*y)) p
    have v := Int.mul_lt_mul_of_pos_right
      (Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (show T ≤ B*4 by omega) n)
         (by rw [Int.mul_assoc]; exact Int.mul_lt_mul_of_pos_left e b : B*4*x < B*y)) p
    simpa using And.intro u v

theorem affineMin (t : 0 ≤ T) (h : openModel A B T 0) :
    5*(B*(A+B)+T*T) ≤ 56*A*B ∧
    (5*(B*(A+B)+T*T) = 56*A*B ↔ 3*A=5*B ∧ T=4*B) := by
  obtain ⟨a,b,l,r⟩ := (affineExact t).mp h
  have i : 0 < 17*B := by omega
  have j : 0 < 3*B+5*T := by omega
  have u := Int.mul_le_mul_of_nonneg_left l (show 0 ≤ 17*B by omega)
  have v := Int.mul_le_mul_of_nonneg_left r (show 0 ≤ 3*B+5*T by omega)
  have g : 56*A*B+(17*B*(B+T)+(3*B+5*T)*T) =
           5*(B*(A+B)+T*T)+(17*B*(3*A)+(3*B+5*T)*(4*B)) := by grind only
  refine ⟨by omega,?_⟩
  constructor
  · intro hg
    have p : T=4*B := by
      by_cases w : T<4*B
      · have := Int.mul_lt_mul_of_pos_left w j
        omega
      omega
    refine ⟨?_,p⟩
    by_cases w : B+T<3*A
    · have := Int.mul_lt_mul_of_pos_left w i
      omega
    omega
  · rintro ⟨e,f⟩
    have p : B+T=3*A := by omega
    rw [p,←f] at g
    omega

theorem attained : openModel 5 3 12 0 ∧
    5*((3:Int)*(5+3)+12*12) = 56*5*3 := by
  rw [affineExact (by decide)]
  decide


theorem smallA (t : 0 ≤ T) (h : openModel A B T K)
    (hd : D=A+B) (s : 8*A<D) :
    (B*D+T*T)*(B*D+T*T) < 64*A*B*(B*B+T*T) := by
  obtain ⟨a,b⟩ := positive h
  obtain ⟨l,r⟩ := endpoints t h hd
  have d : 0<D := by omega
  have v := (h (2*A) D (by omega) (by omega)).1
  rw [←hd] at v
  have g : (D+T)*(2*A)*D = A*D*D+A*(D*D+2*T*D) := by grind only
  have j : K*(2*A)*(2*A) = A*(4*A*K) := by grind only
  have p : D*D+2*T*D < 4*A*K :=
    Int.lt_of_mul_lt_mul_left (a:=A) (by omega) (by omega)
  have q := Int.mul_le_mul_of_nonneg_left (show K ≤ 16*B by omega)
    (show 0 ≤ 4*A by omega)
  have r' : 4*A*(16*B)=64*A*B := by grind only
  have w : 0 < 64*A*B-D*D-2*T*D := by omega
  have m : T*D ≤ 2*B*B := by
    have k := Int.mul_self_le_mul_self (show 0 ≤ 7*D by omega) (show 7*D ≤ 8*B by omega)
    have e : 7*D*(7*D)=49*(D*D) := by grind only
    have f : 8*B*(8*B)=64*(B*B) := by grind only
    have gt := Int.mul_le_mul_of_nonneg_right (show 2*T ≤ 3*D by omega)
      (show 0 ≤ D by omega)
    rw [Int.mul_assoc, Int.mul_assoc] at gt
    rw [Int.mul_assoc 2 B]
    have := Int.mul_pos d d
    omega
  have n := Int.mul_pos w
    (Int.add_pos_of_pos_of_nonneg (Int.mul_pos b b) (Int.mul_nonneg t t))
  have n' := Int.mul_nonneg (Int.mul_nonneg t (show 0 ≤ D by omega))
    (show 0 ≤ 2*B*B-T*D by omega)
  have n'' := Int.mul_nonneg (Int.mul_nonneg t t)
    (Int.add_nonneg (Int.mul_nonneg (show 0 ≤ 2*D-T by omega) t)
      (Int.mul_nonneg (show 0 ≤ 2*A by omega) (show 0 ≤ D by omega)))
  have identity : 64*A*B*(B*B+T*T) - (B*D+T*T)*(B*D+T*T)
      = (64*A*B-D*D-2*T*D)*(B*B+T*T)
       +T*D*(2*B*B-T*D) + T*T*((2*D-T)*T+2*A*D) := by
    subst D; grind only
  omega


theorem middleA (t : 0 ≤ T) (h : openModel A B T K)
    (hd : D=A+B) (s : D ≤ 8*A) (s' : 8*A ≤ 7*D) : B*D+T*T < 56*A*B := by
  obtain ⟨a,b⟩ := positive h
  obtain ⟨l,r⟩ := endpoints t h hd
  have d : 0<D := by omega
  have p := Int.mul_nonneg (show 0≤8*A-D by omega) (show 0≤7*D-8*A by omega)
  have e : (8*A-D)*(7*D-8*A) = 64*(A*B)-7*(D*D) := by subst D;grind only
  have i := Int.mul_self_le_mul_self (show 0≤2*T by omega) (show 2*T≤3*D by omega)
  have k : 2*T*(2*T) = 4*(T*T) := by grind only
  have j : 3*D*(3*D) = 9*(D*D) := by grind only
  have g := Int.mul_lt_mul_of_pos_right (show B<D by omega) d
  have f := Int.mul_pos d d
  rw [Int.mul_assoc 56]
  omega

theorem largeA (t : 0 ≤ T) (h : openModel A B T K)
    (hd : D=A+B) (s : 7*D < 8*A) : B*D+T*T < 56*A*B := by
  obtain ⟨a,b⟩ := positive h
  obtain ⟨l,r⟩ := endpoints t h hd
  have d : 0<D := by omega
  have v := (h T (24*D) t (by omega)).2
  have j := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right (show -12*D ≤ K by omega) t) t
  have e : T*T*(24*D)+(-12)*D*T*T=12*D*(T*T) := by grind only
  have k : B*(24*D)*(24*D)=12*D*(48*(B*D)) := by grind only
  have w : T*T<48*(B*D) :=
    Int.lt_of_mul_lt_mul_left (a:=12*D) (by omega) (by omega)
  have g := Int.mul_lt_mul_of_pos_right s b
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm D B] at g
  rw [Int.mul_assoc 56]
  omega


/-- At radius 1/4, for r=N/(N+M), the inequality
    r > (4-sqrt(15))/8 is equivalent to N>M or 64*N*M>(N+M)^2. -/
def reachable (N M : Int) :=
    0<N ∧ 0<M ∧ (M<N ∨ (N+M)*(N+M)<64*N*M)

private theorem fromRatio {N M : Int} (n : 0<N) (m : 0<M)
    (w : N+M < 56*N) : reachable N M := by
  refine ⟨n,m,?_⟩
  by_cases r : M<N
  · exact Or.inl r
  right
  have p := Int.mul_pos (show 0<55*N-M by omega) m
  have v := Int.mul_pos (show 0<6*N by omega) m
  have q := Int.mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ M-N by omega)
  have e : 64*N*M-(N+M)*(N+M) = (55*N-M)*M+6*N*M+N*(M-N) := by grind only
  omega

theorem necessary (t : 0 ≤ T) (h : openModel A B T K) :
    reachable (A*B) (B*B+T*T) := by
  obtain ⟨a,b⟩ := positive h
  have n := Int.mul_pos a b
  have m := Int.add_pos_of_pos_of_nonneg (Int.mul_pos b b) (Int.mul_nonneg t t)
  have d : A*B + (B*B+T*T) = B*(A+B)+T*T := by grind only
  by_cases s : 8*A<A+B
  · refine ⟨n,m,Or.inr ?_⟩
    rw [d,← Int.mul_assoc 64 A]
    exact smallA t h rfl s
  refine fromRatio n m ?_
  rw [d,← Int.mul_assoc 56 A]
  by_cases r : 8*A≤7*(A+B)
  · exact middleA t h rfl (by omega) r
  exact largeA t h rfl (by omega)

private theorem squareNN (x : Int) : 0 ≤ x*x := by
  by_cases e : 0 ≤ x
  · exact Int.mul_nonneg e e
  have h := Int.mul_pos (show 0 < -x by omega) (show 0 < -x by omega)
  rw [Int.neg_mul_neg] at h
  omega

/-- A strictly positive quadratic with the given central probability,
    obtained by taking the midpoint between curvature constraints. -/
theorem construct (b : 0<B) (k : 0<K)
    (u : K ≤ 16*B) (v : (A+B)*(A+B) < 4*A*K) :
    openModel A B 0 K := by
  intro x y n e
  have p : 0<y := by omega
  have z := Int.mul_pos (show 0 < 4*A*K-(A+B)*(A+B) by omega) (Int.mul_pos p p)
  have w := squareNN (2*K*x-(A+B)*y)
  have id : 4*K*(A*y*y+K*x*x) - 4*K*((A+B+0)*x*y) =
      (2*K*x-(A+B)*y)*(2*K*x-(A+B)*y) + (4*A*K-(A+B)*(A+B))*(y*y) := by grind only
  have l := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right u n) n
  have m := Int.mul_lt_mul_of_pos_left e p
  have r := Int.mul_le_mul_of_nonneg_right (show 4*x ≤ y by omega) (show 0 ≤ 4*x by omega)
  have q := Int.mul_lt_mul_of_pos_left (show 4*x*(4*x)<y*y by omega) b
  have eq : 16*B*x*x=B*(4*x*(4*x)) := by grind only
  constructor
  · exact Int.lt_of_mul_lt_mul_left (a:=4*K) (by omega) (by omega)
  · rw [Int.zero_mul,Int.zero_mul,Int.zero_add,Int.mul_assoc B y]
    omega


private theorem transport {N M U V : Int} (u : 0<U) (v : 0<V)
    (eq : N*V=U*M) (h : reachable N M) : reachable U V := by
  obtain ⟨n,m,q⟩ := h
  refine ⟨u,v,?_⟩
  rcases q with l|r
  · have g := Int.mul_lt_mul_of_pos_right l v
    rw [eq, Int.mul_comm M V] at g
    exact Or.inl (Int.lt_of_mul_lt_mul_right g (by omega))
  · have a := Int.mul_lt_mul_of_pos_left r (Int.mul_pos u u)
    have x : (U*U)*((N+M)*(N+M)) = (N*N)*((U+V)*(U+V)) := by grind only
    have y : (U*U)*(64*N*M) = (N*N)*(64*U*V) := by grind only
    rw [x,y] at a
    exact Or.inr (Int.lt_of_mul_lt_mul_left a (squareNN _))

theorem classify {U V : Int} (u : 0<U) (v : 0<V) :
    (∃ A B T K, 0≤T ∧ openModel A B T K ∧ (A*B)*V=U*(B*B+T*T)) ↔
    V<U ∨ (U+V)*(U+V)<64*U*V := by
  constructor
  · rintro ⟨A,B,T,K,t,h,e⟩
    exact (transport u v e (necessary t h)).2.2
  · rintro (h|h)
    · refine ⟨U,V,0,0,by decide,(affineExact (by decide)).mpr ?_,?_⟩
      · omega
      · grind only
    · have a := Int.mul_pos u u
      have b := Int.mul_pos u v
      have p : 0 < 8*U*V := by rw [Int.mul_assoc];omega
      have q : 0 < (U+V)*(U+V) := Int.mul_pos (by omega) (by omega)
      refine ⟨8*U*U,8*U*V,0,(U+V)*(U+V)+64*U*V,by decide,construct p ?_ ?_ ?_,?_⟩
      · omega
      · have g : 16*(8*U*V) = 2*(64*U*V) := by grind only
        omega
      · have j := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<32) a)
          (show 0<64*U*V-(U+V)*(U+V) by omega)
        have g : 4*(8*U*U)*((U+V)*(U+V)+64*U*V) -
            (8*U*U+8*U*V)*(8*U*U+8*U*V) =
            32*(U*U)*(64*U*V-(U+V)*(U+V)) := by grind only
        omega
      · grind only

end ThreeMass

#print axioms ThreeMass.endpoints
#print axioms ThreeMass.affineExact
#print axioms ThreeMass.affineMin
#print axioms ThreeMass.attained
#print axioms ThreeMass.necessary
#print axioms ThreeMass.classify
