import Std

namespace EvenCliquePorts

def ed (a b : Nat) : Nat × Nat := if a≤b then (a,b) else (b,a)

def tr : List Nat → List (Nat × Nat)
  | x::y::rest => ed x y :: tr (y::rest)
  | _ => []

-- A color occupies one interval of length at most a among 2*a endpoint slots.
theorem half_shift_avoids (a i l r : Nat)
    (hlen : r≤l+a) (hi : l≤i) (hj : i+a<r) : False := by omega

-- a+δ heavy tails give δ doubled rows; the rest each use one light tail.
theorem overload_account (a h : Nat) (hh : a<h) (hh' : h≤2*a) :
    0<h-a ∧ 2*(h-a)≤h ∧ h-2*(h-a)=2*a-h ∧
      (h-a)+(2*a-h)=a ∧ h-a<h := by omega

-- The row endpoint i and its first successor i−1 are the intended cut sites.
def posZero (a i : Nat) : Nat := i%(2*a)
def posOne (a i : Nat) : Nat := (i+2*a-1)%(2*a)
theorem cut_row (a i d : Nat) (hi : 0<i) (hid : i<d) (hd : d≤a) :
    posZero a i=i ∧ posOne a i=i-1 ∧ i-1<d ∧ i+(i-1)=2*i-1 := by
  unfold posZero posOne
  have h0 : i<2*a := by omega
  have h1 : i-1<2*a := by omega
  have h2 : i+2*a-1=(i-1)+2*a := by omega
  rw [Nat.mod_eq_of_lt h0,h2,Nat.add_mod_right,_root_.Nat.mod_eq_of_lt h1]
  omega

theorem trace_last_pair (L : List Nat) (x y : Nat) :
    tr (L++[x,y]) = tr (L++[x]) ++ [ed x y] := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    cases L with
    | nil => rfl
    | cons v R =>
      change ed u v :: tr ((v::R)++[x,y]) =
        (ed u v :: tr ((v::R)++[x])) ++ [ed x y]
      rw [ih]
      rfl

theorem cut_cycle_preserves_edges (v u t : Nat) (L : List Nat) :
    (tr ((t::L)++[v,u]) ++ [ed u t]).Perm
      (tr ((v::u::t::L)++[v])) := by
  rw [trace_last_pair]
  let T := tr ((t::L)++[v])
  change ((T ++ [ed v u]) ++ [ed u t]).Perm ([ed v u,ed u t] ++ T)
  rw [List.append_assoc]
  exact List.perm_append_comm

theorem glue_trace (L R : List Nat) (v : Nat) :
    tr ((L++[v])++R) = tr (L++[v]) ++ tr (v::R) := by
  induction L with
  | nil => rfl
  | cons u L ih => cases L with
    | nil => rfl
    | cons w T =>
      change ed u w :: tr (((w::T)++[v])++R) =
        (ed u w :: tr ((w::T)++[v])) ++ tr (v::R)
      rw [ih]
      rfl

theorem glue_nodup (P R : List Nat) (hP : P.Nodup) (hR : R.Nodup)
    (hd : ∀ x∈P, ∀ y∈R, x≠y) : (P++R).Nodup :=
  List.nodup_append.mpr ⟨hP,hR,hd⟩

-- At most one forbidden member is removed from an overloaded color.
theorem choose_spill_around_one (a delta : Nat) (ha : 0<a) :
    delta≤a+delta-1 := by omega

#print axioms half_shift_avoids
#print axioms overload_account
#print axioms cut_row
#print axioms cut_cycle_preserves_edges
#print axioms glue_trace
#print axioms glue_nodup
#print axioms choose_spill_around_one
end EvenCliquePorts
