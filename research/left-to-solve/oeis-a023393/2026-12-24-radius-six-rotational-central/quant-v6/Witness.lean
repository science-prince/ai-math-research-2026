import Lean
set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
namespace A023393Witness

def points : Array (Int × Int) :=
  #[(4103877519, -2876366170),
   (4932957107, -903079382),
   (4893590910, 1096533716),
   (4075907745, 2921745068),
   (2609958671, 4282258040),
   (728900292, 4961685455),
   (-1268088388, 4851965584),
   (2056507091, -3013923640),
   (2959776796, -1229517275),
   (2920410599, 770095823),
   (1824349848, 2443013354),
   (-56708531, 3122440769),
   (918257679, 660038532),
   (-962800700, 1339465946)]

def point (i : Fin 28) : Int × Int :=
  let p := points[i.val % 14]!
  if i.val < 14 then p else (-p.1,-p.2)

def norm2 (p : Int × Int) : Int := p.1*p.1+p.2*p.2

def dist2 (p q : Int × Int) : Int := norm2 (p.1-q.1,p.2-q.2)

theorem center_bounds : ∀ i : Fin 28,
    norm2 (point i) * 10000000000 ≤ 251496232036 * 1000000000000000000 := by decide

theorem separation : ∀ i j : Fin 28, i < j →
    4000000000000000000 ≤ dist2 (point i) (point j) := by decide

theorem opposite_list : ∀ i : Fin 14,
    point ⟨i.val + 14, by omega⟩ =
       (-(point ⟨i.val, by omega⟩).1, -(point ⟨i.val, by omega⟩).2) := by decide

#print axioms A023393Witness.center_bounds
#print axioms A023393Witness.separation
#print axioms A023393Witness.opposite_list
end A023393Witness
