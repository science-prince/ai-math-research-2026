
import GroupVerified

namespace CubicCompactTail
open CubicInitSharedPhase CubicInitCachedImage CubicForbiddenPeriod CubicForbiddenGroupBit CubicForbiddenBatch

structure CheckedMark where
  ell : Nat
  marks : Marks
  ok : readyCompact ell marks=true

def witnessCheck (D q e g b h : Nat) (c : CheckedMark) : Bool :=
  (decide (1<c.ell ∧ 0<h ∧ g∣h) && (dpow q c.ell (D*h)==1)) &&
  (List.range (h/g)).all (fun r =>
    c.marks.test (subtractMod (dpow q c.ell (e+D*(b+g*r))) q c.ell))

theorem witness_replay (D q e g b h : Nat) (c : CheckedMark)
    (ok : witnessCheck D q e g b h c=true) :
    witnessOK D q e g b ⟨c.ell,h⟩=true := by
  obtain ⟨prop, every⟩ := Bool.and_eq_true_iff.mp ok
  have ellpos : 0<c.ell := by
    have hi : 1<c.ell := (of_decide_eq_true (Bool.and_eq_true_iff.mp prop).1 :
      1<c.ell ∧ 0<h ∧ g∣h).1
    omega
  refine Bool.and_eq_true_iff.mpr ⟨prop,List.all_eq_true.mpr ?_⟩
  intro r hr
  let x := subtractMod (dpow q c.ell (e+D*(b+g*r))) q c.ell
  have hx : x<c.ell := Nat.mod_lt _ ellpos
  have z : (c.marks.expand c.ell).contains x = true := by
    rw [expanded_test c.marks c.ell x hx]
    exact List.all_eq_true.mp every r hr
  have no := marked_pass_false q c.ell (e+D*(b+g*r)) _ (ready_expand _ _ c.ok) z
  exact by simp only [goodLift,no] <;> decide

structure TailShot where
  index : Nat
  lifts : Nat

structure TailPacket where
  q : Nat
  e : Nat
  g : Nat
  shots : Array TailShot

def branchOK (D q e g b : Nat) (marks : Array CheckedMark) : Option TailShot → Bool
| none => false
| some w =>
    match marks[w.index]? with
    | none => false
    | some c => witnessCheck D q e g b w.lifts c

def packetOK (D : Nat) (marks : Array CheckedMark) (T : TailPacket) : Bool :=
  decide (0<T.g) && (List.range T.g).all (fun b => branchOK D T.q T.e T.g b marks T.shots[b]?)

theorem branch_sound (D q e g b p m : Nat) (marks : Array CheckedMark)
    (s : Option TailShot) (he : m%D=e) (hg : 0<g) (hb : m/D%g=b)
    (ok : branchOK D q e g b marks s=true) : p^3+q≠q^m+p := by
  cases s with
  | none => simp [branchOK] at ok
  | some w =>
    cases hm : marks[w.index]? with
    | none => simp [branchOK,hm] at ok
    | some c =>
      have hv : witnessCheck D q e g b w.lifts c=true := by
        simpa only [branchOK,hm] using ok
      exact witness_sound p q m D e g b ⟨c.ell,w.lifts⟩ he hg hb
        (witness_replay D q e g b w.lifts c hv)

theorem packet_sound (D p m : Nat) (marks : Array CheckedMark) (T : TailPacket)
    (he : m%D=T.e) (ok : packetOK D marks T=true) : p^3+T.q≠T.q^m+p := by
  have ⟨hG,hh⟩ := Bool.and_eq_true_iff.mp ok
  have hg : 0<T.g := of_decide_eq_true hG
  have h0 : m/D%T.g ∈ List.range T.g := List.mem_range.mpr (Nat.mod_lt _ hg)
  exact branch_sound D T.q T.e T.g (m/D%T.g) p m marks _ he hg rfl (List.all_eq_true.mp hh _ h0)

def verifiedPacketList (D : Nat) (marks : Array CheckedMark) (ps : List TailPacket) : Bool :=
  ps.all (packetOK D marks)

theorem packetList_sound (D p m : Nat) (marks : Array CheckedMark) (ps : List TailPacket)
    (T : TailPacket) (ht : T∈ps) (he : m%D=T.e)
    (ok : verifiedPacketList D marks ps=true) : p^3+T.q≠T.q^m+p :=
  packet_sound D p m marks T he (List.all_eq_true.mp ok T ht)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
def smallCatalogue : Array CheckedMark := #[
  ⟨37,.listed [26],by decide +kernel⟩,
  ⟨1873,.bits (2^918+2^1193+2^1220+2^1495),by decide +kernel⟩,
  ⟨19,.listed [8],by decide +kernel⟩]
def oldTail : TailPacket := ⟨12841,106,3,#[⟨0,3⟩,⟨1,6⟩,⟨2,3⟩]⟩
theorem oldTail_ok : packetOK 120 smallCatalogue oldTail=true := by decide +kernel
theorem missing_middle_rejected :
    packetOK 120 smallCatalogue ⟨12841,106,3,#[⟨0,3⟩,⟨0,6⟩,⟨2,3⟩]⟩=false :=
  by decide +kernel
theorem old_tail_transferred (p m : Nat) (h : m%120=106) : p^3+12841≠12841^m+p :=
  packet_sound 120 p m smallCatalogue oldTail h oldTail_ok

#print axioms witness_replay
#print axioms branch_sound
#print axioms packet_sound
#print axioms packetList_sound
#print axioms oldTail_ok
#print axioms missing_middle_rejected
#print axioms old_tail_transferred
end CubicCompactTail
