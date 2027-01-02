import E136SoloPacket00
import E136SoloPacket01
import E136SoloPacket02
import E136SoloPacket03
import E136SoloPacket04
import E136SoloPacket05
import E136SoloPacket06
import E136SoloPacket07
import E136SoloPacket08
import E136SoloPacket09
import E136SoloPacket10
import E136SoloPacket11
import E136SoloPacket12
import E136SoloPacket13
import E136SoloPacket14
import E136SoloPacket15
import E136SoloKeys
import CompactGridPrefix
namespace CubicExact136Records
open CubicInitPhaseBlock

def blocks : List Block := [block00, block01, block02, block03, block04, block05, block06, block07, block08, block09, block10, block11, block12, block13, block14, block15]

theorem exactBlockKeys : blocks.flatMap Block.keys = allKeys := rfl

theorem wholePhase (p m j : Nat) (hi : j<8557458) (phase : m%360=136)
    (hp : NoFactors (25+24*j)) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases pref : j<2944
  · exact CubicCompactPrefix.wholePrefix136 p m j pref phase hp
  · let i := j-2944
    have zi : qAt 2944 i=25+24*j := by unfold qAt; omega
    rw [←zi] at hp ⊢
    intro H
    have k := member p m i (by omega) phase hp H
    rw [←exactBlockKeys] at k
    obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp k
    exact b.closed i p m mem phase hp H

#print axioms exactBlockKeys
#print axioms wholePhase
end CubicExact136Records
