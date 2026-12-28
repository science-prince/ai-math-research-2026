import W9Block00
import W9Block01
import W9Block02
import W9Block03
import W9Block04
import W9Block05
import W9Block06
import W9Block07
import W9Block08
import W9Block09
import W9Block10
import W9Block11
import W9Block12
namespace WiderTripodBand
set_option maxHeartbeats 0
private theorem reach126 : fastAdvance 15 125 1 (genesis 30) = state126 := shard126
private theorem reach251 : fastAdvance 15 250 1 (genesis 30) = state251 := by
  calc
    _ = fastAdvance 15 125 126 (fastAdvance 15 125 1 (genesis 30)) := fastAdvance_concat 15 125 125 1 (genesis 30)
    _ = state251 := by rw [reach126, shard251]
private theorem reach376 : fastAdvance 15 375 1 (genesis 30) = state376 := by
  calc
    _ = fastAdvance 15 125 251 (fastAdvance 15 250 1 (genesis 30)) := fastAdvance_concat 15 250 125 1 (genesis 30)
    _ = state376 := by rw [reach251, shard376]
private theorem reach501 : fastAdvance 15 500 1 (genesis 30) = state501 := by
  calc
    _ = fastAdvance 15 125 376 (fastAdvance 15 375 1 (genesis 30)) := fastAdvance_concat 15 375 125 1 (genesis 30)
    _ = state501 := by rw [reach376, shard501]
private theorem reach626 : fastAdvance 15 625 1 (genesis 30) = state626 := by
  calc
    _ = fastAdvance 15 125 501 (fastAdvance 15 500 1 (genesis 30)) := fastAdvance_concat 15 500 125 1 (genesis 30)
    _ = state626 := by rw [reach501, shard626]
private theorem reach751 : fastAdvance 15 750 1 (genesis 30) = state751 := by
  calc
    _ = fastAdvance 15 125 626 (fastAdvance 15 625 1 (genesis 30)) := fastAdvance_concat 15 625 125 1 (genesis 30)
    _ = state751 := by rw [reach626, shard751]
private theorem reach876 : fastAdvance 15 875 1 (genesis 30) = state876 := by
  calc
    _ = fastAdvance 15 125 751 (fastAdvance 15 750 1 (genesis 30)) := fastAdvance_concat 15 750 125 1 (genesis 30)
    _ = state876 := by rw [reach751, shard876]
private theorem reach1001 : fastAdvance 15 1000 1 (genesis 30) = state1001 := by
  calc
    _ = fastAdvance 15 125 876 (fastAdvance 15 875 1 (genesis 30)) := fastAdvance_concat 15 875 125 1 (genesis 30)
    _ = state1001 := by rw [reach876, shard1001]
private theorem reach1126 : fastAdvance 15 1125 1 (genesis 30) = state1126 := by
  calc
    _ = fastAdvance 15 125 1001 (fastAdvance 15 1000 1 (genesis 30)) := fastAdvance_concat 15 1000 125 1 (genesis 30)
    _ = state1126 := by rw [reach1001, shard1126]
private theorem reach1251 : fastAdvance 15 1250 1 (genesis 30) = state1251 := by
  calc
    _ = fastAdvance 15 125 1126 (fastAdvance 15 1125 1 (genesis 30)) := fastAdvance_concat 15 1125 125 1 (genesis 30)
    _ = state1251 := by rw [reach1126, shard1251]
private theorem reach1376 : fastAdvance 15 1375 1 (genesis 30) = state1376 := by
  calc
    _ = fastAdvance 15 125 1251 (fastAdvance 15 1250 1 (genesis 30)) := fastAdvance_concat 15 1250 125 1 (genesis 30)
    _ = state1376 := by rw [reach1251, shard1376]
private theorem reach1501 : fastAdvance 15 1500 1 (genesis 30) = state1501 := by
  calc
    _ = fastAdvance 15 125 1376 (fastAdvance 15 1375 1 (genesis 30)) := fastAdvance_concat 15 1375 125 1 (genesis 30)
    _ = state1501 := by rw [reach1376, shard1501]
private theorem reach1626 : fastAdvance 15 1625 1 (genesis 30) = state1626 := by
  calc
    _ = fastAdvance 15 125 1501 (fastAdvance 15 1500 1 (genesis 30)) := fastAdvance_concat 15 1500 125 1 (genesis 30)
    _ = state1626 := by rw [reach1501, shard1626]
private theorem reach1751 : fastAdvance 15 1750 1 (genesis 30) = state1751 := by
  calc
    _ = fastAdvance 15 125 1626 (fastAdvance 15 1625 1 (genesis 30)) := fastAdvance_concat 15 1625 125 1 (genesis 30)
    _ = state1751 := by rw [reach1626, shard1751]
private theorem reach1876 : fastAdvance 15 1875 1 (genesis 30) = state1876 := by
  calc
    _ = fastAdvance 15 125 1751 (fastAdvance 15 1750 1 (genesis 30)) := fastAdvance_concat 15 1750 125 1 (genesis 30)
    _ = state1876 := by rw [reach1751, shard1876]
private theorem reach2001 : fastAdvance 15 2000 1 (genesis 30) = state2001 := by
  calc
    _ = fastAdvance 15 125 1876 (fastAdvance 15 1875 1 (genesis 30)) := fastAdvance_concat 15 1875 125 1 (genesis 30)
    _ = state2001 := by rw [reach1876, shard2001]
private theorem reach2126 : fastAdvance 15 2125 1 (genesis 30) = state2126 := by
  calc
    _ = fastAdvance 15 125 2001 (fastAdvance 15 2000 1 (genesis 30)) := fastAdvance_concat 15 2000 125 1 (genesis 30)
    _ = state2126 := by rw [reach2001, shard2126]
private theorem reach2251 : fastAdvance 15 2250 1 (genesis 30) = state2251 := by
  calc
    _ = fastAdvance 15 125 2126 (fastAdvance 15 2125 1 (genesis 30)) := fastAdvance_concat 15 2125 125 1 (genesis 30)
    _ = state2251 := by rw [reach2126, shard2251]
private theorem reach2376 : fastAdvance 15 2375 1 (genesis 30) = state2376 := by
  calc
    _ = fastAdvance 15 125 2251 (fastAdvance 15 2250 1 (genesis 30)) := fastAdvance_concat 15 2250 125 1 (genesis 30)
    _ = state2376 := by rw [reach2251, shard2376]
private theorem reach2501 : fastAdvance 15 2500 1 (genesis 30) = state2501 := by
  calc
    _ = fastAdvance 15 125 2376 (fastAdvance 15 2375 1 (genesis 30)) := fastAdvance_concat 15 2375 125 1 (genesis 30)
    _ = state2501 := by rw [reach2376, shard2501]
private theorem reach2626 : fastAdvance 15 2625 1 (genesis 30) = state2626 := by
  calc
    _ = fastAdvance 15 125 2501 (fastAdvance 15 2500 1 (genesis 30)) := fastAdvance_concat 15 2500 125 1 (genesis 30)
    _ = state2626 := by rw [reach2501, shard2626]
private theorem reach2751 : fastAdvance 15 2750 1 (genesis 30) = state2751 := by
  calc
    _ = fastAdvance 15 125 2626 (fastAdvance 15 2625 1 (genesis 30)) := fastAdvance_concat 15 2625 125 1 (genesis 30)
    _ = state2751 := by rw [reach2626, shard2751]
private theorem reach2876 : fastAdvance 15 2875 1 (genesis 30) = state2876 := by
  calc
    _ = fastAdvance 15 125 2751 (fastAdvance 15 2750 1 (genesis 30)) := fastAdvance_concat 15 2750 125 1 (genesis 30)
    _ = state2876 := by rw [reach2751, shard2876]
private theorem reach3001 : fastAdvance 15 3000 1 (genesis 30) = state3001 := by
  calc
    _ = fastAdvance 15 125 2876 (fastAdvance 15 2875 1 (genesis 30)) := fastAdvance_concat 15 2875 125 1 (genesis 30)
    _ = state3001 := by rw [reach2876, shard3001]
private theorem reach3126 : fastAdvance 15 3125 1 (genesis 30) = state3126 := by
  calc
    _ = fastAdvance 15 125 3001 (fastAdvance 15 3000 1 (genesis 30)) := fastAdvance_concat 15 3000 125 1 (genesis 30)
    _ = state3126 := by rw [reach3001, shard3126]
private theorem reach3251 : fastAdvance 15 3250 1 (genesis 30) = state3251 := by
  calc
    _ = fastAdvance 15 125 3126 (fastAdvance 15 3125 1 (genesis 30)) := fastAdvance_concat 15 3125 125 1 (genesis 30)
    _ = state3251 := by rw [reach3126, shard3251]
private theorem reach3376 : fastAdvance 15 3375 1 (genesis 30) = state3376 := by
  calc
    _ = fastAdvance 15 125 3251 (fastAdvance 15 3250 1 (genesis 30)) := fastAdvance_concat 15 3250 125 1 (genesis 30)
    _ = state3376 := by rw [reach3251, shard3376]
private theorem reach3501 : fastAdvance 15 3500 1 (genesis 30) = state3501 := by
  calc
    _ = fastAdvance 15 125 3376 (fastAdvance 15 3375 1 (genesis 30)) := fastAdvance_concat 15 3375 125 1 (genesis 30)
    _ = state3501 := by rw [reach3376, shard3501]
private theorem reach3626 : fastAdvance 15 3625 1 (genesis 30) = state3626 := by
  calc
    _ = fastAdvance 15 125 3501 (fastAdvance 15 3500 1 (genesis 30)) := fastAdvance_concat 15 3500 125 1 (genesis 30)
    _ = state3626 := by rw [reach3501, shard3626]
private theorem reach3751 : fastAdvance 15 3750 1 (genesis 30) = state3751 := by
  calc
    _ = fastAdvance 15 125 3626 (fastAdvance 15 3625 1 (genesis 30)) := fastAdvance_concat 15 3625 125 1 (genesis 30)
    _ = state3751 := by rw [reach3626, shard3751]
private theorem reach3876 : fastAdvance 15 3875 1 (genesis 30) = state3876 := by
  calc
    _ = fastAdvance 15 125 3751 (fastAdvance 15 3750 1 (genesis 30)) := fastAdvance_concat 15 3750 125 1 (genesis 30)
    _ = state3876 := by rw [reach3751, shard3876]
private theorem reach4001 : fastAdvance 15 4000 1 (genesis 30) = state4001 := by
  calc
    _ = fastAdvance 15 125 3876 (fastAdvance 15 3875 1 (genesis 30)) := fastAdvance_concat 15 3875 125 1 (genesis 30)
    _ = state4001 := by rw [reach3876, shard4001]
private theorem reach4126 : fastAdvance 15 4125 1 (genesis 30) = state4126 := by
  calc
    _ = fastAdvance 15 125 4001 (fastAdvance 15 4000 1 (genesis 30)) := fastAdvance_concat 15 4000 125 1 (genesis 30)
    _ = state4126 := by rw [reach4001, shard4126]
private theorem reach4251 : fastAdvance 15 4250 1 (genesis 30) = state4251 := by
  calc
    _ = fastAdvance 15 125 4126 (fastAdvance 15 4125 1 (genesis 30)) := fastAdvance_concat 15 4125 125 1 (genesis 30)
    _ = state4251 := by rw [reach4126, shard4251]
private theorem reach4376 : fastAdvance 15 4375 1 (genesis 30) = state4376 := by
  calc
    _ = fastAdvance 15 125 4251 (fastAdvance 15 4250 1 (genesis 30)) := fastAdvance_concat 15 4250 125 1 (genesis 30)
    _ = state4376 := by rw [reach4251, shard4376]
private theorem reach4501 : fastAdvance 15 4500 1 (genesis 30) = state4501 := by
  calc
    _ = fastAdvance 15 125 4376 (fastAdvance 15 4375 1 (genesis 30)) := fastAdvance_concat 15 4375 125 1 (genesis 30)
    _ = state4501 := by rw [reach4376, shard4501]
private theorem reach4626 : fastAdvance 15 4625 1 (genesis 30) = state4626 := by
  calc
    _ = fastAdvance 15 125 4501 (fastAdvance 15 4500 1 (genesis 30)) := fastAdvance_concat 15 4500 125 1 (genesis 30)
    _ = state4626 := by rw [reach4501, shard4626]
private theorem reach4751 : fastAdvance 15 4750 1 (genesis 30) = state4751 := by
  calc
    _ = fastAdvance 15 125 4626 (fastAdvance 15 4625 1 (genesis 30)) := fastAdvance_concat 15 4625 125 1 (genesis 30)
    _ = state4751 := by rw [reach4626, shard4751]
private theorem reach4876 : fastAdvance 15 4875 1 (genesis 30) = state4876 := by
  calc
    _ = fastAdvance 15 125 4751 (fastAdvance 15 4750 1 (genesis 30)) := fastAdvance_concat 15 4750 125 1 (genesis 30)
    _ = state4876 := by rw [reach4751, shard4876]
private theorem reach5001 : fastAdvance 15 5000 1 (genesis 30) = state5001 := by
  calc
    _ = fastAdvance 15 125 4876 (fastAdvance 15 4875 1 (genesis 30)) := fastAdvance_concat 15 4875 125 1 (genesis 30)
    _ = state5001 := by rw [reach4876, shard5001]
private theorem reach5126 : fastAdvance 15 5125 1 (genesis 30) = state5126 := by
  calc
    _ = fastAdvance 15 125 5001 (fastAdvance 15 5000 1 (genesis 30)) := fastAdvance_concat 15 5000 125 1 (genesis 30)
    _ = state5126 := by rw [reach5001, shard5126]
private theorem reach5251 : fastAdvance 15 5250 1 (genesis 30) = state5251 := by
  calc
    _ = fastAdvance 15 125 5126 (fastAdvance 15 5125 1 (genesis 30)) := fastAdvance_concat 15 5125 125 1 (genesis 30)
    _ = state5251 := by rw [reach5126, shard5251]
private theorem reach5376 : fastAdvance 15 5375 1 (genesis 30) = state5376 := by
  calc
    _ = fastAdvance 15 125 5251 (fastAdvance 15 5250 1 (genesis 30)) := fastAdvance_concat 15 5250 125 1 (genesis 30)
    _ = state5376 := by rw [reach5251, shard5376]
private theorem reach5501 : fastAdvance 15 5500 1 (genesis 30) = state5501 := by
  calc
    _ = fastAdvance 15 125 5376 (fastAdvance 15 5375 1 (genesis 30)) := fastAdvance_concat 15 5375 125 1 (genesis 30)
    _ = state5501 := by rw [reach5376, shard5501]
private theorem reach5626 : fastAdvance 15 5625 1 (genesis 30) = state5626 := by
  calc
    _ = fastAdvance 15 125 5501 (fastAdvance 15 5500 1 (genesis 30)) := fastAdvance_concat 15 5500 125 1 (genesis 30)
    _ = state5626 := by rw [reach5501, shard5626]
private theorem reach5751 : fastAdvance 15 5750 1 (genesis 30) = state5751 := by
  calc
    _ = fastAdvance 15 125 5626 (fastAdvance 15 5625 1 (genesis 30)) := fastAdvance_concat 15 5625 125 1 (genesis 30)
    _ = state5751 := by rw [reach5626, shard5751]
private theorem reach5876 : fastAdvance 15 5875 1 (genesis 30) = state5876 := by
  calc
    _ = fastAdvance 15 125 5751 (fastAdvance 15 5750 1 (genesis 30)) := fastAdvance_concat 15 5750 125 1 (genesis 30)
    _ = state5876 := by rw [reach5751, shard5876]
private theorem reach6001 : fastAdvance 15 6000 1 (genesis 30) = state6001 := by
  calc
    _ = fastAdvance 15 125 5876 (fastAdvance 15 5875 1 (genesis 30)) := fastAdvance_concat 15 5875 125 1 (genesis 30)
    _ = state6001 := by rw [reach5876, shard6001]
private theorem reach6126 : fastAdvance 15 6125 1 (genesis 30) = state6126 := by
  calc
    _ = fastAdvance 15 125 6001 (fastAdvance 15 6000 1 (genesis 30)) := fastAdvance_concat 15 6000 125 1 (genesis 30)
    _ = state6126 := by rw [reach6001, shard6126]
private theorem reach6251 : fastAdvance 15 6250 1 (genesis 30) = state6251 := by
  calc
    _ = fastAdvance 15 125 6126 (fastAdvance 15 6125 1 (genesis 30)) := fastAdvance_concat 15 6125 125 1 (genesis 30)
    _ = state6251 := by rw [reach6126, shard6251]
private theorem reach6252 : fastAdvance 15 6251 1 (genesis 30) = state6252 := by
  calc
    _ = fastAdvance 15 1 6251 (fastAdvance 15 6250 1 (genesis 30)) := fastAdvance_concat 15 6250 1 1 (genesis 30)
    _ = state6252 := by rw [reach6251, shard6252]

private theorem k4_strip_fast : fastGood 15 45 6252 (fastAdvance 15 6251 1 (genesis 30)) = true := by rw [reach6252, strip]

theorem k4_strip : good 15 45 6252 (advance 15 6251 1 (genesis 30)) = true := by
  simpa only [fastGood_eq, fastAdvance_eq] using k4_strip_fast

end WiderTripodBand

#print axioms WiderTripodBand.k4_strip
