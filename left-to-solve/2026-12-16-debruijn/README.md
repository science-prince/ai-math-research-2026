# Even binary de Bruijn independence numbers through order 78

Original entry 15, [OEIS A006946](https://oeis.org/A006946). For the binary loop-ignored graph, the certified independent sets meet the necklace upper bound at every even order 2 through 78. At order 78 the exact count is 149,202,870,142,311,828,523,864. The construction also produces and checks literal bit sets at orders 4 through 28.

[Download the full verification package](A006946-OddGap-n78-W29.zip). The inner README explains the exact formula, credits the prior n=20 result from @sarveshkapre and the construction notes from @Qianfanshuihe and @NotAnonymous33, and distinguishes three Lean modules from the proof on paper and exact finite computation. The [independent full replay](independent-replay.log) regenerated all 38 shape tables. The official general tail (even n≥80 still uncovered) is not resolved.
