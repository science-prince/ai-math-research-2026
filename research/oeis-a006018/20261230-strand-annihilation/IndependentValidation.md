# Independent second replay

Exact sources were rerun in a separate process. Scope: a conditional structural result and finite evidence, not an official checker run.

- `Lean 4.33.1 --trust=0 -DwarningAsError=true -j1 -M1800 --stdin`: EXIT0 in 70.289s; ten axiom-free or standard-only audits.
- `python3 -I SixFixedAlternative.py`: EXIT0 in 0.368s. The exact two 3,600-column results gave 590 excess births; the variant changing only the seventh seed first exceeds at 246 and has least steady birth period 1,800.
- `node FirstSixCensus.js 8 actual`: EXIT0 in 0.414s, 2,048 states, 272 orbits; 268 complete/2,036 starts and four minus-one-edge/12 starts.
- `python3 -I OriginLane.py 1 3 4`: EXIT0 in 6.281s. Actual final events at 6,252 and 9,598; original k=1 has zero surviving strands, the five altered tail phases each have two.
- `node SlotGraphsDouble.js 2 3 4 5 6 7 8 9 10 11 12 13 14`: EXIT0 in 8.390s; both emitters return the exact same ordered first-contact records.

## Selected immutable source checksums

```
56bae22b4fdf71067614407804387e533e52b50f6f98e43a94c040966eabc718  StrandPaper.md
c8079a42417a9f3ce7db83584fe5b5cccd3b94a7709f014a908637ae6fda8142  LaneKernel.lean
6899055dfe3430732c7a6267d2ca048eb573f5e6b7c260539f4efe045c6f9ce6  SlotGraphsDouble.js
9bd5e4f23ce2120cec542f0f5b7636f38006a3975605f0df41d17e366f83ec46  OriginLane.py
f90a9e309dd2c1014b9e319215a094bc260eba2ef654564904eaf588886b4cb0  FirstSixCensus.js
76dd5b58ae5d1a20e1c7d6d4ef59150948cc66fd9a94b110183ee479e6155706  SixFixedAlternative.py
```

## Observed output from the separate replay

```
Origin and slot verification:
ORIGIN 0 sec 6.280564308166504 outSHA 13be9728d88daefa9d4dccc2b129437595bc25c4c70f090a459a3aae3ac3952c {"k": 1, "J": 127, "P7": 840, "P": 84, "burn": 0, "S": 8, "cut": 167, "edges": 21, "missing_degree_hist": [[0, 1], [2, 7]], "cycle_lengths": [1, 7], "pair_delay": 127, "phase_digest": "316efd5072bdeaaabb50d638af87761de060179e038e48033e5d9aaceced4350"}
{"k": 1, "signatures": [{"seed": 118, "initial": [], "remaining": [], "hamming": 0, "deaths": []}, {"seed": 22, "initial": [6, 7], "remaining": [6, 7], "hamming": 2, "deaths": []}, {"seed": 70, "initial": [5, 6], "remaining": [5, 6], "hamming": 2, "deaths": []}, {"seed": 98, "initial": [4, 5], "remaining": [4, 5], "hamming": 2, "deaths": []}, {"seed": 112, "initial": [2, 4], "remaining": [2, 4], "hamming": 2, "deaths": []}, {"seed": 124, "initial": [1, 2], "remaining": [1, 2], "hamming": 2, "deaths": []}, {"seed": 1, "initial": [4, 5, 6, 7], "remaining": [5, 6], "hamming": 2, "deaths": [[168, 4, 7]]}]}
{"k": 3, "J": 243, "P7": 98280, "P": 98280, "burn": 0, "S": 16, "cut": 323, "edges": 120, "missing_degree_hist": [[0, 16]], "cycle_lengths": [1, 1, 5, 9], "pair_delay": 8059, "phase_digest": "d6a7f7864008b423b8e97dff537e62a753d0328b11e86d701d60416ea093b2e2"}
{"k": 3, "signatures": [{"seed": 65144, "initial": [1, 2], "remaining": [], "hamming": 0, "deaths": [[6252, 1, 2]]}]}
{"k": 4, "J": 6297, "P7": 146880, "P": 146880, "burn": 0, "S": 20, "cut": 6397, "edges": 190, "missing_degree_hist": [[0, 20]], "cycle_lengths": [1, 1, 6, 12], "pair_delay": 40859, "phase_digest": "a4538d3e1f6acc633b6ddbb9ab6965302bf6311e43ae198e3cb44208c26c7c36"}
{"k": 4, "signatures": [{"seed": 39397, "initial": [16, 17], "remaining": [], "hamming": 0, "deaths": [[9598, 16, 17]]}]}

SLOT 0 sec 8.390377759933472 outSHA c6fdad4418e2350ac18c2462a1ec9126a2db02984b4e03897e0fec67e7a702a1 {"anchor":2,"x":243,"masks":["45","ba","ea","117","3f8","25","6da"],"sec":0.009}
{"anchor":3,"x":6297,"masks":["203","dfc","46","17b9","1fbe","6841","3bf6"],"sec":0.065}
{"anchor":6,"x":8691,"masks":["9ffffd","600002","3fff19","c000ef","180cce6","33f3315","7effff8"],"sec":0.103}
{"anchor":4,"x":9655,"masks":["bed6","4129","f7","1ff88","36128","de57","69a7c"],"sec":0.108}
{"anchor":5,"x":9655,"masks":["1d75","fe28a","1ff0a6","f49","25407c","bbfb3","7cfd5d"],"sec":0.108}
{"anchor":7,"x":34888,"masks":["9393fff","6dfe000","1f84cc10","46213ef","3b500001","10affffe","6ffffd3e"],"sec":0.218}
{"anchor":10,"x":76363,"masks":["39000096d6","c6ffff6929","ab216ffff","1f54de90980","1e697bff67f","21968400800","2ebffff77b2"],"sec":0.404}
{"anchor":11,"x":196728,"masks":["435b0040002","fca4ffbfffc","bfffdec9453","100002136b2d","170000245db0","28ffffdba2df","7ffffffeb3ce"],"sec":1.024}
{"anchor":12,"x":196728,"masks":["b8d64f","ffffef4529b0","15e1c5c02104f","a1e3b3ffcfb0","23bdbb6b","3ffffdc422494","7ffffc01df040"],"sec":1.025}
{"anchor":13,"x":385201,"masks":["ba5f0fff4209","f45a1f584bff6","b337efa7bfdef","14cc8040000010","3feef1b3800000","110e1c7fffff","5effffeff5d3fc"],"sec":1.859}
{"anchor":8,"x":580200,"masks":["affff29b","50000d64","101127cef","1feed8310","2ff7f6420","a09bdf","5e2d5df4e"],"sec":2.829}
{"anchor":9,"x":580200,"masks":["ffaa38004","55c7ffb","53267ffff","1acd980e00","3a7ffff0c1","58000033e","15e107f"],"sec":2.83}
{"anchor":14,"x":868704,"masks":["12010000835a4e","edfeffff7ca5b1","158000017dd965","1ea7bfffe82269a","38767ffffffaf97","789c000000506c","751b27fffffffba"],"sec":4.177}
{"k":2,"start":267,"got":66,"needed":66,"last":1862,"observed":1596,"missingInWindow":0,"pathReplay":true,"digest":"4a317072461985894d3858b0e4cbfbae3b6535e95895e2582a129e13707d444b"}
{"k":3,"start":6329,"got":120,"needed":120,"last":15551,"observed":9223,"missingInWindow":0,"pathReplay":true,"digest":"db3d45fb270fb22f49d98221a2b491e6e53b6287f581881568ff2360b907cd42"}
{"k":4,"start":9695,"got":190,"needed":190,"last":53365,"observed":43671,"missingInWindow":0,"pathReplay":true,"digest":"5f87cbb7bb6b4d76106d6ff901bf9a5e216de8f000db74c8648c7d931c9ef2ca"}
{"k":5,"start":9703,"got":276,"needed":276,"last":81437,"observed":71735,"missingInWindow":0,"pathReplay":true,"digest":"2f605b863022c28aa47a8c6e6b891ab0a06d1a4295f05a0dd48039fd1e37501c"}
{"k":6,"start":8747,"got":378,"needed":378,"last":20735,"observed":11989,"missingInWindow":0,"pathReplay":true,"digest":"a1d9a3d7d17381ae2f456eb44466ad96d1f94c03d7d07890469b2ead516313bc"}
{"k":7,"start":34952,"got":496,"needed":496,"last":162884,"observed":127933,"missingInWindow":0,"pathReplay":true,"digest":"4482e672523a10bac7ad80cf0cd68464bf9beb6ccd1810c5db92894e6042d5ac"}
{"k":8,"start":580272,"got":630,"needed":630,"last":1238932,"observed":658661,"missingInWindow":0,"pathReplay":true,"digest":"03627dc99c5f3828699617bc364b95d9b81d055cbe838699e232a8be87514778"}
{"k":9,"start":580280,"got":780,"needed":780,"last":1027540,"observed":447261,"missingInWindow":0,"pathReplay":true,"digest":"501e0b1315e9bdbf01298800d3c25c1c255b51a3564a26b6725538e95e00f33c"}
{"k":10,"start":76451,"got":946,"needed":946,"last":413607,"observed":337157,"missingInWindow":0,"pathReplay":true,"digest":"b73770740f3d13e8e4531ce0fb80b7ca951442270379a1f6e1747b7b57af02a2"}
{"k":11,"start":196824,"got":1128,"needed":1128,"last":476518,"observed":279695,"missingInWindow":0,"pathReplay":true,"digest":"fe1b6fa3a200cfe1ae071526b240b4e1c0c26136ac07ef34c1eff6ce76e3c1f5"}
{"k":12,"start":196832,"got":1326,"needed":1326,"last":1309202,"observed":1112371,"missingInWindow":0,"pathReplay":true,"digest":"1c9f243c3974438447cd6a87cc50cad062ef695dcb26aa5250f494d6d107ae5e"}
{"k":13,"start":385313,"got":1540,"needed":1540,"last":1466336,"observed":1081024,"missingInWindow":0,"pathReplay":true,"digest":"2b9d2d8014e0dc0e3a7cbe3db34f83c838b1ca4430800fe0deb2cfc84e747570"}
{"k":14,"start":868824,"got":1770,"needed":1770,"last":3028278,"observed":2159455,"missingInWindow":0,"pathReplay":true,"digest":"1a6cfd9af7f9b792c60510a8dac3367538c683c9052856980cefa0a31b2b9d88"}


Lean stdout:
LEAN EXIT 0 sec 70.28941345214844 'WiderLastLane.scalar_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'WiderLastLane.replay_seen' depends on axioms: [propext]
'WiderLastLane.duplicate_irrelevant' depends on axioms: [propext, Quot.sound]
'WiderLastLane.no_future_clears' depends on axioms: [propext, Quot.sound]
'WiderLastLane.replay_parity' depends on axioms: [propext, Quot.sound]
'WiderLastLane.complete_even_dead' depends on axioms: [propext, Quot.sound]
'WiderLastLane.lane_inverse' depends on axioms: [propext, Quot.sound]
'WiderLastLane.event_order' depends on axioms: [propext, Quot.sound]
'WiderLastLane.gap_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'WiderLastLane.both_or_clear' does not depend on any axioms
```
