import Sieve
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3000
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
theorem w5_0 : Forces 5 (2^2) :=
  verify (a:=2) (k:=3) (u:=4) 2 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p5 : Pr 5 := rootcheck (by decide +kernel) w5_0 (by decide +kernel)
theorem wM3_0 : Forces 31 (5^1) :=
  verify (a:=2) (k:=5) (u:=2) 1 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w3_0 : Forces 3 (2^1) :=
  verify (a:=2) (k:=2) (u:=2) 1 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3 : Pr 3 := rootcheck (by decide +kernel) w3_0 (by decide +kernel)
theorem wM3_1 : Forces 31 (3^1) :=
  verify (a:=3) (k:=5) (u:=25) 1 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p31 : Pr 31 := rootcheck (by decide +kernel) (join wM3_0 wM3_1) (by decide +kernel)
theorem prime3 : Pr ((5^3-1)/4) := p31
theorem wM7_0 : Forces 19531 (31^1) :=
  verify (a:=2) (k:=15) (u:=15796) 1 p31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w7_0 : Forces 7 (3^1) :=
  verify (a:=2) (k:=3) (u:=4) 1 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p7 : Pr 7 := rootcheck (by decide +kernel) w7_0 (by decide +kernel)
theorem wM7_1 : Forces 19531 (7^1) :=
  verify (a:=2) (k:=15) (u:=3125) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p19531 : Pr 19531 := rootcheck (by decide +kernel) (join wM7_0 wM7_1) (by decide +kernel)
theorem prime7 : Pr ((5^7-1)/4) := p19531
theorem w13_0 : Forces 13 (2^2) :=
  verify (a:=2) (k:=4) (u:=12) 2 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p13 : Pr 13 := rootcheck (by decide +kernel) w13_0 (by decide +kernel)
theorem w521_0 : Forces 521 (13^1) :=
  verify (a:=2) (k:=10) (u:=255) 1 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w521_1 : Forces 521 (2^3) :=
  verify (a:=3) (k:=10) (u:=520) 3 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p521 : Pr 521 := rootcheck (by decide +kernel) (join w521_0 w521_1) (by decide +kernel)
theorem wM11_0 : Forces 12207031 (521^1) :=
  verify (a:=2) (k:=24) (u:=2888998) 1 p521 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w71_0 : Forces 71 (7^1) :=
  verify (a:=2) (k:=7) (u:=30) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w71_1 : Forces 71 (5^1) :=
  verify (a:=2) (k:=7) (u:=54) 1 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p71 : Pr 71 := rootcheck (by decide +kernel) (join w71_0 w71_1) (by decide +kernel)
theorem wM11_1 : Forces 12207031 (71^1) :=
  verify (a:=2) (k:=24) (u:=8507852) 1 p71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p12207031 : Pr 12207031 := rootcheck (by decide +kernel) (join wM11_0 wM11_1) (by decide +kernel)
theorem prime11 : Pr ((5^11-1)/4) := p12207031
theorem w601_0 : Forces 601 (5^2) :=
  verify (a:=2) (k:=10) (u:=432) 2 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p601 : Pr 601 := rootcheck (by decide +kernel) w601_0 (by decide +kernel)
theorem wM13_0 : Forces 305175781 (601^1) :=
  verify (a:=2) (k:=29) (u:=208471409) 1 p601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem wM13_1 : Forces 305175781 (31^1) :=
  verify (a:=2) (k:=29) (u:=100257970) 1 p31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p305175781 : Pr 305175781 := rootcheck (by decide +kernel) (join wM13_0 wM13_1) (by decide +kernel)
theorem prime13 : Pr ((5^13-1)/4) := p305175781
theorem w29_0 : Forces 29 (7^1) :=
  verify (a:=2) (k:=5) (u:=16) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p29 : Pr 29 := rootcheck (by decide +kernel) w29_0 (by decide +kernel)
theorem w349_0 : Forces 349 (29^1) :=
  verify (a:=2) (k:=9) (u:=257) 1 p29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p349 : Pr 349 := rootcheck (by decide +kernel) w349_0 (by decide +kernel)
theorem w3491_0 : Forces 3491 (349^1) :=
  verify (a:=2) (k:=12) (u:=1024) 1 p349 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3491 : Pr 3491 := rootcheck (by decide +kernel) w3491_0 (by decide +kernel)
theorem w6983_0 : Forces 6983 (3491^1) :=
  verify (a:=2) (k:=13) (u:=4) 1 p3491 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6983 : Pr 6983 := rootcheck (by decide +kernel) w6983_0 (by decide +kernel)
theorem w13967_0 : Forces 13967 (6983^1) :=
  verify (a:=2) (k:=14) (u:=4) 1 p6983 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p13967 : Pr 13967 := rootcheck (by decide +kernel) w13967_0 (by decide +kernel)
theorem w42272797713043_0 : Forces 42272797713043 (13967^1) :=
  verify (a:=2) (k:=46) (u:=18914095784942) 1 p13967 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w19_0 : Forces 19 (3^2) :=
  verify (a:=2) (k:=5) (u:=7) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p19 : Pr 19 := rootcheck (by decide +kernel) w19_0 (by decide +kernel)
theorem w4523_0 : Forces 4523 (19^1) :=
  verify (a:=2) (k:=13) (u:=1720) 1 p19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w17_0 : Forces 17 (2^4) :=
  verify (a:=3) (k:=5) (u:=16) 4 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p17 : Pr 17 := rootcheck (by decide +kernel) w17_0 (by decide +kernel)
theorem w4523_1 : Forces 4523 (17^1) :=
  verify (a:=3) (k:=13) (u:=4281) 1 p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4523 : Pr 4523 := rootcheck (by decide +kernel) (join w4523_0 w4523_1) (by decide +kernel)
theorem w42272797713043_1 : Forces 42272797713043 (4523^1) :=
  verify (a:=2) (k:=46) (u:=31196095198398) 1 p4523 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p42272797713043 : Pr 42272797713043 := rootcheck (by decide +kernel) (join w42272797713043_0 w42272797713043_1) (by decide +kernel)
theorem wM47_0 : Forces 177635683940025046467781066894531 (42272797713043^1) :=
  verify (a:=2) (k:=108) (u:=99851265685706732320041390545600) 1 p42272797713043 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w163_0 : Forces 163 (3^4) :=
  verify (a:=2) (k:=8) (u:=104) 4 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p163 : Pr 163 := rootcheck (by decide +kernel) w163_0 (by decide +kernel)
theorem w9781_0 : Forces 9781 (163^1) :=
  verify (a:=2) (k:=14) (u:=8386) 1 p163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p9781 : Pr 9781 := rootcheck (by decide +kernel) w9781_0 (by decide +kernel)
theorem w332207361361_0 : Forces 332207361361 (9781^1) :=
  verify (a:=2) (k:=39) (u:=43681780979) 1 p9781 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w73_0 : Forces 73 (3^2) :=
  verify (a:=2) (k:=7) (u:=64) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p73 : Pr 73 := rootcheck (by decide +kernel) w73_0 (by decide +kernel)
theorem w293_0 : Forces 293 (73^1) :=
  verify (a:=2) (k:=9) (u:=16) 1 p73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p293 : Pr 293 := rootcheck (by decide +kernel) w293_0 (by decide +kernel)
theorem w332207361361_1 : Forces 332207361361 (293^1) :=
  verify (a:=2) (k:=39) (u:=113469889302) 1 p293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p332207361361 : Pr 332207361361 := rootcheck (by decide +kernel) (join w332207361361_0 w332207361361_1) (by decide +kernel)
theorem wM47_1 : Forces 177635683940025046467781066894531 (332207361361^1) :=
  verify (a:=2) (k:=108) (u:=76491055419669571460842290769786) 1 p332207361361 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p177635683940025046467781066894531 : Pr 177635683940025046467781066894531 := rootcheck (by decide +kernel) (join wM47_0 wM47_1) (by decide +kernel)
theorem prime47 : Pr ((5^47-1)/4) := p177635683940025046467781066894531
theorem w11_0 : Forces 11 (5^1) :=
  verify (a:=2) (k:=4) (u:=4) 1 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p11 : Pr 11 := rootcheck (by decide +kernel) w11_0 (by decide +kernel)
theorem w89_0 : Forces 89 (11^1) :=
  verify (a:=2) (k:=7) (u:=78) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p89 : Pr 89 := rootcheck (by decide +kernel) w89_0 (by decide +kernel)
theorem w179_0 : Forces 179 (89^1) :=
  verify (a:=2) (k:=8) (u:=4) 1 p89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p179 : Pr 179 := rootcheck (by decide +kernel) w179_0 (by decide +kernel)
theorem w359_0 : Forces 359 (179^1) :=
  verify (a:=2) (k:=9) (u:=4) 1 p179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p359 : Pr 359 := rootcheck (by decide +kernel) w359_0 (by decide +kernel)
theorem w719_0 : Forces 719 (359^1) :=
  verify (a:=2) (k:=10) (u:=4) 1 p359 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p719 : Pr 719 := rootcheck (by decide +kernel) w719_0 (by decide +kernel)
theorem w35951_0 : Forces 35951 (719^1) :=
  verify (a:=2) (k:=16) (u:=19346) 1 p719 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p35951 : Pr 35951 := rootcheck (by decide +kernel) w35951_0 (by decide +kernel)
theorem w23792163643711_0 : Forces 23792163643711 (35951^1) :=
  verify (a:=2) (k:=45) (u:=2668226834291) 1 p35951 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w23792163643711_1 : Forces 23792163643711 (89^1) :=
  verify (a:=2) (k:=45) (u:=5323553499506) 1 p89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w37_0 : Forces 37 (3^2) :=
  verify (a:=2) (k:=6) (u:=26) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p37 : Pr 37 := rootcheck (by decide +kernel) w37_0 (by decide +kernel)
theorem w23792163643711_2 : Forces 23792163643711 (37^1) :=
  verify (a:=2) (k:=45) (u:=15142050243143) 1 p37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p23792163643711 : Pr 23792163643711 := rootcheck (by decide +kernel) (join (join w23792163643711_0 w23792163643711_1) w23792163643711_2) (by decide +kernel)
theorem wM127_0 : Forces 14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 (23792163643711^1) :=
  verify (a:=2) (k:=293) (u:=4151729302934464516052230886404038786706971294992129410088716057966012604785570580780103) 1 p23792163643711 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w12289_0 : Forces 12289 (2^12) :=
  verify (a:=11) (k:=14) (u:=12288) 12 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p12289 : Pr 12289 := rootcheck (by decide +kernel) w12289_0 (by decide +kernel)
theorem w1692416503_0 : Forces 1692416503 (12289^1) :=
  verify (a:=2) (k:=31) (u:=1529732781) 1 p12289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1093_0 : Forces 1093 (13^1) :=
  verify (a:=2) (k:=11) (u:=901) 1 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1093_1 : Forces 1093 (7^1) :=
  verify (a:=2) (k:=11) (u:=9) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1093 : Pr 1093 := rootcheck (by decide +kernel) (join w1093_0 w1093_1) (by decide +kernel)
theorem w1692416503_1 : Forces 1692416503 (1093^1) :=
  verify (a:=2) (k:=31) (u:=1016338774) 1 p1093 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1692416503 : Pr 1692416503 := rootcheck (by decide +kernel) (join w1692416503_0 w1692416503_1) (by decide +kernel)
theorem wM127_1 : Forces 14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 (1692416503^1) :=
  verify (a:=2) (k:=293) (u:=12003005830142945136813051044509284752522799514624238123345012590994001132521512534364839) 1 p1692416503 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w24132781_0 : Forces 24132781 (179^1) :=
  verify (a:=2) (k:=25) (u:=11874131) 1 p179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w53_0 : Forces 53 (13^1) :=
  verify (a:=2) (k:=6) (u:=16) 1 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p53 : Pr 53 := rootcheck (by decide +kernel) w53_0 (by decide +kernel)
theorem w107_0 : Forces 107 (53^1) :=
  verify (a:=2) (k:=7) (u:=4) 1 p53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p107 : Pr 107 := rootcheck (by decide +kernel) w107_0 (by decide +kernel)
theorem w24132781_1 : Forces 24132781 (107^1) :=
  verify (a:=2) (k:=25) (u:=16356018) 1 p107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p24132781 : Pr 24132781 := rootcheck (by decide +kernel) (join w24132781_0 w24132781_1) (by decide +kernel)
theorem wM127_2 : Forces 14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 (24132781^1) :=
  verify (a:=2) (k:=293) (u:=414419645152927782269427962222114594061584472014838852945557608996604808353660396561811) 1 p24132781 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1009_0 : Forces 1009 (2^4) :=
  verify (a:=11) (k:=10) (u:=1008) 4 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1009_1 : Forces 1009 (3^2) :=
  verify (a:=2) (k:=10) (u:=374) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1009 : Pr 1009 := rootcheck (by decide +kernel) (join w1009_0 w1009_1) (by decide +kernel)
theorem w2161279_0 : Forces 2161279 (1009^1) :=
  verify (a:=2) (k:=22) (u:=1583465) 1 p1009 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w2161279_1 : Forces 2161279 (17^1) :=
  verify (a:=2) (k:=22) (u:=1817454) 1 p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2161279 : Pr 2161279 := rootcheck (by decide +kernel) (join w2161279_0 w2161279_1) (by decide +kernel)
theorem wM127_3 : Forces 14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 (2161279^1) :=
  verify (a:=2) (k:=293) (u:=4293739972427125347944264907312604313115883779971966329167699471463582907741496459806858) 1 p2161279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w519499_0 : Forces 519499 (7^2) :=
  verify (a:=2) (k:=19) (u:=15625) 2 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w519499_1 : Forces 519499 (31^1) :=
  verify (a:=2) (k:=19) (u:=58952) 1 p31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p519499 : Pr 519499 := rootcheck (by decide +kernel) (join w519499_0 w519499_1) (by decide +kernel)
theorem wM127_4 : Forces 14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 (519499^1) :=
  verify (a:=2) (k:=293) (u:=9810080916551118381184322198348034071259928857249536756286141240496335869379196460461652) 1 p519499 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w67_0 : Forces 67 (11^1) :=
  verify (a:=2) (k:=7) (u:=64) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p67 : Pr 67 := rootcheck (by decide +kernel) w67_0 (by decide +kernel)
theorem w269_0 : Forces 269 (67^1) :=
  verify (a:=2) (k:=9) (u:=16) 1 p67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p269 : Pr 269 := rootcheck (by decide +kernel) w269_0 (by decide +kernel)
theorem w406729_0 : Forces 406729 (269^1) :=
  verify (a:=2) (k:=19) (u:=358896) 1 p269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w406729_1 : Forces 406729 (3^3) :=
  verify (a:=2) (k:=19) (u:=169885) 3 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p406729 : Pr 406729 := rootcheck (by decide +kernel) (join w406729_0 w406729_1) (by decide +kernel)
theorem wM127_5 : Forces 14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 (406729^1) :=
  verify (a:=2) (k:=293) (u:=9838369990249854614386002357469354485487235801450731527394951680368129273342152034863824) 1 p406729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 : Pr 14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531 := rootcheck (by decide +kernel) (join (join (join (join (join wM127_0 wM127_1) wM127_2) wM127_3) wM127_4) wM127_5) (by decide +kernel)
theorem prime127 : Pr ((5^127-1)/4) := p14693679385278593849609206715278070972733319459651094018859396328480215743184089660644531
theorem w353_0 : Forces 353 (2^5) :=
  verify (a:=3) (k:=9) (u:=352) 5 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p353 : Pr 353 := rootcheck (by decide +kernel) w353_0 (by decide +kernel)
theorem w14827_0 : Forces 14827 (353^1) :=
  verify (a:=2) (k:=14) (u:=1822) 1 p353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p14827 : Pr 14827 := rootcheck (by decide +kernel) w14827_0 (by decide +kernel)
theorem w1039343047_0 : Forces 1039343047 (14827^1) :=
  verify (a:=2) (k:=30) (u:=265624364) 1 p14827 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w23_0 : Forces 23 (11^1) :=
  verify (a:=2) (k:=5) (u:=4) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p23 : Pr 23 := rootcheck (by decide +kernel) w23_0 (by decide +kernel)
theorem w139_0 : Forces 139 (23^1) :=
  verify (a:=2) (k:=8) (u:=64) 1 p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p139 : Pr 139 := rootcheck (by decide +kernel) w139_0 (by decide +kernel)
theorem w1669_0 : Forces 1669 (139^1) :=
  verify (a:=2) (k:=11) (u:=758) 1 p139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1669 : Pr 1669 := rootcheck (by decide +kernel) w1669_0 (by decide +kernel)
theorem w1039343047_1 : Forces 1039343047 (1669^1) :=
  verify (a:=2) (k:=30) (u:=634237505) 1 p1669 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1039343047 : Pr 1039343047 := rootcheck (by decide +kernel) (join w1039343047_0 w1039343047_1) (by decide +kernel)
theorem w7345219640942363023_0 : Forces 7345219640942363023 (1039343047^1) :=
  verify (a:=2) (k:=63) (u:=3243463849560383673) 1 p1039343047 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w481153_0 : Forces 481153 (179^1) :=
  verify (a:=2) (k:=19) (u:=287129) 1 p179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w481153_1 : Forces 481153 (2^7) :=
  verify (a:=5) (k:=19) (u:=481152) 7 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p481153 : Pr 481153 := rootcheck (by decide +kernel) (join w481153_0 w481153_1) (by decide +kernel)
theorem w65436809_0 : Forces 65436809 (481153^1) :=
  verify (a:=2) (k:=26) (u:=55097753) 1 p481153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p65436809 : Pr 65436809 := rootcheck (by decide +kernel) w65436809_0 (by decide +kernel)
theorem w130873619_0 : Forces 130873619 (65436809^1) :=
  verify (a:=2) (k:=27) (u:=4) 1 p65436809 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p130873619 : Pr 130873619 := rootcheck (by decide +kernel) w130873619_0 (by decide +kernel)
theorem w7345219640942363023_1 : Forces 7345219640942363023 (130873619^1) :=
  verify (a:=2) (k:=63) (u:=296664763608258096) 1 p130873619 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p7345219640942363023 : Pr 7345219640942363023 := rootcheck (by decide +kernel) (join w7345219640942363023_0 w7345219640942363023_1) (by decide +kernel)
theorem w67453888113427805316462991886411_0 : Forces 67453888113427805316462991886411 (7345219640942363023^1) :=
  verify (a:=2) (k:=106) (u:=33903269361371273223447282295055) 1 p7345219640942363023 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p67453888113427805316462991886411 : Pr 67453888113427805316462991886411 := rootcheck (by decide +kernel) w67453888113427805316462991886411_0 (by decide +kernel)
theorem w38306388520734516361166168462373942791_0 : Forces 38306388520734516361166168462373942791 (67453888113427805316462991886411^1) :=
  verify (a:=2) (k:=125) (u:=19677036829802713493953292626928535963) 1 p67453888113427805316462991886411 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p38306388520734516361166168462373942791 : Pr 38306388520734516361166168462373942791 := rootcheck (by decide +kernel) w38306388520734516361166168462373942791_0 (by decide +kernel)
theorem w510241095096183757930733363918820917976121_0 : Forces 510241095096183757930733363918820917976121 (38306388520734516361166168462373942791^1) :=
  verify (a:=2) (k:=139) (u:=22090875740797791682737363193195783058118) 1 p38306388520734516361166168462373942791 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p510241095096183757930733363918820917976121 : Pr 510241095096183757930733363918820917976121 := rootcheck (by decide +kernel) w510241095096183757930733363918820917976121_0 (by decide +kernel)
theorem wM149_0 : Forces 35032461608120426773093239582247903282006548546912894293926707097244777067146515037165954709053039550781 (510241095096183757930733363918820917976121^1) :=
  verify (a:=2) (k:=344) (u:=231501081641269850186627786247302504173095211314931976193792356544348781770233197973984033426253710516) 1 p510241095096183757930733363918820917976121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w8713_0 : Forces 8713 (11^2) :=
  verify (a:=2) (k:=14) (u:=1626) 2 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p8713 : Pr 8713 := rootcheck (by decide +kernel) w8713_0 (by decide +kernel)
theorem w620542613309_0 : Forces 620542613309 (8713^1) :=
  verify (a:=2) (k:=40) (u:=383140415976) 1 p8713 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w491_0 : Forces 491 (7^2) :=
  verify (a:=2) (k:=9) (u:=138) 2 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p491 : Pr 491 := rootcheck (by decide +kernel) w491_0 (by decide +kernel)
theorem w983_0 : Forces 983 (491^1) :=
  verify (a:=2) (k:=10) (u:=4) 1 p491 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p983 : Pr 983 := rootcheck (by decide +kernel) w983_0 (by decide +kernel)
theorem w620542613309_1 : Forces 620542613309 (983^1) :=
  verify (a:=2) (k:=40) (u:=221372452389) 1 p983 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p620542613309 : Pr 620542613309 := rootcheck (by decide +kernel) (join w620542613309_0 w620542613309_1) (by decide +kernel)
theorem w45920153384867_0 : Forces 45920153384867 (620542613309^1) :=
  verify (a:=2) (k:=46) (u:=17189350480387) 1 p620542613309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p45920153384867 : Pr 45920153384867 := rootcheck (by decide +kernel) w45920153384867_0 (by decide +kernel)
theorem wM149_1 : Forces 35032461608120426773093239582247903282006548546912894293926707097244777067146515037165954709053039550781 (45920153384867^1) :=
  verify (a:=2) (k:=344) (u:=8358559552010950878899097163514024135027613445714019112574975434178928284498147591929301907651909980497) 1 p45920153384867 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p35032461608120426773093239582247903282006548546912894293926707097244777067146515037165954709053039550781 : Pr 35032461608120426773093239582247903282006548546912894293926707097244777067146515037165954709053039550781 := rootcheck (by decide +kernel) (join wM149_0 wM149_1) (by decide +kernel)
theorem prime149 : Pr ((5^149-1)/4) := p35032461608120426773093239582247903282006548546912894293926707097244777067146515037165954709053039550781
theorem w15877_0 : Forces 15877 (3^4) :=
  verify (a:=3) (k:=14) (u:=8539) 4 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w15877_1 : Forces 15877 (7^2) :=
  verify (a:=2) (k:=14) (u:=8649) 2 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p15877 : Pr 15877 := rootcheck (by decide +kernel) (join w15877_0 w15877_1) (by decide +kernel)
theorem w1968749_0 : Forces 1968749 (15877^1) :=
  verify (a:=2) (k:=21) (u:=1378080) 1 p15877 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1968749 : Pr 1968749 := rootcheck (by decide +kernel) w1968749_0 (by decide +kernel)
theorem w60081451169922001_0 : Forces 60081451169922001 (1968749^1) :=
  verify (a:=2) (k:=56) (u:=11099399775753422) 1 p1968749 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w60081451169922001_1 : Forces 60081451169922001 (601^1) :=
  verify (a:=2) (k:=56) (u:=47452694954184905) 1 p601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p60081451169922001 : Pr 60081451169922001 := rootcheck (by decide +kernel) (join w60081451169922001_0 w60081451169922001_1) (by decide +kernel)
theorem wM181_0 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (60081451169922001^1) :=
  verify (a:=2) (k:=419) (u:=606895009810079268796924511089707087076953167598809634311279595541749966017958378006630886866831750321494299503170643118419901) 1 p60081451169922001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w15731_0 : Forces 15731 (11^2) :=
  verify (a:=2) (k:=14) (u:=5977) 2 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w15731_1 : Forces 15731 (13^1) :=
  verify (a:=2) (k:=14) (u:=9403) 1 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p15731 : Pr 15731 := rootcheck (by decide +kernel) (join w15731_0 w15731_1) (by decide +kernel)
theorem w297315901_0 : Forces 297315901 (15731^1) :=
  verify (a:=2) (k:=29) (u:=72751692) 1 p15731 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w297315901_1 : Forces 297315901 (3^3) :=
  verify (a:=2) (k:=29) (u:=191356223) 3 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p297315901 : Pr 297315901 := rootcheck (by decide +kernel) (join w297315901_0 w297315901_1) (by decide +kernel)
theorem wM181_1 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (297315901^1) :=
  verify (a:=2) (k:=419) (u:=148520297884725654924357514959935484756295042718128397309278272806101275116676916351669745147404174839787713745705279915166835) 1 p297315901 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w4831_0 : Forces 4831 (23^1) :=
  verify (a:=2) (k:=13) (u:=4501) 1 p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w4831_1 : Forces 4831 (7^1) :=
  verify (a:=2) (k:=13) (u:=2620) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4831 : Pr 4831 := rootcheck (by decide +kernel) (join w4831_0 w4831_1) (by decide +kernel)
theorem w579721_0 : Forces 579721 (4831^1) :=
  verify (a:=2) (k:=20) (u:=39260) 1 p4831 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p579721 : Pr 579721 := rootcheck (by decide +kernel) w579721_0 (by decide +kernel)
theorem w69566521_0 : Forces 69566521 (579721^1) :=
  verify (a:=2) (k:=27) (u:=53787217) 1 p579721 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p69566521 : Pr 69566521 := rootcheck (by decide +kernel) w69566521_0 (by decide +kernel)
theorem wM181_2 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (69566521^1) :=
  verify (a:=2) (k:=419) (u:=608970358272870978331160359951667220218281909505472782343617317376713653432389840692805997157973666907024779224854323499338215) 1 p69566521 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w41_0 : Forces 41 (2^3) :=
  verify (a:=3) (k:=6) (u:=40) 3 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p41 : Pr 41 := rootcheck (by decide +kernel) w41_0 (by decide +kernel)
theorem w83_0 : Forces 83 (41^1) :=
  verify (a:=2) (k:=7) (u:=4) 1 p41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p83 : Pr 83 := rootcheck (by decide +kernel) w83_0 (by decide +kernel)
theorem w499_0 : Forces 499 (83^1) :=
  verify (a:=2) (k:=9) (u:=64) 1 p83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p499 : Pr 499 := rootcheck (by decide +kernel) w499_0 (by decide +kernel)
theorem w20478961_0 : Forces 20478961 (499^1) :=
  verify (a:=2) (k:=25) (u:=12655509) 1 p499 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w20478961_1 : Forces 20478961 (3^3) :=
  verify (a:=3) (k:=25) (u:=11827915) 3 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p20478961 : Pr 20478961 := rootcheck (by decide +kernel) (join w20478961_0 w20478961_1) (by decide +kernel)
theorem wM181_3 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (20478961^1) :=
  verify (a:=2) (k:=419) (u:=161698929171336163722101808320762125518535099035383485720049238988547297554688531374385109322109339544560699561071252080618070) 1 p20478961 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w10781_0 : Forces 10781 (7^2) :=
  verify (a:=2) (k:=14) (u:=9762) 2 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w10781_1 : Forces 10781 (11^1) :=
  verify (a:=2) (k:=14) (u:=1350) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p10781 : Pr 10781 := rootcheck (by decide +kernel) (join w10781_0 w10781_1) (by decide +kernel)
theorem w6597973_0 : Forces 6597973 (10781^1) :=
  verify (a:=2) (k:=23) (u:=3032606) 1 p10781 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6597973 : Pr 6597973 := rootcheck (by decide +kernel) w6597973_0 (by decide +kernel)
theorem wM181_4 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (6597973^1) :=
  verify (a:=2) (k:=419) (u:=679500284789861119221852107395327899706684253308767837544641345910670362096179125003004523939071738306115024825322585560070844) 1 p6597973 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w169831_0 : Forces 169831 (37^1) :=
  verify (a:=2) (k:=18) (u:=12500) 1 p37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w169831_1 : Forces 169831 (3^3) :=
  verify (a:=7) (k:=18) (u:=136242) 3 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p169831 : Pr 169831 := rootcheck (by decide +kernel) (join w169831_0 w169831_1) (by decide +kernel)
theorem wM181_5 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (169831^1) :=
  verify (a:=2) (k:=419) (u:=99507394652480655110225302021120780139280120591621492654757083102474304745994198724744823174475359878550344035377974195762668) 1 p169831 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w229_0 : Forces 229 (19^1) :=
  verify (a:=2) (k:=8) (u:=203) 1 p19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p229 : Pr 229 := rootcheck (by decide +kernel) w229_0 (by decide +kernel)
theorem w9161_0 : Forces 9161 (229^1) :=
  verify (a:=2) (k:=14) (u:=7139) 1 p229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p9161 : Pr 9161 := rootcheck (by decide +kernel) w9161_0 (by decide +kernel)
theorem wM181_6 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (9161^1) :=
  verify (a:=2) (k:=419) (u:=692938175606100523126105510681451477709710969333855175317105072825831397343604540118487572349605352906201201595120495724688144) 1 p9161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w127_0 : Forces 127 (3^2) :=
  verify (a:=3) (k:=7) (u:=107) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w127_1 : Forces 127 (7^1) :=
  verify (a:=2) (k:=7) (u:=16) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p127 : Pr 127 := rootcheck (by decide +kernel) (join w127_0 w127_1) (by decide +kernel)
theorem w7621_0 : Forces 7621 (127^1) :=
  verify (a:=2) (k:=13) (u:=4737) 1 p127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p7621 : Pr 7621 := rootcheck (by decide +kernel) w7621_0 (by decide +kernel)
theorem wM181_7 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (7621^1) :=
  verify (a:=2) (k:=419) (u:=329822680898355198616646547252790930737180471889484262489164656901317492685363118614707329967410278090676188790072964745900598) 1 p7621 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w5167_0 : Forces 5167 (41^1) :=
  verify (a:=2) (k:=13) (u:=1929) 1 p41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w5167_1 : Forces 5167 (3^2) :=
  verify (a:=3) (k:=13) (u:=5042) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p5167 : Pr 5167 := rootcheck (by decide +kernel) (join w5167_0 w5167_1) (by decide +kernel)
theorem wM181_8 : Forces 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 (5167^1) :=
  verify (a:=2) (k:=419) (u:=301380016333484683626078343652775993293131051471290317966818111842438735536062296323785545107859343567839669105544003249133303) 1 p5167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 : Pr 815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781 := rootcheck (by decide +kernel) (join (join (join (join (join (join (join (join wM181_0 wM181_1) wM181_2) wM181_3) wM181_4) wM181_5) wM181_6) wM181_7) wM181_8) (by decide +kernel)
theorem prime181 : Pr ((5^181-1)/4) := p815663058499815565838786763657068444462645532258620818469829556933715405574685778402862015856733535201783524826169013977050781
theorem w929_0 : Forces 929 (2^5) :=
  verify (a:=3) (k:=10) (u:=928) 5 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p929 : Pr 929 := rootcheck (by decide +kernel) w929_0 (by decide +kernel)
theorem w79_0 : Forces 79 (13^1) :=
  verify (a:=2) (k:=7) (u:=64) 1 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p79 : Pr 79 := rootcheck (by decide +kernel) w79_0 (by decide +kernel)
theorem w87691_0 : Forces 87691 (79^1) :=
  verify (a:=2) (k:=17) (u:=42577) 1 p79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w87691_1 : Forces 87691 (37^1) :=
  verify (a:=2) (k:=17) (u:=26261) 1 p37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p87691 : Pr 87691 := rootcheck (by decide +kernel) (join w87691_0 w87691_1) (by decide +kernel)
theorem w1578439_0 : Forces 1578439 (87691^1) :=
  verify (a:=2) (k:=21) (u:=262144) 1 p87691 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1578439 : Pr 1578439 := rootcheck (by decide +kernel) w1578439_0 (by decide +kernel)
theorem w139056794980253_0 : Forces 139056794980253 (1578439^1) :=
  verify (a:=2) (k:=47) (u:=13015561446249) 1 p1578439 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w191_0 : Forces 191 (19^1) :=
  verify (a:=2) (k:=8) (u:=69) 1 p19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p191 : Pr 191 := rootcheck (by decide +kernel) w191_0 (by decide +kernel)
theorem w4967_0 : Forces 4967 (191^1) :=
  verify (a:=2) (k:=13) (u:=4694) 1 p191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4967 : Pr 4967 := rootcheck (by decide +kernel) w4967_0 (by decide +kernel)
theorem w29803_0 : Forces 29803 (4967^1) :=
  verify (a:=2) (k:=15) (u:=64) 1 p4967 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p29803 : Pr 29803 := rootcheck (by decide +kernel) w29803_0 (by decide +kernel)
theorem w139056794980253_1 : Forces 139056794980253 (29803^1) :=
  verify (a:=2) (k:=47) (u:=73345625793366) 1 p29803 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p139056794980253 : Pr 139056794980253 := rootcheck (by decide +kernel) (join w139056794980253_0 w139056794980253_1) (by decide +kernel)
theorem w384723706740836646499_0 : Forces 384723706740836646499 (139056794980253^1) :=
  verify (a:=2) (k:=69) (u:=269190207689556623044) 1 p139056794980253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p384723706740836646499 : Pr 384723706740836646499 := rootcheck (by decide +kernel) w384723706740836646499_0 (by decide +kernel)
theorem w59247450838088843560847_0 : Forces 59247450838088843560847 (384723706740836646499^1) :=
  verify (a:=2) (k:=76) (u:=54312218064693938195407) 1 p384723706740836646499 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p59247450838088843560847 : Pr 59247450838088843560847 := rootcheck (by decide +kernel) w59247450838088843560847_0 (by decide +kernel)
theorem w4177156944967188156130003670858609781761_0 : Forces 4177156944967188156130003670858609781761 (59247450838088843560847^1) :=
  verify (a:=2) (k:=132) (u:=649725197873568879931296319120111664777) 1 p59247450838088843560847 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4177156944967188156130003670858609781761 : Pr 4177156944967188156130003670858609781761 := rootcheck (by decide +kernel) w4177156944967188156130003670858609781761_0 (by decide +kernel)
theorem wM929_0 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (4177156944967188156130003670858609781761^1) :=
  verify (a:=2) (k:=2156) (u:=996070349661289174316450170614924746421954167439926496523444336607412241091058565784783744284016872210383874331117279357038410927348948936245097143309398123276797707585852444915874229884260237123800857967256252788843869717690798436726063832850110764518944695574969294623679775367099432100949053277903062543841337028789044748262662685725756532126098629647455111651072492992498655733079902512796938689780172262125714191407377552069401372743875302678039533039909265959883312961364436478797814321637786990857938757717785469718814525949694894559125019509396079565543107355079975797289978216624503814866034584735181635556662044449623713692360553822110968) 1 p4177156944967188156130003670858609781761 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w390001_0 : Forces 390001 (5^4) :=
  verify (a:=2) (k:=19) (u:=147860) 4 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p390001 : Pr 390001 := rootcheck (by decide +kernel) w390001_0 (by decide +kernel)
theorem w59509429687890001_0 : Forces 59509429687890001 (390001^1) :=
  verify (a:=2) (k:=56) (u:=54907849397931989) 1 p390001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w59509429687890001_1 : Forces 59509429687890001 (5^4) :=
  verify (a:=2) (k:=56) (u:=33579269040543807) 4 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w59509429687890001_2 : Forces 59509429687890001 (601^1) :=
  verify (a:=2) (k:=56) (u:=12967654461418185) 1 p601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p59509429687890001 : Pr 59509429687890001 := rootcheck (by decide +kernel) (join (join w59509429687890001_0 w59509429687890001_1) w59509429687890001_2) (by decide +kernel)
theorem w1334402673828313149547634216455312875601_0 : Forces 1334402673828313149547634216455312875601 (59509429687890001^1) :=
  verify (a:=2) (k:=130) (u:=1080676974092424965387027307531790906147) 1 p59509429687890001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w234750601_0 : Forces 234750601 (601^1) :=
  verify (a:=2) (k:=28) (u:=99360537) 1 p601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w234750601_1 : Forces 234750601 (31^1) :=
  verify (a:=2) (k:=28) (u:=139302538) 1 p31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p234750601 : Pr 234750601 := rootcheck (by decide +kernel) (join w234750601_0 w234750601_1) (by decide +kernel)
theorem w1334402673828313149547634216455312875601_1 : Forces 1334402673828313149547634216455312875601 (234750601^1) :=
  verify (a:=2) (k:=130) (u:=654080694705024679996379805230751157601) 1 p234750601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1334402673828313149547634216455312875601 : Pr 1334402673828313149547634216455312875601 := rootcheck (by decide +kernel) (join w1334402673828313149547634216455312875601_0 w1334402673828313149547634216455312875601_1) (by decide +kernel)
theorem wM929_1 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (1334402673828313149547634216455312875601^1) :=
  verify (a:=2) (k:=2156) (u:=3786658475272580518737933865988785029968960689857247143042080706916410438328816279962866052247351957571162039910553916346188422157920885596063674316403707968092768229476337913360656321939264825265842494427021550231188457294693485026932295779235228797994353717955263976308461073985972334486600998603559989956581128632454625998721833215037087073512499198703464007756211725755012126067061186960261264740451044064025765525698203913220859452551761769362321093422176416620250821229024276170847567845122055633891107358969802300366854031659042572966047782354009344811358427646015234479789086166604221323146379301509236068224241012581306719664644884324510246) 1 p1334402673828313149547634216455312875601 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w337_0 : Forces 337 (2^4) :=
  verify (a:=5) (k:=9) (u:=336) 4 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w337_1 : Forces 337 (7^1) :=
  verify (a:=2) (k:=9) (u:=64) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p337 : Pr 337 := rootcheck (by decide +kernel) (join w337_0 w337_1) (by decide +kernel)
theorem w112559_0 : Forces 112559 (337^1) :=
  verify (a:=2) (k:=17) (u:=35254) 1 p337 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p112559 : Pr 112559 := rootcheck (by decide +kernel) w112559_0 (by decide +kernel)
theorem w129217733_0 : Forces 129217733 (112559^1) :=
  verify (a:=2) (k:=27) (u:=63840375) 1 p112559 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p129217733 : Pr 129217733 := rootcheck (by decide +kernel) w129217733_0 (by decide +kernel)
theorem w605514296839_0 : Forces 605514296839 (129217733^1) :=
  verify (a:=2) (k:=40) (u:=32364912280) 1 p129217733 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p605514296839 : Pr 605514296839 := rootcheck (by decide +kernel) w605514296839_0 (by decide +kernel)
theorem w25431600467239_0 : Forces 25431600467239 (605514296839^1) :=
  verify (a:=2) (k:=45) (u:=4398046511104) 1 p605514296839 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p25431600467239 : Pr 25431600467239 := rootcheck (by decide +kernel) w25431600467239_0 (by decide +kernel)
theorem w431947226814793053965448991778881_0 : Forces 431947226814793053965448991778881 (25431600467239^1) :=
  verify (a:=2) (k:=109) (u:=141083655566140891604651825028865) 1 p25431600467239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w113_0 : Forces 113 (2^4) :=
  verify (a:=3) (k:=7) (u:=112) 4 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p113 : Pr 113 := rootcheck (by decide +kernel) w113_0 (by decide +kernel)
theorem w32771_0 : Forces 32771 (113^1) :=
  verify (a:=2) (k:=16) (u:=30834) 1 p113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w32771_1 : Forces 32771 (29^1) :=
  verify (a:=2) (k:=16) (u:=18905) 1 p29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p32771 : Pr 32771 := rootcheck (by decide +kernel) (join w32771_0 w32771_1) (by decide +kernel)
theorem w65543_0 : Forces 65543 (32771^1) :=
  verify (a:=2) (k:=17) (u:=4) 1 p32771 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p65543 : Pr 65543 := rootcheck (by decide +kernel) w65543_0 (by decide +kernel)
theorem w1193275859_0 : Forces 1193275859 (65543^1) :=
  verify (a:=2) (k:=31) (u:=566142857) 1 p65543 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1193275859 : Pr 1193275859 := rootcheck (by decide +kernel) w1193275859_0 (by decide +kernel)
theorem w16705862027_0 : Forces 16705862027 (1193275859^1) :=
  verify (a:=2) (k:=34) (u:=16384) 1 p1193275859 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p16705862027 : Pr 16705862027 := rootcheck (by decide +kernel) w16705862027_0 (by decide +kernel)
theorem w431947226814793053965448991778881_1 : Forces 431947226814793053965448991778881 (16705862027^1) :=
  verify (a:=2) (k:=109) (u:=410067459735320065129252982304231) 1 p16705862027 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p431947226814793053965448991778881 : Pr 431947226814793053965448991778881 := rootcheck (by decide +kernel) (join w431947226814793053965448991778881_0 w431947226814793053965448991778881_1) (by decide +kernel)
theorem wM929_2 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (431947226814793053965448991778881^1) :=
  verify (a:=2) (k:=2156) (u:=1580920621015781967302181690950837211052642200424661607788815740862951006295656061042164116871116564730261789222728748101768073811013240133243414421128723294925063428276880554029826029925939775438919560890073302684276407144901621569055071616071607288008894786196611690354091476924682632120589015772299958609678768514062773635130119558485755281213372725630013329354110739368763653923303553834073175855518581695897828063143726095033476511236931638192384877309735961248701395485545262309149160223835661933923148352988691664313029613693192448460089406243197157189046533719084003288536208936712009556971791289905616149111324864274248040101120959530412259) 1 p431947226814793053965448991778881 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w439_0 : Forces 439 (73^1) :=
  verify (a:=2) (k:=9) (u:=64) 1 p73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p439 : Pr 439 := rootcheck (by decide +kernel) w439_0 (by decide +kernel)
theorem w115019_0 : Forces 115019 (439^1) :=
  verify (a:=2) (k:=17) (u:=95834) 1 p439 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p115019 : Pr 115019 := rootcheck (by decide +kernel) w115019_0 (by decide +kernel)
theorem w175979071_0 : Forces 175979071 (115019^1) :=
  verify (a:=2) (k:=28) (u:=170920606) 1 p115019 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p175979071 : Pr 175979071 := rootcheck (by decide +kernel) w175979071_0 (by decide +kernel)
theorem w2111748853_0 : Forces 2111748853 (175979071^1) :=
  verify (a:=2) (k:=31) (u:=4096) 1 p175979071 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2111748853 : Pr 2111748853 := rootcheck (by decide +kernel) w2111748853_0 (by decide +kernel)
theorem w88693451827_0 : Forces 88693451827 (2111748853^1) :=
  verify (a:=2) (k:=37) (u:=52067371581) 1 p2111748853 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p88693451827 : Pr 88693451827 := rootcheck (by decide +kernel) w88693451827_0 (by decide +kernel)
theorem w67939184099483_0 : Forces 67939184099483 (88693451827^1) :=
  verify (a:=2) (k:=46) (u:=35187777060731) 1 p88693451827 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p67939184099483 : Pr 67939184099483 := rootcheck (by decide +kernel) w67939184099483_0 (by decide +kernel)
theorem w33632031931522326531782695489_0 : Forces 33632031931522326531782695489 (67939184099483^1) :=
  verify (a:=2) (k:=95) (u:=177675275945741539468171674) 1 p67939184099483 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w883_0 : Forces 883 (7^2) :=
  verify (a:=2) (k:=10) (u:=707) 2 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p883 : Pr 883 := rootcheck (by decide +kernel) w883_0 (by decide +kernel)
theorem w125387_0 : Forces 125387 (883^1) :=
  verify (a:=2) (k:=17) (u:=6574) 1 p883 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p125387 : Pr 125387 := rootcheck (by decide +kernel) w125387_0 (by decide +kernel)
theorem w1003097_0 : Forces 1003097 (125387^1) :=
  verify (a:=2) (k:=20) (u:=256) 1 p125387 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1003097 : Pr 1003097 := rootcheck (by decide +kernel) w1003097_0 (by decide +kernel)
theorem w6018583_0 : Forces 6018583 (1003097^1) :=
  verify (a:=2) (k:=23) (u:=64) 1 p1003097 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6018583 : Pr 6018583 := rootcheck (by decide +kernel) w6018583_0 (by decide +kernel)
theorem w88906508077_0 : Forces 88906508077 (6018583^1) :=
  verify (a:=2) (k:=37) (u:=52064079551) 1 p6018583 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p88906508077 : Pr 88906508077 := rootcheck (by decide +kernel) w88906508077_0 (by decide +kernel)
theorem w33632031931522326531782695489_1 : Forces 33632031931522326531782695489 (88906508077^1) :=
  verify (a:=2) (k:=95) (u:=19059253094063517365869195069) 1 p88906508077 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p33632031931522326531782695489 : Pr 33632031931522326531782695489 := rootcheck (by decide +kernel) (join w33632031931522326531782695489_0 w33632031931522326531782695489_1) (by decide +kernel)
theorem wM929_3 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (33632031931522326531782695489^1) :=
  verify (a:=2) (k:=2156) (u:=1891178421624589585703105723350243188539486272705668015845351062452878582563954505986642651584029783080638597956245335267052955095778176130020475093851207645941775594775217202397056430355275929063171424051988532241597180094783707120364857194043626323394713970943924287984097456112912547743301969967156785892900016332809399957903294588116011445148433677574664622758462576722989199739515480226917553559872916174580023809321661919936956046988923918726471618358459406175398981068319699216385079794681184716684172704403214182874533499291098211843319443361875290008091459777383060178693068119587296118514334606660382878072588207045708431877335934914457418) 1 p33632031931522326531782695489 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w4969_0 : Forces 4969 (3^3) :=
  verify (a:=2) (k:=13) (u:=4782) 3 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w4969_1 : Forces 4969 (23^1) :=
  verify (a:=2) (k:=13) (u:=1086) 1 p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4969 : Pr 4969 := rootcheck (by decide +kernel) (join w4969_0 w4969_1) (by decide +kernel)
theorem w496901_0 : Forces 496901 (4969^1) :=
  verify (a:=2) (k:=19) (u:=69433) 1 p4969 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p496901 : Pr 496901 := rootcheck (by decide +kernel) w496901_0 (by decide +kernel)
theorem w1547355341777494553_0 : Forces 1547355341777494553 (496901^1) :=
  verify (a:=2) (k:=61) (u:=774714746516616929) 1 p496901 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w103_0 : Forces 103 (17^1) :=
  verify (a:=2) (k:=7) (u:=64) 1 p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p103 : Pr 103 := rootcheck (by decide +kernel) w103_0 (by decide +kernel)
theorem w1031_0 : Forces 1031 (103^1) :=
  verify (a:=2) (k:=11) (u:=1024) 1 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1031 : Pr 1031 := rootcheck (by decide +kernel) w1031_0 (by decide +kernel)
theorem w12373_0 : Forces 12373 (1031^1) :=
  verify (a:=2) (k:=14) (u:=4096) 1 p1031 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p12373 : Pr 12373 := rootcheck (by decide +kernel) w12373_0 (by decide +kernel)
theorem w123731_0 : Forces 123731 (12373^1) :=
  verify (a:=2) (k:=17) (u:=1024) 1 p12373 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p123731 : Pr 123731 := rootcheck (by decide +kernel) w123731_0 (by decide +kernel)
theorem w1547355341777494553_1 : Forces 1547355341777494553 (123731^1) :=
  verify (a:=2) (k:=61) (u:=474635703044495772) 1 p123731 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1547355341777494553 : Pr 1547355341777494553 := rootcheck (by decide +kernel) (join w1547355341777494553_0 w1547355341777494553_1) (by decide +kernel)
theorem wM929_4 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (1547355341777494553^1) :=
  verify (a:=2) (k:=2156) (u:=5091209222405106283234312615219573616862374034759537566083937675234187617863048070709041246251884223467806842122417729811480302443084080533682356252850840028863537278252660421174778232565594722389722071935187271049047965403300786012401496427223636372534461373151017575068971171444296113327175008618291721491395976308885385183394781691939497408722618099884019017802126712356789450327355434448788214128649165068976941885956193785924680772922216325275438813514325213371466798548042520836681837252516260192266851182476529337087309434562485948168808781646790053029117973601818244571664020381439216598938463350015903359924649448301386245303983051634724347) 1 p1547355341777494553 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w5449753_0 : Forces 5449753 (983^1) :=
  verify (a:=2) (k:=23) (u:=777092) 1 p983 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w5449753_1 : Forces 5449753 (11^1) :=
  verify (a:=2) (k:=23) (u:=4503709) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p5449753 : Pr 5449753 := rootcheck (by decide +kernel) (join w5449753_0 w5449753_1) (by decide +kernel)
theorem w53586124207787_0 : Forces 53586124207787 (5449753^1) :=
  verify (a:=2) (k:=46) (u:=3014273141081) 1 p5449753 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w8779_0 : Forces 8779 (19^1) :=
  verify (a:=2) (k:=14) (u:=8558) 1 p19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w8779_1 : Forces 8779 (11^1) :=
  verify (a:=2) (k:=14) (u:=8769) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p8779 : Pr 8779 := rootcheck (by decide +kernel) (join w8779_0 w8779_1) (by decide +kernel)
theorem w35117_0 : Forces 35117 (8779^1) :=
  verify (a:=2) (k:=16) (u:=16) 1 p8779 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p35117 : Pr 35117 := rootcheck (by decide +kernel) w35117_0 (by decide +kernel)
theorem w4916381_0 : Forces 4916381 (35117^1) :=
  verify (a:=2) (k:=23) (u:=148607) 1 p35117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4916381 : Pr 4916381 := rootcheck (by decide +kernel) w4916381_0 (by decide +kernel)
theorem w53586124207787_1 : Forces 53586124207787 (4916381^1) :=
  verify (a:=2) (k:=46) (u:=32922110510853) 1 p4916381 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p53586124207787 : Pr 53586124207787 := rootcheck (by decide +kernel) (join w53586124207787_0 w53586124207787_1) (by decide +kernel)
theorem w397823386118610689_0 : Forces 397823386118610689 (53586124207787^1) :=
  verify (a:=2) (k:=59) (u:=154483631498350675) 1 p53586124207787 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p397823386118610689 : Pr 397823386118610689 := rootcheck (by decide +kernel) w397823386118610689_0 (by decide +kernel)
theorem wM929_5 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (397823386118610689^1) :=
  verify (a:=2) (k:=2156) (u:=712976154894824241899321485033849782155579670882817512492924651409673627521489697100610390749185770391284019597067850073314418722308734196825002364241392964383036996562458971859847305922068873866048817639913608893284896092493509907503911263402652270415562951950319454323572609249099024177504965016986146156659378789269777787808483288676748258281634019309625426113452668065338912124468233678929920881826249628298606528716439127180285030032845626812560383584666568008625772641242878213997313966059491559616981913898695741822088321416859822301612038792918980528120454056864840676638265584533043918724861629288737663228707530259902270896208081265698382) 1 p397823386118610689 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w17573_0 : Forces 17573 (191^1) :=
  verify (a:=2) (k:=15) (u:=13468) 1 p191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p17573 : Pr 17573 := rootcheck (by decide +kernel) w17573_0 (by decide +kernel)
theorem w13624382047_0 : Forces 13624382047 (17573^1) :=
  verify (a:=2) (k:=34) (u:=11561489438) 1 p17573 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w691_0 : Forces 691 (23^1) :=
  verify (a:=2) (k:=10) (u:=379) 1 p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w691_1 : Forces 691 (5^1) :=
  verify (a:=2) (k:=10) (u:=132) 1 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p691 : Pr 691 := rootcheck (by decide +kernel) (join w691_0 w691_1) (by decide +kernel)
theorem w13624382047_1 : Forces 13624382047 (691^1) :=
  verify (a:=2) (k:=34) (u:=10276783192) 1 p691 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p13624382047 : Pr 13624382047 := rootcheck (by decide +kernel) (join w13624382047_0 w13624382047_1) (by decide +kernel)
theorem w22125996444329_0 : Forces 22125996444329 (13624382047^1) :=
  verify (a:=2) (k:=45) (u:=22045381923771) 1 p13624382047 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p22125996444329 : Pr 22125996444329 := rootcheck (by decide +kernel) w22125996444329_0 (by decide +kernel)
theorem wM929_6 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (22125996444329^1) :=
  verify (a:=2) (k:=2156) (u:=578750724417247388364512658870797689294179784302079618040564060097969263227763108426684985522512334337185654393401696735181961760507943921025593930024425888761534331723844145913071264940472265654564933672375406970288157893527803612608998425961578315849452839275858392311661201611664668366727315599510451434719881863371092575118146788732591723800045174974340532404556863760639206615764461872848394150356850919736475745008383338042939678068155122008059052765482216221362620327559196558791208638405010074838931883719923574710077449635314884401844022874014312326487437855023726068488983414830069071177546971751761141826713064249268260180774496044574209) 1 p22125996444329 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w227_0 : Forces 227 (113^1) :=
  verify (a:=2) (k:=8) (u:=4) 1 p113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p227 : Pr 227 := rootcheck (by decide +kernel) w227_0 (by decide +kernel)
theorem w2061161_0 : Forces 2061161 (227^2) :=
  verify (a:=2) (k:=21) (u:=1972909) 2 p227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2061161 : Pr 2061161 := rootcheck (by decide +kernel) w2061161_0 (by decide +kernel)
theorem w6090817323763_0 : Forces 6090817323763 (2061161^1) :=
  verify (a:=2) (k:=43) (u:=1689074964720) 1 p2061161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w6090817323763_1 : Forces 6090817323763 (3^4) :=
  verify (a:=11) (k:=43) (u:=1408863766424) 4 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p6090817323763 : Pr 6090817323763 := rootcheck (by decide +kernel) (join w6090817323763_0 w6090817323763_1) (by decide +kernel)
theorem wM929_7 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (6090817323763^1) :=
  verify (a:=2) (k:=2156) (u:=3033898453216369643921177089837645084072016606346802326915407055382843395893423868111215408234382838909250151827722601765846702596953049295361832171504178519937642530603378458175577467242973661789636139513771335345513376668459706586366171953053337376816854647053280024318266049176389083486470586815405954205860845314649596966101380038720325984818249685656880147037362024086478323097995789589624217620719740805043016226583922312891708992607001539571531836994483229188095792588573776061105059297605493893892250869355000356228152998773629227464257809139804921283434880338127968523405795190563716397558866705020161822549389180047948056491159668271813316) 1 p6090817323763 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1277_0 : Forces 1277 (29^1) :=
  verify (a:=2) (k:=11) (u:=964) 1 p29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1277_1 : Forces 1277 (11^1) :=
  verify (a:=2) (k:=11) (u:=135) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1277 : Pr 1277 := rootcheck (by decide +kernel) (join w1277_0 w1277_1) (by decide +kernel)
theorem w30649_0 : Forces 30649 (1277^1) :=
  verify (a:=2) (k:=15) (u:=12213) 1 p1277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p30649 : Pr 30649 := rootcheck (by decide +kernel) w30649_0 (by decide +kernel)
theorem w29423041_0 : Forces 29423041 (30649^1) :=
  verify (a:=2) (k:=25) (u:=19178924) 1 p30649 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p29423041 : Pr 29423041 := rootcheck (by decide +kernel) w29423041_0 (by decide +kernel)
theorem wM929_8 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (29423041^1) :=
  verify (a:=2) (k:=2156) (u:=3752197769799527058335693524270686785474483130747036091756949651904011863388894026313981092352247113443395944437897960274278807250815768519878064092844248652970339137250901903688776741005296995880112003799826789954763901572729441994714839013901327740234080447228023276589659566142876880925568859830050933515165454976443817664908020196375131461033834314211507160138024487947815907438098648750652834317082586053107318873472372622045447406568906849891625783157071643123898664206460465003975729817832638250804344593193782876511518671080328643059050963508731353528195632869351164221117121092052850934750210051393931861767758652273421894370475427901947254) 1 p29423041 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w11489_0 : Forces 11489 (359^1) :=
  verify (a:=2) (k:=14) (u:=11448) 1 p359 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p11489 : Pr 11489 := rootcheck (by decide +kernel) w11489_0 (by decide +kernel)
theorem wM929_9 : Forces 5509016039626555102750433597331990169604225940558929822422390345689877069708514964293008457825789737049099302890500942018248417429545964133503170592940440726276547975639475016617516186843032093097304656022225792362707443263444662781304807328667506652585537427105052484227060716466072291841412861288516914472168090388096419737654884109599498783666101176941228364171080991550625301158170433832040404967589048438616962117215694992499357824095007364664275364387621749200734655594684777716853976532655915942037358303037157334647655433195811452366126548502804087019566986220509138690549500686036870379961039469169205642917752641096740262582898139953613281 (11489^1) :=
  verify (a:=2) (k:=2156) (u:=167389139557609507497157578744666986774980123275925589980438753158445037151842154709955150689373255399408732562962283711761223271810766048968490908599151665308198369390860881177563055187218294308441686427154174326385755733497292783039074833991529048513988863234012895439517964763289638968045555942530312076666249662005388925408583134182030854805394660792506361279298715620437169475428408358422732608128875342781535287644296974884646415182076826458013637824378007567400008972438174495108533316152068964077210946636829719950763305275645659195419159552026076288124488971326148499772588181727128571498969679627797175414163958121623601834842805508228347) 1 p11489 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem allL : Forces (M 929) 2270806142765568948513276750432615760914996046699275559857340203094608793354764137973918742780109535703856273392056249715088747887176298556661768650195047839875455595179687704466074323079300895952229047204757285059 := by
  have h := (join (join (join (join (join (join (join (join (join wM929_0 wM929_1) wM929_2) wM929_3) wM929_4) wM929_5) wM929_6) wM929_7) wM929_8) wM929_9)
  exact h
theorem prime929 : Pr ((5^929-1)/4) :=
  finish p929 (by decide +kernel) allL (by decide +kernel) (mod5 (by decide +kernel))
#print axioms prime929
end VerifiedTen
