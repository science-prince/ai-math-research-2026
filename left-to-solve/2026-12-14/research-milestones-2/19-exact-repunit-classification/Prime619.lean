import Sieve
open F22 R19
namespace Checked619
set_option exponentiation.threshold 3000
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem w17_0 : Forces 17 (2^4) :=
  verify (a:=3) (k:=5) (u:=16) 4 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p17 : Pr 17 := rootcheck (by decide +kernel) w17_0 (by decide +kernel)
theorem w103_0 : Forces 103 (17^1) :=
  verify (a:=2) (k:=7) (u:=64) 1 p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p103 : Pr 103 := rootcheck (by decide +kernel) w103_0 (by decide +kernel)
theorem w619_0 : Forces 619 (103^1) :=
  verify (a:=2) (k:=10) (u:=64) 1 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p619 : Pr 619 := rootcheck (by decide +kernel) w619_0 (by decide +kernel)
theorem w3709_0 : Forces 3709 (103^1) :=
  verify (a:=2) (k:=12) (u:=60) 1 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3709 : Pr 3709 := rootcheck (by decide +kernel) w3709_0 (by decide +kernel)
theorem wN_0 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (3709^1) :=
  verify (a:=2) (k:=1436) (u:=136027786168824152860791884529695508688359783050111510733893709239098204726770851505244381225901957620622390222155788114539693028471008581477528565926704887618849637417005485502855355996086459115195496848824348703368695233758574875659395777743272651535045765148027188719363712523205900193828575627555740520399933468851499863063840725699012756670145074104894843677996490567709726882375032979309905750602789347290734734373215961295400) 1 p3709 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w28429_0 : Forces 28429 (103^1) :=
  verify (a:=2) (k:=15) (u:=6823) 1 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w5_0 : Forces 5 (2^2) :=
  verify (a:=2) (k:=3) (u:=4) 2 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p5 : Pr 5 := rootcheck (by decide +kernel) w5_0 (by decide +kernel)
theorem w11_0 : Forces 11 (5^1) :=
  verify (a:=2) (k:=4) (u:=4) 1 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p11 : Pr 11 := rootcheck (by decide +kernel) w11_0 (by decide +kernel)
theorem w23_0 : Forces 23 (11^1) :=
  verify (a:=2) (k:=5) (u:=4) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p23 : Pr 23 := rootcheck (by decide +kernel) w23_0 (by decide +kernel)
theorem w28429_1 : Forces 28429 (23^1) :=
  verify (a:=2) (k:=15) (u:=8026) 1 p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p28429 : Pr 28429 := rootcheck (by decide +kernel) (join w28429_0 w28429_1) (by decide +kernel)
theorem wN_1 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (28429^1) :=
  verify (a:=2) (k:=1436) (u:=169535004165853466591661790502754456485367339825556586289210445116971758424318101909410507393511301032052741276496473953132568309694757721166871524891177519608069329854426113142064646083302675143383443961963254585700444801768007158629544116077438239335650100664039622339500236514171074293289706608025544764782687862698515732673827398348751767222330050715140643046780271880690069337107277808063952050203243788739272425545913232517458) 1 p28429 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w9661_0 : Forces 9661 (23^1) :=
  verify (a:=2) (k:=14) (u:=4420) 1 p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w3_0 : Forces 3 (2^1) :=
  verify (a:=2) (k:=2) (u:=2) 1 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p3 : Pr 3 := rootcheck (by decide +kernel) w3_0 (by decide +kernel)
theorem w7_0 : Forces 7 (3^1) :=
  verify (a:=2) (k:=3) (u:=4) 1 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p7 : Pr 7 := rootcheck (by decide +kernel) w7_0 (by decide +kernel)
theorem w9661_1 : Forces 9661 (7^1) :=
  verify (a:=2) (k:=14) (u:=8274) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p9661 : Pr 9661 := rootcheck (by decide +kernel) (join w9661_0 w9661_1) (by decide +kernel)
theorem w11071507_0 : Forces 11071507 (9661^1) :=
  verify (a:=2) (k:=24) (u:=1379138) 1 p9661 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p11071507 : Pr 11071507 := rootcheck (by decide +kernel) w11071507_0 (by decide +kernel)
theorem w18799418887_0 : Forces 18799418887 (11071507^1) :=
  verify (a:=2) (k:=35) (u:=7602568077) 1 p11071507 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p18799418887 : Pr 18799418887 := rootcheck (by decide +kernel) w18799418887_0 (by decide +kernel)
theorem w58616588089667_0 : Forces 58616588089667 (18799418887^1) :=
  verify (a:=2) (k:=46) (u:=22901690831251) 1 p18799418887 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p58616588089667 : Pr 58616588089667 := rootcheck (by decide +kernel) w58616588089667_0 (by decide +kernel)
theorem w18991774541052109_0 : Forces 18991774541052109 (58616588089667^1) :=
  verify (a:=2) (k:=55) (u:=10055888988284647) 1 p58616588089667 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p18991774541052109 : Pr 18991774541052109 := rootcheck (by decide +kernel) w18991774541052109_0 (by decide +kernel)
theorem w25297043688681409189_0 : Forces 25297043688681409189 (18991774541052109^1) :=
  verify (a:=2) (k:=65) (u:=11597190019290917818) 1 p18991774541052109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p25297043688681409189 : Pr 25297043688681409189 := rootcheck (by decide +kernel) w25297043688681409189_0 (by decide +kernel)
theorem w59117897713198738371603984809_0 : Forces 59117897713198738371603984809 (25297043688681409189^1) :=
  verify (a:=2) (k:=96) (u:=58674289370531432450200952279) 1 p25297043688681409189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p59117897713198738371603984809 : Pr 59117897713198738371603984809 := rootcheck (by decide +kernel) w59117897713198738371603984809_0 (by decide +kernel)
theorem wN_2 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (59117897713198738371603984809^1) :=
  verify (a:=2) (k:=1436) (u:=541391464166005552962541198307274692336529638977802067464821584355900535856507853739487272371913023413458788801092795282345634607359250707862713141659970879019452941896184990211324956312182237617883790742586316026947642431508864832897447029306603766794346917641569970740840404327648016174911245082450445958036793079924244061804285630526442287295490143522159518991576988016690530311095478767836607075321225017429931517095132914613211) 1 p59117897713198738371603984809 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w13_0 : Forces 13 (2^2) :=
  verify (a:=2) (k:=4) (u:=12) 2 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p13 : Pr 13 := rootcheck (by decide +kernel) w13_0 (by decide +kernel)
theorem w53_0 : Forces 53 (13^1) :=
  verify (a:=2) (k:=6) (u:=16) 1 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p53 : Pr 53 := rootcheck (by decide +kernel) w53_0 (by decide +kernel)
theorem w743_0 : Forces 743 (53^1) :=
  verify (a:=2) (k:=10) (u:=38) 1 p53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p743 : Pr 743 := rootcheck (by decide +kernel) w743_0 (by decide +kernel)
theorem w1487_0 : Forces 1487 (743^1) :=
  verify (a:=2) (k:=11) (u:=4) 1 p743 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1487 : Pr 1487 := rootcheck (by decide +kernel) w1487_0 (by decide +kernel)
theorem w101117_0 : Forces 101117 (1487^1) :=
  verify (a:=2) (k:=17) (u:=58194) 1 p1487 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p101117 : Pr 101117 := rootcheck (by decide +kernel) w101117_0 (by decide +kernel)
theorem w10468643011_0 : Forces 10468643011 (101117^1) :=
  verify (a:=2) (k:=34) (u:=6840557236) 1 p101117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w29_0 : Forces 29 (7^1) :=
  verify (a:=2) (k:=5) (u:=16) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p29 : Pr 29 := rootcheck (by decide +kernel) w29_0 (by decide +kernel)
theorem w10468643011_1 : Forces 10468643011 (29^1) :=
  verify (a:=2) (k:=34) (u:=9566646250) 1 p29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p10468643011 : Pr 10468643011 := rootcheck (by decide +kernel) (join w10468643011_0 w10468643011_1) (by decide +kernel)
theorem w14991096791753_0 : Forces 14991096791753 (10468643011^1) :=
  verify (a:=2) (k:=44) (u:=446098231106) 1 p10468643011 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p14991096791753 : Pr 14991096791753 := rootcheck (by decide +kernel) w14991096791753_0 (by decide +kernel)
theorem w1887439050468869713_0 : Forces 1887439050468869713 (14991096791753^1) :=
  verify (a:=2) (k:=61) (u:=1711808667908482218) 1 p14991096791753 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1887439050468869713 : Pr 1887439050468869713 := rootcheck (by decide +kernel) w1887439050468869713_0 (by decide +kernel)
theorem w191975512798309556522192051165603_0 : Forces 191975512798309556522192051165603 (1887439050468869713^1) :=
  verify (a:=2) (k:=108) (u:=59127724519917885260158161106785) 1 p1887439050468869713 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p191975512798309556522192051165603 : Pr 191975512798309556522192051165603 := rootcheck (by decide +kernel) w191975512798309556522192051165603_0 (by decide +kernel)
theorem w39546955636451768643571562540114219_0 : Forces 39546955636451768643571562540114219 (191975512798309556522192051165603^1) :=
  verify (a:=2) (k:=115) (u:=37102995944241105216410243172900646) 1 p191975512798309556522192051165603 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p39546955636451768643571562540114219 : Pr 39546955636451768643571562540114219 := rootcheck (by decide +kernel) w39546955636451768643571562540114219_0 (by decide +kernel)
theorem wN_3 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (39546955636451768643571562540114219^1) :=
  verify (a:=2) (k:=1436) (u:=1115740147767443491982335868412532896555427309552381821261466324921985098009217331998267835877035038806197287130887841582781068125034967848882056674999999442040892573878437185602117058927162122210971571026010926555912485957621853390657235197918643776482477757537704276320293060565834424608386483273717563112125276358097871287999709803100991138475019942313600360849844355455342380540673453714577696529235546964640206344719997168780734) 1 p39546955636451768643571562540114219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1487527_0 : Forces 1487527 (103^1) :=
  verify (a:=2) (k:=21) (u:=728728) 1 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w41_0 : Forces 41 (2^3) :=
  verify (a:=3) (k:=6) (u:=40) 3 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p41 : Pr 41 := rootcheck (by decide +kernel) w41_0 (by decide +kernel)
theorem w83_0 : Forces 83 (41^1) :=
  verify (a:=2) (k:=7) (u:=4) 1 p41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p83 : Pr 83 := rootcheck (by decide +kernel) w83_0 (by decide +kernel)
theorem w1487527_1 : Forces 1487527 (83^1) :=
  verify (a:=2) (k:=21) (u:=950209) 1 p83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1487527 : Pr 1487527 := rootcheck (by decide +kernel) (join w1487527_0 w1487527_1) (by decide +kernel)
theorem wN_4 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (1487527^1) :=
  verify (a:=2) (k:=1436) (u:=725777251486587290803157640017092870606059756020214631439437819039332553891600532918489287270808091555513800368945712681662124713789420059904010396093078866227678269903146330642085460467922206166038937180634536359866349087563394056716819877458570632310780433305992129349344431500335349279147474860952307234734206747315813114826596214807155246349193065291012241064046106613615074803828812050618184037625550760290842830851440805897217) 1 p1487527 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w4527469_0 : Forces 4527469 (103^1) :=
  verify (a:=2) (k:=23) (u:=2229179) 1 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w37_0 : Forces 37 (3^2) :=
  verify (a:=2) (k:=6) (u:=26) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p37 : Pr 37 := rootcheck (by decide +kernel) w37_0 (by decide +kernel)
theorem w4527469_1 : Forces 4527469 (37^1) :=
  verify (a:=2) (k:=23) (u:=680341) 1 p37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p4527469 : Pr 4527469 := rootcheck (by decide +kernel) (join w4527469_0 w4527469_1) (by decide +kernel)
theorem wN_5 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (4527469^1) :=
  verify (a:=2) (k:=1436) (u:=579724997095388688269377615515021881163778421588610938005835292807739383931863532987004834633535275544356082653128733821196569446978420068306546767274588016039270814607622884138829721303614815304553299395892771899354567488020154356195135531329239225716664711007827864654015842473163988376746323532168700200399146481025219136045673040556888734835590727080074381663325920068304451817955370896664726231788580927738822131336872166499979) 1 p4527469 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1289_0 : Forces 1289 (23^1) :=
  verify (a:=2) (k:=11) (u:=444) 1 p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1289_1 : Forces 1289 (2^3) :=
  verify (a:=3) (k:=11) (u:=1288) 3 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1289 : Pr 1289 := rootcheck (by decide +kernel) (join w1289_0 w1289_1) (by decide +kernel)
theorem w2579_0 : Forces 2579 (1289^1) :=
  verify (a:=2) (k:=12) (u:=4) 1 p1289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p2579 : Pr 2579 := rootcheck (by decide +kernel) w2579_0 (by decide +kernel)
theorem w642310267_0 : Forces 642310267 (2579^1) :=
  verify (a:=2) (k:=30) (u:=266761232) 1 p2579 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w642310267_1 : Forces 642310267 (103^1) :=
  verify (a:=2) (k:=30) (u:=539371433) 1 p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p642310267 : Pr 642310267 := rootcheck (by decide +kernel) (join w642310267_0 w642310267_1) (by decide +kernel)
theorem wN_6 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (642310267^1) :=
  verify (a:=2) (k:=1436) (u:=665110968599741891112941137460769548042705615079720255171936695702660330996544760838377154504101653698023304548630772162389512971009046807677583391001316740347750164476318041030573592928787883651594655054025383805081781532374831609260536114167816300359772023733421441071404346701467187856327055586575192963160595092262369254645078238703787796061112546220738082843319066489716258496350618752641614136497779521805643650369707735964391) 1 p642310267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w421_0 : Forces 421 (7^1) :=
  verify (a:=2) (k:=9) (u:=370) 1 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w421_1 : Forces 421 (5^1) :=
  verify (a:=2) (k:=9) (u:=279) 1 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p421 : Pr 421 := rootcheck (by decide +kernel) (join w421_0 w421_1) (by decide +kernel)
theorem w53047_0 : Forces 53047 (421^1) :=
  verify (a:=2) (k:=16) (u:=41258) 1 p421 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p53047 : Pr 53047 := rootcheck (by decide +kernel) w53047_0 (by decide +kernel)
theorem w954847_0 : Forces 954847 (53047^1) :=
  verify (a:=2) (k:=20) (u:=262144) 1 p53047 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p954847 : Pr 954847 := rootcheck (by decide +kernel) w954847_0 (by decide +kernel)
theorem w24193913287_0 : Forces 24193913287 (954847^1) :=
  verify (a:=2) (k:=35) (u:=23007105919) 1 p954847 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p24193913287 : Pr 24193913287 := rootcheck (by decide +kernel) w24193913287_0 (by decide +kernel)
theorem wN_7 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (24193913287^1) :=
  verify (a:=2) (k:=1436) (u:=78512650051759462464358539101026981587523499841413350597450800996420633212279613207825983060755211347544479432301521410455658347532973266029550154582185046723637432373617914927622861000426712700833293359129579325202559282914748340390874746560748379004362159363720433125464272373740142652712753546508840779997935696502060861262331014893896152060447651111196809985101934859561564665861648880804322909521438967119597364470664699301886) 1 p24193913287 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w397_0 : Forces 397 (11^1) :=
  verify (a:=2) (k:=9) (u:=290) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w397_1 : Forces 397 (3^2) :=
  verify (a:=3) (k:=9) (u:=34) 2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p397 : Pr 397 := rootcheck (by decide +kernel) (join w397_0 w397_1) (by decide +kernel)
theorem w13499_0 : Forces 13499 (397^1) :=
  verify (a:=2) (k:=14) (u:=2361) 1 p397 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p13499 : Pr 13499 := rootcheck (by decide +kernel) w13499_0 (by decide +kernel)
theorem w330545029709161_0 : Forces 330545029709161 (13499^1) :=
  verify (a:=2) (k:=49) (u:=157220339326550) 1 p13499 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1123_0 : Forces 1123 (17^1) :=
  verify (a:=2) (k:=11) (u:=613) 1 p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1123_1 : Forces 1123 (11^1) :=
  verify (a:=2) (k:=11) (u:=848) 1 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1123 : Pr 1123 := rootcheck (by decide +kernel) (join w1123_0 w1123_1) (by decide +kernel)
theorem w13477_0 : Forces 13477 (1123^1) :=
  verify (a:=2) (k:=14) (u:=4096) 1 p1123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p13477 : Pr 13477 := rootcheck (by decide +kernel) w13477_0 (by decide +kernel)
theorem w330545029709161_1 : Forces 330545029709161 (13477^1) :=
  verify (a:=2) (k:=49) (u:=218313525656890) 1 p13477 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p330545029709161 : Pr 330545029709161 := rootcheck (by decide +kernel) (join w330545029709161_0 w330545029709161_1) (by decide +kernel)
theorem wN_8 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (330545029709161^1) :=
  verify (a:=2) (k:=1436) (u:=287551839223469899676034050882337535099840764383248138090035667304932606201182369351589822585717865325081072044000736740938247890592465952305375378860304646128924871341194804435518136629304567076467117428640224460499071917916951719707550912861871827142304923933914830491789744933390894115903462327004569804205279578683532791575759780740733112616414360665867723521526225416446109030583814201600527248077143704320934439391571682364939) 1 p330545029709161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w151_0 : Forces 151 (5^2) :=
  verify (a:=3) (k:=8) (u:=59) 2 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p151 : Pr 151 := rootcheck (by decide +kernel) w151_0 (by decide +kernel)
theorem w1114381_0 : Forces 1114381 (151^1) :=
  verify (a:=2) (k:=21) (u:=564429) 1 p151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w1114381_1 : Forces 1114381 (41^1) :=
  verify (a:=2) (k:=21) (u:=90131) 1 p41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1114381 : Pr 1114381 := rootcheck (by decide +kernel) (join w1114381_0 w1114381_1) (by decide +kernel)
theorem w422879580647947_0 : Forces 422879580647947 (1114381^1) :=
  verify (a:=2) (k:=49) (u:=4961740009803) 1 p1114381 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w137_0 : Forces 137 (17^1) :=
  verify (a:=2) (k:=8) (u:=119) 1 p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p137 : Pr 137 := rootcheck (by decide +kernel) w137_0 (by decide +kernel)
theorem w204679_0 : Forces 204679 (137^1) :=
  verify (a:=2) (k:=18) (u:=57233) 1 p137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w204679_1 : Forces 204679 (83^1) :=
  verify (a:=2) (k:=18) (u:=72683) 1 p83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p204679 : Pr 204679 := rootcheck (by decide +kernel) (join w204679_0 w204679_1) (by decide +kernel)
theorem w422879580647947_1 : Forces 422879580647947 (204679^1) :=
  verify (a:=2) (k:=49) (u:=74937587740415) 1 p204679 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p422879580647947 : Pr 422879580647947 := rootcheck (by decide +kernel) (join w422879580647947_0 w422879580647947_1) (by decide +kernel)
theorem wN_9 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (422879580647947^1) :=
  verify (a:=2) (k:=1436) (u:=303179633538587241030234626229174005985049008908172442167429258412715617571245321081408631184219215381703809539930640461677585042417395049799723176968626964015672415809806242467510067738851899747946265367845515109575406672978829217514934880144235419824625088505130954302696433014058238075126036995358053130290379504398002337028320699347546758422441109253509403184852631550725293887913887401814631636902966746493177171844774033842010) 1 p422879580647947 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w811_0 : Forces 811 (3^4) :=
  verify (a:=3) (k:=10) (u:=680) 4 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p811 : Pr 811 := rootcheck (by decide +kernel) w811_0 (by decide +kernel)
theorem w9733_0 : Forces 9733 (811^1) :=
  verify (a:=2) (k:=14) (u:=4096) 1 p811 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p9733 : Pr 9733 := rootcheck (by decide +kernel) w9733_0 (by decide +kernel)
theorem w38933_0 : Forces 38933 (9733^1) :=
  verify (a:=2) (k:=16) (u:=16) 1 p9733 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p38933 : Pr 38933 := rootcheck (by decide +kernel) w38933_0 (by decide +kernel)
theorem w545063_0 : Forces 545063 (38933^1) :=
  verify (a:=2) (k:=20) (u:=16384) 1 p38933 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p545063 : Pr 545063 := rootcheck (by decide +kernel) w545063_0 (by decide +kernel)
theorem w1090127_0 : Forces 1090127 (545063^1) :=
  verify (a:=2) (k:=21) (u:=4) 1 p545063 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1090127 : Pr 1090127 := rootcheck (by decide +kernel) w1090127_0 (by decide +kernel)
theorem w1227923413309_0 : Forces 1227923413309 (1090127^1) :=
  verify (a:=2) (k:=41) (u:=40125047580) 1 p1090127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w233_0 : Forces 233 (29^1) :=
  verify (a:=2) (k:=8) (u:=23) 1 p29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p233 : Pr 233 := rootcheck (by decide +kernel) w233_0 (by decide +kernel)
theorem w467_0 : Forces 467 (233^1) :=
  verify (a:=2) (k:=9) (u:=4) 1 p233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p467 : Pr 467 := rootcheck (by decide +kernel) w467_0 (by decide +kernel)
theorem w1227923413309_1 : Forces 1227923413309 (467^1) :=
  verify (a:=2) (k:=41) (u:=1090581887101) 1 p467 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1227923413309 : Pr 1227923413309 := rootcheck (by decide +kernel) (join w1227923413309_0 w1227923413309_1) (by decide +kernel)
theorem w1517713338849924001_0 : Forces 1517713338849924001 (1227923413309^1) :=
  verify (a:=2) (k:=61) (u:=831378302995948818) 1 p1227923413309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem p1517713338849924001 : Pr 1517713338849924001 := rootcheck (by decide +kernel) w1517713338849924001_0 (by decide +kernel)
theorem wN_10 : Forces 1149139339972917612905859963756803959098341443304966913142347324923898626737719076860276030395228900386874376453787094334535897724625161448243286016083472616301829493727589186752415411518815513513188653607789335439056683481774870999044049378038610542097905774057044077931436914036888020005064547897035207825993485927279302571673236827045083340815370132092682949566420825990422295705880874452974385602210816159640671685338020324707031 (1517713338849924001^1) :=
  verify (a:=2) (k:=1436) (u:=26174256150590164057252122272644064055693577373799725570200476282684072906723438132940647768715640281093323556099860734327814158098192431149554957311029216047926515572495026951810675708163629198026723118783960255188634988758042436550588041029818896112301833396381185009365204087230406430487039373817275274954298510072538412981586177934807996440439916619967593810812509574519033342459778930331155556142403987274733768557993253749486) 1 p1517713338849924001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem allL : Forces (M 619) 5473421315348550982436441066124582726325969718719320166231672729377294611738235169417511192362613864226231474242537990456910256385780861645857986232879 := by
  have h := (join (join (join (join (join (join (join (join (join (join wN_0 wN_1) wN_2) wN_3) wN_4) wN_5) wN_6) wN_7) wN_8) wN_9) wN_10)
  exact h
theorem prime619 : Pr ((5^619-1)/4) :=
  finish p619 (by decide +kernel) allL (by decide +kernel) (mod5 (by decide +kernel))
#print axioms prime619
end Checked619
set_option exponentiation.threshold 1000

theorem Checked619.prime619_divisors : ∀ d : Nat, d ∣ ((5^619-1)/4) → d = 1 ∨ d = ((5^619-1)/4) := by
  intro d hd
  have hn := Checked619.prime619.1
  by_cases e : d=1
  · exact Or.inl e
  have pos : 0<d := by
    by_cases h : d=0
    · rw [h] at hd; simp at hd
    · omega
  exact Or.inr (R19.primeDivisor Checked619.prime619 hd (by omega))
#print axioms Checked619.prime619_divisors
