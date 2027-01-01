import Frobenius
import CompactTail
namespace CubicResultantCatalogue
open CubicFrobenius CubicForbiddenGroupBit CubicCompactTail
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
def residues17 : List Nat := [2,3,5,12,14,15]
theorem checked17 : readyCompact 17 (.listed residues17)=true :=
  ready_by_resultant 17 residues17 (by norm_num) (by decide +kernel)
def ready17 : CheckedMark := ⟨17,.listed residues17,checked17⟩
#print axioms checked17
def residues97 : List Nat := [5,8,9,11,12,22,27,28,31,32,33,39,40,42,43,48,49,54,55,57,58,64,65,66,69,70,75,85,86,88,89,92]
theorem checked97 : readyCompact 97 (.listed residues97)=true :=
  ready_by_resultant 97 residues97 (by norm_num) (by decide +kernel)
def ready97 : CheckedMark := ⟨97,.listed residues97,checked97⟩
#print axioms checked97
def residues101 : List Nat := [4,10,14,18,26,29,30,31,45,47,54,56,67,69,71,83,84,90,91,96]
theorem checked101 : readyCompact 101 (.listed residues101)=true :=
  ready_by_resultant 101 residues101 (by norm_num) (by decide +kernel)
def ready101 : CheckedMark := ⟨101,.listed residues101,checked101⟩
#print axioms checked101
def residues109 : List Nat := [10,20,22,29,31,33,34,38,42,46,48,50,51,52,57,58,61,63,67,76,78,80,83,87,88,89,92,99]
theorem checked109 : readyCompact 109 (.listed residues109)=true :=
  ready_by_resultant 109 residues109 (by norm_num) (by decide +kernel)
def ready109 : CheckedMark := ⟨109,.listed residues109,checked109⟩
#print axioms checked109
def residues113 : List Nat := [5,9,10,11,15,17,19,20,22,23,32,38,39,40,44,46,47,55,56,57,58,66,67,69,73,74,75,81,90,91,93,94,96,98,102,103,104,108]
theorem checked113 : readyCompact 113 (.listed residues113)=true :=
  ready_by_resultant 113 residues113 (by norm_num) (by decide +kernel)
def ready113 : CheckedMark := ⟨113,.listed residues113,checked113⟩
#print axioms checked113
def residues151 : List Nat := [2,5,11,19,20,37,50,61,90,93,147,150]
theorem checked151 : readyCompact 151 (.listed residues151)=true :=
  ready_by_resultant 151 residues151 (by norm_num) (by decide +kernel)
def ready151 : CheckedMark := ⟨151,.listed residues151,checked151⟩
#print axioms checked151
def residues163 : List Nat := [4,14,18,25,34,36,49,72,74,127,135,140,159,162]
theorem checked163 : readyCompact 163 (.listed residues163)=true :=
  ready_by_resultant 163 residues163 (by norm_num) (by decide +kernel)
def ready163 : CheckedMark := ⟨163,.listed residues163,checked163⟩
#print axioms checked163
def residues193 : List Nat := [1,5,10,12,19,36,39,41,47,54,55,59,64,68,76,82,87,88,90,92,103,111,125,128,131,136,138,146,170,173,174,181,188]
theorem checked193 : readyCompact 193 (.listed residues193)=true :=
  ready_by_resultant 193 residues193 (by norm_num) (by decide +kernel)
def ready193 : CheckedMark := ⟨193,.listed residues193,checked193⟩
#print axioms checked193
def residues241 : List Nat := [20,21,23,25,33,35,41,42,44,49,56,73,81,87,89,93,96,97,98,99,104,105,118,123,131,136,137,140,143,145,160,161,163,168,172,179,185,192,197,203,207,216,220,221,231]
theorem checked241 : readyCompact 241 (.listed residues241)=true :=
  ready_by_resultant 241 residues241 (by norm_num) (by decide +kernel)
def ready241 : CheckedMark := ⟨241,.listed residues241,checked241⟩
#print axioms checked241
def residues251 : List Nat := [212]
theorem checked251 : readyCompact 251 (.listed residues251)=true :=
  ready_by_resultant 251 residues251 (by norm_num) (by decide +kernel)
def ready251 : CheckedMark := ⟨251,.listed residues251,checked251⟩
#print axioms checked251
def residues257 : List Nat := [7,36,42,50,62,66,70,85,94,95,100,110,112,125,127,135,145,208,215,221,231,241,255,256]
theorem checked257 : readyCompact 257 (.listed residues257)=true :=
  ready_by_resultant 257 residues257 (by norm_num) (by decide +kernel)
def ready257 : CheckedMark := ⟨257,.listed residues257,checked257⟩
#print axioms checked257
def residues271 : List Nat := [3,42,52,53,62,116,131,134,140,154,155,166,172,183,185,193,194,198,201,203,215,218,243,261,268]
theorem checked271 : readyCompact 271 (.listed residues271)=true :=
  ready_by_resultant 271 residues271 (by norm_num) (by decide +kernel)
def ready271 : CheckedMark := ⟨271,.listed residues271,checked271⟩
#print axioms checked271
def residues337 : List Nat := [5,11,16,42,63,67,78,83,88,109,112,113,115,128,144,150,156,160,165,176,177,180,184,188,198,209,222,224,225,228,253,257,263,270,273,275,276,284,287,294,295,299,300,312,321,326,333]
theorem checked337 : readyCompact 337 (.listed residues337)=true :=
  ready_by_resultant 337 residues337 (by norm_num) (by decide +kernel)
def ready337 : CheckedMark := ⟨337,.listed residues337,checked337⟩
#print axioms checked337
def residues353 : List Nat := [7,222,323,337,343]
theorem checked353 : readyCompact 353 (.listed residues353)=true :=
  ready_by_resultant 353 residues353 (by norm_num) (by decide +kernel)
def ready353 : CheckedMark := ⟨353,.listed residues353,checked353⟩
#print axioms checked353
def residues379 : List Nat := [9,15,72,97,106,128,165,175,176,177,190,203,213,222,229,236,251,273,284,292,297,306,311,320,349,368]
theorem checked379 : readyCompact 379 (.listed residues379)=true :=
  ready_by_resultant 379 residues379 (by norm_num) (by decide +kernel)
def ready379 : CheckedMark := ⟨379,.listed residues379,checked379⟩
#print axioms checked379
def residues401 : List Nat := [44,57,61,74,76,79,80,81,97,123,129,135,158,182,187,212,232,268,321,327,345,379]
theorem checked401 : readyCompact 401 (.listed residues401)=true :=
  ready_by_resultant 401 residues401 (by norm_num) (by decide +kernel)
def ready401 : CheckedMark := ⟨401,.listed residues401,checked401⟩
#print axioms checked401
def residues433 : List Nat := [2,34,39,49,65,68,72,79,85,89,91,96,101,108,140,145,148,167,190,205,209,217,220,221,228,241,253,278,279,294,307,357,361,384,394,411,423,424]
theorem checked433 : readyCompact 433 (.listed residues433)=true :=
  ready_by_resultant 433 residues433 (by norm_num) (by decide +kernel)
def ready433 : CheckedMark := ⟨433,.listed residues433,checked433⟩
#print axioms checked433
def residues449 : List Nat := [7,8,26,34,40,44,47,65,79,99,111,116,122,131,133,137,141,144,146,171,173,187,199,223,245,248,250,298,307,316,326,332,342,346,356,375,376,380,381,384,400,418,441]
theorem checked449 : readyCompact 449 (.listed residues449)=true :=
  ready_by_resultant 449 residues449 (by norm_num) (by decide +kernel)
def ready449 : CheckedMark := ⟨449,.listed residues449,checked449⟩
#print axioms checked449
def residues487 : List Nat := [54,93,106,200,203,264,284]
theorem checked487 : readyCompact 487 (.listed residues487)=true :=
  ready_by_resultant 487 residues487 (by norm_num) (by decide +kernel)
def ready487 : CheckedMark := ⟨487,.listed residues487,checked487⟩
#print axioms checked487
def residues541 : List Nat := [2,8,50,62,106,185,189,213,292,333,428,435,439,469,472,491,539]
theorem checked541 : readyCompact 541 (.listed residues541)=true :=
  ready_by_resultant 541 residues541 (by norm_num) (by decide +kernel)
def ready541 : CheckedMark := ⟨541,.listed residues541,checked541⟩
#print axioms checked541
def residues577 : List Nat := [22,29,31,36,63,64,66,69,71,95,97,118,128,131,134,136,147,171,173,186,205,213,228,254,258,268,270,282,285,296,312,316,323,331,340,349,351,355,364,392,395,396,401,406,407,408,440,441,444,449,463,480,506,508,514,532,540,541,546,576]
theorem checked577 : readyCompact 577 (.listed residues577)=true :=
  ready_by_resultant 577 residues577 (by norm_num) (by decide +kernel)
def ready577 : CheckedMark := ⟨577,.listed residues577,checked577⟩
#print axioms checked577
def residues593 : List Nat := [123]
theorem checked593 : readyCompact 593 (.listed residues593)=true :=
  ready_by_resultant 593 residues593 (by norm_num) (by decide +kernel)
def ready593 : CheckedMark := ⟨593,.listed residues593,checked593⟩
#print axioms checked593
def residues601 : List Nat := [1,21,39,74,84,133,141,146,148,151,155,204,269,278,286,310,332,369,383,394,417,436,501,564,565,571]
theorem checked601 : readyCompact 601 (.listed residues601)=true :=
  ready_by_resultant 601 residues601 (by norm_num) (by decide +kernel)
def ready601 : CheckedMark := ⟨601,.listed residues601,checked601⟩
#print axioms checked601
def residues641 : List Nat := [41,57,117,131,144,218,224,236,272,307,335,343,368,388,392,397,424,442,477,481,483,494,518,533,542,598,608,634]
theorem checked641 : readyCompact 641 (.listed residues641)=true :=
  ready_by_resultant 641 residues641 (by norm_num) (by decide +kernel)
def ready641 : CheckedMark := ⟨641,.listed residues641,checked641⟩
#print axioms checked641
def residues673 : List Nat := [7,23,48,77,78,80,81,87,102,115,126,138,156,160,189,191,200,218,219,221,229,253,256,269,270,272,281,311,312,314,322,344,351,361,381,383,400,401,423,444,449,454,459,467,468,471,473,474,482,487,493,497,503,513,515,524,526,555,566,567,571,589,592,593,619,625,632,636,646,650,672]
theorem checked673 : readyCompact 673 (.listed residues673)=true :=
  ready_by_resultant 673 residues673 (by norm_num) (by decide +kernel)
def ready673 : CheckedMark := ⟨673,.listed residues673,checked673⟩
#print axioms checked673
def residues701 : List Nat := [26,35,75,78,108,119,135,155,159,184,296,378,460,483,520,521,542,566,583,593,597,610,623,645,666,675]
theorem checked701 : readyCompact 701 (.listed residues701)=true :=
  ready_by_resultant 701 residues701 (by norm_num) (by decide +kernel)
def ready701 : CheckedMark := ⟨701,.listed residues701,checked701⟩
#print axioms checked701
def residues751 : List Nat := [88]
theorem checked751 : readyCompact 751 (.listed residues751)=true :=
  ready_by_resultant 751 residues751 (by norm_num) (by decide +kernel)
def ready751 : CheckedMark := ⟨751,.listed residues751,checked751⟩
#print axioms checked751
def residues757 : List Nat := [96,105,119,127,130,131,181,223,243,289,311,318,521,609,611,640,641,683,694,718]
theorem checked757 : readyCompact 757 (.listed residues757)=true :=
  ready_by_resultant 757 residues757 (by norm_num) (by decide +kernel)
def ready757 : CheckedMark := ⟨757,.listed residues757,checked757⟩
#print axioms checked757
def residues769 : List Nat := [25,256,365,419,528,613,674,676,737]
theorem checked769 : readyCompact 769 (.listed residues769)=true :=
  ready_by_resultant 769 residues769 (by norm_num) (by decide +kernel)
def ready769 : CheckedMark := ⟨769,.listed residues769,checked769⟩
#print axioms checked769
def residues811 : List Nat := [439,503,553,565,612]
theorem checked811 : readyCompact 811 (.listed residues811)=true :=
  ready_by_resultant 811 residues811 (by norm_num) (by decide +kernel)
def ready811 : CheckedMark := ⟨811,.listed residues811,checked811⟩
#print axioms checked811
def residues881 : List Nat := [388,394,726]
theorem checked881 : readyCompact 881 (.listed residues881)=true :=
  ready_by_resultant 881 residues881 (by norm_num) (by decide +kernel)
def ready881 : CheckedMark := ⟨881,.listed residues881,checked881⟩
#print axioms checked881
def residues929 : List Nat := [157,217,370,805,865]
theorem checked929 : readyCompact 929 (.listed residues929)=true :=
  ready_by_resultant 929 residues929 (by norm_num) (by decide +kernel)
def ready929 : CheckedMark := ⟨929,.listed residues929,checked929⟩
#print axioms checked929
def residues977 : List Nat := [801]
theorem checked977 : readyCompact 977 (.listed residues977)=true :=
  ready_by_resultant 977 residues977 (by norm_num) (by decide +kernel)
def ready977 : CheckedMark := ⟨977,.listed residues977,checked977⟩
#print axioms checked977
def residues1009 : List Nat := [29,30,42,45,102,146,163,175,237,271,283,286,293,307,347,392,422,429,435,475,558,600,629,715,915,921,947,954,964,996]
theorem checked1009 : readyCompact 1009 (.listed residues1009)=true :=
  ready_by_resultant 1009 residues1009 (by norm_num) (by decide +kernel)
def ready1009 : CheckedMark := ⟨1009,.listed residues1009,checked1009⟩
#print axioms checked1009
def residues1051 : List Nat := [31,58,68,69,70,146,158,176,223,247,310,350,380,435,441,444,560,609,662,700,711,742,791,874,960,1050]
theorem checked1051 : readyCompact 1051 (.listed residues1051)=true :=
  ready_by_resultant 1051 residues1051 (by norm_num) (by decide +kernel)
def ready1051 : CheckedMark := ⟨1051,.listed residues1051,checked1051⟩
#print axioms checked1051
def residues1153 : List Nat := [287,320,446,624,640,709,735,773,788,793,799,933,962,1049,1111,1149]
theorem checked1153 : readyCompact 1153 (.listed residues1153)=true :=
  ready_by_resultant 1153 residues1153 (by norm_num) (by decide +kernel)
def ready1153 : CheckedMark := ⟨1153,.listed residues1153,checked1153⟩
#print axioms checked1153
def residues1201 : List Nat := [26,32,59,112,127,190,228,230,275,540,654,684,721,850,858,860,1004,1031,1068,1151,1154]
theorem checked1201 : readyCompact 1201 (.listed residues1201)=true :=
  ready_by_resultant 1201 residues1201 (by norm_num) (by decide +kernel)
def ready1201 : CheckedMark := ⟨1201,.listed residues1201,checked1201⟩
#print axioms checked1201
def residues1217 : List Nat := [442]
theorem checked1217 : readyCompact 1217 (.listed residues1217)=true :=
  ready_by_resultant 1217 residues1217 (by norm_num) (by decide +kernel)
def ready1217 : CheckedMark := ⟨1217,.listed residues1217,checked1217⟩
#print axioms checked1217
def residues1249 : List Nat := [191,376,795,863,1002,1187]
theorem checked1249 : readyCompact 1249 (.listed residues1249)=true :=
  ready_by_resultant 1249 residues1249 (by norm_num) (by decide +kernel)
def ready1249 : CheckedMark := ⟨1249,.listed residues1249,checked1249⟩
#print axioms checked1249
def residues1297 : List Nat := [28,302,535,591,680,719,891,926,978,1001,1275]
theorem checked1297 : readyCompact 1297 (.listed residues1297)=true :=
  ready_by_resultant 1297 residues1297 (by norm_num) (by decide +kernel)
def ready1297 : CheckedMark := ⟨1297,.listed residues1297,checked1297⟩
#print axioms checked1297
def residues1301 : List Nat := [167,316,599,761,1147]
theorem checked1301 : readyCompact 1301 (.listed residues1301)=true :=
  ready_by_resultant 1301 residues1301 (by norm_num) (by decide +kernel)
def ready1301 : CheckedMark := ⟨1301,.listed residues1301,checked1301⟩
#print axioms checked1301
def residues1361 : List Nat := [356]
theorem checked1361 : readyCompact 1361 (.listed residues1361)=true :=
  ready_by_resultant 1361 residues1361 (by norm_num) (by decide +kernel)
def ready1361 : CheckedMark := ⟨1361,.listed residues1361,checked1361⟩
#print axioms checked1361
def residues1459 : List Nat := [1403]
theorem checked1459 : readyCompact 1459 (.listed residues1459)=true :=
  ready_by_resultant 1459 residues1459 (by norm_num) (by decide +kernel)
def ready1459 : CheckedMark := ⟨1459,.listed residues1459,checked1459⟩
#print axioms checked1459
def residues1553 : List Nat := [438]
theorem checked1553 : readyCompact 1553 (.listed residues1553)=true :=
  ready_by_resultant 1553 residues1553 (by norm_num) (by decide +kernel)
def ready1553 : CheckedMark := ⟨1553,.listed residues1553,checked1553⟩
#print axioms checked1553
def residues1601 : List Nat := [480,617,618,675,688,1431,1433,1501,1539]
theorem checked1601 : readyCompact 1601 (.listed residues1601)=true :=
  ready_by_resultant 1601 residues1601 (by norm_num) (by decide +kernel)
def ready1601 : CheckedMark := ⟨1601,.listed residues1601,checked1601⟩
#print axioms checked1601
def residues1621 : List Nat := [539,710,879,1062,1198,1253,1580]
theorem checked1621 : readyCompact 1621 (.listed residues1621)=true :=
  ready_by_resultant 1621 residues1621 (by norm_num) (by decide +kernel)
def ready1621 : CheckedMark := ⟨1621,.listed residues1621,checked1621⟩
#print axioms checked1621
def residues1697 : List Nat := [1662]
theorem checked1697 : readyCompact 1697 (.listed residues1697)=true :=
  ready_by_resultant 1697 residues1697 (by norm_num) (by decide +kernel)
def ready1697 : CheckedMark := ⟨1697,.listed residues1697,checked1697⟩
#print axioms checked1697
def residues1801 : List Nat := [31,98,226,466,496,571,979,1100,1344,1537,1779]
theorem checked1801 : readyCompact 1801 (.listed residues1801)=true :=
  ready_by_resultant 1801 residues1801 (by norm_num) (by decide +kernel)
def ready1801 : CheckedMark := ⟨1801,.listed residues1801,checked1801⟩
#print axioms checked1801
def residues1999 : List Nat := [683]
theorem checked1999 : readyCompact 1999 (.listed residues1999)=true :=
  ready_by_resultant 1999 residues1999 (by norm_num) (by decide +kernel)
def ready1999 : CheckedMark := ⟨1999,.listed residues1999,checked1999⟩
#print axioms checked1999
def residues2017 : List Nat := [99,131,133,185,186,193,348,354,370,374,421,478,489,538,596,630,643,647,684,785,815,847,852,857,886,890,898,953,989,1040,1066,1075,1087,1090,1092,1116,1117,1133,1156,1167,1175,1179,1183,1196,1251,1286,1458,1459,1527,1535,1592,1593,1630,1663,1664,1674,1685,1712,1730,1768,1771,1772,1781,1822,1824,1830,1831,1857,1875,1886,1927,1935,1939,2005,2008]
theorem checked2017 : readyCompact 2017 (.listed residues2017)=true :=
  ready_by_resultant 2017 residues2017 (by norm_num) (by decide +kernel)
def ready2017 : CheckedMark := ⟨2017,.listed residues2017,checked2017⟩
#print axioms checked2017
def residues2081 : List Nat := [59,97,194,246,877,1187,1642,1814,1824,1835,1870,2022]
theorem checked2081 : readyCompact 2081 (.listed residues2081)=true :=
  ready_by_resultant 2081 residues2081 (by norm_num) (by decide +kernel)
def ready2081 : CheckedMark := ⟨2081,.listed residues2081,checked2081⟩
#print axioms checked2081
def residues2113 : List Nat := [385,828]
theorem checked2113 : readyCompact 2113 (.listed residues2113)=true :=
  ready_by_resultant 2113 residues2113 (by norm_num) (by decide +kernel)
def ready2113 : CheckedMark := ⟨2113,.listed residues2113,checked2113⟩
#print axioms checked2113
def residues2129 : List Nat := [61]
theorem checked2129 : readyCompact 2129 (.listed residues2129)=true :=
  ready_by_resultant 2129 residues2129 (by norm_num) (by decide +kernel)
def ready2129 : CheckedMark := ⟨2129,.listed residues2129,checked2129⟩
#print axioms checked2129
def residues2161 : List Nat := [14,107,296,475,621,642,738,1115,1323,1563,1575,1783,2053]
theorem checked2161 : readyCompact 2161 (.listed residues2161)=true :=
  ready_by_resultant 2161 residues2161 (by norm_num) (by decide +kernel)
def ready2161 : CheckedMark := ⟨2161,.listed residues2161,checked2161⟩
#print axioms checked2161
def residues2251 : List Nat := [276,557,703,799,1636]
theorem checked2251 : readyCompact 2251 (.listed residues2251)=true :=
  ready_by_resultant 2251 residues2251 (by norm_num) (by decide +kernel)
def ready2251 : CheckedMark := ⟨2251,.listed residues2251,checked2251⟩
#print axioms checked2251
def residues2269 : List Nat := [2151]
theorem checked2269 : readyCompact 2269 (.listed residues2269)=true :=
  ready_by_resultant 2269 residues2269 (by norm_num) (by decide +kernel)
def ready2269 : CheckedMark := ⟨2269,.listed residues2269,checked2269⟩
#print axioms checked2269
def residues2273 : List Nat := [1602]
theorem checked2273 : readyCompact 2273 (.listed residues2273)=true :=
  ready_by_resultant 2273 residues2273 (by norm_num) (by decide +kernel)
def ready2273 : CheckedMark := ⟨2273,.listed residues2273,checked2273⟩
#print axioms checked2273
def residues2377 : List Nat := [1080]
theorem checked2377 : readyCompact 2377 (.listed residues2377)=true :=
  ready_by_resultant 2377 residues2377 (by norm_num) (by decide +kernel)
def ready2377 : CheckedMark := ⟨2377,.listed residues2377,checked2377⟩
#print axioms checked2377
def residues2593 : List Nat := [233,975,1238,1519,1532,1747,1756,2213]
theorem checked2593 : readyCompact 2593 (.listed residues2593)=true :=
  ready_by_resultant 2593 residues2593 (by norm_num) (by decide +kernel)
def ready2593 : CheckedMark := ⟨2593,.listed residues2593,checked2593⟩
#print axioms checked2593
def residues2689 : List Nat := [5,365,634,834,1119,1381,1678,1966,1996,2111,2161,2321,2398,2444,2667]
theorem checked2689 : readyCompact 2689 (.listed residues2689)=true :=
  ready_by_resultant 2689 residues2689 (by norm_num) (by decide +kernel)
def ready2689 : CheckedMark := ⟨2689,.listed residues2689,checked2689⟩
#print axioms checked2689
def residues2753 : List Nat := [1456]
theorem checked2753 : readyCompact 2753 (.listed residues2753)=true :=
  ready_by_resultant 2753 residues2753 (by norm_num) (by decide +kernel)
def ready2753 : CheckedMark := ⟨2753,.listed residues2753,checked2753⟩
#print axioms checked2753
def residues2801 : List Nat := [118,192,221,242,260,870,1139,1819,2032,2198]
theorem checked2801 : readyCompact 2801 (.listed residues2801)=true :=
  ready_by_resultant 2801 residues2801 (by norm_num) (by decide +kernel)
def ready2801 : CheckedMark := ⟨2801,.listed residues2801,checked2801⟩
#print axioms checked2801
def residues2971 : List Nat := [1319,1898]
theorem checked2971 : readyCompact 2971 (.listed residues2971)=true :=
  ready_by_resultant 2971 residues2971 (by norm_num) (by decide +kernel)
def ready2971 : CheckedMark := ⟨2971,.listed residues2971,checked2971⟩
#print axioms checked2971
def residues3001 : List Nat := [212,621,1105,1531,2241]
theorem checked3001 : readyCompact 3001 (.listed residues3001)=true :=
  ready_by_resultant 3001 residues3001 (by norm_num) (by decide +kernel)
def ready3001 : CheckedMark := ⟨3001,.listed residues3001,checked3001⟩
#print axioms checked3001
def residues3041 : List Nat := [927,1303,1839,2215,2394]
theorem checked3041 : readyCompact 3041 (.listed residues3041)=true :=
  ready_by_resultant 3041 residues3041 (by norm_num) (by decide +kernel)
def ready3041 : CheckedMark := ⟨3041,.listed residues3041,checked3041⟩
#print axioms checked3041
def residues3137 : List Nat := [614,1032,2302,2720]
theorem checked3137 : readyCompact 3137 (.listed residues3137)=true :=
  ready_by_resultant 3137 residues3137 (by norm_num) (by decide +kernel)
def ready3137 : CheckedMark := ⟨3137,.listed residues3137,checked3137⟩
#print axioms checked3137
def residues3169 : List Nat := [314,878,898,1462,1740]
theorem checked3169 : readyCompact 3169 (.listed residues3169)=true :=
  ready_by_resultant 3169 residues3169 (by norm_num) (by decide +kernel)
def ready3169 : CheckedMark := ⟨3169,.listed residues3169,checked3169⟩
#print axioms checked3169
def residues3313 : List Nat := [2059]
theorem checked3313 : readyCompact 3313 (.listed residues3313)=true :=
  ready_by_resultant 3313 residues3313 (by norm_num) (by decide +kernel)
def ready3313 : CheckedMark := ⟨3313,.listed residues3313,checked3313⟩
#print axioms checked3313
def residues3361 : List Nat := [5,30,59,111,169,208,237,273,293,325,372,390,391,411,425,467,483,571,603,660,803,1008,1085,1120,1164,1267,1280,1425,1524,1542,1619,1622,1623,1712,1779,1832,1849,1997,2005,2097,2125,2138,2145,2202,2221,2478,2486,2624,2714,2773,2778,2813,2875,2923,2948,2979,2981,3029,3051,3128,3147,3195,3204,3228,3230,3322,3335]
theorem checked3361 : readyCompact 3361 (.listed residues3361)=true :=
  ready_by_resultant 3361 residues3361 (by norm_num) (by decide +kernel)
def ready3361 : CheckedMark := ⟨3361,.listed residues3361,checked3361⟩
#print axioms checked3361
def residues3457 : List Nat := [375,473,701,726,896,1498,2709]
theorem checked3457 : readyCompact 3457 (.listed residues3457)=true :=
  ready_by_resultant 3457 residues3457 (by norm_num) (by decide +kernel)
def ready3457 : CheckedMark := ⟨3457,.listed residues3457,checked3457⟩
#print axioms checked3457
def residues3511 : List Nat := [643,2375]
theorem checked3511 : readyCompact 3511 (.listed residues3511)=true :=
  ready_by_resultant 3511 residues3511 (by norm_num) (by decide +kernel)
def ready3511 : CheckedMark := ⟨3511,.listed residues3511,checked3511⟩
#print axioms checked3511
def residues3673 : List Nat := [3490]
theorem checked3673 : readyCompact 3673 (.listed residues3673)=true :=
  ready_by_resultant 3673 residues3673 (by norm_num) (by decide +kernel)
def ready3673 : CheckedMark := ⟨3673,.listed residues3673,checked3673⟩
#print axioms checked3673
def residues4051 : List Nat := [208,248,1005,2477,2872,3953,4035]
theorem checked4051 : readyCompact 4051 (.listed residues4051)=true :=
  ready_by_resultant 4051 residues4051 (by norm_num) (by decide +kernel)
def ready4051 : CheckedMark := ⟨4051,.listed residues4051,checked4051⟩
#print axioms checked4051
def residues4129 : List Nat := [376,1342,1985,2951]
theorem checked4129 : readyCompact 4129 (.listed residues4129)=true :=
  ready_by_resultant 4129 residues4129 (by norm_num) (by decide +kernel)
def ready4129 : CheckedMark := ⟨4129,.listed residues4129,checked4129⟩
#print axioms checked4129
def residues4201 : List Nat := [669,703,863,1015,1039,1077,1482,1702,1732,1822,1823,1935,1998,2129,2189,2322,2402,2413,2524,2698,2763,3039,3080,3207,3333,3721,3744,3816,4015,4175]
theorem checked4201 : readyCompact 4201 (.listed residues4201)=true :=
  ready_by_resultant 4201 residues4201 (by norm_num) (by decide +kernel)
def ready4201 : CheckedMark := ⟨4201,.listed residues4201,checked4201⟩
#print axioms checked4201
def residues4481 : List Nat := [65,1279,1768,1773,1808,1813,2257,2302,2593,3348,3474,3682,4350,4380,4420]
theorem checked4481 : readyCompact 4481 (.listed residues4481)=true :=
  ready_by_resultant 4481 residues4481 (by norm_num) (by decide +kernel)
def ready4481 : CheckedMark := ⟨4481,.listed residues4481,checked4481⟩
#print axioms checked4481
def residues4561 : List Nat := [412,2512,3385]
theorem checked4561 : readyCompact 4561 (.listed residues4561)=true :=
  ready_by_resultant 4561 residues4561 (by norm_num) (by decide +kernel)
def ready4561 : CheckedMark := ⟨4561,.listed residues4561,checked4561⟩
#print axioms checked4561
def residues4591 : List Nat := [239]
theorem checked4591 : readyCompact 4591 (.listed residues4591)=true :=
  ready_by_resultant 4591 residues4591 (by norm_num) (by decide +kernel)
def ready4591 : CheckedMark := ⟨4591,.listed residues4591,checked4591⟩
#print axioms checked4591
def residues4801 : List Nat := [403,1544,2719,3206,3497,4019,4310,4426]
theorem checked4801 : readyCompact 4801 (.listed residues4801)=true :=
  ready_by_resultant 4801 residues4801 (by norm_num) (by decide +kernel)
def ready4801 : CheckedMark := ⟨4801,.listed residues4801,checked4801⟩
#print axioms checked4801
def residues4861 : List Nat := [3689]
theorem checked4861 : readyCompact 4861 (.listed residues4861)=true :=
  ready_by_resultant 4861 residues4861 (by norm_num) (by decide +kernel)
def ready4861 : CheckedMark := ⟨4861,.listed residues4861,checked4861⟩
#print axioms checked4861
def residues5009 : List Nat := [276,479,4852]
theorem checked5009 : readyCompact 5009 (.listed residues5009)=true :=
  ready_by_resultant 5009 residues5009 (by norm_num) (by decide +kernel)
def ready5009 : CheckedMark := ⟨5009,.listed residues5009,checked5009⟩
#print axioms checked5009
def residues5011 : List Nat := [2980,4729]
theorem checked5011 : readyCompact 5011 (.listed residues5011)=true :=
  ready_by_resultant 5011 residues5011 (by norm_num) (by decide +kernel)
def ready5011 : CheckedMark := ⟨5011,.listed residues5011,checked5011⟩
#print axioms checked5011
def residues5021 : List Nat := [3679]
theorem checked5021 : readyCompact 5021 (.listed residues5021)=true :=
  ready_by_resultant 5021 residues5021 (by norm_num) (by decide +kernel)
def ready5021 : CheckedMark := ⟨5021,.listed residues5021,checked5021⟩
#print axioms checked5021
def residues5023 : List Nat := [1501,2885,3598]
theorem checked5023 : readyCompact 5023 (.listed residues5023)=true :=
  ready_by_resultant 5023 residues5023 (by norm_num) (by decide +kernel)
def ready5023 : CheckedMark := ⟨5023,.listed residues5023,checked5023⟩
#print axioms checked5023
def residues5051 : List Nat := [1028]
theorem checked5051 : readyCompact 5051 (.listed residues5051)=true :=
  ready_by_resultant 5051 residues5051 (by norm_num) (by decide +kernel)
def ready5051 : CheckedMark := ⟨5051,.listed residues5051,checked5051⟩
#print axioms checked5051
def residues5059 : List Nat := [1327]
theorem checked5059 : readyCompact 5059 (.listed residues5059)=true :=
  ready_by_resultant 5059 residues5059 (by norm_num) (by decide +kernel)
def ready5059 : CheckedMark := ⟨5059,.listed residues5059,checked5059⟩
#print axioms checked5059
def residues5077 : List Nat := [14,1239,4717]
theorem checked5077 : readyCompact 5077 (.listed residues5077)=true :=
  ready_by_resultant 5077 residues5077 (by norm_num) (by decide +kernel)
def ready5077 : CheckedMark := ⟨5077,.listed residues5077,checked5077⟩
#print axioms checked5077
def residues5081 : List Nat := [2055,4844]
theorem checked5081 : readyCompact 5081 (.listed residues5081)=true :=
  ready_by_resultant 5081 residues5081 (by norm_num) (by decide +kernel)
def ready5081 : CheckedMark := ⟨5081,.listed residues5081,checked5081⟩
#print axioms checked5081
def residues5101 : List Nat := [129,664,703,971,2087,2449]
theorem checked5101 : readyCompact 5101 (.listed residues5101)=true :=
  ready_by_resultant 5101 residues5101 (by norm_num) (by decide +kernel)
def ready5101 : CheckedMark := ⟨5101,.listed residues5101,checked5101⟩
#print axioms checked5101
def residues5113 : List Nat := [1258,2705,2830,3217,4253,4357]
theorem checked5113 : readyCompact 5113 (.listed residues5113)=true :=
  ready_by_resultant 5113 residues5113 (by norm_num) (by decide +kernel)
def ready5113 : CheckedMark := ⟨5113,.listed residues5113,checked5113⟩
#print axioms checked5113
def residues5153 : List Nat := [823,1685,1759,1965,3621,4212,4652]
theorem checked5153 : readyCompact 5153 (.listed residues5153)=true :=
  ready_by_resultant 5153 residues5153 (by norm_num) (by decide +kernel)
def ready5153 : CheckedMark := ⟨5153,.listed residues5153,checked5153⟩
#print axioms checked5153
def residues5167 : List Nat := [2,2017,3075,3555,3853,4000,4174,4182,4364,4456,4537,5102]
theorem checked5167 : readyCompact 5167 (.listed residues5167)=true :=
  ready_by_resultant 5167 residues5167 (by norm_num) (by decide +kernel)
def ready5167 : CheckedMark := ⟨5167,.listed residues5167,checked5167⟩
#print axioms checked5167
def residues5189 : List Nat := [2744]
theorem checked5189 : readyCompact 5189 (.listed residues5189)=true :=
  ready_by_resultant 5189 residues5189 (by norm_num) (by decide +kernel)
def ready5189 : CheckedMark := ⟨5189,.listed residues5189,checked5189⟩
#print axioms checked5189
def residues5209 : List Nat := [2,136,206,341,497,1766,1939,2099,2189,3112,3566,3914,4176,4272,4741]
theorem checked5209 : readyCompact 5209 (.listed residues5209)=true :=
  ready_by_resultant 5209 residues5209 (by norm_num) (by decide +kernel)
def ready5209 : CheckedMark := ⟨5209,.listed residues5209,checked5209⟩
#print axioms checked5209
def residues5227 : List Nat := [2]
theorem checked5227 : readyCompact 5227 (.listed residues5227)=true :=
  ready_by_resultant 5227 residues5227 (by norm_num) (by decide +kernel)
def ready5227 : CheckedMark := ⟨5227,.listed residues5227,checked5227⟩
#print axioms checked5227
def residues5231 : List Nat := [3141]
theorem checked5231 : readyCompact 5231 (.listed residues5231)=true :=
  ready_by_resultant 5231 residues5231 (by norm_num) (by decide +kernel)
def ready5231 : CheckedMark := ⟨5231,.listed residues5231,checked5231⟩
#print axioms checked5231
def residues5233 : List Nat := [207,3119,4759]
theorem checked5233 : readyCompact 5233 (.listed residues5233)=true :=
  ready_by_resultant 5233 residues5233 (by norm_num) (by decide +kernel)
def ready5233 : CheckedMark := ⟨5233,.listed residues5233,checked5233⟩
#print axioms checked5233
def residues5237 : List Nat := [1501,1793,2544,2645]
theorem checked5237 : readyCompact 5237 (.listed residues5237)=true :=
  ready_by_resultant 5237 residues5237 (by norm_num) (by decide +kernel)
def ready5237 : CheckedMark := ⟨5237,.listed residues5237,checked5237⟩
#print axioms checked5237
def residues5273 : List Nat := [1588]
theorem checked5273 : readyCompact 5273 (.listed residues5273)=true :=
  ready_by_resultant 5273 residues5273 (by norm_num) (by decide +kernel)
def ready5273 : CheckedMark := ⟨5273,.listed residues5273,checked5273⟩
#print axioms checked5273
def residues5281 : List Nat := [778,1364,1505,1905,3287,3322,3751,3786,4418,4596,5145]
theorem checked5281 : readyCompact 5281 (.listed residues5281)=true :=
  ready_by_resultant 5281 residues5281 (by norm_num) (by decide +kernel)
def ready5281 : CheckedMark := ⟨5281,.listed residues5281,checked5281⟩
#print axioms checked5281
def residues5323 : List Nat := [2564]
theorem checked5323 : readyCompact 5323 (.listed residues5323)=true :=
  ready_by_resultant 5323 residues5323 (by norm_num) (by decide +kernel)
def ready5323 : CheckedMark := ⟨5323,.listed residues5323,checked5323⟩
#print axioms checked5323
def residues5347 : List Nat := [958,1831]
theorem checked5347 : readyCompact 5347 (.listed residues5347)=true :=
  ready_by_resultant 5347 residues5347 (by norm_num) (by decide +kernel)
def ready5347 : CheckedMark := ⟨5347,.listed residues5347,checked5347⟩
#print axioms checked5347
def residues5351 : List Nat := [2,3396]
theorem checked5351 : readyCompact 5351 (.listed residues5351)=true :=
  ready_by_resultant 5351 residues5351 (by norm_num) (by decide +kernel)
def ready5351 : CheckedMark := ⟨5351,.listed residues5351,checked5351⟩
#print axioms checked5351
def residues5381 : List Nat := [4304]
theorem checked5381 : readyCompact 5381 (.listed residues5381)=true :=
  ready_by_resultant 5381 residues5381 (by norm_num) (by decide +kernel)
def ready5381 : CheckedMark := ⟨5381,.listed residues5381,checked5381⟩
#print axioms checked5381
def residues5393 : List Nat := [2453,2845]
theorem checked5393 : readyCompact 5393 (.listed residues5393)=true :=
  ready_by_resultant 5393 residues5393 (by norm_num) (by decide +kernel)
def ready5393 : CheckedMark := ⟨5393,.listed residues5393,checked5393⟩
#print axioms checked5393
def residues5413 : List Nat := [2]
theorem checked5413 : readyCompact 5413 (.listed residues5413)=true :=
  ready_by_resultant 5413 residues5413 (by norm_num) (by decide +kernel)
def ready5413 : CheckedMark := ⟨5413,.listed residues5413,checked5413⟩
#print axioms checked5413
def residues5417 : List Nat := [2299]
theorem checked5417 : readyCompact 5417 (.listed residues5417)=true :=
  ready_by_resultant 5417 residues5417 (by norm_num) (by decide +kernel)
def ready5417 : CheckedMark := ⟨5417,.listed residues5417,checked5417⟩
#print axioms checked5417
def residues5431 : List Nat := [209,4513]
theorem checked5431 : readyCompact 5431 (.listed residues5431)=true :=
  ready_by_resultant 5431 residues5431 (by norm_num) (by decide +kernel)
def ready5431 : CheckedMark := ⟨5431,.listed residues5431,checked5431⟩
#print axioms checked5431
def residues5437 : List Nat := [631,1003,2090,4473]
theorem checked5437 : readyCompact 5437 (.listed residues5437)=true :=
  ready_by_resultant 5437 residues5437 (by norm_num) (by decide +kernel)
def ready5437 : CheckedMark := ⟨5437,.listed residues5437,checked5437⟩
#print axioms checked5437
def residues5441 : List Nat := [477,499,818,1686,2466,2604,2701,3348,3627]
theorem checked5441 : readyCompact 5441 (.listed residues5441)=true :=
  ready_by_resultant 5441 residues5441 (by norm_num) (by decide +kernel)
def ready5441 : CheckedMark := ⟨5441,.listed residues5441,checked5441⟩
#print axioms checked5441
def residues5521 : List Nat := [1389,1901,1936,2625,3117,4452,4822]
theorem checked5521 : readyCompact 5521 (.listed residues5521)=true :=
  ready_by_resultant 5521 residues5521 (by norm_num) (by decide +kernel)
def ready5521 : CheckedMark := ⟨5521,.listed residues5521,checked5521⟩
#print axioms checked5521
def residues5527 : List Nat := [1752,4601]
theorem checked5527 : readyCompact 5527 (.listed residues5527)=true :=
  ready_by_resultant 5527 residues5527 (by norm_num) (by decide +kernel)
def ready5527 : CheckedMark := ⟨5527,.listed residues5527,checked5527⟩
#print axioms checked5527
def residues5569 : List Nat := [581,1759,3634,4877]
theorem checked5569 : readyCompact 5569 (.listed residues5569)=true :=
  ready_by_resultant 5569 residues5569 (by norm_num) (by decide +kernel)
def ready5569 : CheckedMark := ⟨5569,.listed residues5569,checked5569⟩
#print axioms checked5569
def residues5581 : List Nat := [726,984,2990,3925,4915,5132]
theorem checked5581 : readyCompact 5581 (.listed residues5581)=true :=
  ready_by_resultant 5581 residues5581 (by norm_num) (by decide +kernel)
def ready5581 : CheckedMark := ⟨5581,.listed residues5581,checked5581⟩
#print axioms checked5581
def residues5641 : List Nat := [846,1958,2437]
theorem checked5641 : readyCompact 5641 (.listed residues5641)=true :=
  ready_by_resultant 5641 residues5641 (by norm_num) (by decide +kernel)
def ready5641 : CheckedMark := ⟨5641,.listed residues5641,checked5641⟩
#print axioms checked5641
def residues5647 : List Nat := [5646]
theorem checked5647 : readyCompact 5647 (.listed residues5647)=true :=
  ready_by_resultant 5647 residues5647 (by norm_num) (by decide +kernel)
def ready5647 : CheckedMark := ⟨5647,.listed residues5647,checked5647⟩
#print axioms checked5647
def residues5657 : List Nat := [4395,4573]
theorem checked5657 : readyCompact 5657 (.listed residues5657)=true :=
  ready_by_resultant 5657 residues5657 (by norm_num) (by decide +kernel)
def ready5657 : CheckedMark := ⟨5657,.listed residues5657,checked5657⟩
#print axioms checked5657
def residues5701 : List Nat := [4021,5070]
theorem checked5701 : readyCompact 5701 (.listed residues5701)=true :=
  ready_by_resultant 5701 residues5701 (by norm_num) (by decide +kernel)
def ready5701 : CheckedMark := ⟨5701,.listed residues5701,checked5701⟩
#print axioms checked5701
def residues5711 : List Nat := [2804]
theorem checked5711 : readyCompact 5711 (.listed residues5711)=true :=
  ready_by_resultant 5711 residues5711 (by norm_num) (by decide +kernel)
def ready5711 : CheckedMark := ⟨5711,.listed residues5711,checked5711⟩
#print axioms checked5711
def residues5741 : List Nat := [2954,3362]
theorem checked5741 : readyCompact 5741 (.listed residues5741)=true :=
  ready_by_resultant 5741 residues5741 (by norm_num) (by decide +kernel)
def ready5741 : CheckedMark := ⟨5741,.listed residues5741,checked5741⟩
#print axioms checked5741
def residues5743 : List Nat := [400,4923]
theorem checked5743 : readyCompact 5743 (.listed residues5743)=true :=
  ready_by_resultant 5743 residues5743 (by norm_num) (by decide +kernel)
def ready5743 : CheckedMark := ⟨5743,.listed residues5743,checked5743⟩
#print axioms checked5743
def residues5791 : List Nat := [2265]
theorem checked5791 : readyCompact 5791 (.listed residues5791)=true :=
  ready_by_resultant 5791 residues5791 (by norm_num) (by decide +kernel)
def ready5791 : CheckedMark := ⟨5791,.listed residues5791,checked5791⟩
#print axioms checked5791
def residues5801 : List Nat := [2,891]
theorem checked5801 : readyCompact 5801 (.listed residues5801)=true :=
  ready_by_resultant 5801 residues5801 (by norm_num) (by decide +kernel)
def ready5801 : CheckedMark := ⟨5801,.listed residues5801,checked5801⟩
#print axioms checked5801
def residues5839 : List Nat := [3709]
theorem checked5839 : readyCompact 5839 (.listed residues5839)=true :=
  ready_by_resultant 5839 residues5839 (by norm_num) (by decide +kernel)
def ready5839 : CheckedMark := ⟨5839,.listed residues5839,checked5839⟩
#print axioms checked5839
def residues5849 : List Nat := [2840]
theorem checked5849 : readyCompact 5849 (.listed residues5849)=true :=
  ready_by_resultant 5849 residues5849 (by norm_num) (by decide +kernel)
def ready5849 : CheckedMark := ⟨5849,.listed residues5849,checked5849⟩
#print axioms checked5849
def residues5857 : List Nat := [3801,4153]
theorem checked5857 : readyCompact 5857 (.listed residues5857)=true :=
  ready_by_resultant 5857 residues5857 (by norm_num) (by decide +kernel)
def ready5857 : CheckedMark := ⟨5857,.listed residues5857,checked5857⟩
#print axioms checked5857
def residues5861 : List Nat := [4008]
theorem checked5861 : readyCompact 5861 (.listed residues5861)=true :=
  ready_by_resultant 5861 residues5861 (by norm_num) (by decide +kernel)
def ready5861 : CheckedMark := ⟨5861,.listed residues5861,checked5861⟩
#print axioms checked5861
def residues5869 : List Nat := [937,4639]
theorem checked5869 : readyCompact 5869 (.listed residues5869)=true :=
  ready_by_resultant 5869 residues5869 (by norm_num) (by decide +kernel)
def ready5869 : CheckedMark := ⟨5869,.listed residues5869,checked5869⟩
#print axioms checked5869
def residues5881 : List Nat := [324,556,1055,1580,1709,1710,1731,2164,2177,2198,2316,2591,2697,2744,2754,3104,3188,3342,3407,3447,3584,3736,3856,4114,4202,4284,4382,4559,4869,4888,5068,5148,5165,5323,5360,5408,5441,5480,5484,5661,5756,5784,5816]
theorem checked5881 : readyCompact 5881 (.listed residues5881)=true :=
  ready_by_resultant 5881 residues5881 (by norm_num) (by decide +kernel)
def ready5881 : CheckedMark := ⟨5881,.listed residues5881,checked5881⟩
#print axioms checked5881
def residues5923 : List Nat := [2589,4505]
theorem checked5923 : readyCompact 5923 (.listed residues5923)=true :=
  ready_by_resultant 5923 residues5923 (by norm_num) (by decide +kernel)
def ready5923 : CheckedMark := ⟨5923,.listed residues5923,checked5923⟩
#print axioms checked5923
def residues5953 : List Nat := [2851,3102,4329,5069]
theorem checked5953 : readyCompact 5953 (.listed residues5953)=true :=
  ready_by_resultant 5953 residues5953 (by norm_num) (by decide +kernel)
def ready5953 : CheckedMark := ⟨5953,.listed residues5953,checked5953⟩
#print axioms checked5953
def residues6067 : List Nat := [5365]
theorem checked6067 : readyCompact 6067 (.listed residues6067)=true :=
  ready_by_resultant 6067 residues6067 (by norm_num) (by decide +kernel)
def ready6067 : CheckedMark := ⟨6067,.listed residues6067,checked6067⟩
#print axioms checked6067
def residues6079 : List Nat := [2]
theorem checked6079 : readyCompact 6079 (.listed residues6079)=true :=
  ready_by_resultant 6079 residues6079 (by norm_num) (by decide +kernel)
def ready6079 : CheckedMark := ⟨6079,.listed residues6079,checked6079⟩
#print axioms checked6079
def residues6091 : List Nat := [472,503,1488,1787,2060,2650,3392]
theorem checked6091 : readyCompact 6091 (.listed residues6091)=true :=
  ready_by_resultant 6091 residues6091 (by norm_num) (by decide +kernel)
def ready6091 : CheckedMark := ⟨6091,.listed residues6091,checked6091⟩
#print axioms checked6091
def residues6113 : List Nat := [881,5512]
theorem checked6113 : readyCompact 6113 (.listed residues6113)=true :=
  ready_by_resultant 6113 residues6113 (by norm_num) (by decide +kernel)
def ready6113 : CheckedMark := ⟨6113,.listed residues6113,checked6113⟩
#print axioms checked6113
def residues6121 : List Nat := [471,2078,2777,2907,3284,4127,4928,5497]
theorem checked6121 : readyCompact 6121 (.listed residues6121)=true :=
  ready_by_resultant 6121 residues6121 (by norm_num) (by decide +kernel)
def ready6121 : CheckedMark := ⟨6121,.listed residues6121,checked6121⟩
#print axioms checked6121
def residues6133 : List Nat := [354,2692,5724]
theorem checked6133 : readyCompact 6133 (.listed residues6133)=true :=
  ready_by_resultant 6133 residues6133 (by norm_num) (by decide +kernel)
def ready6133 : CheckedMark := ⟨6133,.listed residues6133,checked6133⟩
#print axioms checked6133
def residues6151 : List Nat := [631,5845]
theorem checked6151 : readyCompact 6151 (.listed residues6151)=true :=
  ready_by_resultant 6151 residues6151 (by norm_num) (by decide +kernel)
def ready6151 : CheckedMark := ⟨6151,.listed residues6151,checked6151⟩
#print axioms checked6151
def residues6199 : List Nat := [907]
theorem checked6199 : readyCompact 6199 (.listed residues6199)=true :=
  ready_by_resultant 6199 residues6199 (by norm_num) (by decide +kernel)
def ready6199 : CheckedMark := ⟨6199,.listed residues6199,checked6199⟩
#print axioms checked6199
def residues6211 : List Nat := [577,4513]
theorem checked6211 : readyCompact 6211 (.listed residues6211)=true :=
  ready_by_resultant 6211 residues6211 (by norm_num) (by decide +kernel)
def ready6211 : CheckedMark := ⟨6211,.listed residues6211,checked6211⟩
#print axioms checked6211
def residues6217 : List Nat := [411,2815,2910,4598,5496,5621,5835]
theorem checked6217 : readyCompact 6217 (.listed residues6217)=true :=
  ready_by_resultant 6217 residues6217 (by norm_num) (by decide +kernel)
def ready6217 : CheckedMark := ⟨6217,.listed residues6217,checked6217⟩
#print axioms checked6217
def residues6229 : List Nat := [1756,2987]
theorem checked6229 : readyCompact 6229 (.listed residues6229)=true :=
  ready_by_resultant 6229 residues6229 (by norm_num) (by decide +kernel)
def ready6229 : CheckedMark := ⟨6229,.listed residues6229,checked6229⟩
#print axioms checked6229
def residues6257 : List Nat := [4674]
theorem checked6257 : readyCompact 6257 (.listed residues6257)=true :=
  ready_by_resultant 6257 residues6257 (by norm_num) (by decide +kernel)
def ready6257 : CheckedMark := ⟨6257,.listed residues6257,checked6257⟩
#print axioms checked6257
def residues6277 : List Nat := [2]
theorem checked6277 : readyCompact 6277 (.listed residues6277)=true :=
  ready_by_resultant 6277 residues6277 (by norm_num) (by decide +kernel)
def ready6277 : CheckedMark := ⟨6277,.listed residues6277,checked6277⟩
#print axioms checked6277
def residues6301 : List Nat := [46,103,177,283,508,606,608,635,707,750,829,1048,1050,1490,1556,1596,1623,1791,1833,1928,2106,2113,2208,2326,2568,2810,2920,3139,3177,3330,3340,3390,3544,3553,3663,3684,3747,3773,3853,3955,4061,4252,4431,4619,4684,4740,4859,4865,4929,4945,5026,5183,5214,5228,5278,5536,5650,5809,5912,5935,5941,5986,6003,6112,6278,6291]
theorem checked6301 : readyCompact 6301 (.listed residues6301)=true :=
  ready_by_resultant 6301 residues6301 (by norm_num) (by decide +kernel)
def ready6301 : CheckedMark := ⟨6301,.listed residues6301,checked6301⟩
#print axioms checked6301
def residues6311 : List Nat := [2515]
theorem checked6311 : readyCompact 6311 (.listed residues6311)=true :=
  ready_by_resultant 6311 residues6311 (by norm_num) (by decide +kernel)
def ready6311 : CheckedMark := ⟨6311,.listed residues6311,checked6311⟩
#print axioms checked6311
def residues6329 : List Nat := [1441]
theorem checked6329 : readyCompact 6329 (.listed residues6329)=true :=
  ready_by_resultant 6329 residues6329 (by norm_num) (by decide +kernel)
def ready6329 : CheckedMark := ⟨6329,.listed residues6329,checked6329⟩
#print axioms checked6329
def residues6337 : List Nat := [2149,2157,2505,3638,3781]
theorem checked6337 : readyCompact 6337 (.listed residues6337)=true :=
  ready_by_resultant 6337 residues6337 (by norm_num) (by decide +kernel)
def ready6337 : CheckedMark := ⟨6337,.listed residues6337,checked6337⟩
#print axioms checked6337
def residues6343 : List Nat := [4786]
theorem checked6343 : readyCompact 6343 (.listed residues6343)=true :=
  ready_by_resultant 6343 residues6343 (by norm_num) (by decide +kernel)
def ready6343 : CheckedMark := ⟨6343,.listed residues6343,checked6343⟩
#print axioms checked6343
def residues6353 : List Nat := [3346]
theorem checked6353 : readyCompact 6353 (.listed residues6353)=true :=
  ready_by_resultant 6353 residues6353 (by norm_num) (by decide +kernel)
def ready6353 : CheckedMark := ⟨6353,.listed residues6353,checked6353⟩
#print axioms checked6353
def residues6361 : List Nat := [968,1079,2156]
theorem checked6361 : readyCompact 6361 (.listed residues6361)=true :=
  ready_by_resultant 6361 residues6361 (by norm_num) (by decide +kernel)
def ready6361 : CheckedMark := ⟨6361,.listed residues6361,checked6361⟩
#print axioms checked6361
def residues6373 : List Nat := [2098,3154]
theorem checked6373 : readyCompact 6373 (.listed residues6373)=true :=
  ready_by_resultant 6373 residues6373 (by norm_num) (by decide +kernel)
def ready6373 : CheckedMark := ⟨6373,.listed residues6373,checked6373⟩
#print axioms checked6373
def residues6421 : List Nat := [1370,5595]
theorem checked6421 : readyCompact 6421 (.listed residues6421)=true :=
  ready_by_resultant 6421 residues6421 (by norm_num) (by decide +kernel)
def ready6421 : CheckedMark := ⟨6421,.listed residues6421,checked6421⟩
#print axioms checked6421
def residues6427 : List Nat := [289,526,1881,1946,3116,3397,5277]
theorem checked6427 : readyCompact 6427 (.listed residues6427)=true :=
  ready_by_resultant 6427 residues6427 (by norm_num) (by decide +kernel)
def ready6427 : CheckedMark := ⟨6427,.listed residues6427,checked6427⟩
#print axioms checked6427
def residues6469 : List Nat := [2964,3066,4268]
theorem checked6469 : readyCompact 6469 (.listed residues6469)=true :=
  ready_by_resultant 6469 residues6469 (by norm_num) (by decide +kernel)
def ready6469 : CheckedMark := ⟨6469,.listed residues6469,checked6469⟩
#print axioms checked6469
def residues6473 : List Nat := [1962]
theorem checked6473 : readyCompact 6473 (.listed residues6473)=true :=
  ready_by_resultant 6473 residues6473 (by norm_num) (by decide +kernel)
def ready6473 : CheckedMark := ⟨6473,.listed residues6473,checked6473⟩
#print axioms checked6473
def residues6481 : List Nat := [10,433,1075,1183,1299,1535,1807,1847,2171,2416,2784,2826,2930,3100,3186,3560,3817,3929,4156,4786,4840,4926,5257,5291,5352,5905]
theorem checked6481 : readyCompact 6481 (.listed residues6481)=true :=
  ready_by_resultant 6481 residues6481 (by norm_num) (by decide +kernel)
def ready6481 : CheckedMark := ⟨6481,.listed residues6481,checked6481⟩
#print axioms checked6481
def residues6491 : List Nat := [2475]
theorem checked6491 : readyCompact 6491 (.listed residues6491)=true :=
  ready_by_resultant 6491 residues6491 (by norm_num) (by decide +kernel)
def ready6491 : CheckedMark := ⟨6491,.listed residues6491,checked6491⟩
#print axioms checked6491
def residues6521 : List Nat := [15,186]
theorem checked6521 : readyCompact 6521 (.listed residues6521)=true :=
  ready_by_resultant 6521 residues6521 (by norm_num) (by decide +kernel)
def ready6521 : CheckedMark := ⟨6521,.listed residues6521,checked6521⟩
#print axioms checked6521
def residues6553 : List Nat := [217,1767,1774,2014,2110,2330,4556,4605,4697,6237]
theorem checked6553 : readyCompact 6553 (.listed residues6553)=true :=
  ready_by_resultant 6553 residues6553 (by norm_num) (by decide +kernel)
def ready6553 : CheckedMark := ⟨6553,.listed residues6553,checked6553⟩
#print axioms checked6553
def residues6571 : List Nat := [1186,1473,1526,2701]
theorem checked6571 : readyCompact 6571 (.listed residues6571)=true :=
  ready_by_resultant 6571 residues6571 (by norm_num) (by decide +kernel)
def ready6571 : CheckedMark := ⟨6571,.listed residues6571,checked6571⟩
#print axioms checked6571
def residues6577 : List Nat := [3294]
theorem checked6577 : readyCompact 6577 (.listed residues6577)=true :=
  ready_by_resultant 6577 residues6577 (by norm_num) (by decide +kernel)
def ready6577 : CheckedMark := ⟨6577,.listed residues6577,checked6577⟩
#print axioms checked6577
def residues6581 : List Nat := [1306,3986,4641]
theorem checked6581 : readyCompact 6581 (.listed residues6581)=true :=
  ready_by_resultant 6581 residues6581 (by norm_num) (by decide +kernel)
def ready6581 : CheckedMark := ⟨6581,.listed residues6581,checked6581⟩
#print axioms checked6581
def residues6637 : List Nat := [2547]
theorem checked6637 : readyCompact 6637 (.listed residues6637)=true :=
  ready_by_resultant 6637 residues6637 (by norm_num) (by decide +kernel)
def ready6637 : CheckedMark := ⟨6637,.listed residues6637,checked6637⟩
#print axioms checked6637
def residues6659 : List Nat := [2]
theorem checked6659 : readyCompact 6659 (.listed residues6659)=true :=
  ready_by_resultant 6659 residues6659 (by norm_num) (by decide +kernel)
def ready6659 : CheckedMark := ⟨6659,.listed residues6659,checked6659⟩
#print axioms checked6659
def residues6661 : List Nat := [2,998,2541,2738,4597,5510,6509]
theorem checked6661 : readyCompact 6661 (.listed residues6661)=true :=
  ready_by_resultant 6661 residues6661 (by norm_num) (by decide +kernel)
def ready6661 : CheckedMark := ⟨6661,.listed residues6661,checked6661⟩
#print axioms checked6661
def residues6679 : List Nat := [2709,3068,3515,3757,4212,4346,5162,6321]
theorem checked6679 : readyCompact 6679 (.listed residues6679)=true :=
  ready_by_resultant 6679 residues6679 (by norm_num) (by decide +kernel)
def ready6679 : CheckedMark := ⟨6679,.listed residues6679,checked6679⟩
#print axioms checked6679
def residues6689 : List Nat := [3931]
theorem checked6689 : readyCompact 6689 (.listed residues6689)=true :=
  ready_by_resultant 6689 residues6689 (by norm_num) (by decide +kernel)
def ready6689 : CheckedMark := ⟨6689,.listed residues6689,checked6689⟩
#print axioms checked6689
def residues6691 : List Nat := [3436]
theorem checked6691 : readyCompact 6691 (.listed residues6691)=true :=
  ready_by_resultant 6691 residues6691 (by norm_num) (by decide +kernel)
def ready6691 : CheckedMark := ⟨6691,.listed residues6691,checked6691⟩
#print axioms checked6691
def residues6703 : List Nat := [2960]
theorem checked6703 : readyCompact 6703 (.listed residues6703)=true :=
  ready_by_resultant 6703 residues6703 (by norm_num) (by decide +kernel)
def ready6703 : CheckedMark := ⟨6703,.listed residues6703,checked6703⟩
#print axioms checked6703
def residues6737 : List Nat := [5404]
theorem checked6737 : readyCompact 6737 (.listed residues6737)=true :=
  ready_by_resultant 6737 residues6737 (by norm_num) (by decide +kernel)
def ready6737 : CheckedMark := ⟨6737,.listed residues6737,checked6737⟩
#print axioms checked6737
def residues6763 : List Nat := [3246]
theorem checked6763 : readyCompact 6763 (.listed residues6763)=true :=
  ready_by_resultant 6763 residues6763 (by norm_num) (by decide +kernel)
def ready6763 : CheckedMark := ⟨6763,.listed residues6763,checked6763⟩
#print axioms checked6763
def residues6833 : List Nat := [1499]
theorem checked6833 : readyCompact 6833 (.listed residues6833)=true :=
  ready_by_resultant 6833 residues6833 (by norm_num) (by decide +kernel)
def ready6833 : CheckedMark := ⟨6833,.listed residues6833,checked6833⟩
#print axioms checked6833
def residues6841 : List Nat := [2180,5711,6345]
theorem checked6841 : readyCompact 6841 (.listed residues6841)=true :=
  ready_by_resultant 6841 residues6841 (by norm_num) (by decide +kernel)
def ready6841 : CheckedMark := ⟨6841,.listed residues6841,checked6841⟩
#print axioms checked6841
def residues6911 : List Nat := [2163,5389]
theorem checked6911 : readyCompact 6911 (.listed residues6911)=true :=
  ready_by_resultant 6911 residues6911 (by norm_num) (by decide +kernel)
def ready6911 : CheckedMark := ⟨6911,.listed residues6911,checked6911⟩
#print axioms checked6911
def residues6917 : List Nat := [1753]
theorem checked6917 : readyCompact 6917 (.listed residues6917)=true :=
  ready_by_resultant 6917 residues6917 (by norm_num) (by decide +kernel)
def ready6917 : CheckedMark := ⟨6917,.listed residues6917,checked6917⟩
#print axioms checked6917
def residues6961 : List Nat := [426,582,585,787,1712,3330,5054,5943,6346]
theorem checked6961 : readyCompact 6961 (.listed residues6961)=true :=
  ready_by_resultant 6961 residues6961 (by norm_num) (by decide +kernel)
def ready6961 : CheckedMark := ⟨6961,.listed residues6961,checked6961⟩
#print axioms checked6961
def residues6997 : List Nat := [5103]
theorem checked6997 : readyCompact 6997 (.listed residues6997)=true :=
  ready_by_resultant 6997 residues6997 (by norm_num) (by decide +kernel)
def ready6997 : CheckedMark := ⟨6997,.listed residues6997,checked6997⟩
#print axioms checked6997
def resultantMarks : Array CheckedMark := #[ready17,ready97,ready101,ready109,ready113,ready151,ready163,ready193,ready241,ready251,ready257,ready271,ready337,ready353,ready379,ready401,ready433,ready449,ready487,ready541,ready577,ready593,ready601,ready641,ready673,ready701,ready751,ready757,ready769,ready811,ready881,ready929,ready977,ready1009,ready1051,ready1153,ready1201,ready1217,ready1249,ready1297,ready1301,ready1361,ready1459,ready1553,ready1601,ready1621,ready1697,ready1801,ready1999,ready2017,ready2081,ready2113,ready2129,ready2161,ready2251,ready2269,ready2273,ready2377,ready2593,ready2689,ready2753,ready2801,ready2971,ready3001,ready3041,ready3137,ready3169,ready3313,ready3361,ready3457,ready3511,ready3673,ready4051,ready4129,ready4201,ready4481,ready4561,ready4591,ready4801,ready4861,ready5009,ready5011,ready5021,ready5023,ready5051,ready5059,ready5077,ready5081,ready5101,ready5113,ready5153,ready5167,ready5189,ready5209,ready5227,ready5231,ready5233,ready5237,ready5273,ready5281,ready5323,ready5347,ready5351,ready5381,ready5393,ready5413,ready5417,ready5431,ready5437,ready5441,ready5521,ready5527,ready5569,ready5581,ready5641,ready5647,ready5657,ready5701,ready5711,ready5741,ready5743,ready5791,ready5801,ready5839,ready5849,ready5857,ready5861,ready5869,ready5881,ready5923,ready5953,ready6067,ready6079,ready6091,ready6113,ready6121,ready6133,ready6151,ready6199,ready6211,ready6217,ready6229,ready6257,ready6277,ready6301,ready6311,ready6329,ready6337,ready6343,ready6353,ready6361,ready6373,ready6421,ready6427,ready6469,ready6473,ready6481,ready6491,ready6521,ready6553,ready6571,ready6577,ready6581,ready6637,ready6659,ready6661,ready6679,ready6689,ready6691,ready6703,ready6737,ready6763,ready6833,ready6841,ready6911,ready6917,ready6961,ready6997]
theorem catalogue_size : resultantMarks.size=178 := by decide +kernel
#print axioms catalogue_size
end CubicResultantCatalogue
