import TailMarks00
import TailMarks01
import TailMarks02
import TailMarks03
import TailMarks04
import TailMarks05
import TailMarks06
import TailMarks07
import TailMarks08
import TailMarks09
import TailMarks10
import TailMarks11
import TailMarks12
import TailMarks13
import TailMarks14
import TailMarks15
import TailMarks16
import TailMarks17
namespace CubicGlobalTails
open CubicCompactTail
set_option maxRecDepth 38000
def allMarks : Array CheckedMark := #[ready17,ready97,ready101,ready109,ready113,ready151,ready163,ready193,ready241,ready251,ready257,ready271,ready337,ready353,ready379,ready401,ready433,ready449,ready487,ready541,ready577,ready593,ready601,ready641,ready673,ready701,ready751,ready757,ready769,ready811,ready881,ready929,ready977,ready1009,ready1051,ready1153,ready1201,ready1217,ready1249,ready1297,ready1301,ready1361,ready1459,ready1553,ready1601,ready1621,ready1697,ready1801,ready1999,ready2017,ready2081,ready2113,ready2129,ready2161,ready2251,ready2269,ready2273,ready2377,ready2593,ready2689,ready2753,ready2801,ready2971,ready3001,ready3041,ready3137,ready3169,ready3313,ready3361,ready3457,ready3511,ready3673,ready4051,ready4129,ready4201,ready4481,ready4561,ready4591,ready4801,ready4861,ready5009,ready5011,ready5021,ready5023,ready5051,ready5059,ready5077,ready5081,ready5101,ready5113,ready5153,ready5167,ready5189,ready5209,ready5227,ready5231,ready5233,ready5237,ready5273,ready5281,ready5323,ready5347,ready5351,ready5381,ready5393,ready5413,ready5417,ready5431,ready5437,ready5441,ready5521,ready5527,ready5569,ready5581,ready5641,ready5647,ready5657,ready5701,ready5711,ready5741,ready5743,ready5791,ready5801,ready5839,ready5849,ready5857,ready5861,ready5869,ready5881,ready5923,ready5953,ready6067,ready6079,ready6091,ready6113,ready6121,ready6133,ready6151,ready6199,ready6211,ready6217,ready6229,ready6257,ready6277,ready6301,ready6311,ready6329,ready6337,ready6343,ready6353,ready6361,ready6373,ready6421,ready6427,ready6469,ready6473,ready6481,ready6491,ready6521,ready6553,ready6571,ready6577,ready6581,ready6637,ready6659,ready6661,ready6679,ready6689,ready6691,ready6703,ready6737,ready6763,ready6833,ready6841,ready6911,ready6917,ready6961,ready6997]
theorem mark_count : allMarks.size=178 := by decide +kernel
#print axioms mark_count
end CubicGlobalTails
