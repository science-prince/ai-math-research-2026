import json,time
from pathlib import Path
J=2944; widths=[65536,8554514]
M=4294967291
phases=[(120,2,[5,61,17,41,7,31,11,13,241,73,37,181]),(2520,1928,[5,7,13,17,19,31,37,41,61,71,73,127,181,211,241,421,631,2521])]
def seed(d,e,l):
 I={(a**3-a)%l for a in range(l)}
 w=0
 for r in range(l):
  q=(25+24*r)%l; h=next((h for h in range(1,4) if pow(q,d*h,l)==1),None)
  if h is not None and all((pow(q,e+d*k,l)-q)%l not in I for k in range(h)): w|=1<<r
 return w
def tile(w,l,width):
 d=l
 while d<width+J%l:
  w|=w<<d; d*=2
 return (w>>(J%l))&((1<<width)-1)
for d,e,ls in phases:
 vals=[(l,seed(d,e,l)) for l in ls]
 for w in widths:
  keys=vals if w<1000000 else ([x for x in vals if x[0]<=1000] if d==2520 else vals)
  answer=0
  for l,k in keys: answer |= tile(k,l,w)
  name='SyntheticBench'+str(d)+'w'+str(w); moduli=[l for l,_ in keys]
  output=f'''import SyntheticPeriods
namespace {name}
open CubicSyntheticPeriods
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    blockSyntheticMask {d} {J} {w} {e} {moduli} % {M}={answer%M} := by decide +kernel
#print axioms exact_word_checksum
end {name}
'''
  Path(name+'.lean').write_text(output)
  print(json.dumps(dict(phase=e,D=d,J=J,width=w,ell_count=len(keys),moduli=moduli,hash_mod=M,hash=answer%M,
    fully_external_ones=answer.bit_count())))
