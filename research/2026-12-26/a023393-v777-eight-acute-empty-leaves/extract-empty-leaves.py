from pathlib import Path
from fractions import Fraction as F
import json,hashlib
P=Path("lts-research-recovery/20261226-deeper-v766-complete-affine-bridge/affine-candidates.json")
assert hashlib.sha256(P.read_bytes()).hexdigest()=="45c51b2907dd47f68db7f451f70e3d84644a7ca2ed12a3afff7f98196695bd00"
a=json.loads(P.read_bytes())
out=[]
def normbox(L,U):
 lo=[max(L[:i+1]) for i in range(7)]
 hi=[min(U[i:]) for i in range(7)]
 if all(a<=b for a,b in zip(lo,hi)):
  hi[4]=min(hi[4],3188);hi[5]=min(hi[5],6376-lo[4]);hi=[min(hi[i:]) for i in range(7)]
 return lo,hi
for z in a["split"]:
 def collect(t,path):
  if "cut" in t:return collect(t["left"],path+"L")+collect(t["right"],path+"R")
  return [(path,t)]
 for j,(tp,t) in enumerate(collect(z["tree"],"")):
  if t["fit"]["status"]!="empty":continue
  L,U=t["lo"],t["hi"]; l,h=normbox(L,U); R=None
  bad=[i for i in range(7) if l[i]>h[i]]
  if bad:R=dict(typ="reversed",axis=bad[0],lower=l[bad[0]],upper=h[bad[0]])
  elif h[0]**2+h[1]**2<4000000:R=dict(typ="acute",sum=h[0]**2+h[1]**2)
  elif l[4]+l[5]>6376:R=dict(typ="cap",sum=l[4]+l[5])
  assert R
  out.append(dict(key=z["key"],path=z["path"],leaf=j,tail=tp,rawLo=L,rawHi=U,lo=l,hi=h,obstruction=R))
assert len(out)==8
print(json.dumps(out,separators=(",",":")))
