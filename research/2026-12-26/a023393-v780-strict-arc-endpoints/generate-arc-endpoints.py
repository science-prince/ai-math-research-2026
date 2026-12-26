# A023393 V780: exact endpoint inequality and conservative contact-gate census
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
import hashlib,json,runpy,sys
R=Path("lts-research-recovery")
P=R/"20261226-deeper-v771-log-tangent-complete"
V=R/"20261226-deeper-v778-exact-fourteen-real-covers"
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
for w,h in [(P,"ccf3f3fb0b7d53ba35b1ce1bcc7498ab635cd3989770e6f1e20bc6ff694206c4"),(V,"d2d65330bcf2bfb2c999618b641a06393896e6c7ec8c7153412d12756432c09e")]:
 assert sha(w/"MANIFEST.json")==h
 for name,x in json.loads((w/"MANIFEST.json").read_bytes())["artifacts"].items():assert sha(w/name)==x["sha256"]
W=runpy.run_path(str(P/"exact-log-tangent-replay.py"))
old=json.loads((P/"independent-log-tangent-actual.json").read_bytes())["results"]
covers=json.loads((V/"exact-cover-tree.json").read_bytes())["positiveBoxes"]
assert len(covers)==55
N=10**6;S=4*N;OT=5013
gates={}; endpoints=[]; links=[]; arctags=Counter();triv=0
def gate(q):
 global triv
 k=W["angle"](q)
 if not k:
  triv+=1
  return k,None
 z=max(F(0),q)
 assert 0<k<=500000 and 0<=z<=1
 D=10**15
 x=F(3141592654*k,D)
 if k==500000:assert not z
 else:assert z<=1-x*x/2+x**4/24-x**6/720
 tup=(z.numerator,z.denominator,k)
 i=gates.setdefault(tup,len(gates))
 return k,i

for idx,r in enumerate(x for x in old if x["status"]=="closed"):
 B=r["result"]; L,H=B["fitLo"],B["fitHi"];assert [L,H]==covers[idx]
 lv0,lv1=[x*x for x in L[:2]],[x*x for x in H[:2]]
 rawLV=sorted(W["P"]["extremal"](W["intervals"](lv0,lv1)+[((-1,-1),-S)],2))
 assert all(F(v).denominator==1 for vs in rawLV for v in vs)
 lv=[tuple(map(int,vs)) for vs in rawLV]
 lows, highs=L+[OT]*7,H+[OT]*7
 def xval(j,v):return v*v if j<2 else v
 def pos(j,p):
  a,b=xval(j,lows[j]),xval(j,highs[j])
  return F(p-a,b-a) if a!=b else F(0)
 n0=len(endpoints)
 for sa,sd,typ,linear,weight,cat in B["arcs"]:
  assert typ=="ordinary" and weight>0
  i,j=sorted((sa,sd));a,b,c=map(F,linear)
  certC,cat0=W["lower_rectangle"](i,j,typ,L,H,lv)
  assert cat==cat0
  arctags[cat]+=1
  endpoints0=[]
  if cat=="acute-polygon":
   assert (i,j)==(0,1)
   prod=min(p*q for p,q in lv);pfloor=W["P"]["root_down"](prod)
   assert pfloor>0 and pfloor**2<=prod*N*N
   ceiling=F((H[0]**2+H[1]**2-S)*N,2*pfloor); assert ceiling<=1
   params={"productRootDown":pfloor,"productMin":prod,"ceiling":str(ceiling)}
   for p,q in lv:
    k,jg=gate(F((p+q-S)*N,2*pfloor)); endpoints0.append((p,q,F(k),[jg],{}))
  else:
   xy=list(product(sorted({xval(i,lows[i]),xval(i,highs[i])}),sorted({xval(j,lows[j]),xval(j,highs[j])})))
   if cat=="zero":
    assert i<2 and j==6 and lows[6]-highs[1]>=2000
    params={}
    for p,q in xy:endpoints0.append((p,q,F(0),[],{}))
   elif cat=="raw-stable":
    assert min(lows[i],lows[j])>=2613 and lows[i]**2+lows[j]**2>=S and max(highs[j]-lows[i],highs[i]-lows[j])<=2000
    params={}
    for p,q in xy:
     Q=F(p*p+q*q-S,2*p*q);k,jg=gate(Q)
     endpoints0.append((p,q,F(k),[jg],{}))
   else:
    assert cat=="low-square-log-tangent" and i<2 and 2<=j<6
    Lm,Um=lows[j],highs[j];R0=F(Lm+Um,2)
    assert highs[i]**2<=Lm**2-S and lows[i]**2+Lm**2>=S and max(Um-lows[i],highs[i]-Lm)<=2000
    z=F(Um-Lm,Um+Lm); w=(R0-Lm)/(R0+Lm); D=2*z; C=2*w/(1-w*w)
    assert 0<=z<1 and 0<=w<1
    params=dict(L=Lm,U=Um,R=str(R0),D=str(D),C=str(C))
    for p,q in xy:
     rt=W["P"]["root_down"](p); assert rt>0 and rt**2<=p*N*N
     f=lambda y:F((p+y*y-S)*N,2*y*rt)
     kl,il=gate(f(Lm));ku,iu=gate(f(Um))
     assert kl>=ku
     H0=C+F(q,R0)-1
     assert H0>=0
     z0=F(kl) if kl==ku or Lm==Um else kl-(kl-ku)*H0/D
     endpoints0.append((p,q,z0,[il,iu],dict(rootDown=rt,LTick=kl,UTick=ku)))
  exact={(x,y):t for x,y,t in certC}
  assert len(exact)==len(endpoints0)
  for p,q,k,gateids,details in endpoints0:
   floor=int(k//1); assert floor==exact[p,q]
   lhs=a*pos(i,p)+b*pos(j,q)+c
   assert lhs<=floor<=k
   endpoints.append(dict(cell=idx,pair=[sa,sd],style=cat,point=[p,q],affine=[lhs.numerator,lhs.denominator],bound=[k.numerator,k.denominator],floor=floor,gateIds=gateids,details=details))
  off=len(endpoints)-len(endpoints0)
  links.append(dict(cell=idx,pair=[sa,sd],style=cat,offset=off,count=len(endpoints0),params=params))
 assert len(endpoints)-n0==B["corners"]
assert len(endpoints)==1705 and len(links)==617
assert arctags=={'raw-stable':414,'low-square-log-tangent':158,'acute-polygon':36,'zero':9}
rowlist=sorted(gates,key=gates.get)
meta=dict(positiveCells=len(covers),arcs=len(links),arcClasses=arctags,corners=len(endpoints),deduplicatedConservativeGates=len(rowlist),zeroTickOccurrences=triv)

def integer(a):return str(a) if a>=0 else "("+str(a)+")"
def structure(L):return "⟨"+",".join(map(integer,L))+"⟩"
def render(t,what,check,allname,thm,block):
 o=[]; names=[]
 for e in range(0,len(t),block):
  n=f"{thm}_{e//block}";names.append(n)
  o.append(f"def {n} : List {what} := [\n  "+",\n  ".join(structure(d) for d in t[e:e+block])+"]")
  o.append(f"set_option maxRecDepth 20000 in\nset_option maxHeartbeats 2000000 in\nprivate theorem {n}_pass : {n}.all {check} = true := by decide +kernel")
 bn=f"{allname}Blocks"
 o.append(f"def {bn} : List (List {what}) := ["+",".join(names)+"]")
 o.append(f"def {allname} : List {what} := {bn}.flatten")
 o.append(f"set_option maxRecDepth 30000 in\nset_option maxHeartbeats 4000000 in\nprivate theorem {thm}Blocks : {bn}.all (fun b=>b.all {check}) = true := by\n"+
          f"  simp only [{bn}, List.all_cons, List.all_nil,"+",".join(a+"_pass" for a in names)+", Bool.and_self]")
 o.append(f"theorem {thm} : {allname}.all {check} = true := valid_flatten {thm}Blocks")
 return "\n\n".join(o)
if len(sys.argv)>1 and sys.argv[1]=="--lean":
 gh=render(rowlist,"Gate","gateChecked","exactGates","all_gate_checks",8)
 ch=render([[*e["affine"],e["floor"],*e["bound"]] for e in endpoints],
             "Endpoint","endpointChecked","exactEndpoints","all_endpoint_checks",32)
 print(gh+"\n\n"+ch)

elif len(sys.argv)>1 and sys.argv[1]=="--json":
 print(json.dumps(dict(meta=meta,gateTable=rowlist,arcTable=links,endpointTable=endpoints),separators=(",",":")))
else:print(json.dumps(meta,sort_keys=True))
