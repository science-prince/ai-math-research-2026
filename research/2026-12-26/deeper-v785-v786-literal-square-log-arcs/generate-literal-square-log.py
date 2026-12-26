# Exact late squared/log arc corpus using only integer endpoint formulas.
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,subprocess,sys
P=Path("lts-research-recovery")
R=P/"20261226-deeper-v775-strict-literal-circulation-corpus"
A=P/"20261226-deeper-v780-strict-arc-endpoints"
C=P/"20261226-deeper-v771-log-tangent-complete"
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
seen=[(R,"aef4297a3b29f66f2dc6b3743b0b9cd8c9c4b6780836be3480b4e066d058203c"),(A,"f15060c36a338f3d7b9f287a78721d9902c794ab205343d7221d1d26b3558b79")]
for place,h in seen:
 assert sha(place/"MANIFEST.json")==h
 for p,info in json.loads((place/"MANIFEST.json").read_bytes())["artifacts"].items():
  assert sha(place/p)==info["sha256"] and (place/p).stat().st_size==info["bytes"]
raw=json.loads((A/"exact-arc-endpoint-corpus.json").read_bytes())
geom=json.loads(subprocess.check_output(["python3",str(R/"generate-literal-corpus.py"),"--json"]))["records"]
exact=[x["result"] for x in json.loads((C/"independent-log-tangent-actual.json").read_bytes())["results"] if x["status"]=="closed"]
route=[]
for g in geom:
 m={}
 for _,es in g["walks"]:
  for i,k,p,r,c in es:
   if (i,k) in m:assert m[i,k]==(r,c)
   else:m[i,k]=r,c
 route.append(m)
out=[];checks=0;triv=0;degenerateY=0
for arc in raw["arcTable"]:
 if arc["style"]!="low-square-log-tangent":continue
 j=arc["cell"];i,k=arc["pair"];l=exact[j]["fitLo"];h=exact[j]["fitHi"]
 v0,v1=min(i,k),max(i,k);assert v0<2<=v1<6
 a,b,c,d=l[v0],h[v0],l[v1],h[v1]
 assert a>0 and 2000<=c<=d and b-c<=2*1000 and d-a<=2*1000 and 4_000_000<=a*a+c*c and b*b+4_000_000<=c*c
 D=geom[j]["denom"]
 r,C0=route[j].get((i,k),route[j].get((k,i)));u,v=r[v0],r[v1]
 assert all(not x or t in (v0,v1) for t,x in enumerate(r))
 g={}; 
 for row in raw["endpointTable"][arc["offset"]:arc["offset"]+arc["count"]]:
  p2,q=row["point"]
  assert row["cell"]==j and row["pair"]==[i,k] and q in (c,d)
  p={a*a:a,b*b:b}[p2]
  f=row["details"];assert f["rootDown"]==10**6*p
  T0,T1=f["LTick"],f["UTick"];assert T1<=T0
  G0,G1=row["gateIds"]
  for T,G,m in ((T0,G0,c),(T1,G1,d)):
   Q=F(p*p+m*m-4_000_000,2*p*m)
   if not T:
    assert G is None;triv+=1
   else:
    x,y,t=raw["gateTable"][G];assert t==T and F(x,y)==Q
  actual=F(T0) if c==d else T0-(T0-T1)*F(d-c if q==c else d+7*c,8*c)
  assert actual==F(*row["bound"])
  assert F(*row["affine"])==F(u*p2+v*q+C0,D) and F(u*p2+v*q+C0,D)<=actual
  g[p,q]=(T0,T1)
  checks+=1
 assert g[a,c]==g[a,d] and g[b,c]==g[b,d]
 degenerateY+=c==d
 out.append([j,i,k,a,b,c,d,u,v,C0,D,*g[a,c],*g[b,c]])
assert len(out)==158
def intp(a):return str(a) if a>=0 else f"({a})"
def show(a):return "⟨"+",".join(map(intp,a))+"⟩"
def emit():
 ss=["namespace A023393LiteralSquareLog\nopen Set\nopen A023393ClippedCorner"]
 names=[]
 for j in range(0,len(out),9):
  n=f"block{j//9}";names.append(n)
  ss.append(f"def {n} : List Arc := [\n  "+",\n  ".join(show(a) for a in out[j:j+9])+"]")
  ss.append(f"set_option maxRecDepth 18000 in\nset_option maxHeartbeats 1700000 in\nprivate theorem {n}_pass : {n}.all arcOK = true := by decide +kernel")
 ss.append("def groups : List (List Arc) := ["+",".join(names)+"]")
 ss.append("def table : List Arc := groups.flatten")
 ss.append("set_option maxRecDepth 22000 in\nset_option maxHeartbeats 1500000 in\nprivate theorem groups_pass : groups.all (fun g=>g.all arcOK)=true := by\n"+
       "  simp only [groups,List.all_cons,List.all_nil,"+",".join(n+"_pass" for n in names)+",Bool.and_self]")
 ss.append(r"""
theorem exact_arc_checks : table.all arcOK=true := A023393ExactArcEndpoints.valid_flatten groups_pass
theorem count : table.length=158 := by decide +kernel

theorem exact_square_log_arc {e : Arc} (M : e∈table) {s y : ℝ}
    (sx : s∈Icc ((μ e.x0)^2) ((μ e.x1)^2))
    (sy : y∈Icc (μ e.y0) (μ e.y1)) :
    pcoef e.u e.den*s+ycoef e.v e.den*y+constant e.w e.den≤angular (Real.sqrt s) y :=
  literal_low_real e (List.all_eq_true.mp exact_arc_checks e M) sx sy

end A023393LiteralSquareLog
#print axioms A023393LiteralSquareLog.exact_arc_checks
#print axioms A023393LiteralSquareLog.count
#print axioms A023393LiteralSquareLog.exact_square_log_arc
""")
 return "\n\n".join(ss)
info=dict(arcRows=len(out),distinctCornerComparisons=checks,zeroGateOccurrences=triv,degenerateMediumIntervals=degenerateY,affineFormsMatchedToV775=True)
if len(sys.argv)>1 and sys.argv[1]=="--lean":print(emit(),end="")
elif len(sys.argv)>1 and sys.argv[1]=="--json":print(json.dumps(dict(info=info,rows=out),separators=(",",":")))
else:print(json.dumps(info,sort_keys=True))
