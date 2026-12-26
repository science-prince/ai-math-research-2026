# A023393 V784: connect the raw stable rectangle arc rows to actual rational point gates.
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,subprocess,sys
P=Path("lts-research-recovery")
R=P/"20261226-deeper-v775-strict-literal-circulation-corpus"
A=P/"20261226-deeper-v780-strict-arc-endpoints"
C=P/"20261226-deeper-v771-log-tangent-complete"
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(R/"MANIFEST.json")=="aef4297a3b29f66f2dc6b3743b0b9cd8c9c4b6780836be3480b4e066d058203c"
assert sha(A/"MANIFEST.json")=="f15060c36a338f3d7b9f287a78721d9902c794ab205343d7221d1d26b3558b79"
for u in (R,A):
 for p,info in json.loads((u/"MANIFEST.json").read_bytes())["artifacts"].items():
  assert sha(u/p)==info["sha256"] and (u/p).stat().st_size==info["bytes"]
raw=json.loads((A/"exact-arc-endpoint-corpus.json").read_bytes())
geom=json.loads(subprocess.check_output(["python3",str(R/"generate-literal-corpus.py"),"--json"]))["records"]
dated=json.loads((C/"independent-log-tangent-actual.json").read_bytes())["results"]
exact=[x["result"] for x in dated if x["status"]=="closed"]
assert len(geom)==len(exact)==55
route=[]
for j,w in enumerate(geom):
 a={}
 for _,es in w["walks"]:
  for i,k,p,r,c in es:
   if (i,k) in a:assert a[i,k]==(r,c)
   else:a[i,k]=r,c
 route.append(a)
out=[]; checks=0; withZero=0
gate=raw["gateTable"];eps=raw["endpointTable"]
for arc in raw["arcTable"]:
 if arc["style"]!="raw-stable":continue
 j=arc["cell"];i,k=arc["pair"];l=exact[j]["fitLo"]+[5013]*7;h=exact[j]["fitHi"]+[5013]*7
 v0,v1=min(i,k),max(i,k);assert v0>=2
 a,b,c,d=l[v0],h[v0],l[v1],h[v1]
 assert 2000<=a<=b and 2000<=c<=d and b-c<=2000 and d-a<=2000
 D=geom[j]["denom"]
 r,C0=route[j].get((i,k),route[j].get((k,i)))
 u,v=[r[t] if t<7 else 0 for t in (v0,v1)]
 assert all(not x or t in (v0,v1) for t,x in enumerate(r))
 g={}
 for row in eps[arc["offset"]:arc["offset"]+arc["count"]]:
  p,q=row["point"]
  assert row["cell"]==j and row["pair"]==[i,k]
  assert F(*row["affine"])==F(u*p+v*q+C0,D)
  T=row["floor"]
  assert F(*row["bound"])==T and u*p+v*q+C0<=D*T
  z=F(p*p+q*q-4000000,2*p*q)
  hID=row["gateIds"][0]
  if T==0:
   assert hID is None;withZero+=1
  else:
   num,den,kt=gate[hID]
   assert T==kt and F(num,den)==z
  assert (p,q) not in g
  g[p,q]=T
  checks+=1
 row=[j,i,k,a,b,c,d,u,v,C0,D,g[a,c],g[a,d],g[b,c],g[b,d]]
 out.append(row)
assert len(out)==414
intp=lambda a:str(a) if a>=0 else f"({a})"
show=lambda r:"⟨"+",".join(map(intp,r))+"⟩"
def emit():
 names=[];s=[]
 s.append("namespace A023393RawArcInstantiation\nopen Set\nopen A023393AffineEnvelope")
 s.append("noncomputable section")
 for j in range(0,len(out),12):
  n=f"block{j//12}";names.append(n)
  s.append(f"def {n} : List RawArc := [\n  "+",\n  ".join(show(a) for a in out[j:j+12])+"]")
  s.append(f"set_option maxRecDepth 16000 in\nset_option maxHeartbeats 1500000 in\nprivate theorem {n}_pass : {n}.all rawOK = true := by decide +kernel")
 s.append("def groups : List (List RawArc) := ["+",".join(names)+"]")
 s.append("def table : List RawArc := groups.flatten")
 s.append("set_option maxRecDepth 22000 in\nset_option maxHeartbeats 1500000 in\nprivate theorem groups_pass : groups.all (fun g=>g.all rawOK)=true := by\n"+
     "  simp only [groups,List.all_cons,List.all_nil,"+",".join(n+"_pass" for n in names)+",Bool.and_self]")
 s.append(r"""
theorem raw_all : table.all rawOK=true := A023393ExactArcEndpoints.valid_flatten groups_pass
theorem count : table.length=414 := by decide +kernel

theorem each_raw_arc {A : RawArc} (M : A∈table)
    (co : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.arccos) {x y : ℝ}
    (hx : x∈Icc (μ A.x0) (μ A.x1)) (hy : y∈Icc (μ A.y0) (μ A.y1)) :
    α A.u A.den*x+α A.v A.den*y+κ A.w A.den≤Real.arccos (max 0 (cap x y)) :=
  raw_arc_real A (List.all_eq_true.mp raw_all A M) co hx hy

end
end A023393RawArcInstantiation
#print axioms A023393RawArcInstantiation.raw_all
#print axioms A023393RawArcInstantiation.count
#print axioms A023393RawArcInstantiation.each_raw_arc
""")
 return "\n\n".join(s)
info=dict(rawStableArcs=414,distinctCornerChecks=checks,noneGateZero=withZero,linkedV775=True)
if len(sys.argv)>1 and sys.argv[1]=="--lean":print(emit(),end="")
elif len(sys.argv)>1 and sys.argv[1]=="--json":print(json.dumps(dict(info=info,rows=out),separators=(",",":")))
else:print(json.dumps(info,sort_keys=True))
