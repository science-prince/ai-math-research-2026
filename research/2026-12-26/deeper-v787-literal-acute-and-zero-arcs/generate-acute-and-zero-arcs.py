# V787 direct corpus: acute-polygon five-corner arcs and zero affine arcs.
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,subprocess,sys
P=Path("lts-research-recovery")
R=P/"20261226-deeper-v775-strict-literal-circulation-corpus"
A=P/"20261226-deeper-v780-strict-arc-endpoints"
C=P/"20261226-deeper-v771-log-tangent-complete"
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for u,h in [(R,"aef4297a3b29f66f2dc6b3743b0b9cd8c9c4b6780836be3480b4e066d058203c"),(A,"f15060c36a338f3d7b9f287a78721d9902c794ab205343d7221d1d26b3558b79")]:
 assert sha(u/"MANIFEST.json")==h
 for p,info in json.loads((u/"MANIFEST.json").read_bytes())["artifacts"].items():
  assert sha(u/p)==info["sha256"] and (u/p).stat().st_size==info["bytes"]
raw=json.loads((A/"exact-arc-endpoint-corpus.json").read_bytes())
geom=json.loads(subprocess.check_output(["python3",str(R/"generate-literal-corpus.py"),"--json"]))["records"]
exact=[x["result"] for x in json.loads((C/"independent-log-tangent-actual.json").read_bytes())["results"] if x["status"]=="closed"]
route=[]
for w in geom:
 n={}
 for _,es in w["walks"]:
  for i,k,p,r,c in es:
   if (i,k) in n:assert n[i,k]==(r,c)
   else:n[i,k]=r,c
 route.append(n)
out=[]; zeros=[]; checks=0;zc=0;noGate=0;S=4_000_000
for arc in raw["arcTable"]:
 style=arc["style"]
 if style not in ("acute-polygon","zero"):continue
 j=arc["cell"];i,k=arc["pair"];l=exact[j]["fitLo"];h=exact[j]["fitHi"]
 i0,i1=sorted((i,k))
 D=geom[j]["denom"]
 r,W=route[j].get((i,k),route[j].get((k,i)))
 U,V=r[i0],r[i1]
 assert all(not x or t in (i0,i1) for t,x in enumerate(r))
 assert i0<2
 a,b=l[i0]**2,h[i0]**2
 if style=="zero":
  assert i1==6
  c,d=l[i1],h[i1]
  for ep in raw["endpointTable"][arc["offset"]:arc["offset"]+arc["count"]]:
   p,q=ep["point"];assert [i,k]==ep["pair"] and j==ep["cell"]
   new=U*p+V*q+W;assert F(*ep["affine"])==F(new,D) and new<=0 and ep["floor"]==0
   zc+=1
  assert all(U*p+V*q+W<=0 for p in (a,b) for q in (c,d))
  zeros.append([j,i,k,a,b,c,d,U,V,W,D])
  continue
 assert (i0,i1)==(0,1)
 c,d=l[i1]**2,h[i1]**2
 z=arc["params"]["productRootDown"]
 assert z>0 and (b+d-S)*10**6<=2*z
 f=max(a,S-d);m=max(f,min(b,S-c))
 corners=[(f,d),(b,d),(f,max(c,S-f)),(m,max(c,S-m)),(b,max(c,S-b))]
 epRows={}
 for ep in raw["endpointTable"][arc["offset"]:arc["offset"]+arc["count"]]:
  p,q=ep["point"];T=ep["floor"]
  assert z*z<=p*q*10**12 and F(*ep["affine"])==F(U*p+V*q+W,D) and U*p+V*q+W<=D*T
  G=ep["gateIds"][0]
  if T:
   g,h,k0=raw["gateTable"][G];assert T==k0 and F(g,h)==F((p+q-S)*10**6,2*z)
  else:
   assert G is None;noGate+=1
  epRows[p,q]=T;checks+=1
 assert set(corners)==set(epRows)
 out.append([j,i,k,a,b,c,d,z,U,V,W,D,*[epRows[s] for s in corners]])
assert len(out)==36 and len(zeros)==9
def num(a):return str(a) if a>=0 else f"({a})"
def show(a):return "⟨"+",".join(map(num,a))+"⟩"
def emit():
 ss=["namespace A023393LiteralAcute\nopen Set A023393ClippedCorner"]
 names=[]
 for k in range(0,36,6):
  n=f"block{k//6}";names.append(n)
  ss.append(f"def {n} : List Arc := [\n  "+",\n  ".join(show(a) for a in out[k:k+6])+"]")
  ss.append(f"set_option maxRecDepth 12000 in\nset_option maxHeartbeats 1500000 in\nprivate theorem {n}_pass : {n}.all good = true := by decide +kernel")
 ss.append("def groups : List (List Arc) := ["+",".join(names)+"]\ndef table : List Arc := groups.flatten")
 ss.append("private theorem groups_pass : groups.all (fun g=>g.all good)=true := by\n"+
      "  simp only [groups,List.all_cons,List.all_nil,"+",".join(n+"_pass" for n in names)+",Bool.and_self]")
 ss.append("def zeroTable : List ZeroArc := [\n  "+",\n  ".join(show(a) for a in zeros)+"]")
 ss.append(r"""
theorem every_acute_ok : table.all good=true := A023393ExactArcEndpoints.valid_flatten groups_pass

theorem every_zero_ok : zeroTable.all zeroOK=true := by decide +kernel
theorem count_acute : table.length=36 := by decide +kernel
theorem count_zero : zeroTable.length=9 := by decide +kernel

theorem exact_acute_arc {e : Arc} (h : e∈table) {p q : ℝ}
    (hp : p∈Icc (σ e.a) (σ e.b)) (hq : q∈Icc (σ e.c) (σ e.d))
    (p0 : 0<p) (q0 : 0<q) (acute : 4≤p+q) :
    coef e.u e.den*p+coef e.v e.den*q+cen e.w e.den≤angular (Real.sqrt p) (Real.sqrt q) :=
  acute_real e (List.all_eq_true.mp every_acute_ok e h) hp hq p0 q0 acute

theorem exact_zero_arc {e : ZeroArc} (h : e∈zeroTable) {p q : ℝ}
    (hp : p∈Icc (σ e.a) (σ e.b)) (hq : q∈Icc (μ e.c) (μ e.d)) :
    coef e.u e.den*p+ycoef e.v e.den*q+cen e.w e.den≤angular (Real.sqrt p) q :=
  zero_arc_real e (List.all_eq_true.mp every_zero_ok e h) hp hq

end A023393LiteralAcute
#print axioms A023393LiteralAcute.every_acute_ok
#print axioms A023393LiteralAcute.every_zero_ok
#print axioms A023393LiteralAcute.count_acute
#print axioms A023393LiteralAcute.count_zero
#print axioms A023393LiteralAcute.exact_acute_arc
#print axioms A023393LiteralAcute.exact_zero_arc
""")
 return "\n\n".join(ss)
s=dict(acuteArcs=36,zeroArcs=9,distinctAcuteCorners=checks,distinctZeroCorners=zc,zeroTickAcuteCorners=noGate,affineFormsMatchedToV775=True)
if len(sys.argv)>1 and sys.argv[1]=="--lean":print(emit(),end="")
elif len(sys.argv)>1 and sys.argv[1]=="--json":print(json.dumps(dict(info=s,acute=out,zero=zeros),separators=(",",":")))
else:print(json.dumps(s,sort_keys=True))
