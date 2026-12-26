# A023393 V775: deterministic transport of every final V771 domain and circulation.
from pathlib import Path
from fractions import Fraction as F
from math import lcm
import hashlib, json,runpy, sys, time
P=Path("lts-research-recovery")
S=P/"20261226-deeper-v771-log-tangent-complete"
D=P/"20261226-deeper-v767-affine-kernel-domain"
BASE=D/"V767AffineDomainCertificate.lean"
ACT=S/"independent-log-tangent-actual.json"
MAT=S/"MANIFEST.json"
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(MAT)=="ccf3f3fb0b7d53ba35b1ce1bcc7498ab635cd3989770e6f1e20bc6ff694206c4"
man=json.loads(MAT.read_bytes())
for n,d in man["artifacts"].items():assert sha(S/n)==d["sha256"] and (S/n).stat().st_size==d["bytes"]
for n,d in man["dependencies"].items():
    f=Path(n); assert sha(f)==d["sha256"] and f.stat().st_size==d["bytes"]
orig=runpy.run_path(str(S/"exact-log-tangent-replay.py"))
work=orig["end_to_end"].__globals__
audit=work["audit"]
def collect(ky,lo,hi,data,cycles,fitKind):
    a=audit(ky,lo,hi,data,cycles,fitKind)
    return dict(a,_fit=fitKind,_circuits=cycles)
work["audit"]=collect
refits=json.loads((S/"scouted-refits.json").read_bytes())
frozen=json.loads(ACT.read_bytes())["results"]
actual=work["end_to_end"](refits)
assert len(actual)==len(frozen)==63
def clear(r):
    if "result" not in r:return r
    return dict(r,result={k:v for k,v in r["result"].items() if not k.startswith("_")})
assert json.dumps([clear(r) for r in actual],sort_keys=True)==json.dumps(frozen,sort_keys=True)
norm=work["intervals"]
charts=work["W"]["charts"]
def extract(r):
    res=r["result"];fit=res["_fit"];ky=r["key"]
    L,U=res["fitLo"],res["fitHi"]
    LL,UU=[L[0]**2,L[1]**2,*L[2:]],[U[0]**2,U[1]**2,*U[2:]]
    lo,hi=LL+[5013]*7,UU+[5013]*7
    cur={}
    for i,j,kind,vec,count,category in res["arcs"]:
        assert kind=="ordinary" and (i,j) not in cur
        A,B,C=map(F,vec)
        Fm=[F(0)]*8;Fm[-1]=C
        for k,t in zip(sorted([i,j]),[A,B]):
            if lo[k]!=hi[k]:
                assert k<7
                w=t/(hi[k]-lo[k]);Fm[k]+=w;Fm[-1]-=w*lo[k]
        cur[i,j]=(Fm,count)
    D0=int(res["divisor"]);D=lcm(D0,*(f.denominator for w,_ in cur.values() for f in w))
    q=D//D0
    assert D>0 and q>0
    route=[];flow={};total=[0]*8; C=charts(*ky[:2])
    for w,walk in res["_circuits"]:
        assert w>0
        seq=[]
        for i,j,kind in walk:
            assert kind=="ordinary" and 0<=i<14 and 0<=j<14 and i!=j
            gap=C[i,j]; assert gap in (0,1)
            a=tuple(sorted((i,j))) if fit=="fixed" else (i,j)
            assert a in cur
            flow[a]=flow.get(a,0)+w
            N=[int(x*D) for x in cur[a][0]]
            assert [F(j,D) for j in N]==cur[a][0]
            step=[i,j,bool(gap),N[:7],N[-1]]; seq.append(step)
            for k,x in enumerate(N):total[k]+=w*x
            total[-1]-=w*gap*1000000*D
        assert all(u[1]==v[0] for u,v in zip(seq,seq[1:]+seq[:1]))
        route.append([w,seq])
    assert flow=={k:w for k,(_,w) in cur.items()}
    model=[int(x)*q for x in res["linearNum"]]+[int(res["constantNum"])*q]
    assert total==model
    low=norm(LL[:2],UU[:2])+[((-1,-1),-4000000)]
    med=norm(LL[2:6],UU[2:6])+[((1,-1,0,0),0),((0,1,-1,0),0),((0,0,1,-1),0),((0,0,1,1),6376)]
    hi1=norm(LL[6:],UU[6:])
    rows=[(v+(0,)*5,b) for v,b in low]+[((0,0)+v+(0,),b) for v,b in med]+[((0,)*6+v,b) for v,b in hi1]
    constraints=[]; M=[0]*7; z=0
    for i,w in res["domainMultiplier"]:
        v,b=rows[i];W=int(w)*q; constraints.append([W,v,b])
        assert W>0
        for j,x in enumerate(v):M[j]+=W*x
        z+=W*b
    assert M==[-x for x in model[:7]]
    gap=model[-1]-z; assert gap>0 and F(gap,D)==F(res["margin"])
    return dict(key=ky,path=r["path"],leaf=r["leaf"],sub=r.get("logSubleaf"),
                denom=D,linear=model[:7],constant=model[-1],domain=constraints,walks=route,margin=res["margin"])

def fmt(x):return str(x) if x>=0 else "("+str(x)+")"
def arr(xs):return "#["+",".join(map(fmt,xs))+"]"
def seq(xs):return "["+", ".join(xs)+"]"
def obj(a):return "⟨"+", ".join(a)+"⟩"
def domain(c):
    terms=[obj([fmt(w),arr(v),fmt(b)]) for w,v,b in c["domain"]]
    return obj([arr(c["linear"]),fmt(c["constant"]),fmt(c["denom"]),"["+",".join(terms)+" ]"])
def walk(w):
    weight,es=w
    return obj([str(weight),seq(obj([str(i),str(j),"true" if b else "false",arr(v),fmt(k)]) for i,j,b,v,k in es)])
INJECT=r"""
structure LiteralStep where
  src : Nat
  dst : Nat
  wrap : Bool
  row : Array Int
  constant : Int

structure LiteralWalk where
  weight : Nat
  steps : List LiteralStep

structure LiteralLeaf where
  geometry : Cell
  arcs : List LiteralWalk

def trailFrom (i : Nat) : List LiteralStep → Option Nat
  | [] => some i
  | a :: as => if i = a.src then trailFrom a.dst as else none

def saneStep (s : LiteralStep) : Bool :=
  decide (s.src < 14 ∧ s.dst < 14 ∧ s.src ≠ s.dst ∧ s.row.size = 7)

def closedWalk (t : LiteralWalk) : Bool :=
  match t.steps with
  | [] => false
  | s::_ => decide (0<t.weight ∧ trailFrom s.src t.steps=some s.src) && t.steps.all saneStep

def stepConst (D : Int) (s : LiteralStep) : Int :=
  s.constant - if s.wrap then D*1000000 else 0

def stepsCoeff (i : Nat) : List LiteralStep → Int
  | [] => 0
  | a :: as => entry a.row i + stepsCoeff i as

def stepsConst (D : Int) : List LiteralStep → Int
  | [] => 0
  | a :: as => stepConst D a + stepsConst D as

def walkCoeff (i : Nat) : List LiteralWalk → Int
  | [] => 0
  | t :: ts => (t.weight:Int)*stepsCoeff i t.steps + walkCoeff i ts

def walkConst (D : Int) : List LiteralWalk → Int
  | [] => 0
  | t :: ts => (t.weight:Int)*stepsConst D t.steps + walkConst D ts

def leafVerified (c : LiteralLeaf) : Bool :=
  good c.geometry && (c.arcs.all closedWalk &&
    ((List.range 7).all (fun i => decide (walkCoeff i c.arcs = entry c.geometry.affine i)) &&
      decide (walkConst c.geometry.divisor c.arcs = c.geometry.constant)))
"""
def lean(cases):
    header=BASE.read_text().split("def corpusBlock0",1)[0].replace("A023393AffineDomainCertificate","A023393FinalLiteralCertificates")
    out=[header,INJECT]
    ns=[]
    for j in range(0,len(cases),3):
        n=f"literal{j//3}";ns.append(n)
        body=[obj([domain(c),seq(map(walk,c["walks"]))]) for c in cases[j:j+3]]
        out.append(f"def {n} : List LiteralLeaf := [\n  "+",\n  ".join(body)+f"\n]\nset_option maxRecDepth 20000 in\nset_option maxHeartbeats 2500000 in\nprivate theorem {n}_good : {n}.all leafVerified = true := by decide +kernel\n")
    allns=" ++ ".join(ns)
    out.append(f"def table : List LiteralLeaf := {allns}\ntheorem all_checked : table.all leafVerified = true := by\n  simp only [table,List.all_append,"+",".join(n+"_good" for n in ns)+",Bool.and_self]\n")
    out.append(r"""
theorem number_of_positive_cells : table.length = 55 := by decide +kernel

theorem literal_cell_positive {c : LiteralLeaf} (h : c ∈ table) (x : Fin 7 → ℝ)
    (domain : ∀ t ∈ c.geometry.terms, eval t.coefficients x ≤ (t.upper : ℝ)) :
    0 < ((c.geometry.constant : ℝ) + eval c.geometry.affine x) / (c.geometry.divisor : ℝ) :=
  verified_cell_positive c.geometry
    (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp all_checked) c h)).1 x domain

theorem literal_cell_has_trace_data {c : LiteralLeaf} (h : c ∈ table) :
    c.arcs.all closedWalk = true ∧
    ((List.range 7).all (fun i => decide (walkCoeff i c.arcs = entry c.geometry.affine i))) = true ∧
    walkConst c.geometry.divisor c.arcs = c.geometry.constant := by
  have A := (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp all_checked) c h)).2
  exact ⟨(Bool.and_eq_true_iff.mp A).1,(Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp A).2).1,of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp A).2).2⟩

end A023393FinalLiteralCertificates
#print axioms A023393FinalLiteralCertificates.all_checked
#print axioms A023393FinalLiteralCertificates.number_of_positive_cells
#print axioms A023393FinalLiteralCertificates.literal_cell_positive
#print axioms A023393FinalLiteralCertificates.literal_cell_has_trace_data
""")
    return "\n".join(out)

cases=[extract(r) for r in actual if r["status"]=="closed"]
assert len(cases)==55 and all(c["margin"]!="0" for c in cases)
assert sum(len(c["domain"]) for c in cases)==288
info=dict(positive=len(cases),empty=len(actual)-len(cases),multipliers=288,walks=sum(len(c["walks"]) for c in cases),
    directedStepOccurrences=sum(len(es) for c in cases for _,es in c["walks"]),
    maximumExactDenominator=max(c["denom"] for c in cases),
    minimumPositiveTicks=str(min(F(c["margin"]) for c in cases)))
out=lean(cases)
info.update(leanBytes=len(out.encode()),leanSHA256=hashlib.sha256(out.encode()).hexdigest())
if len(sys.argv)>1 and sys.argv[1]=="--emit":
    print(out,end="")
elif len(sys.argv)>1 and sys.argv[1]=="--json":
    print(json.dumps({"facts":info,"records":cases},separators=(",",":")))
else:
    print(json.dumps(info,sort_keys=True))
