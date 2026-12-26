
# Explicit per-occurrence references; the Lean kernel independently checks every source-bound link.
from pathlib import Path
import json,sys, subprocess,hashlib
P=Path("lts-research-recovery")
def stage(stem):return next(P.glob(stem+'*'))
F=stage('20261226-deeper-v775')
C=stage('20261226-deeper-v778')
R=stage('20261226-deeper-v784')
L=stage('20261226-deeper-v785-v786')
A=stage('20261226-deeper-v787')
RR=[R/'raw-arc-literal-data.json',L/'literal-square-log-data.json',A/'literal-acute-and-zero-data.json',C/'exact-cover-tree.json',F/'generate-literal-corpus.py']
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def j(f):return json.loads(f.read_text())
raw,log,ac,cov=[j(f) for f in RR[:4]]
data=[raw['rows'],log['rows'],ac['acute'],ac['zero']]
cs=json.loads(subprocess.check_output([sys.executable,str(RR[4]),'--json'],timeout=15))['records']
assert len(cs)==len(cov['positiveBoxes'])==55
rows={}
def powe(q,t):return q*q if t else q
for k,dt in enumerate(data):
  for ii,r in enumerate(dt):
    n,si,sj,x0,x1,y0,y1,*tail=r
    i,j=sorted((si,sj))
    if k==2: tail=tail[1:]
    u,v,w,d=tail[:4]
    bs=(12,9,6,999)[k]
    lo,hi=[v+[5013]*7 for v in cov['positiveBoxes'][n]]
    assert 0<=i<j<14 and ((k in (1,2,3))==(i<2)) and ((k==2)==(j<2))
    assert [x0,x1,y0,y1]==[powe(q,t) for q,t in [(lo[i],k in (2,3)),(hi[i],k in (2,3)),(lo[j],k==2),(hi[j],k==2)]]
    assert (i<7 or u==0) and (j<7 or v==0)
    vec=[0]*7
    if i<7:vec[i]=u
    if j<7:vec[j]=v
    key=n,si,sj,d,w,tuple(vec)
    assert key not in rows
    rows[key]=[k,ii//bs,ii%bs]
used={}
RFS=[]
for n,c in enumerate(cs):
    H=[]
    for _,ww in c['walks']:
      W=[]
      for i,j,wrap,vec,w in ww:
        ref=rows.get((n,i,j,c['denom'],w,tuple(vec))) or rows[n,j,i,c['denom'],w,tuple(vec)]
        used[tuple(ref)]=used.get(tuple(ref),0)+1
        W.append(ref)
      H.append(W)
    RFS.append(H)
assert len(used)==len(rows)==617 and sum(used.values())==940
facts=dict(cells=55,walks=sum(map(len,RFS)),unique=len(used),occurrences=sum(used.values()),uniqueByClass=list(map(len,data)),
           directedOccurrencesByClass=[sum(v for r,v in used.items() if r[0]==k)for k in range(4)],
           sourceInputSHA256={str(f):sha(f) for f in RR})
def listf(s):return "["+",".join(s)+"]"
def fmt(ref):return "⟨"+",".join(map(str,ref))+"⟩"
def hints(H):return listf(listf(map(fmt,W)) for W in H)

def lean():
 out=['namespace A023393UnifiedArcDispatch\nopen A023393FinalLiteralCertificates']
 for k,j in enumerate(range(0,55,3)):
  out.append(f'def hints{k} : List (List (List Ref)) := ['+",\n".join(hints(H) for H in RFS[j:j+3])+']')
  out.append(f'set_option maxRecDepth 25000 in\nset_option maxHeartbeats 3500000 in\nprivate theorem block{k}_checked :\n    (List.range\' {j} {min(3,55-j)}).all (fun n => match table[n]? with\n      | none=>false\n      | some C=>cellOK n C ((hints{k}[n-{j}]?).getD []))=true := by decide +kernel')
 out.append('def hints : List (List (List Ref)) := '+ ' ++ '.join(f'hints{k}' for k in range(19)))
 # Chunked indexing via the bounded finite interval; definitional lookup branch is exactly the checked one.
 out.append("def hintAt (n : Nat) : List (List Ref) :=")
 for k,j in enumerate(range(0,55,3)):
  out.append(f"  if n<{j+3} then (hints{k}[n-{j}]?).getD [] else")
 out.append("  []")
 out.append(r"""
def dispatchOK (n : Nat) : Bool :=
  match table[n]? with
  | none=>false
  | some C=>cellOK n C (hintAt n)

theorem exact_dispatch (n : Nat) (h : n<55) : dispatchOK n=true := by
""")
 out.extend(f"  by_cases u{k} : n<{j+3}\n  · have hn : n∈List.range' {j} {min(3,55-j)} := List.mem_range'_1.2 ⟨by omega,by omega⟩\n    simpa only [dispatchOK,hintAt,"+",".join(f"if_neg u{q}"for q in range(k))+(f",if_pos u{k}"if k else "if_pos u0")+f"] using List.all_eq_true.mp block{k}_checked n hn" for k,j in enumerate(range(0,54,3)))
 out.append("  have hn : n∈List.range' 54 1 := List.mem_range'_1.2 ⟨by omega,by omega⟩\n  have u18 : n<57 := by omega\n  simpa only [dispatchOK,hintAt,"+",".join(f"if_neg u{q}"for q in range(18))+",if_pos u18] using List.all_eq_true.mp block18_checked n hn")
 out.append(r"""
theorem every_directed_arc {n : Nat} (h : n<55) {C : LiteralLeaf} (hc : table[n]?=some C)
    {w : LiteralWalk} (hw : w∈C.arcs) {e : LiteralStep} (he : e∈w.steps) :
    ∃ r d, lookup r=some d ∧ descriptorOK n r.kind C.geometry.divisor e d=true := by
  have H := exact_dispatch n h
  unfold dispatchOK at H
  rw [hc] at H
  exact one_arc_link H hw he

theorem total_occurrences : (table.flatMap (fun c=>c.arcs.flatMap (·.steps))).length=940 := by decide +kernel

end A023393UnifiedArcDispatch
#print axioms A023393UnifiedArcDispatch.exact_dispatch
#print axioms A023393UnifiedArcDispatch.every_directed_arc
#print axioms A023393UnifiedArcDispatch.total_occurrences
""")
 return '\n'.join(out)+'\n'
Q=lean()
facts.update(hintsSHA256=hashlib.sha256(Q.encode()).hexdigest())
if '--lean' in sys.argv:print(Q,end='')
elif '--json' in sys.argv: print(json.dumps({'info':facts,'hints':RFS},sort_keys=True,separators=(',',':')))
else: print(json.dumps(facts,sort_keys=True))
