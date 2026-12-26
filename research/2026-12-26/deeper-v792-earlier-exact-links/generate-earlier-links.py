
from pathlib import Path
import json,sys,runpy,hashlib
P=Path('lts-research-recovery')
D=P/'20261226-deeper-v790-early-corpus-transport';M=json.loads((D/'MANIFEST.json').read_bytes())
p=D/'early-corpus-exact.json';b=p.read_bytes();assert M['artifacts'][p.name]['sha256']==hashlib.sha256(b).hexdigest()
J=json.loads(b);nRows=62
assert len(J['rows'])==len(J['boxes'])==nRows and J['facts']['signedSteps']==904
W=runpy.run_path(str(P/'20261226-deeper-v760-first-band-closure/first-band-exact-replay.py'))
shapes=J['chartModes']
charts=[]
for sh,z in shapes:
 m,s=W['atlas'][sh]
 left=[6,1,*m[:2],0,*m[2:]] if z==0 else [6,*m[:2],0,*m[2:],1]
 right=[6]
 for k in range(7):right.extend([k+7]+[r for r,c in zip(m,s) if c==k])
 charts.append([left,right])

choices=[12,9,6,6,6]
by={}
allR={}
for k,rows in enumerate(J['arcRows']):
 for z,r in enumerate(rows):
  n,i,j,*f=r
  x,y=sorted((i,j))
  a,b,c,d,*t=f
  if k==2:t=t[1:]
  u,v,w,D0,*_=t
  k0=n,i,j,D0,w
  assert 0<=x<y<14 and ((k!=0)==(x<2)) and ((k==2)==(y<2))
  B=J['boxes'][n]
  L,U=B['lower']+[5013]*7,B['upper']+[5013]*7
  zfun=lambda pp,m:m*m if pp else m
  assert (a,b,c,d)==(zfun(k in (2,3,4),L[x]),zfun(k in (2,3,4),U[x]),zfun(k==2,L[y]),zfun(k==2,U[y]))
  assert (x<7 or u==0) and (y<7 or v==0)
  coeff=[0]*7
  if x<7:coeff[x]=u
  if y<7:coeff[y]=v
  key=(*k0,tuple(coeff))
  assert key not in by
  h=(k,z//choices[k],z%choices[k]); by[key]=h
  allR[h]=False
refs=[]
hit=[0]*5
for n,C in enumerate(J['rows']):
 chart=charts[J['boxes'][n]['chartClass']]
 record=[]
 for weight,walk in C['walks']:
  obs=[]
  for s,t,wrap,coeff,c in walk:
   u,v=(t,s) if wrap else (s,t)
   assert any(u in U and v in U and U.index(u)<U.index(v) for U in chart)
   assert not any(u in U and v in U and U.index(u)>U.index(v) for U in chart)
   key=(n,s,t,C['denom'],c,tuple(coeff))
   z=by.get(key) or by[n,t,s,C['denom'],c,tuple(coeff)]
   allR[z]=True;hit[z[0]]+=1;obs.append(z)
  record.append(obs)
 refs.append(record)
assert all(allR.values()) and len(allR)==604 and sum(hit)==904
def L(xs):return '['+','.join(xs)+']'
def A(xs):return '#'+L(xs)
def ints(xs):return L(map(str,xs))
def B(z):return '⟨'+','.join(map(str,z))+'⟩'
def cell(z):return L(L(map(B,w))for w in z)

def proof_blocks(first,count,packet=4):
 Out=[]
 for k,j in enumerate(range(0,nRows,packet)):
  Out.append(f"  {'by_cases hb'+str(k)+' : n<'+str(j+packet)+chr(10)+'  · ' if j+packet<nRows else ''}"
       f"have hn : n∈List.range' {j} {min(packet,nRows-j)} := List.mem_range'_1.2 ⟨by omega,by omega⟩")
  h=[f'if_neg hb{x}'for x in range(k)]
  if j+packet<nRows:h+=[f'if_pos hb{k}']
  else:
   Out.append(f"    have hb{k} : n<{j+packet} := by omega".replace("    ","  ",1))
   h+=[f'if_pos hb{k}']
  pad='    ' if j+packet<nRows else '  '
  Out.append(pad+f"simpa only [{first},{count},"+','.join(h)+f"] using List.all_eq_true.mp block{k}_checked n hn")
 return '\n'.join(Out)+'\n'
def main():
 S=['namespace A023393EarlierJoin\nopen A023393FinalLiteralCertificates A023393UnifiedArcDispatch A023393LiteralChartOrders']
 S.append("def charts : Array ChartPair := "+A('⟨'+ints(a)+','+ints(b)+'⟩'for a,b in charts))
 S.append(r"""
def chartAtEarly (n : Nat) : ChartPair :=
  charts[(A023393EarlierStructure.chartKey[n]?).getD 0]?.getD ⟨[],[]⟩

def ancillaries (n : Nat) (C : LiteralLeaf) : Bool :=
  (C.arcs.all (fun w=>w.steps.all (orderOK (chartAtEarly n)))) &&
  (C.geometry.terms.all (fun t=>rowTags.any (earlyDomainOK n t)) && decide (earlyHi n 4+earlyHi n 5≤6390))

def mappedCell (n : Nat) (C : LiteralLeaf) (h : List (List Ref)) : Bool :=
  earlyCellOK n C h && ancillaries n C
""")
 for k,j in enumerate(range(0,nRows,4)):
  S.append(f"def hints{k} : List (List (List Ref)) := ["+",\n".join(cell(h)for h in refs[j:j+4])+"]")
  S.append(f"set_option maxRecDepth 22000 in\nset_option maxHeartbeats 4500000 in\nprivate theorem block{k}_checked :\n"
    f"    (List.range' {j} {min(4,nRows-j)}).all (fun n => match earlyLeaf n with\n"
    f"      | none=>false\n      | some C=>mappedCell n C ((hints{k}[n-{j}]?).getD []))=true := by decide +kernel")
 S.append("def hintsAt (n : Nat) : List (List Ref) :=")
 for k,j in enumerate(range(0,nRows,4)):S.append(f"  if n<{j+4} then (hints{k}[n-{j}]?).getD [] else")
 S.append("  []")
 S.append(r"""
def allData (n : Nat) : Bool :=
  match earlyLeaf n with
  | none=>false
  | some C=>mappedCell n C (hintsAt n)

theorem exact_all_data (n : Nat) (h : n<62) : allData n=true := by
""".rstrip())
 S.append(proof_blocks("allData","hintsAt"))
 S.append(r"""
theorem specific_data {n : Nat} (h : n<62) {C : LiteralLeaf} (hc : earlyLeaf n=some C) :
    earlyCellOK n C (hintsAt n)=true ∧
    (C.arcs.all (fun w=>w.steps.all (orderOK (chartAtEarly n))))=true ∧
    (C.geometry.terms.all (fun t=>rowTags.any (earlyDomainOK n t)))=true ∧
    earlyHi n 4+earlyHi n 5≤6390 := by
  have H := exact_all_data n h
  unfold allData at H
  rw [hc] at H
  have X := Bool.and_eq_true_iff.mp H
  have Y := Bool.and_eq_true_iff.mp X.2
  have Z := Bool.and_eq_true_iff.mp Y.2
  exact ⟨X.1,Y.1,Z.1,of_decide_eq_true Z.2⟩

theorem each_early_step {n : Nat} (h : n<62) {C : LiteralLeaf} (hc : earlyLeaf n=some C)
    {w : LiteralWalk} (hw : w∈C.arcs) {e : LiteralStep} (he : e∈w.steps) :
    ∃ r d, earlyLookup r=some d ∧ descOK n r.kind C.geometry.divisor e d=true :=
  earlyLink (specific_data h hc).1 hw he

end A023393EarlierJoin
#print axioms A023393EarlierJoin.exact_all_data
#print axioms A023393EarlierJoin.specific_data
#print axioms A023393EarlierJoin.each_early_step
""")
 return '\n'.join(S)+'\n'
s=main()
if '--lean' in sys.argv:print(s,end='')
elif '--json' in sys.argv:print(json.dumps(dict(refs=refs,charts=charts,keys=shapes,arcOccurrences=hit,
 total=sum(hit),uniques=len(allR),sourceSHA256=hashlib.sha256(p.read_bytes()).hexdigest()),sort_keys=True,separators=(',',':')))
else:print(json.dumps(dict(occurrences=hit,total=sum(hit),uniques=len(allR),charts=len(charts),leanBytes=len(s.encode()))))
