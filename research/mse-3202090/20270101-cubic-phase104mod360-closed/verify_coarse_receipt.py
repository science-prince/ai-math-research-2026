from pathlib import Path
import re,json,hashlib
from collections import defaultdict
T=json.loads(Path('../whole_coarse_candidate.json').read_text())
assert (T['J'],T['D'],T['phase'],T['refinement'])==(2944,360,104,7)
C=T['candidates']; assert len(C)==2177 and C==sorted(set(C))
a=Path('CoarseInputs.lean').read_text()
assert C==[j for _,ls in re.findall(r'^def keys(\d+) : List Nat := (.*)$',a,re.M) for j in json.loads(ls)]
m=Path('CoarseMarks.lean').read_text()
cache={int(l):set(json.loads(s)) for l,s in re.findall(r'^def residueList(\d+) : List Nat := (.+)',m,re.M)}
assert [(l,sorted(cache[l])) for l in sorted(cache)]==[(l,ys) for l,ys in T['marks']]
assert len(cache)==158 and sum(map(len,cache.values()))==586
ells=sorted(cache); payload=[]
for i in range(7):
 src=Path(f'CoarseRules{i}.lean').read_text()
 a=re.findall(r'^def decisions\d+ : List Decision360 := \[(.*)\]$',src,re.M)
 assert len(a)==5
 for rs in a:
  for fact,i0,h0,rf in re.findall(r'\.factor (\d+)|\.direct (\d+) (\d+)|\.refine7 #\[([^\]]*)\]',rs):
   if fact: payload.append(['factor',int(fact)])
   elif i0: payload.append(['direct',ells[int(i0)],int(h0)])
   else:
    v=[]
    for tail,idx,h in re.findall(r'(\.tail)|\.period (\d+) (\d+)',rf):
      v.append(['tail'] if tail else ['witness',ells[int(idx)],int(h)])
    assert len(v)==7
    payload.append(['refined',v])
assert payload==[xs[1:] for xs in T['rules']]
assert [i for i,*_ in T['rules']]==C
M=defaultdict(set); used=0; split=0; tails=set(); nFact=0;nDirect=0;nFine=0
ext={(int(q),int(e)) for j,q,e in (r.split() for r in Path('../residual-independent.tsv').read_text().splitlines()[1:]) if int(j)>=2944 and int(e)%360==104}
for i,r in zip(C,payload):
 q=25+24*(2944+i)
 if r[0]=='factor':
   d=r[1]; assert 1<d<q and q%d==0; nFact+=1; continue
 if r[0]=='direct': jobs=[(360,104,r[1],r[2])];nDirect+=1
 else:
   jobs=[];split+=1
   for b,v in enumerate(r[1]):
    e=104+360*b
    if v[0]=='tail': tails.add((q,e))
    else: jobs.append((2520,e,v[1],v[2]));nFine+=1
 for d,e,l,h in jobs:
  assert pow(q,d*h,l)==1
  for k in range(h):M[l].add((pow(q,e+d*k,l)-q)%l);used+=1
assert (nFact,nDirect,nFine,split)==(1093,1050,237,34)
assert M==cache and tails==ext and len(tails)==1
T0=Path('timing.log').read_text()
names=['SevenFinePhases','CoarseInputs','CoarseCandidates','CoarseMarks']+[f'CoarseRules{i}' for i in range(7)]+[
 'CoarseTerminal','CoarseUnbounded','CombinedResidual']
rows=[]
for k in names:
 s=Path(k+'.lean').read_bytes(); l=Path(k+'.actual.log').read_bytes(); o=Path(k+'.olean').read_bytes()
 y=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",l.decode(),re.M)
 assert [a.split('.')[-1] for a,_ in y]==re.findall(r'^#print axioms (\S+)',s.decode(),re.M),k
 assert all(set(re.split(r',\s*',r.strip()))<={'propext','Classical.choice','Quot.sound',''} for _,r in y),k
 t=re.findall(rf'^{k} EXIT=0 NANOSEC=(\d+) OLEAN=(\d+)$',T0,re.M)
 assert len(t)==1 and int(t[0][1])==len(o),k
 rows.append(dict(module=k,exit0=True,seconds=int(t[0][0])/1e9,bytes=len(o),audits=len(y),
   source_sha256=hashlib.sha256(s).hexdigest(),raw_sha256=hashlib.sha256(l).hexdigest(),object_sha256=hashlib.sha256(o).hexdigest()))
independent=Path('coarse-independent.actual.log').read_text().strip()
assert 'EXACT_PROSPECTS=2177 FACTORS=1093 DIRECT=1050 REFINED_PARENT_ROWS=34 REFINED_MODULAR=237 VERIFIED_KNOWN_TAIL=1' in independent
assert len(rows)==14 and sum(r['audits'] for r in rows)==207
print(json.dumps(dict(pinned_lean='4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
   selected_phase360=104,coarse_covers_fine_phases=[104+360*x for x in range(7)],distinct_previous_closed_phase=2480,
   independently_confirmed_2177=len(C),direct_factors=nFact,direct_coarse_witnesses=nDirect,refined_parent_count=split,
   refined_modular_witnesses=nFine,exact_preproved_tails=sorted(tails),moduli=158,marked_nonresidues=586,replayed_lifts=used,
   remaining_phase_residues=832,current_all_phase_prefix=7040,independent_direct=independent,actual_modules=14,
   standard_only_audits=207,certificate_reviews=rows),indent=2))
