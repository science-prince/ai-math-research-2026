from pathlib import Path
import json,hashlib,re
from collections import defaultdict
T=json.loads(Path('../whole_phase_candidate.json').read_text())
assert (T['J'],T['W'],T['D'],T['phase'])==(2944,8554514,2520,2480)
ks=list(map(int,T['candidates']))
assert len(ks)==len(set(ks))==1031 and sorted(ks)==ks and all(0<=i<T['W'] for i in ks)
a=Path('WholeInputs.lean').read_text()
data_a=[]
for _,w in re.findall(r'^def keys(\d+) : List Nat := (.*)$',a,re.M):data_a.extend(json.loads(w))
assert data_a==ks
m=Path('WholeMarks.lean').read_text()
marks={}
for l,v in re.findall(r'^def masks(\d+) : Marks := (.*)$',m,re.M):
 l=int(l)
 if v.startswith('.listed '): marks[l]=set(json.loads(v[8:]))
 else:
  w=int(v[6:],16); marks[l]={j for j in range(w.bit_length()) if w>>j&1}
assert sorted((l,sorted(ys)) for l,ys in marks.items())==[(l,ys) for l,ys in T['marks']]
ells=sorted(marks)
assert len(ells)==38 and sum(map(len,marks.values()))==118
rs=[]
for index in range(17):
 w=Path(f'WholeRule{index:02}.lean').read_text()
 p=re.findall(r'\.(factor|period)\s+(\d+)(?:\s+(\d+))?',w)
 assert len(p)==(7 if index==16 else 64),index
 for k,v,h in p:rs.append((k,int(v) if k=='factor' else ells[int(v)],int(h) if h else 0))
assert rs==[(k,d,h) for _,k,d,h in T['certs']]
z=defaultdict(set); lifts=0
for i, (k,d,h) in zip(ks,rs):
 q=25+24*(2944+i)
 if k=='factor':
  assert 1<d<q and q%d==0
  continue
 assert h and pow(q,2520*h,d)==1
 for x in range(h):
  z[d].add((pow(q,2480+2520*x,d)-q)%d);lifts+=1
assert z==marks
assert sum(k=='factor' for k,d,h in rs)==507 and sum(k=='period' for k,d,h in rs)==524

tr=Path('timing.log').read_text()
names=['OneWholePhase','WholeInputs','WholeMarks']+[f'WholeRule{i:02}' for i in range(17)]+[
 'WholeCandidates','WholeTerminal','WholePrefixJoin','WholeUnbounded']
out=[]
for n in names:
 s=Path(n+'.lean').read_bytes(); log=Path(n+'.actual.log').read_bytes(); obj=Path(n+'.olean').read_bytes()
 v=re.findall(rf'^{n} EXIT=0 NANOSEC=(\d+) OLEAN=(\d+)$',tr,re.M)
 assert len(v)==1 and int(v[0][1])==len(obj)
 assert 'sorryAx' not in log.decode() and 'error:' not in log.decode()
 audits=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log.decode(),re.M)
 assert all(set(re.split(r',\s*',aa.strip()))<={'propext','Classical.choice','Quot.sound',''} for _,aa in audits)
 assert [nm.split('.')[-1] for nm,_ in audits]==re.findall(r'^#print axioms (\S+)',s.decode(),re.M)
 out.append(dict(module=n,exit0=True,seconds=int(v[0][0])/1e9,olean_bytes=len(obj),audits=len(audits),
  source_sha256=hashlib.sha256(s).hexdigest(),stdout_sha256=hashlib.sha256(log).hexdigest(),olean_sha256=hashlib.sha256(obj).hexdigest()))
assert len(out)==24 and sum(r['audits'] for r in out)==65
extra=Path('independent_phase.actual.log').read_text().strip()
assert 'EXACT_CANDIDATES=1031 FACTORS=507 PRIME_MODULAR_WITNESSES=524 DIRECT_CUBIC_COMPARISONS=39629 MISMATCH=0' in extra
print(json.dumps(dict(pinned_lean='4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',q_bound_removed=True,
 m_modulus=2520,m_residue=2480,width_numeric=8554514,all_grid_lanes=8557458,candidates=1031,
 verified_proper_factors=507,verified_modular_witnesses=524,moduli=38,checked_nonresidues=118,verified_lifts=lifts,
 independent_literal_check=extra,standard_only_audits=65,actual_modules=24,receipt=out),indent=2))
