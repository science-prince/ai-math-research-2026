"""Source-only exactly equivalent split of the highest-cost planned contiguous window."""
from pathlib import Path
from hashlib import sha256
import re,json
D=Path(__file__).resolve().parent; B=D.parent
H=lambda a:sha256(a).hexdigest()
M=(B/'candidates/CANDIDATE-MANIFEST.json').read_bytes();assert H(M)=='d9440a247957e36e6a450e7cdb7f5e4156bea08d94b443e561dc5212c5902ed1'
m=json.loads(M)['plans'][7]; assert m['part']==8 and m['interval']==[22261,22772] and m['oldProbeProxy']==5127
P=(B/'PRIMARY-REBLOCK-PLAN.json').read_bytes();assert H(P)=='351febad5a1ae19b7a08e70611db4fe73b45264bd7df27a56f3b6836f6bc1c13'
p=json.loads(P)['staticPrimary']['batches'][7]; assert p['range']==m['interval'] and p['routeBytesSHA']==m['unchangedRouteSHA']
src,nb,sh=m['source'];br=(B/'candidates'/src).read_bytes();assert len(br)==nb and H(br)==sh;s=br.decode()
R=list(re.finditer(r'^private def rowList(\d+) : List Row := \[',s,re.M));W=list(re.finditer(r'^private def word(\d+) : Nat := (\d+)$',s,re.M))
z0=s.index('private def residualPacket : Packet :=');z1=s.index('theorem covered : Claim 22261 22772 :='); head=s[:R[0].start()]
rows={int(r[1]):s[r.start():R[i+1].start() if i+1<len(R) else z0] for i,r in enumerate(R)}
words={int(w[1]):(int(w[2]),s[w.start():W[i+1].start() if i+1<len(W) else z1]) for i,w in enumerate(W)}
assert sorted(rows)==[q['n'] for q in p['exactResiduals']] and H(b''.join(v.to_bytes(32,'little') for v,_ in words.values()))==p['routeBytesSHA']
assert [(v[0],v[2]) for v in p['words']]==[(k,v[0]) for k,v in words.items()]
def glue(op,ar):
    if len(ar)==1:return ar[0]
    k=len(ar)//2;return '('+op+' '+glue(op,ar[:k])+' '+glue(op,ar[k:])+')'
results=[]
for suffix,lo,hi,cap in [('A',22261,22580,853),('B',22581,22772,4274)]:
    n='WiderH2V38Part08'+suffix
    here=[k for k in rows if lo<=k<=hi]; sub=[k for k in words if lo<=k<=hi]
    assert sub==list(range(lo,hi+1,32)) and sub[-1]+31==hi
    assert sum(q['oldEstimatedProbes'] for q in p['exactResiduals'] if q['n'] in here)==cap
    for k in here:
        rr=re.findall(r'⟨'+str(k)+r',.*?⟩',rows[k]);assert len(rr)==1
        assert H(rr[0].encode())==next(q['rowSHA256'] for q in p['exactResiduals'] if q['n']==k)
    text=(head.replace('WiderH2V38Part08',n)+''.join(rows[k] for k in here)+
         'private def residualPacket : Packet := '+glue('unite',[f'rowPacket{k}' for k in here])+'\n\n'+
         ''.join(words[k][1] for k in sub)+f'theorem covered : Claim {lo} {hi} := '+glue('glue',[f'interval{k}' for k in sub])+
         f'\n\n#print axioms covered\nend {n}\n').encode()
    f=D/(n+'.lean');f.open('xb').write(text)
    results.append(dict(scope=[lo,hi],untouchedResiduals=here,routeStarts=sub,source=[f.name,len(text),H(text)],proxy=cap,
        routeSHA256=H(b''.join(words[k][0].to_bytes(32,'little') for k in sub)),expectedAudit=n+'.covered'))
n='WiderH2V38Part08Split';t=f'''import WiderH2V38Part08A
import WiderH2V38Part08B

namespace {n}
open WiderH2WindowProd

theorem covered : Claim 22261 22772 :=
  glue WiderH2V38Part08A.covered WiderH2V38Part08B.covered

#print axioms covered
end {n}
'''.encode()
f=D/(n+'.lean');f.open('xb').write(t)
v=dict(scope='Static unchanged source split only. No checked module, no new coverage or official submission.',
  previousLedgerSHA='b9e3909213b002b38f210f1d599b1adb6e5c5f763cff54be5451c9120425741c',originalHypothesisSource=m['source'],originalRange=m['interval'],
  parts=results,join=dict(source=[f.name,len(t),H(t)],expectedAudit=n+'.covered',requiresBothPreviousStrictSuccessful=True))
out=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode();(D/'STATIC-MANIFEST.json').open('xb').write(out);print('split',[(z['scope'],z['proxy']) for z in results],H(out))
