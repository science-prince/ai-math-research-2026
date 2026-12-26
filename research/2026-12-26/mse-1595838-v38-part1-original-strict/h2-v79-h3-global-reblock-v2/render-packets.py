"""Render exact planned Word/Row inputs as candidate local Lean modules (no compile)."""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
from functools import lru_cache
import json,re
D=Path(__file__).resolve().parent; B=D.parent; R=B/'h2-cached-segments-v79'
H=lambda b:sha256(b).hexdigest()
def pin(p,h,b=None):
    a=p.read_bytes();assert p.is_file() and not p.is_symlink() and H(a)==h and (b is None or len(a)==b),p
    return a
primary=pin(D/'PRIMARY-REBLOCK-PLAN.json','351febad5a1ae19b7a08e70611db4fe73b45264bd7df27a56f3b6836f6bc1c13')
plan=json.loads(primary); v=plan['staticPrimary']; assert v['minimumParts']==16
old=json.loads(pin(B/'h2-v79-h3-remainder-plan-v1/STATIC-PLAN.json',plan['originalPlanSHA'])); catalog={w['source'][0]:w['source'] for w in old['windows']}
@lru_cache(None)
def read(src):
    n,b,h=catalog[src]; return pin(R/n,h,b).decode()
def fold(op,S):
    assert S
    if len(S)==1:return S[0]
    k=len(S)//2;return '('+op+' '+fold(op,S[:k])+' '+fold(op,S[k:])+')'
ss='set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\n'
def row_cert(n,s):
    k=str(n); r=f'rowList{k}'; d=f'rowPacket{k}'
    t=f'private def {r} : List Row := [{s}]\n\n'
    for label,expr in (('bound', 'staticBounds'),('prime','primeLists'),('small','(fun r => decide (smallCoprime r))'),('wheel','wheeled'),('gap','(fun r => decide r.cheapGap)')):
      t+=ss+f'private theorem {label}{k} : {r}.all {expr} = true := by decide +kernel\n\n'
    t+=f'private def {d} : Packet :=\n  ⟨{r}.map Row.n, allCertified {r} '+ ' '.join(label+k for label in ('bound','prime','small','wheel','gap'))+'⟩\n\n'
    return t,d
def word_cert(n,a):
    return f'''private def word{n} : Nat := {a}
{ss}private theorem checked{n} : WiderH2Route.verifyBlock {n} 32 word{n} = true := by decide +kernel
private theorem marked{n} : WiderH2VerifiedChunk.markerOK {n} 32 word{n} residualPacket.indices = true := by decide +kernel
private theorem interval{n} : Claim {n} {n+31} := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked{n} marked{n}
    residualPacket.sound (x-{n}) (by omega)
  have hn : {n}+(x-{n})=x := by omega
  simpa only [hn] using h

'''
ap=ArgumentParser();ap.add_argument('--compare',action='store_true');a=ap.parse_args()
F=D/'candidates'
if not a.compare:F.mkdir(mode=0o700)
items=[];covered=20020; special=[]
for k,p in enumerate(v['batches'],1):
    lo,hi=p['range']; assert lo==covered+1 and hi-lo+1==p['rows'] and hi-lo+1<=512; covered=hi
    ns=f'WiderH2V38Part{k:02d}'
    imports=['WiderH2AdaptiveDevCore']; certs=[]; pnames=[]
    for z in p['exactResiduals']:
        n=z['n']; s=read(z['originalSource']); m=re.findall(r'^  (⟨'+str(n)+r',.*⟩),?$',s,re.M); assert len(m)==1 and H(m[0].encode())==z['rowSHA256']
        if z['existingWitness']:
            assert n==23869 and z['existingWitness']=='WiderRaw23869ComparisonV9.comparison' and z['effectiveEstimatedProbes']==0
            imports.append('WiderRaw23869ComparisonV9');special.append(k)
            d='hard23869Packet'
            t=f'''private def {d} : Packet :=
  ⟨[23869], by
    intro i hi
    have he : i = 23869 := List.eq_of_mem_singleton hi
    subst i
    exact {z['existingWitness']}⟩

'''
        else:t,d=row_cert(n,m[0]);assert z['effectiveEstimatedProbes']==z['oldEstimatedProbes']
        certs.append(t);pnames.append(d)
    w=[]
    for n,s0,p0 in p['words']:
        s=read(s0);vs=re.findall(r'^private def word'+str(n)+r' : Nat := (\d+)$',s,re.M)
        assert vs==[str(p0)];w.append((n,p0))
    assert [n for n,_ in w]==list(range(lo,hi+1,32)); assert H(b''.join(x.to_bytes(32,'little') for _,x in w))==p['routeBytesSHA']
    h=''.join('import '+imp+'\n' for imp in imports)+f'\nnamespace {ns}\nopen WiderResidualData WiderResidualBatch WiderH2WindowProd\n\n'
    rp=fold('unite',pnames) if pnames else 'emptyPacket'
    t=(h+''.join(certs)+f'private def residualPacket : Packet := {rp}\n\n'+''.join(word_cert(n,vv) for n,vv in w)+
      f'theorem covered : Claim {lo} {hi} := '+fold('glue',[f'interval{n}' for n,_ in w])+f'\n\n#print axioms covered\nend {ns}\n').encode()
    out=F/(ns+'.lean')
    if a.compare:assert t==out.read_bytes()
    else:out.open('xb').write(t)
    items.append(dict(part=k,interval=[lo,hi],unchangedRouteSHA=p['routeBytesSHA'],source=[out.name,len(t),H(t)],imports=imports,
        expectedAudit=ns+'.covered',oldProbeProxy=p['estimatedOldProbes'],hard23869Imported=k in special))
assert special==[13] and covered==25460 and len(items)==16
z=dict(scope='Generated exact data-preserving local candidate modules only; not compiled or stock-verified. No case count.',
       staticPrimarySHA=H(primary),plans=items,requiresPrecedingContiguousThrough=20020)
out=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode();p=F/'CANDIDATE-MANIFEST.json'
if a.compare:assert p.read_bytes()==out
else:p.open('xb').write(out)
print('STATIC',len(items),'exact windows',sum(x["source"][1] for x in items),'bytes','proof reused in',special,H(out))
