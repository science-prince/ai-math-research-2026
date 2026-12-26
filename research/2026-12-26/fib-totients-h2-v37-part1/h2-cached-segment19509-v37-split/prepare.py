"""Losslessly split the exact V79 19509..20020 route, without running Lean."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json,re
D=Path(__file__).resolve().parent;P=D.parent
def sha(b):return sha256(b).hexdigest()
def pin(p,h):
    b=p.read_bytes();assert not p.is_symlink() and sha(b)==h,p
    return b
lo,hi=19509,20020
h='5dacd43b9f232e559cd1e8ca62b1265a578f611030b8fb3a06a541be03d0d6b7'
ledgerHash='fb855a6bba9d10acab456830266d37632995f4909372fafab13cdec36a06c95b'
prior=json.loads(pin(P/'h2-verified-prefix-ledger-15008-with-18151-and-30428-and-31310.actual.json',ledgerHash))
assert prior['range']==[4501,19508] and prior['verifiedUniqueCases']==15011
p=P/'h2-cached-segments-v79/WiderH2Segment19509.lean';raw=pin(p,h);s=raw.decode()
a=pin(P/'audit-restored-v37-v79-inputs-v5.raw.json','ba0e34cb6bfc2cb9dde816e0d77625e2e3a81ae4c34b0f76f0ea3835f4938ead')
A=json.loads(a)
assert A['range']==[lo,hi] and A['sourceSHA256']==h and A['priorLedgerSHA256']==ledgerHash
assert A['words']==16 and A['cases']==512 and A['residualCoprimeProbes']==8702
T={r[0]:r for r in json.loads(pin(P/'h2-adaptive-minimum-cutoff-exact.table.json','e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'))}
def count(n):
    _,B,m,_,_,ds=T[n]
    ans=0
    for r in ds:
        f=(4 if m%2 else 2 if r%2 else 1)*r
        for d in (1,2*r-1 if m%2 else f-1):
            i=max(0,(1001-d)//f+1); j=max(0,(B-d)//f+1)
            ans+=sum(gcd(d+f*x,30030)==1 for x in range(i,j))
    return ans
Rs=list(re.finditer(r'^private def rows(\d+) : List Row := \[',s,re.M))
Ws=list(re.finditer(r'^private def word(\d+) : Nat := (\d+)$',s,re.M))
re0=s.index('private def residualPacket : Packet :=')
we=s.index('theorem covered : Claim 19509 20020 :=')
H=s[:Rs[0].start()]
rows={};words={}
for k,r in enumerate(Rs):
    name=int(r[1]);f=s[r.start():(Rs[k+1].start() if k+1<len(Rs) else re0)]
    nums=[int(n) for n in re.findall(r'⟨(\d+),\d+,(?:true|false),',f)]
    assert nums and f'private def packet{name} : Packet :=' in f
    rows[name]=(nums,f)
for k,w in enumerate(Ws):
    n,v=int(w[1]),int(w[2]);f=s[w.start():(Ws[k+1].start() if k+1<len(Ws) else we)]
    assert f'private theorem interval{n} : Claim {n} {n+31} :=' in f
    words[n]=(v,f)
assert list(words)==list(range(lo,hi+1,32)) and [n for z,_ in rows.values() for n in z]==A['residualRows']
assert sha(b''.join(v.to_bytes(32,'little') for v,_ in words.values()))==A['routePayloadSHA256']
def fold(op,S):
    assert S
    if len(S)==1:return S[0]
    k=len(S)//2
    return '('+op+' '+fold(op,S[:k])+' '+fold(op,S[k:])+')'
parts=[];usedWords=[];usedP=[]
for i,(l,u) in enumerate([(19509,19572),(19573,19636),(19637,19700),(19701,20020)],1):
    w=list(range(l,u+1,32))
    assert w[-1]+31==u
    rr=[k for k,(nn,_) in rows.items() if any(l<=n<=u for n in nn)]
    assert all(all(l<=n<=u for n in rows[k][0]) for k in rr)
    numbers=[n for k in rr for n in rows[k][0]]
    ns=f'WiderH2Segment{l}V37Part{i}'
    a0=H.replace('WiderH2Segment19509',ns)
    a1=''.join(rows[r][1] for r in rr)
    a2='private def residualPacket : Packet := '+fold('unite',[f'packet{x}' for x in rr])+'\n\n'
    a3=''.join(words[z][1] for z in w)
    a4=f'theorem covered : Claim {l} {u} := '+fold('glue',[f'interval{x}' for x in w])+f'\n\n#print axioms covered\nend {ns}\n'
    text=(a0+a1+a2+a3+a4).encode();S=D/(ns+'.lean');S.open('xb').write(text)
    parts.append(dict(part=i,range=[l,u],routeStarts=w,residualGroups=rr,residualRows=numbers,
        admittedTestCounts=[count(n) for n in numbers],source=[S.name,len(text),sha(text)],proof=ns+'.covered',
        wholeRouteWordsSHA=sha(b''.join(words[n][0].to_bytes(32,'little') for n in w))))
    usedWords+=w;usedP+=numbers
assert usedWords==list(words) and usedP==A['residualRows']
assert [sum(x['admittedTestCounts']) for x in parts]==[3762,2763,1751,426]
j=dict(scope='Exact static split only. No Lean compile, coverage credit or stock.',
       source=[p.name,len(raw),h],priorLedgerSHA256=ledgerHash,pinnedArithmeticSHA256=sha(a),exactRowCount=512,parts=parts)
(D/'STATIC-MANIFEST.json').open('x').write(json.dumps(j,indent=2,sort_keys=True)+'\n')
print(json.dumps([dict(l=x['range'],tests=sum(x['admittedTestCounts']),source=x['source']) for x in parts],sort_keys=True))
