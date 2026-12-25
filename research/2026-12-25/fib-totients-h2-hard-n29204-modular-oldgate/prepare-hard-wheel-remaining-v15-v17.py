"""Stage three immutable original wheel progression sources and exact arithmetic records; no Lean."""
from hashlib import sha256
from pathlib import Path
from math import gcd,prod
import json,os,re,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
base=(D/'WiderWheelStream149PlusV14.lean').read_bytes()
assert sha(base)=='767d80f531dcb75e437d83dbe5f02e0c29a75633bb27c2b329010cb1781d1b70'
wa=(P/'hard-n29204-wheel-slices-v11-static.raw.log').read_bytes()
assert sha(wa)=='28d410740ab9f18eecdf2444553ad6058d6fb29d62670c898ecf9f76f518aa98'
wb=next(r for r in json.loads(wa)['results'] if r['sliceCells']==128)
old=(P/'hard-n29204-v1-static.raw.log').read_bytes()
assert sha(old)=='e6ffa80b70912a3798c1201708abc69f46acfd7f367a7051de99ab76ac7fb54e'
n,B,m,L,U,_=json.loads(old)['exactRow'];assert (n,B,m)==(29204,1793133,29204)
A=prod(L);F,F1=0,1
for _ in range(n):F,F1=F1,F+F1
assert F%A==0 and gcd(F//A,A)==1
prev=(P/'hard-n29204-wheel-eligible-v12-static.json').read_bytes()
assert sha(prev)=='234fd06a4295fced623585405124dbbd123b7576f59dc31c47b6c366fb167089'
V13=json.loads(prev)
variants=[
 ('149Minus',15,3,0),('49Plus',16,0,8),('49Minus',17,1,0)
]
S=base.decode()
for name,ver,idx,prefix in variants:
    r,s,a,l,u,h0,c,checked,maxM=wb['streamBounds'][idx]
    assert (1001-a)//s+1==l and (B-a)//s+1==u and (u-l).bit_length()==h0
    assert (u-l+127)//128==c
    prefixCode=S[:S.index('set_option maxRecDepth')]
    prefixCode=prefixCode.replace('WiderWheelStream149PlusV14',f'WiderWheelStream{name}V{ver}')
    prefixCode=prefixCode.replace('block149Plus',f'block{name}').replace('check149Plus',f'check{name}')
    prefixCode=prefixCode.replace('298 1 7 (4+128*i)',f'{s} {a} 7 ({l}+128*i)')
    assert f'apWheelTree 30030 1001 1793133 {s} {a} 7 ({l}+128*i)' in prefixCode
    blocks=[]
    for i in range(c):
        start=l+(i<<7)
        xs=[x for j in range(start,start+128) if 1001 < (x:=s*j+a)<=B and gcd(x,30030)==1]
        Q=prod(xs);R=F%(A*Q)
        assert R%A==0 and R//A==(F//A)%Q and gcd(R//A,Q)==1
        blocks.append([i,start,len(xs),(A*Q).bit_length(),sha(str(Q).encode()),sha(str(R).encode())])
    assert [b[1] for b in blocks]==list(range(l,u,128))
    assert sum(min(u,b[1]+128)-b[1] for b in blocks)==u-l and sum(b[2] for b in blocks)==checked
    assert max(b[3] for b in blocks)==maxM
    if prefix:
        assert prefix==8 and V13['stream']==[s,a,l,u,c]
        assert all(V13['firstEight'][i]==[b[0],b[1],b[3],b[4],b[5]] for i,b in enumerate(blocks[:8]))
    groups=[(lo,min(4,c-lo)) for lo in range(prefix,c,4)]
    source=[]
    if prefix:
        source.append('''theorem prefix8 : Claim 0 8 :=
  fun i _ h => WiderWheelEligible29204V13.firstEightVerified i h
#print axioms prefix8
''')
    for i,(l0,w) in enumerate(groups):
        source.append(f'''set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase{i} : (List.range {w}).all (fun j => check{name} ({l0}+j)) = true := by
  decide +kernel
#print axioms phase{i}

theorem piece{i} : Claim {l0} {l0+w} := @pack {l0} {w} phase{i}
''')
    def j(i,k):
        if i==k:return f'piece{i}'
        h=(i+k)//2
        return '(join '+j(i,h)+' '+j(h+1,k)+')'
    joined=j(0,len(groups)-1)
    if prefix:joined=f'(join prefix8 {joined})'
    tail=f'''
theorem all{c} : Claim 0 {c} := {joined}
#print axioms all{c}

theorem original{name} :
    checkProgression c29204 30030 1001 1793133 {a} {s} = true :=
  @exactOldProgressionBySlices 29204 (powers ex) 30030 1001 1793133 {a} {s} 7 {c}
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi => all{c} i (Nat.zero_le i) hi)
#print axioms original{name}
end WiderWheelStream{name}V{ver}
'''
    o=D/f'WiderWheelStream{name}V{ver}.lean';o.open('x').write(prefixCode+'\n'.join(source)+tail)
    b=o.read_bytes()
    result={'scope':'one original progression, exact finite numeric replay only and source staged',
            'source':[o.name,len(b),sha(b)],'stream':[r,s,a,l,u,7,c],'completeWheel':False,'completeRow':False,
            'wheelReplaySHA':sha(wa),'typedTemplateSourceSHA':sha(base),
            'groups':groups,'reusedVerifiedPrefix':prefix,'exactWheelCells':checked,
            'maxModulusBits':maxM,'independentExactValues':blocks}
    j0=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
    (P/f'hard-n29204-wheel-stream{name.lower()}-v{ver}-static.json').open('xb').write(j0)
    print(name,'source',len(b),sha(b),'replay',len(j0),sha(j0),'groups',len(groups),'alreadyProved',prefix)
