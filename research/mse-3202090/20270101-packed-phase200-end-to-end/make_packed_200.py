#!/usr/bin/env python3
"""Generate inlined finite modular witness data; Lean independently verifies each packet."""
from pathlib import Path
from collections import Counter
import re, json
raw=0
tag=Counter()
blocks={}
for p in Path('../group120').glob('GroupCert200_*.lean'):
    if not re.fullmatch(r'GroupCert200_[0-9]+\.lean',p.name): continue
    for line in p.read_text().splitlines():
        m=re.match(r'^def certs([0-9]+) : List Decision360 := \[(.*)\]$',line)
        if not m: continue
        i=int(m[1])
        raw+=len(line.encode())+1
        children=[]
        for a in re.findall(r'\.refine7 #\[[^\]]*\]|\.factor \d+|\.direct \d+ \d+',m[2]):
            if a.startswith('.refine7'):
                subs=tuple(tuple(s.split()) for s in a[11:-1].split(','))
                assert len(subs)==7,(a,subs)
                children.append(('refine7',subs))
            elif a.startswith('.factor'):
                children.append(('factor',int(a.split()[1])))
            else:
                _,q,h=a.split();children.append(('direct',int(q),int(h)))
        assert re.sub(r'\.refine7 #\[[^\]]*\]|\.factor \d+|\.direct \d+ \d+|,|\s','',m[2])=='',i
        words=[]
        def scalar(k,x):
            tag[k]+=1
            if k in ('direct','period'):
                ix,h=map(int,x)
                assert 0<=ix and 1<=h<=3
                z=2+3*ix+h-1
                assert z<32768
                return z
            if k=='factor':
                d=int(x[0]); assert 0<d<32768
                return 32768+d
            assert k=='tail' and not x
            return 1
        for k,*x in children:
            if k=='refine7':
                tag[k]+=1; words.append(0)
                for a,*b in x[0]: words.append(scalar(a[1:],b))
            else: words.append(scalar(k,x))
        tape=sum(v<<(16*k) for k,v in enumerate(words))
        def unpack(n, ws):
            k=0; ans=[]
            def one(t,direct):
                if t>=32768: return ('factor',t-32768)
                if t==1:
                    assert not direct;return ('tail',)
                assert t>=2
                return ('direct' if direct else 'period',(t-2)//3,(t-2)%3+1)
            for _ in range(n):
                v=ws[k];k+=1
                if v:
                    ans.append(one(v,True))
                else:
                    a=[one(w,False) for w in ws[k:k+7]];k+=7
                    ans.append(('refine7',tuple(tuple([f'.{z[0]}',*map(str,z[1:])]) for z in a)))
            assert k==len(ws)
            return ans
        assert unpack(len(children),[(tape>>(16*r))%65536 for r in range(len(words))])==children
        blocks[i]=(len(words),hex(tape),len(children))
assert list(sorted(blocks))==list(range(20))
have=['import PackedWitnessTape',*(f'import GroupCert200_{i}' for i in range(4)),'',
      'namespace CubicPackedPhase200',
      'open CubicPackedWitnessTape CubicSevenFinePhases CubicGroupCoarseMarks GroupCoarse200','']
for i,(n,x,_) in sorted(blocks.items()):
    have+=['set_option maxHeartbeats 85000000 in','set_option maxRecDepth 45000 in',
           f'theorem tape{i} : check 2944 200 unionMarks ks{i} {n} {x} = true := by decide +kernel',
           f'#print axioms tape{i}']
have+=['end CubicPackedPhase200','']
result='\n'.join(have)
Path('PackedPhase200.lean').write_text(result)
print(json.dumps(dict(rows=sum(x[2] for x in blocks.values()),packets=len(blocks),word_count=sum(x[0] for x in blocks.values()),
    literal_before=raw,literal_after=sum(len(x[1]) for x in blocks.values()),all_target_lean_bytes=len(result.encode()),
    tags=tag),sort_keys=True))
