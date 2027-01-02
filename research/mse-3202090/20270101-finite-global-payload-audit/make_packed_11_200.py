#!/usr/bin/env python3
from pathlib import Path
import re,tarfile,json,glob,collections
archive=Path('../prime-phase-final/full-local-840-reproduction.tar.gz')
all_ds=set(); records=collections.Counter(); ls={}
with tarfile.open(archive,'r|gz') as tar:
    for f in tar:
        if not f.name.endswith('.lean'):
            continue
        for raw in tar.extractfile(f):
            if not raw.startswith(b'def certs') or b' := [' not in raw:
                continue
            for d in re.findall(rb'\.factor (\d+)',raw):
                all_ds.add(int(d)); records['factor']+=1
            for k in ['period','immediate','direct','certified','refine7','tail']:
                records[k] += raw.count(b'.'+k.encode())
            for i in re.findall(rb'\.(?:period|direct) (\d+) ',raw):
                ls.setdefault('max_index',0)
                ls['max_index']=max(ls['max_index'],int(i))
            for l in re.findall(rb'\.(?:immediate|certified) cl(\d+) ',raw):
                ls.setdefault('moduli',set()).add(int(l))
ds=sorted(all_ds); ind={d:i for i,d in enumerate(ds)}
assert len(ds)<2048
packets={}
for f in glob.glob('../group120/GroupCert200_*.lean'):
    if not re.fullmatch(r'.*/GroupCert200_[0-9]+\.lean',f):
        continue
    for s in Path(f).read_text().splitlines():
        z=re.match(r'^def certs(\d+) : List Decision360 := \[(.*)\]$',s)
        if not z:
            continue
        i=int(z[1]); txt=z[2]
        cases=re.findall(r'\.refine7 #\[[^\]]*\]|\.factor \d+|\.direct \d+ \d+',txt)
        ws=[]
        def encode_atom(a):
            tag,*x=a.split()
            if tag=='.factor': return [2,ind[int(x[0])]]
            if tag=='.tail': return [1]
            assert tag in ('.period','.direct'),a
            j,h=map(int,x)
            assert 1<=h<=3
            code=3+3*j+h-1
            assert code<2048
            return [code]
        for a in cases:
            if a.startswith('.refine7'):
                ws.append(0)
                fine=a[11:-1].split(',')
                assert len(fine)==7
                for b in fine: ws.extend(encode_atom(b))
            else: ws.extend(encode_atom(a))
        bits=sum(n<<(11*j) for j,n in enumerate(ws))
        def decode_atom(ws,p,isFine):
            n=ws[p]
            if n==0: raise AssertionError('nested marker')
            if n==1:
                assert isFine
                return '.tail',p+1
            if n==2: return '.factor '+str(ds[ws[p+1]]),p+2
            return ('.period' if isFine else '.direct')+f' {(n-3)//3} {(n-3)%3+1}',p+1
        extracted=[(bits>>(11*j))%2048 for j in range(len(ws))]
        outside=[]; at=0
        while at<len(extracted):
            if extracted[at]==0:
                at+=1; fine=[]
                for _ in range(7):
                    a,at=decode_atom(extracted,at,True); fine.append(a)
                outside.append('.refine7 #['+','.join(fine)+']')
            else:
                a,at=decode_atom(extracted,at,False); outside.append(a)
        assert at==len(ws) and outside==cases,(i,outside,cases)
        packets[i]=(len(ws),hex(bits),len(cases))
assert sorted(packets)==list(range(20))
pre=['import PackedWitness11',*(f'import GroupCert200_{i}' for i in range(4)),'',
     'namespace CubicPacked11Phase200',
     'open CubicPackedWitness11 CubicSevenFinePhases CubicGroupCoarseMarks GroupCoarse200',
     'def factorIndices : Array Nat := #'+str(ds),'']
for i,(n,b,_) in sorted(packets.items()):
    pre+=['set_option maxHeartbeats 85000000 in','set_option maxRecDepth 45000 in',
          f'theorem tape{i} : check 2944 200 unionMarks factorIndices ks{i} {n} {b} = true := by decide +kernel',
          f'#print axioms tape{i}']
s='\n'.join(pre+['end CubicPacked11Phase200',''])
Path('PackedPhase20011.lean').write_text(s)
tags_recorded=sum(records.values())
estimate=dict(global_factor_count=len(ds),global_factor_literal_bytes=len(str(ds)),
    counted_historical_witness_symbols=tags_recorded,global_moduli_named_count=len(ls.get('moduli',[])),
    max_recorded_old_local_modulus_index=ls.get('max_index'),local_packets=len(packets),
    local_rows=sum(c for n,b,c in packets.values()),local_hex_count=sum(len(b) for n,b,c in packets.values()),
    local_11bit_words=sum(n for n,b,c in packets.values()),
    expected_hex_floor_all_11bit=(11*(tags_recorded+records['factor'])+3)//4,
    expected_hex_floor_all_16bit=4*tags_recorded,tags=records,
    local_file_bytes=len(s.encode()))
Path('packed-phase200-11.generation.json').write_text(json.dumps(estimate,sort_keys=True)+'\n')
print(json.dumps(estimate,sort_keys=True))
