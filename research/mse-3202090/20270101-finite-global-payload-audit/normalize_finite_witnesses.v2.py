#!/usr/bin/env python3
"""Audit and normalize existing exact-Lean finite-phase certificate data.
Independent token round-trips and arithmetic comparisons are engineering evidence,
not a new Lean proof or stock verdict.
"""
from pathlib import Path
from collections import Counter, defaultdict
from functools import cache
import hashlib, gzip, json, re, tarfile, time
J=2944
start=time.monotonic()
src=Path('../prime-phase-final/full-local-840-reproduction.tar.gz')
sha=hashlib.sha256(src.read_bytes()).hexdigest()
assert sha=='f8c03dae72d375e5df86539a3c02e5289a9b6a664b49c20610ab858a16a3081d'
mods={}
with tarfile.open(src,'r|gz') as t:
    for f in t:
        if f.isfile() and f.name.endswith('.lean'):
            mods[f.name.rsplit('/',1)[-1][:-5]]=t.extractfile(f).read().decode()
names={'MultiCert','GroupCert','GreedyCert','PrimeCert','MidCert','NextCert','LastCert'}
tables={}
for m,text in mods.items():
    z=re.search(r'^def unionMarks : Array CheckedMark := #\[(.*?)\]$',text,re.M)
    if z:
        tables[m]=[int(i) for i in re.findall(r'\bcl(\d+)\b',z[1])]
        assert len(tables[m])==len(set(tables[m])),m
by_phase=defaultdict(dict)
records=Counter()
divs=set(); ells=set(); raw_len=0
atom=re.compile(r'\.(factor|immediate|direct|certified|period|tail)\b(?: (cl)?(\d+))?(?: (\d+))?')
def parse_atom(text, atlas, fine):
    m=atom.fullmatch(text)
    assert m,text
    mode, named, x, h=m.groups()
    records[mode]+=1
    if mode=='tail':
        assert fine and named is x is h is None
        return ('tail',)
    if mode=='factor':
        assert not fine and named is h is None
        d=int(x); divs.add(d)
        return ('factor',d)
    assert mode in (('certified','period') if fine else ('immediate','direct')),text
    l=int(x) if named else atlas[int(x)]
    ells.add(l)
    assert 1<=int(h)<=3
    return ('mark',l,int(h))
pattern=r'\.refine7 #\[[^\]]*\]|\.(?:factor|direct|immediate) (?:cl)?\d+(?: \d+)?'
for m,source in mods.items():
    pre=re.sub(r'\d.*','',m)
    if pre not in names:
        continue
    e=int(re.fullmatch(r'[^0-9]+(\d+)_\d+',m)[1])
    ia=re.findall(r'^import (\S+)',source,re.M)
    assert len(ia)==1 and ia[0] in tables,(m,ia)
    atlas=tables[ia[0]]
    keys={int(i):[int(t) for t in x.split(',')] for i,x in re.findall(r'^def ks(\d+) : List Nat := \[([^\]]*)\]$',source,re.M)}
    for k,txt in re.findall(r'^def certs(\d+) : List [\w.]+ := \[(.*)\]$',source,re.M):
        k=int(k); raw_len+=len(txt.encode())
        vs=re.findall(pattern,txt)
        assert ''.join(re.sub(pattern,'',txt).split()).replace(',','')=='',(m,k)
        assert len(vs)==len(keys[k])
        assert k not in by_phase[e],(m,k)
        out=[]
        for v in vs:
            if v.startswith('.refine7'):
                more=v[11:-1].split(',')
                assert len(more)==7
                records['refine7']+=1
                out.append(('refine',*(parse_atom(x,atlas,True) for x in more)))
            else:
                out.append(parse_atom(v,atlas,False))
        by_phase[e][k]=list(zip(keys[k],out))
expected_phases=[i for i in range(360) if i%6 in (2,4)]
assert set(expected_phases)-set(by_phase)=={104} and not set(by_phase)-set(expected_phases)
assert sum(len(p) for p in by_phase.values())==4473
assert sum(len(items) for p in by_phase.values() for items in p.values())==282432
assert sum(records.values())==510590
# The first concrete full-phase proof predates the seven regular source layouts.
# Its separate legacy mark atlas and decisions are normalized with the same semantics.
z=re.search(r'^def marks104 : Array CheckedMark := #\[(.*?)\]$', mods['CoarseMarks'],re.M)
assert z is not None
atlas=[int(i) for i in re.findall(r'\bmark(\d+)\b',z[1])]
assert len(atlas)==len(set(atlas))
keys={int(i):[int(t) for t in x.split(',')] for i,x in
      re.findall(r'^def keys(\d+) : List Nat := \[([^\]]*)\]$',mods['CoarseInputs'],re.M)}
assert all(name in mods for name in [f'CoarseRules{k}' for k in range(7)])
for m in [f'CoarseRules{k}' for k in range(7)]:
    for k,txt in re.findall(r'^def decisions(\d+) : List Decision360 := \[(.*)\]$',mods[m],re.M):
        k=int(k); raw_len+=len(txt.encode())
        vs=re.findall(pattern,txt)
        assert ''.join(re.sub(pattern,'',txt).split()).replace(',','')=='',(m,k)
        assert len(vs)==len(keys[k]) and k not in by_phase[104],(m,k)
        out=[]
        for v in vs:
            if v.startswith('.refine7'):
                more=v[11:-1].split(',')
                assert len(more)==7
                records['refine7']+=1
                out.append(('refine',*(parse_atom(x.strip(),atlas,True) for x in more)))
            else:
                out.append(parse_atom(v,atlas,False))
        by_phase[104][k]=list(zip(keys[k],out))
assert sorted(by_phase)==expected_phases
assert sorted(by_phase[104])==sorted(keys)
assert sum(len(p) for p in by_phase[104].values())==2177
legacy104_packets=len(by_phase[104])
divs=sorted(divs); ells=sorted(ells)
di={d:i for i,d in enumerate(divs)}; li={l:i for i,l in enumerate(ells)}
assert len(divs)<2048 and 3+3*len(ells)<2048
@cache
def image(l):
    return {(x*x*x-x)%l for x in range(l)}
verified=Counter()
def verify_atom(q,D,e,v):
    kind,*x=v
    if kind=='factor':
        d,=x; assert 1<d<q and q%d==0
    elif kind=='mark':
        l,h=x
        assert pow(q,D*h,l)==1
        assert all((pow(q,e+D*j,l)-q)%l not in image(l) for j in range(h))
    else:
        assert kind=='tail' and D==2520
    verified[kind]+=1
def encode_one(v):
    t,*x=v
    if t=='factor': return [2,di[x[0]]]
    if t=='tail': return [1]
    if t=='refine': return [0]+[b for a in x for b in encode_one(a)]
    assert t=='mark'
    return [3+3*li[x[0]]+x[1]-1]
def encode_byte_values(ws):
    out=[]
    for n in ws:
        if n<224:
            out.append(n)
        else:
            assert n<2048
            d=n-224; out += [224+(d>>8),d%256]
    return out
def extract_byte_digits(ws):
    k=0; out=[]
    while k<len(ws):
        n=ws[k]; k+=1
        if n<224: out.append(n)
        else: 
            assert k<len(ws)
            out.append(224+256*(n-224)+ws[k])
            k+=1
    return out
def decode_one(ws,k,fine=False):
    n=ws[k]; k+=1
    if n==0:
        assert not fine
        cells=[]
        for _ in range(7):
            f,k=decode_one(ws,k,True); cells.append(f)
        return ('refine',*cells),k
    if n==1:
        assert fine
        return ('tail',),k
    if n==2:
        assert not fine
        d=divs[ws[k]]; return ('factor',d),k+1
    return ('mark',ells[(n-3)//3],(n-3)%3+1),k
normalized={}
size=Counter()
for e,packets in sorted(by_phase.items()):
    flat=[]
    assert sorted(packets)==list(range(len(packets))),e
    last=-1
    for si,items in sorted(packets.items()):
        ws=[]
        for j,v in items:
            assert last<j,(e,si,j,last)
            last=j
            q=25+24*(J+j)
            if v[0]=='refine':
                for b,f in enumerate(v[1:]):
                    verify_atom(q,2520,e+360*b,f)
            else: verify_atom(q,360,e,v)
            ws.extend(encode_one(v))
        v11=sum(n<<(11*i) for i,n in enumerate(ws))
        vb=encode_byte_values(ws); code_b=sum(n<<(8*i) for i,n in enumerate(vb))
        back11=[(v11>>(11*i))%2048 for i in range(len(ws))]
        backb=extract_byte_digits([(code_b>>(8*i))%256 for i in range(len(vb))])
        assert back11==backb==ws
        pos=0
        for _,v in items:
            got,pos=decode_one(backb,pos)
            assert got==v
        assert pos==len(ws)
        size['packets']+=1;size['keys']+=len(items)
        size['11bit_hex_literal_bytes']+=len(hex(v11))
        size['varbyte_hex_literal_bytes']+=len(hex(code_b))
        size['varbyte_digits']+=len(vb)
        size['symbols_11bit']+=len(ws)
        flat.append(dict(keys=[j for j,v in items],words11=len(ws),encoded11=hex(v11),
                         words8=len(vb),encoded8=hex(code_b)))
    normalized[str(e)]=flat
assert size['keys']==284609 and size['packets']==4473+legacy104_packets
assert sum(records.values())==510590+2177+34*7
total_json=dict(J=J,phase_count=len(by_phase),moduli=ells,divisors=divs,phase=normalized)
buf=(json.dumps(total_json,separators=(',',':'),sort_keys=True)+'\n').encode()
packed=gzip.compress(buf,mtime=0)
Path('normalized-finite-witnesses.v2.json.gz').write_bytes(packed)
meta=dict(first_exact_full_source_sha256=sha,phase_count=len(by_phase),max_modulus=max(ells),modulus_count=len(ells),global_divisors=len(divs),
          raw_decision_payload_bytes=raw_len,universal_full_image_hex_payload_upper_chars=sum((l+3)//4 for l in ells),
          normalized_pack_bytes=len(packed),normalized_pack_sha256=hashlib.sha256(packed).hexdigest(),
          elapsed=time.monotonic()-start,counts=size,arithmetic_checked=verified,records=records,
          note='External arithmetic replay and two exact decoding round-trips; tail tags counted, not independently reproved; no global single-file Lean or stock acceptance.')
Path('normalized-finite-witnesses.v2.summary.json').write_text(json.dumps(meta,sort_keys=True)+'\n')
print(json.dumps(meta,sort_keys=True))
