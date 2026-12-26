"""Exact integer wheel-slice replay across all four original AP windows, no Lean."""
from pathlib import Path
from hashlib import sha256
from math import gcd,prod
from time import process_time
import json,os,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
P=Path(__file__).resolve().parent
sha=lambda x:sha256(x).hexdigest()
f=(P/'hard-n29204-v1-static.raw.log').read_bytes()
assert sha(f)=='e6ffa80b70912a3798c1201708abc69f46acfd7f367a7051de99ab76ac7fb54e'
v=json.loads(f);n,B,m,L,U,rs=v['exactRow'];assert n==m==29204 and B==1793133 and rs==[49,149]
D=prod(L);assert D.bit_length()==130
F,Fnext=0,1
for _ in range(n):F,Fnext=Fnext,F+Fnext
C=F//D;assert F%D==0 and gcd(C,D)==1
def fibmod(N):
    a,b=0,1
    for bit in bin(n)[2:]:
        x=a*(2*b-a)%N;y=(a*a+b*b)%N
        a,b=(x,y) if bit=='0' else (y,(x+y)%N)
    return a
def pack(step,a,base,h):
    p=[]
    for j in range(base,base+(1<<h)):
        x=step*j+a
        if 1001<x<=B and gcd(x,30030)==1:p.append(x)
    Q=prod(p)
    assert gcd(C,Q)==1
    r=fibmod(D*Q);assert r==F%(D*Q) and (r//D)==C%Q and gcd(r//D,Q)==1
    return len(p),Q,r
A=[]
for h in (4,5,6,7,8):
    slices=[];st=[]
    for rank,step,a,l,u,span,w in v['exactStreams']:
        count=(span+(1<<h)-1)//(1<<h)
        assert l+(1<<h)*count>=u and (count-1)*(1<<h)<span
        whole=span.bit_length()
        assert h<=whole and count<=2**(whole-h)
        every=[]
        for i in range(count):
            ll,q,r=pack(step,a,l+(i<<h),h);every.append((ll,q.bit_length(),(D*q).bit_length()))
            slices.append([rank,step,a,l+(i<<h),h,ll,q.bit_length(),sha(str(q).encode()),sha(str(r).encode())])
        assert sum(t[0] for t in every)==w
        st.append([rank,step,a,l,u,whole,count,sum(t[0] for t in every),max(t[2] for t in every)])
    assert sum(x[5] for x in slices)==20982
    A.append({'sliceHeight':h,'sliceCells':1<<h,'blocks':len(slices),'wheelCells':20982,
      'maxFibModulusBits':max(r[-1] for r in st),'perStream':[x[6] for x in st],
      'canonicalSliceDigest':sha((json.dumps(slices,separators=(',',':'))+'\n').encode()),'streamBounds':st})
S=[]
for h,index in ((5,16200),(6,16400),(7,16500)):
    ll,q,r=pack(98,1,index,h)
    assert ll>0 and 98*(index+(1<<h)-1)+1<=1793133
    S.append([h,index,ll,q.bit_length(),(D*q).bit_length(),sha(str(q).encode()),sha(str(r).encode())])
print(json.dumps({'scope':'all exact AP slices checked by independent integer replay, no Lean proof or stock',
  'baselineRowsSHA256':sha(f),'index':n,'cutoff':B,'divisorBits':D.bit_length(),'strippedCofactorBits':C.bit_length(),
  'offsetRule':'start=before(anchor,step,1001); exact count ceil(span/2^h); blocks beyond cut have product 1',
  'results':A,'fixedActualSamples':S},sort_keys=True))
