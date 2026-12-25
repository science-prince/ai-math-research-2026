"""Independent input coverage and integer comparison audit; no compiler."""
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import json,os,re,resource,sys
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(80*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(5,5))
d=Path(__file__).resolve().parent;p=d.parent
get=lambda path,H: (lambda z: z if sha256(z).hexdigest()==H else (_ for _ in ()).throw(AssertionError(path)))(path.read_bytes())
ix=int(sys.argv[1]);assert ix in (1,2)
manifestSHA='f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'
man=json.loads(get(d/'MANIFEST.json',manifestSHA));meta=man['segments'][ix];C,sz,S=meta['source'];lo,hi=meta['range']
assert (lo,hi,S)==((8245,8756,'61ba403b74ff2aa09173528ebbcb0bd8127f99b84a39c6d2b703eb736c464a65') if ix==1 else
    (8757,9268,'67ff00ec2e5b03bd097047298216379d8d49b3c241f14b36390625f845cceee5'))
s=get(d/C,S).decode(); assert len(s.encode())==sz and hi-lo==511
route=get(p/'h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
words=[(int(a),int(b)) for a,b in re.findall(r'^private def word(\d+) : Nat := (\d+)$',s,re.M)]
assert [a for a,b in words]==list(range(lo,hi+1,32))
seq=b''.join(b.to_bytes(32,'little') for a,b in words)
assert seq==bytes(v if v<66 else 255 for v in route[lo-4501:hi-4500])
assert sha256(seq).hexdigest()==meta['routePayloadSHA256']
holes=[lo+i for i,v in enumerate(seq) if v==255];assert holes==sum(meta['markerGroups'],[])
t=json.loads(get(p/'h2-adaptive-minimum-cutoff-exact.table.json','e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37')); R=[x for x in t if x[0] in holes];assert [r[0] for r in R]==holes
H=max(x[1] for x in R); isp=bytearray(b'\x01')*(H+1);isp[:2]=b'\x00\x00'
for q in range(2,isqrt(H)+1):
    if isp[q]:isp[q*q::q]=b'\0'*(1+(H-q*q)//q)
pr=[i for i in range(2,H+1) if isp[i]]
F=[0,1]
for _ in range(2,hi+2):F.append(F[-1]+F[-2])
checks=[]
for n,B,m,L,U,rs in R:
    e=2*n+1-m; assert m in (n,n+1) and B%4==1 and B>=1001
    assert f'⟨{n},{B},{str(m==n+1).lower()},{L},{U}⟩' in s
    M=F[m]; N=F[e]; LL=[q for q in pr if q<=B and M%q==0];UU=[q for q in pr if q<=B and N%q==0]
    assert L==LL and set(U)<=set(UU) and len(set(U))==len(U)
    cap=100*(7*m//10)//(((B+1)**100).bit_length()-1); assert M<(B+1)**(cap+1)
    a,b=(1618033,1000000) if m==n+1 else (1000000,1618034); assert a*N<=b*M
    A=a*prod(q-1 for q in L)*prod(U); D=b*prod(q-1 for q in U)*prod(L); k=4 if m%2 else 2
    margin=B*A**k-(B+k*cap)*D**k; assert margin>0
    checks.append([n,B,m,cap,len(L),len(U),len(UU),str(margin)])
print(json.dumps({'scope':'static arithmetic only; no Lean/stock','sourceSHA256':S,'range':meta['range'],'packedRoutes':len(seq),'markerGroups':meta['markerGroups'],'markerChecks':checks},sort_keys=True))
