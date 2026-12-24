import sys,json,hashlib,functools,time,collections
N=1<<21; D=10; MOD=3**D; INV=(MOD+1)//2
b=int(sys.argv[1]) if len(sys.argv)>1 else 16
mode=sys.argv[2] if len(sys.argv)>2 else 'v'
@functools.lru_cache(maxsize=1<<(b+1))
def block(lo,t):
  z=lo; data=[]
  for _ in range(t):
    r=z%4 if mode=='v' else (z+1)%4
    e=2-r if r%2 else 0
    data.append((e,1 if (r-1)%4<2 else -1))
    if mode=='v': z=(3*z+e)//2
    else: z=6*(z//4)+(1,2,3,5)[z%4]
  return z,data
x=3 if mode=='v' else 2
z=3; P=3**b
count=[0]*MOD; zeros=0; signed=0
last=0; sigma=[]; corr=[]; odd=0; ternary=0
D27={}
def sigma_of(a,c): return a if a else (1 if c else -1)
for a in (-1,0,1):
 for c in (-1,0,1):
  for d in (-1,0,1):
   val=((9*a+6*c+4*d)*17)%27  # inverse of 8 modulo 27
   assert val not in D27
   D27[val]=sigma_of(a,c)*sigma_of(c,d)
checkpoints={}
before=time.monotonic()
for i in range(0,N,b):
 t=min(b,N-i); hi,lo=x>>(t+1),x%(1<<(t+1))
 d,seq=block(lo,t)
 for j,(e,s) in enumerate(seq):
  k=i+j
  odd+=e==0
  lastprod=s*last
  signed+=lastprod
  sigma.append(1 if s>0 else 0)
  corr.append(e+1)
  last=s
  count[z]+=1
  z=((3*z+e)*INV)%MOD
  if k>=2: ternary+=D27[z%27]
  if k+1 in (10000,200000,524288,1048576,N): checkpoints[k+1]=(odd,signed,ternary,z)
 x=((P if t==b else 3**t)*hi<<1)+d
 assert (x if mode=='v' else x+1)%MOD==z
assert ternary==signed-lastprod
assert checkpoints[10000][0]==6610
v=x if mode=='v' else x+1
print(json.dumps(dict(N=N,b=b,mode=mode,checkpoints=checkpoints,checksum=hashlib.sha256(bytes(corr)).hexdigest(),sigma=hashlib.sha256(bytes(sigma)).hexdigest(),finalbits=v.bit_length(),finalsmall=v%2**50,mod27=[sum(c for i,c in enumerate(count) if i%27==j) for j in range(27)],support10=sum(c>0 for c in count),count10=hashlib.sha256(','.join(map(str,count)).encode()).hexdigest(), elapsed=time.monotonic()-before)))
