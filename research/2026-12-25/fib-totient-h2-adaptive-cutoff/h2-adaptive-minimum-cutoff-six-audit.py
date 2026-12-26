from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import json,os,resource,time
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
d=Path(__file__).resolve().parent
p=d/'h2-adaptive-minimum-cutoff-exact.table.json'
b=p.read_bytes()
assert sha256(b).hexdigest()=='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
sample={5732,5765,5935,5984,6110,6159}
t=[r for r in json.loads(b) if r[0] in sample]; assert len(t)==6
bound=max(r[1] for r in t)
s=bytearray(b'\1')*(bound+1);s[:2]=b'\0\0'
for p in range(2,isqrt(bound)+1):
 if s[p]:s[p*p::p]=b'\0'*(1+(bound-p*p)//p)
pr=[p for p in range(2,bound+1) if s[p]]
def fib(n):
 x,y=0,1
 for _ in range(n):x,y=y,x+y
 return x
tries=0; notes=[]; init=time.monotonic()
for n,B,m,L,U,_ in t:
 f,g=fib(m),fib(2*n+1-m)
 aa=[q for q in pr if q<=B and f%q==0]
 bb=[q for q in pr if q<=B and g%q==0]
 assert aa==L and set(U)<=set(bb)
 d=4 if m%2 else 2
 scale_a,scale_b=(1618033,10**6) if m==n+1 else (10**6,1618034)
 def eval_at(K,uu):
  c=100*(7*m//10)//(((K+1)**100).bit_length()-1)
  af=[x for x in aa if x<=K]; bf=[x for x in uu if x<=K]
  A=scale_a*prod(x-1 for x in af)*prod(bf)
  D=scale_b*prod(x-1 for x in bf)*prod(af)
  return K*A**d-(K+d*c)*D**d
 for K in range(1001,B,4):
  tries+=1
  # Use the complete upper prime set to give every smaller cutoff its strongest chance.
  assert eval_at(K,bb)<=0,(n,K)
 assert eval_at(B,U)>0
 notes.append([n,B,L,U,len(bb),str(eval_at(B,U))])
print(json.dumps(dict(exact_minima=notes,smaller_cutoffs_rejected=tries,runtime=round(time.monotonic()-init,3),
                      scope='exact independent recurrence/sieve and brute cutoff minimality for six prospective Lean markers'),sort_keys=True))
