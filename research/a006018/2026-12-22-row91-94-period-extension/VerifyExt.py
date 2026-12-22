#!/usr/bin/env python3
"""A006018 center-2 exact extension; prerequisite independent archived certificate U83."""
import math, hashlib, contextlib, io, sys, zipfile
from pathlib import Path
assert __debug__
B=128
Z=(1<<B)-1
def kstep(s,w):
 t=~(s|w)
 b=t&-t
 u=s|b
 assert u&1
 return u>>1,w|b,b.bit_length()-1-B
def upprefix(d,n,tripod=False):
 S=[Z]*(d+1)
 out=[]
 for i in range(n):
  w=0
  for j in range(d+1):
   if i==j==0 or (tripod and (i==0 or j==0)):
    # The actual source boundary swaps 0 and 2, leaving every other value fixed.
    k=i+j
    v=2 if k==0 else 0 if k==2 else k
    b=1<<(B+v-i)
    assert not (b&S[j]) and (S[j]|b)&1
    S[j]=(S[j]|b)>>1
    w|=b
   else:
    S[j],w,_=kstep(S[j],w)
  out.append(w)
 return out
def fprimes(q):
 a=2
 while a*a<=q:
  if q%a==0:
   yield a
   while q%a==0:q//=a
  a+=1
 if q>1:yield q
def short(a,i,q):
 d=q
 for p in fprimes(q):
  while d%p==0:
   s=d//p
   if any(a[t]!=a[t+s] for t in range(i,i+d-s)):break
   d=s
 return d
def get(U,i):
 L,P,Y=U
 return Y[i if i<L else L+(i-L)%P]
def steprow(U,cap=3_000_000):
 L,P,_=U
 s=Z; out=[]; word=[]; states={}
 for i in range(cap):
  if i>=L and (i-L)%P==0:
   if s in states:
    A=states[s]; Q=i-A
    break
   states[s]=i
  s,w,dd=kstep(s,get(U,i)); out.append(w); word.append(dd)
 else: raise ValueError(("single row cap",L,P,len(states),i,s))
 T=short(out,A,Q); r=short(word,A,Q)
 E=A
 while E and out[E-1]==out[E-1+T]:E-=1
 print("row certificate A,Q,r,E,T,span,mask",A,Q,r,E,T,min(word[A:]),max(word[A:]),s,flush=True)
 return (E,T,out[:E+T]),r
def graphs(f, bits):
 """Transient bounded by node count; each directed cycle's word period via divisors."""
 N=len(f)
 ans=1
 cycles=set()
 power=[]
 for v in range(N):
  path=[]
  while v not in path:
   path.append(v)
   v=f[v]
  cyc=path[path.index(v):]
  jj=cyc.index(min(cyc))
  cyc=tuple(cyc[jj:]+cyc[:jj])
  if cyc in cycles:continue
  cycles.add(cyc)
  p=short([bits[i] for i in cyc],0,len(cyc))
  power.append((len(cyc),p))
  ans=math.lcm(ans,p)
 return ans, sorted(power)
def fast2(U,D,maxtry=12):
 """Add rows d=D-1,D, and attempt to prove band through D (D even)."""
 assert D%2==0
 h=D//2
 L,P,Y=U
 M=((1<<(D+1))-1)<<(B-h)
 lo=B-h; hi=B+h+1
 assert Y[-P:]==[x&M for x in Y[-P:]]
 assert all(x.bit_count()==D-1 for x in Y[-P:])
 jk=[]
 for i in range(P):
  v=(M^get(U,L+i))>>lo
  assert v.bit_count()==2
  jk.append(((v&-v).bit_length()-1,v.bit_length()-1))
 x=y=Z; out=[]
 def literal_until(n):
  nonlocal x,y
  for i in range(len(out),n):
   x,w,_=kstep(x,get(U,i)); y,w,_=kstep(y,w); out.append(w)
 for it in range(maxtry+1):
  A=L+it*P
  literal_until(A)
  print("trying paired certificate",D,A,flush=True)
  if x>>hi or y>>hi or (x&y)&((1<<lo)-1)!=((1<<lo)-1):
   print("unsupported initial outside bits",x>>hi,y>>hi,flush=True)
   continue
  symbols=[]; bits=[0,1]
  for j in range(lo,hi):
   a,b=(x>>j)&1,(y>>j)&1
   if a!=b:
    symbols.append(len(bits)); bits.append(a)
   else:symbols.append(-a)
  S=symbols.copy(); guards=set(); trace=[]
  # -1 both used, 0 neither used, +i one used with owner bits[i].
  # Positive codes - excluding 0 - map through index 1 -> row first,
  # index 0 is owner bit zero, represented by a special code -2 for singly used by second.
  CONST2=-2
  ok=True
  for i,(j,k) in enumerate(jk):
   a,b=S[j],S[k]
   if a==-1 or b==-1:
    print("two hole already full",i,j,k,flush=True); ok=False; break
   bcode=lambda v: 0 if v==CONST2 else v
   trace.append((j,k,bcode(a)))
   if a==0:
    S[j]=1
    if b==0:S[k]=CONST2
    else:guards.add((0,bcode(b))); S[k]=-1
   else:
    S[j]=-1
    if b==0:S[k]=a
    else:guards.add((bcode(a),bcode(b))); S[k]=-1
   if S.pop(0)!=-1:
    print("leftmost leaving slot not double-used",i,flush=True); ok=False; break
   S.append(0)
  if not ok:continue
  if any((u>0 and (v in (-1,0))) or (u<=0 and u!=v) for u,v in zip(symbols,S)):
   print("end phase profile mismatch",flush=True)
   continue
  f=[0,1]+[0 if v==CONST2 else v for u,v in zip(symbols,S) if u>0]
  assert len(f)==len(bits)
  # Each guard is an edge between two symbols whose bits must differ.
  # Repeatedly apply end-phase predecessor map to both endpoints.
  allguards=set()
  while guards:
   u,v=guards.pop()
   if (u,v) in allguards:continue
   allguards.add((u,v))
   if bits[u]==bits[v]:
    print("guard failed",u,v,flush=True); ok=False; break
   guards.add((f[u],f[v]))
  if not ok:continue
  cyc,cycles=graphs(f,bits)
  print("pair state anchor,masks,dependency,initial bits,guard closure,cycle sizes", A,(x,y),f,bits,len(allguards),cycles,flush=True)
  T=len(f)
  def bit_at(i,q):
   # Trace argument q is potentially huge; a path to a repeat costs at most |f| steps.
   path=[]
   while q and i not in path:
    path.append(i); i=f[i]; q-=1
   if q:
    r=path.index(i)
    i=path[r+q%(len(path)-r)]
   return bits[i]
  Cand=P*cyc
  def disp(n,r):
   q,t=divmod(n,P)
   j,k,a=trace[t]
   return (k if r==bit_at(a,q) else j)-h
  rs=[]
  for r in (1,0):
   w=[]
   for p in fprimes(Cand):
    s=Cand//p
    anchor=T*P
    cand=next(((j,disp(anchor+j,r),disp(anchor+j+s,r)) for j in range(min(5000,P*cyc)) if disp(anchor+j,r)!=disp(anchor+j+s,r)),None)
    w.append((p,cand))
   print("row prime-divisor witnesses (first-row code 1)",r,Cand,w,flush=True)
   rs.append(Cand if all(z is not None for _,z in w) else None)
  E=A
  while E and out[E-1]==M:E-=1
  return (E,1,out[:E]+[M]),rs
 raise ValueError(("no paired certificate",D,L,P,maxtry))
def seed():
 L0,P0=37029,3444
 Y=upprefix(83,L0+P0,tripod=True)
 assert Y==upprefix(83,L0+P0), "two boundary implementations must agree on the entire aggregate prefix"
 if "--replay-old" in sys.argv:
  source=Path('Period83.py')
  if source.is_file():
   f=source.read_bytes()
  else:
   with zipfile.ZipFile('Left-to-Solve-A006018-31-exact-periods.zip') as archive:
    f=archive.read('Period83.py')
  assert hashlib.sha256(f).hexdigest()=='f004bc5889e50ce826c498cf779cad38432cad326b363c52942f735d617307c3'
  env={}
  with contextlib.redirect_stdout(io.StringIO()):
   exec(compile(f, 'Period83.py','exec'),env)
  assert (env['L'],env['P'],env['U'])==(L0,P0,Y)
  print("independent aggregate prefix agrees with replay of archived state inductions",flush=True)
 return (L0,P0,Y)

import json,struct

def emit(U,d,nb):
 L,P,Y=U
 T=[Z]*nb
 for j in range(L):
  v=get(U,j)
  for i in range(nb):T[i],v,_=kstep(T[i],v)
 crop=B-64
 mask=(1<<128)-1
 # All excluded low bits are used; high bits untouched.
 assert all((s&((1<<crop)-1))==((1<<crop)-1) and s>>(crop+128)==0 for s in T)
 A=[(w>>crop) for w in Y[L:]]
 assert all(w<=mask and (Y[L+i]&((1<<crop)-1))==0 for i,w in enumerate(A))
 header=json.dumps(dict(d=d,l=L,p=P,states=[[(s>>crop>>(32*q))&0xffffffff for q in range(4)] for s in T])).encode()
 sys.stdout.buffer.write(struct.pack("<I",len(header))+header)
 sys.stdout.buffer.write(b"".join((v.to_bytes(16,"little") for v in A)))


def through90(V):
 periods={}
 V,periods[84]=steprow(V)
 V,r=fast2(V,86)
 periods[85],periods[86]=r
 for d in range(87,91):V,periods[d]=steprow(V)
 assert list(periods.items())==[(84,127428),(85,5351976),(86,5351976),
   (87,88),(88,3960),(89,3960),(90,174240)]
 k=11
 assert 8*k%periods[87]==0 and 8*k%periods[88]!=0
 assert (8*k*(4*k+1))%periods[88]==(8*k*(4*k+1))%periods[89]==0
 print("exact periods",periods,"k=11 second alternative verified; first fails")
 return V


def postband94(cap=4_000_000):
 # Only invoke after Band94.js has verified the infinite width-95 band.
 A=235089
 Y=upprefix(94,A,tripod=True)
 M=((1<<95)-1)<<(B-47)
 E=A
 while E and Y[E-1]==M:E-=1
 print("row-94 aggregate onset from proof-backed anchor",A,E,flush=True)
 U=(E,1,Y[:E]+[M])
 k=12
 ans={}
 for d in range(95,100):
  print("row",d,flush=True)
  U,ans[d]=steprow(U,cap)
  if d==97:
   b2=(8*k*(4*k+1))%ans[96]==(8*k*(4*k+1))%ans[97]==0
   print("k=12 row 95 condition, second alternative:",8*k%ans[95]==0,b2,flush=True)
 if len(ans)==5:
  assert 8*k%ans[95]==0
  b1=(8*k)%ans[96]==(8*k+2)%ans[97]==(2*(4*k+1)*(4*k+2))%ans[98]==(2*(4*k+1)*(4*k+2))%ans[99]==0
  b2=(8*k*(4*k+1))%ans[96]==(8*k*(4*k+1))%ans[97]==0
  assert b2 and not b1 and ans=={95:96,96:4704,97:4704,98:4704,99:230496}
  print("using certified width-95 band:",ans,"first alternative:",b1,"second alternative:",b2)
 return ans

if __name__=="__main__":
 assert len(set(sys.argv)&{"--early","--row91","--probe","--pair91"})<=1
 if "--after-band94" in sys.argv:
  postband94()
 elif "--early" in sys.argv:
  with contextlib.redirect_stdout(sys.stderr):
   V=seed(); V,p=steprow(V)
   assert p==127428
  emit(V,85,2)
 elif set(sys.argv)&{"--row91","--probe","--pair91"}:
  with contextlib.redirect_stdout(sys.stderr):
   V=through90(seed())
  emit(V,91,1 if "--row91" in sys.argv else 2 if "--pair91" in sys.argv else 4)
 else:
  through90(seed())
