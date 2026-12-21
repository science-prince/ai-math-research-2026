import zipfile, math, hashlib
from pathlib import Path
archive=Path('Left-to-Solve-A006018-31-exact-periods.zip')
assert __debug__, 'Run with assertions enabled.'
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='ac22cb8615a97ad1b64fca5c84a25d7445c451825fba1620815ec1eda2325664'
src=zipfile.ZipFile(archive).read('Period83.py')
assert hashlib.sha256(src).hexdigest()=='f004bc5889e50ce826c498cf779cad38432cad326b363c52942f735d617307c3'
exec(compile(src,'frozen Period83.py','exec'),globals())

def factors(n):
 p=2;s=[]
 while p*p<=n:
  if n%p==0:
   s.append(p)
   while n%p==0:n//=p
  p+=1
 if n>1:s.append(n)
 return s

def advance(d,L,P,U,cap=2400000):
 s=Z; out=[]; word=[]; states={}
 for i in range(cap):
  if i>=L and (i-L)%P==0:
   if s in states:
    A=states[s]; Q=i-A; break
   states[s]=i
  w=U[i if i<L else L+(i-L)%P]
  v=~(s|w); b=v&-v
  s|=b
  assert s&1
  s>>=1
  out.append(w|b)
  word.append(b.bit_length()-1-B)
 else:
  print('CAP',d,cap,len(states),flush=True)
  return None
 divs=set()
 for q in range(1,math.isqrt(Q)+1):
  if Q%q==0:divs.update((q,Q//q))
 T=next(k for k in sorted(divs) if out[A:A+Q-k]==out[A+k:])
 r=next(k for k in sorted(divs) if word[A:A+Q-k]==word[A+k:])
 E=A
 while E and out[E-1]==out[E-1+T]:E-=1
 print('ROW',d,'cert-cycle-start',A,'cert-cycle-len',Q,'least',r,'out-start',E,'out-period',T,flush=True)
 return E,T,out[:E+T],r

def pair(d,L,P,U,A,h):
 v=[Z,Z]; u=[]; lo=B-h; hi=B+h+1
 M=((1<<(2*h+1))-1)<<lo
 for i in range(A):
  w=U[i if i<L else L+(i-L)%P]
  for c in range(2):
   t=~(v[c]|w); b=t&-t; v[c]|=b; assert v[c]&1; v[c]>>=1;w|=b
  u.append(w)
 z,g=v
 assert z>>hi==g>>hi==0 and (z&g)&((1<<lo)-1)==(1<<lo)-1
 S=[]; bits=[0,1,0]
 for j in range(lo,hi):
  a=(z>>j)&1;b=(g>>j)&1
  if a!=b:
   S.append(len(bits));bits.append(a)
  else:S.append(-a)
 old=S.copy(); req=set(); out=[]
 for i in range(A,A+P):
  w=U[L+(i-L)%P]; holes=(M^w)>>lo
  assert not w&~M and holes.bit_count()==2
  j=(holes&-holes).bit_length()-1;k=holes.bit_length()-1
  a=S[j]; b=S[k]; assert a>=0 and b>=0
  out.append((j,k,a))
  if a==0:
   S[j]=1
   if b==0:S[k]=2
   else:req.add((b,2));S[k]=-1
  else:
   S[j]=-1
   if b==0:S[k]=a
   else:req.add((a,b));S[k]=-1
  assert S.pop(0)==-1
  S.append(0)
 assert all(a==b or min(a,b)>0 for a,b in zip(old,S))
 assert sorted(x for x in S if x>=3)==list(range(3,len(bits)))
 seen=set();ph=[];bs=tuple(bits)
 while bs not in seen:
  assert len(ph)<100000
  seen.add(bs);ph.append(bs)
  assert all(bs[a]!=bs[b] for a,b in req)
  bs=bs[:3]+tuple(bs[b] for a,b in zip(old,S) if a>0)
 assert ph[0]==bs
 C=P*len(ph)
 assert C==5351976
 def disp(t,k):
  r,c=divmod(t%C,P);j,l,a=out[c]
  return ((l if a>0 and ph[r][a]==k else j) if k==1 else
    (j if a>0 and ph[r][a]==1 else l))-h
 for k in range(2):
  for p in factors(C):
   j=next((t for t in range(min(4096,C)) if disp(t,k)!=disp(t+C//p,k)),None)
   assert j is not None
   print('WIT',d+k,p,j,(disp(j,k),disp(j+C//p,k)),flush=True)
 E=A
 while E and u[E-1]==M:E-=1
 print('PAIR',d,d+1,'band',E,'cycle',C,'phases',len(ph),'slots',len(bits)-3,'requirements',len(req),flush=True)
 return E,1,u[:E]+[M]



def abstract_band(d,L,P,U,h,q,anchor,expected_start):
 A=anchor
 assert A>=L and (A-L)%P==0
 lo=B-h; hi=B+h+1
 mask=((1<<(2*h+1))-1)<<lo; low=(1<<lo)-1
 out=[]; states=[Z]*q
 for i in range(A):
  w=U[i if i<L else L+(i-L)%P]
  for j,s in enumerate(states):
   x=~(s|w); b=x&-x;s|=b;assert s&1;states[j]=s>>1;w|=b
  out.append(w)
 if not all(s&low==low and s>>hi==0 for s in states):
  print('BAD_ACTUAL_START',d,A,flush=True);return None
 S=[sum(s>>i&1 for s in states) for i in range(lo,hi)]
 start=S[:];shapes={}
 for t in range(A,A+P):
  w=U[L+(t-L)%P]
  if w&~mask or (mask^w).bit_count()!=q:
   print('BAD_INPUT',d,t,flush=True);return None
  x=(mask^w)>>lo
  holes=[]
  while x:
   b=x&-x;holes.append(b.bit_length()-1);x^=b
  shape=tuple(S[j] for j in holes)
  assert all(c+i<q for i,c in enumerate(shape))
  shapes[shape]=shapes.get(shape,0)+1
  for j in holes:S[j]+=1
  assert S.pop(0)==q
  S.append(0)
 assert S==start
 E=A
 while E and out[E-1]==mask:E-=1
 assert E==expected_start
 print('CERTIFIED_BAND',d,d+q-1,'radius',h,'from',E,'phase',P,
       'concrete_start',A,'holes',q,'shapes',sorted(shapes.items()),flush=True)
 return E,1,out[:E]+[mask]



# All indices below are zero-based, as in the question's b(n).
periods={}
L,P,U,periods[84]=advance(84,L,P,U)
assert periods[84]==127428
L,P,U=pair(85,L,P,U,L+P,43)
assert (L,P)==(43944,1)
for d in range(87,91): L,P,U,periods[d]=advance(d,L,P,U)
assert [periods[d] for d in range(87,91)]==[88,3960,3960,174240]
for k,phase,anchor,onset,exact in (
    (12,174240,235089,196635,[96,4704,4704,4704]),
    (13,4704,200297,104752,[104,5512,5512,281112]),
    (14,281112,404386,385092,[112,112,114,6612]),
    (15,6612,873461,868587,[120,120,122,7564]),
):
 assert P==phase
 if k==15:
  a=advance(115,L,P,U)
  assert a and a[-1]==6612
  periods[115]=a[-1]
 L,P,U=abstract_band(8*k-5,L,P,U,4*k-1,4,anchor,onset)
 for i,wanted in enumerate(exact):
  d=8*k-1+i
  L,P,U,periods[d]=advance(d,L,P,U)
  assert periods[d]==wanted
assert (114*58)%periods[114]==0 and (114*58)%periods[115]==0
for k in range(11,16):
 assert (8*k)%periods[8*k-1]==0
 assert (8*k*(4*k+1))%periods[8*k]==0
 assert (8*k*(4*k+1))%periods[8*k+1]==0
print('CERTIFICATION_FINISHED',dict(sorted(periods.items())),flush=True)
