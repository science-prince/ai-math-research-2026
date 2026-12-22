# Python 3, keep assertions enabled
assert __debug__
B=128
L,P,U=0,1,[0]
Z=(1<<B)-1
for d in list(range(53))+[55,56,57,58]:
 if d==0:L,U=4,[0]*5
 if d==55:
  assert (L,P)==(20529,32500)
  Q=14820000; A=L
  assert Q%P==0
  M=((1<<55)-1)<<(B-27)
  x=y=Z; u=[]
  for i in range(A+Q):
   if i==A: pair=(x,y)
   w=U[i if i<L else L+(i-L)%P]
   t=~(x|w); b=t&-t; x|=b
   assert x&1
   x>>=1; w|=b
   t=~(y|w); b=t&-t; y|=b
   assert y&1
   y>>=1; w|=b
   if i<A:u.append(w)
   else:assert w==M
  assert pair==(x,y)
  print('pair',A,Q,pair)
  L,P,U=A,1,u+[M]
  while L and U[L-1]==M:L-=1
  print('U54',L)
 s=Z; out=[]; word=[]; states={}
 while True:
  i=len(out)
  if i>=L and (i-L)%P==0:
   if s in states:
    A=states[s]; Q=i-A; break
   states[s]=i
  w=U[i if i<L else L+(i-L)%P]
  t=~(s|w); b=t&-t if i or d else 4<<B
  s|=b
  assert s&1
  s>>=1
  out.append(w|b); word.append(b.bit_length()-1-B)
 T=next(k for k in range(1,Q+1) if Q%k==0 and out[A:A+Q-k]==out[A+k:])
 E=A
 while E and out[E-1]==out[E-1+T]:E-=1
 if d>=55:
  r=next(k for k in range(1,Q+1) if Q%k==0 and word[A:A+Q-k]==word[A+k:])
  print(d,A,Q,s,r,E,T)
 L,P,U=E,T,out[:E+T]

A=51537; Q=8769600
assert (A-L)%P==Q%P==0
M=((1<<63)-1)<<(B-31)
x=y=z=h=Z; u=[]
for i in range(A):
 w=U[i if i<L else L+(i-L)%P]
 for s in (x,y,z,h):
  t=~(s|w); b=t&-t; s|=b
  assert s&1
  x,y,z,h=y,z,h,s>>1
  w|=b
 u.append(w)
pair=x,y
lo=B-31; hi=B+32
assert z>>hi==h>>hi==0 and ((z&h)+1)%(1<<lo)==0
start=[]; bits=[0,1,0]
for j in range(lo,hi):
 a=z>>j&1; b=h>>j&1
 if a!=b:
  start.append(len(bits)); bits.append(a)
 else:start.append(-a)
S=start.copy(); req=set()
J={i:0 for i in range(256)}
for prime in (2,3,5,7,29):
 for i0 in range(256):J[i0+(Q*96//prime)%Q]=0
for i in range(A,A+Q):
 w=U[L+(i-L)%P]
 t=~(x|w); b=t&-t; x|=b
 assert x&1
 x>>=1; w|=b
 t=~(y|w); b=t&-t; y|=b
 assert y&1
 y>>=1; w|=b
 v=(M^w)>>lo
 assert not w&~M and v.bit_count()==2
 j=(v&-v).bit_length()-1; k=v.bit_length()-1
 a=S[j]; b=S[k]
 if i-A in J:J[i-A]=(j,k,a)
 assert a>=0 and b>=0
 if a==0:
  S[j]=1
  if b==0:S[k]=2
  else:req.add((b,2)); S[k]=-1
 else:
  S[j]=-1
  if b==0:S[k]=a
  else:req.add((a,b)); S[k]=-1
 assert S.pop(0)==-1
 S.append(0)
assert pair==(x,y)
assert all(a==b or min(a,b)>0 for a,b in zip(start,S))
print(pair,start,S,req)
seen=set();phases=[];first=tuple(bits)
while tuple(bits) not in seen:
 assert len(seen)<100000
 seen.add(tuple(bits));phases.append(bits)
 assert all(bits[a]!=bits[b] for a,b in req)
 bits=bits[:3]+[bits[b] for a,b in zip(start,S) if a>0]
print('phases',len(seen))
assert len(seen)==96 and tuple(bits)==first
def disp(t,row):
 r,c=divmod(t,Q)
 j,k,a=J[c]
 return (k if phases[r][a]==row else j)-31
for row in (1,0):
 for prime in (2,3,5,7,29):
  t=next(t for t in range(256) if disp(t,row)!=disp(t+Q*96//prime,row))
  print(row,prime,t,disp(t,row),disp(t+Q*96//prime,row))
L,P,U=A,1,u+[M]
while L and U[L-1]==M:L-=1
print('U62',L)
for d in range(63,69):
 s=Z; out=[]; word=[]; states={}
 while True:
  i=len(out)
  if i>=L and (i-L)%P==0:
   if s in states:
    A=states[s]; Q=i-A; break
   states[s]=i
  w=U[i if i<L else L+(i-L)%P]
  t=~(s|w); b=t&-t if i or d else 4<<B
  s|=b
  assert s&1
  s>>=1
  out.append(w|b); word.append(b.bit_length()-1-B)
 T=next(k for k in range(1,Q+1) if Q%k==0 and out[A:A+Q-k]==out[A+k:])
 E=A
 while E and out[E-1]==out[E-1+T]:E-=1
 if d>=55:
  r=next(k for k in range(1,Q+1) if Q%k==0 and word[A:A+Q-k]==word[A+k:])
  print(d,A,Q,s,r,E,T)
 L,P,U=E,T,out[:E+T]

A=654209;Q=942480
assert (A-L)%P==Q%P==0
x=y=Z; u=[]; g=bytearray(); h=bytearray()
M=((1<<71)-1)<<(B-35)
for i in range(A+Q):
 if i==A:pair=x,y
 w=U[i if i<L else L+(i-L)%P]
 t=~(x|w); b=t&-t; x|=b; g.append(b.bit_length()-1)
 assert x&1
 x>>=1; w|=b
 t=~(y|w); b=t&-t; y|=b; h.append(b.bit_length()-1)
 assert y&1
 y>>=1; w|=b
 if i<A:u.append(w)
 else:assert w==M
assert pair==(x,y)
for d,v in enumerate((g,h),69):
 r=next(k for k in range(1,Q+1) if Q%k==0 and v[A:A+Q-k]==v[A+k:])
 print(d,A,Q,pair[d-69],r)
L,P,U=A,1,u+[M]
while L and U[L-1]==M:L-=1
print('U70',L)
for d in range(71,77):
 s=Z; out=[]; word=[]; states={}
 while True:
  i=len(out)
  if i>=L and (i-L)%P==0:
   if s in states:
    A=states[s]; Q=i-A; break
   states[s]=i
  w=U[i if i<L else L+(i-L)%P]
  t=~(s|w); b=t&-t if i or d else 4<<B
  s|=b
  assert s&1
  s>>=1
  out.append(w|b); word.append(b.bit_length()-1-B)
 T=next(k for k in range(1,Q+1) if Q%k==0 and out[A:A+Q-k]==out[A+k:])
 E=A
 while E and out[E-1]==out[E-1+T]:E-=1
 if d>=65:
  r=next(k for k in range(1,Q+1) if Q%k==0 and word[A:A+Q-k]==word[A+k:])
  print(d,A,Q,s,r,E,T)
 L,P,U=E,T,out[:E+T]

A=L+P;Q=P
M=((1<<79)-1)<<(B-39)
z=h=Z;u=[]
for i in range(A):
 w=U[i if i<L else L+(i-L)%P]
 for s in (z,h):
  t=~(s|w); b=t&-t; s|=b
  assert s&1
  z,h=h,s>>1
  w|=b
 u.append(w)
lo=B-39; hi=B+40
assert z>>hi==h>>hi==0 and ((z&h)+1)%(1<<lo)==0
start=[]; bits=[0,1,0]
for j in range(lo,hi):
 a=z>>j&1; b=h>>j&1
 if a!=b:
  start.append(len(bits)); bits.append(a)
 else:start.append(-a)
S=start.copy(); req=set()
J={i:0 for i in range(256)}
for prime in (2,3,11,19,37):
 for i0 in range(256):J[i0+(Q*3344//prime)%Q]=0
for i in range(A,A+Q):
 w=U[L+(i-L)%P]
 v=(M^w)>>lo
 assert not w&~M and v.bit_count()==2
 j=(v&-v).bit_length()-1; k=v.bit_length()-1
 a=S[j]; b=S[k]
 if i-A in J:J[i-A]=(j,k,a)
 assert a>=0 and b>=0
 if a==0:
  S[j]=1
  if b==0:S[k]=2
  else:req.add((b,2)); S[k]=-1
 else:
  S[j]=-1
  if b==0:S[k]=a
  else:req.add((a,b)); S[k]=-1
 assert S.pop(0)==-1
 S.append(0)
assert all(a==b or min(a,b)>0 for a,b in zip(start,S))
print(start,S,req)
seen=set();phases=[];first=tuple(bits)
while tuple(bits) not in seen:
 assert len(seen)<100000
 seen.add(tuple(bits));phases.append(bits)
 assert all(bits[a]!=bits[b] for a,b in req)
 bits=bits[:3]+[bits[b] for a,b in zip(start,S) if a>0]
print('phases',len(seen))
assert len(seen)==3344 and tuple(bits)==first
def disp(t,row):
 r,c=divmod(t,Q)
 j,k,a=J[c]
 return (k if phases[r][a]==row else j)-39
for row in (1,0):
 for prime in (2,3,11,19,37):
  t=next(t for t in range(256) if disp(t,row)!=disp(t+Q*3344//prime,row))
  print(row,prime,t,disp(t,row),disp(t+Q*3344//prime,row))
L,P,U=A,1,u+[M]
while L and U[L-1]==M:L-=1
print('U78',L)
for d in range(79,84):
 s=Z; out=[]; word=[]; states={}
 while True:
  i=len(out); assert i<1000000
  if i>=L and (i-L)%P==0:
   if s in states:
    A=states[s]; Q=i-A; break
   states[s]=i
  w=U[i if i<L else L+(i-L)%P]
  t=~(s|w); b=t&-t if i or d else 4<<B
  s|=b
  assert s&1
  s>>=1
  out.append(w|b); word.append(b.bit_length()-1-B)
 T=next(k for k in range(1,Q+1) if Q%k==0 and out[A:A+Q-k]==out[A+k:])
 E=A
 while E and out[E-1]==out[E-1+T]:E-=1
 if d>=65:
  r=next(k for k in range(1,Q+1) if Q%k==0 and word[A:A+Q-k]==word[A+k:])
  print(d,A,Q,s,r,E,T)
 L,P,U=E,T,out[:E+T]
