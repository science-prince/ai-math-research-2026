
from math import comb
from time import monotonic
from hashlib import sha256

T=1000; Q=T**3; N=10000
# The A and C rows have uniform signs; B has one opposite-sign
# top coefficient at X^(h+1), equal to -1.
B,A,C=1,0,0
yes={2:[],4:[]}
flags=[]
st=monotonic()
for m in range(N+1):
    D,E,G=-B-Q*C,B-A+C,A-C
    if m>=14 and m%6 in (2,4):
        h=(m-2)//3
        q=Q**h
        y=T**m
        c=1 if m%6==2 else comb(m,2)+h+1
        lower=abs(B)+abs(A)*y+(abs(C)-c*q)*y**2
        w=m-3*h
        ok0=4*c<=T**w and lower<c*q*y**2
        d=None
        if ok0:
            d=0
        elif m%6==2:
            c=3*comb(m+1,4)+comb(m+1,2)*h-comb(h+1,2)
            assert c>0
            BR,AR,CR=(m+1)*B+D,(m+1)*A+E,(m+1)*C+G
            sc=c*(q//Q)
            assert CR>=sc
            assert BR+2*q*Q>=0 and AR<=0
            lower=(BR+2*q*Q)+(-AR)*y+(CR-sc)*y**2
            if 4*c<=T**5 and lower<sc*y**2:
                d=1
        flags.append((m,d))
        if d is not None:yes[m%6].append(m)
    B,A,C=D,E,G
for r,m0 in ((2,14),(4,16)):
    y=yes[r]
    assert y==list(range(m0,y[-1]+1,6)),(r,y[-1])
    print(r,len(y),y[-1],flush=True)
print('total',sum(map(len,yes.values())),'sha',sha256(repr(flags).encode()).hexdigest(),'seconds',monotonic()-st)
