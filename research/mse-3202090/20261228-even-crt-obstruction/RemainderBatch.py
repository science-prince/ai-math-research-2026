"""Direct remainders of (Y-1)^m modulo Y^3-Y+X; exact integer arithmetic."""
from hashlib import sha256
from time import monotonic
import sys

def add(a,b):
    r=[0]*max(len(a),len(b))
    for i,x in enumerate(a):r[i]+=x
    for i,x in enumerate(b):r[i]+=x
    while r and not r[-1]:r.pop()
    return r

def neg(a):return [-x for x in a]

def step(P):
    B,A,C=P
    return add(neg(B),[0]+neg(C)),add(add(B,neg(A)),C),add(A,neg(C))

def ae(P,q):
    r=0
    for x in reversed(P):r=q*r+abs(x)
    return r

def check(Ps,m,T):
    assert m>=14 and m%3
    r0=(m-2)%3
    i=(m-2)//3
    w=3*i+2*m
    c=1 if r0==0 else m*(m-1)//2+i+1
    assert abs(Ps[2][-1])==c and len(Ps[2])==i+1
    assert all(not R or 3*(len(R)-1)+j*m<w for j,R in enumerate(Ps[:2]))
    # Divide out T**(2m) for no leading contribution to lower rows.
    v=ae(Ps[0],T**3)+T**m*ae(Ps[1],T**3)+T**(2*m)*ae(Ps[2][:-1],T**3)
    return 2*v<c*T**w and 4*c<=T**(3*m-w)

def scan(N,T):
    assert T>=2
    t=monotonic()
    P=([1],[],[])
    records=[]; rejected={}
    for m in range(1,N+1):
        P=step(P)
        if not (m>=14 and m%6 in (2,4)):continue
        ok=check(P,m,T)
        records.append((m,ok))
        if not ok and m%6 not in rejected:rejected[m%6]=m
    for r in (2,4):
        choices=[m for m,s in records if m%6==r and s]
        print('m mod6',r,'proved high side',len(choices),
              'latest',max(choices,default=None),'first outside this T certificate',rejected.get(r),flush=True)
    print('PAPER_HIGH_SIDE_PERIOD',N,T,T**3,'total',sum(x[1] for x in records),
          'records SHA',sha256(';'.join(f'{m}:{int(s)}' for m,s in records).encode()).hexdigest(),
          'seconds',monotonic()-t,flush=True)

if __name__=='__main__':
    scan(int(sys.argv[1]) if len(sys.argv)>1 else 3100,1000)
