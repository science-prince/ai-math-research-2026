#!/usr/bin/env python3
from collections import Counter
from hashlib import sha256
from math import comb,isqrt
from echo_debt_audit import direct

g=direct(4800)
print('n='+str(len(g))+' sha256='+sha256(','.join(map(str,g)).encode()).hexdigest())
C2=lambda x:comb(max(0,x),2) if x>=2 else 0
C3=lambda x:comb(max(0,x),3) if x>=3 else 0
acc=0
for t in range(100001):
    h,b=divmod(t,10)
    acc+=C2(h-2)
    assert acc==10*C3(h-2)+(b+1)*C2(h-2)
    assert 1200*acc>=2*t**3-207*t*t+6991*t-280800
print('exact_discrete_scales=100001')
kcount=0;tested=0
for N in (792,996,1198,1792,2000,2207,2500,3210,4000,4500):
    t=isqrt(200*N//99)
    for r in range(0,len(g)-N,137):
        h=g[r:r+N+1]
        E=list(zip(h,h[1:])); f=Counter(a+b for a,b in E)
        assert len(set(E))==N
        W=sum(x+y for x,y in E)
        e=0;debt=0
        for K in range(1,t+1):
            e+=f[K]
            M=K*(K-1)//2-e
            assert M>=C2(K//10-2)
            debt+=M;kcount+=1
        assert W>=N*(t+1)-(t**3-t)//6 +debt
        S=sum(h)
        assert 9*(132*S+23*N)**2>=35200*N**3
        tested+=1
print(f'actual_local_blocks={tested} nested_hole_checks={kcount}')
print('INTEGRATED_EXACT_CHECK_EXIT0')
