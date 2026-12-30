"""Exact constants and threshold replay for SplitPrimeNormExponent.md."""
from fractions import Fraction as F
from hashlib import sha256
from json import dumps
from sys import argv

K=F(9999,10000)
assert F(2,30000)+F(3,10**9) < 1-K
assert 4**11 < K*10**9
assert K*1000**2-F(1,1000)>F(6,5)
assert F(63,80)*4**2*F(7,12)**2 > 1
assert ((1+F(1,64))/(1-F(1,4)))*((1+F(1,8))/(1-F(1,2)))**2 < 7
assert 1+1+F(5,4) < 7
assert F(1000,999)+F(1,1000) < F(3,2)
assert 10000 < 14*1000**11

def root_floor(n):
    lo,hi=0,1
    while hi**3<=n: hi*=2
    while hi-lo>1:
        j=(lo+hi)//2
        if j**3<=n:lo=j
        else:hi=j
    assert lo**3<=n<(lo+1)**3
    return lo

def log_unit(v,steps=40):
    assert 1<=v<=2
    w=(v-1)/(v+1)
    lo=2*sum((w**(2*i+1)/F(2*i+1) for i in range(steps)),F(0))
    hi=lo+2*w**(2*steps+1)/((2*steps+1)*(1-w*w))
    return lo,hi

def log_pos(v):
    i=0
    while v>=2: v/=2;i+=1
    x,y=log_unit(v);u,w=log_unit(F(2))
    return x+i*u,y+i*w

def main():
    Qs=list(map(int,argv[1:]))
    assert Qs and Qs==sorted(set(Qs))
    rows=[]
    for Q in Qs:
        assert Q>=10**9
        T=F(root_floor(Q*10**18),10**6)
        assert T>=1000 and T**3<=Q<(T+F(1,10**6))**3
        a,b=((T-F(1,2))*x for x in log_pos(5*K*Q))
        n=a.__floor__()
        assert n<a<b<n+1
        vals=[start+6*((n-start)//6) for start in (14,16)]
        cnt=[1+(last-start)//6 for last,start in zip(vals,(14,16))]
        lo=(a*10**7).__floor__();hi=(b*10**7).__ceil__()
        assert hi-lo==1
        rows.append([Q,T.numerator,T.denominator,n,*vals,*cnt,sum(cnt),lo,hi])
        print(Q, T, n, vals,cnt,sum(cnt),lo,hi)
    print("rows SHA-256",sha256(dumps(rows,separators=(",",":")).encode()).hexdigest())

if __name__=="__main__":
    main()
