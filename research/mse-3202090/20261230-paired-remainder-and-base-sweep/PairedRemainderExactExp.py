"""Independent endpoints via exp Taylor series (no logarithms)."""
from fractions import Fraction as F
from hashlib import sha256
from json import dumps

K=F(500001,500000)
def exp_bounds(z, N=128):
    assert 0<z<N+2
    a=F(1)
    total=a
    for n in range(1,N+1):
        a=a*z/n
        total+=a
    tail=a*z/(N+1)/(1-z/F(N+2))
    return total,total+tail

def main():
    P=[]
    for Q,T,M in [(10**9,F(1000),13805),(10**10,F(215443469,100000),33060)]:
        assert T**3<=Q
        a=(3*T+2)/(6*T*T)
        lo,hi=exp_bounds((M+1)*a)
        lo_next,hi_next=exp_bounds((M+2)*a)
        assert hi<T/K<lo_next
        ns=[]
        for r,st in ((2,14),(4,16)):
            stop=M-(M-r)%6
            cnt=(stop-st)//6+1
            assert stop%6==r and stop<=M<stop+6
            ns.append([st,stop,cnt])
        P.append([Q,M,ns])
        print('independent exact exponential comparisons',P[-1])
    dig=sha256(dumps(P,separators=(',',':')).encode()).hexdigest()
    print('interval hash',dig)

if __name__=="__main__":
    main()
