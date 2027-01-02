"""Exact finite thresholds for the paired-remainder spectral bound."""
from fractions import Fraction as F
from hashlib import sha256
from json import dumps

K=F(500001,500000)
def lunit(v, steps=30):
    assert 1 <= v <= 2
    s=(v-1)/(v+1)
    v1=2*sum((s**(2*j+1)/F(2*j+1) for j in range(steps)),F(0))
    rem=2*s**(2*steps+1)/(F(2*steps+1)*(1-s*s))
    return v1,v1+rem

def ln(v):
    j=0
    while v>=2: v/=2;j+=1
    a,b=lunit(v)
    c,d=lunit(F(2))
    return a+j*c,b+j*d

def distinct_even(m):
    return [sum((n%6==r) for n in range(14,m+1,2)) for r in (2,4)]

def safety():
    assert (3*(1+F(2,2**13))**2)/(3-F(4,2**2)) < 2
    assert (3*(1+F(2,1000**13))**2)/(3-F(4,1000**2)) < K

def main():
    safety()
    rows=[]
    for Q,T in [(10**9,F(1000)),(10**10,F(2154434690,10**6))]:
        assert T>=1000 and T**3<=Q
        Lam=1/(2*T)+1/(3*T*T)
        a,b=(x/Lam for x in ln(T/K))
        n=int(a)
        assert n < a < b < n+1
        M=n-1
        num=distinct_even(M)
        lo=(a*10**7).__floor__(); high=(b*10**7).__ceil__()
        assert high-lo==1
        rows.append([Q,T.numerator,T.denominator,M,*num,sum(num),lo,high])
        print('Q',Q,'T',T,'endpoint m',M,'counts',num,sum(num),
              'threshold*(10^7) strictly between',lo,high)
    he=sha256(dumps(rows,separators=(',',':')).encode()).hexdigest()
    print('exact interval rows SHA256',he)

if __name__=='__main__':
    main()
