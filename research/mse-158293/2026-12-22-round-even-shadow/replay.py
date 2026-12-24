import hashlib
from fractions import Fraction

def original(x):
    a, b = divmod(x, 4)
    return 6*a + (1, 2, 3, 5)[b]

def shifted(y):
    return (3*y + ((y & 3) == 1)) >> 1

def third_shift(y):
    v, w = divmod(3*y, 2)
    return v+ (w and v & 1)

def pwindow(y, n):
    start = y
    for _ in range(n):
        y = shifted(y)
    q=3**n
    p=(2**n)*y
    D=p-start*q
    assert 5*abs(D)<(2+(start%2))*q
    R=p%(q*4)
    assert 15*R < 4*q or 56*q < 15*R or (16*q < 15*R and 45*R < 88*q) or (92*q < 45*R and 15*R < 44*q)
    if start%4 == 1:
        assert q < 15*D and 5*D < 3*q
    elif start%4 == 2:
        assert 5*abs(D)<2*q and 45*abs(D)>2*q
    elif start%4 == 3:
        assert -3*q < 5*D and 15*D < -q
    else:
        assert 15*abs(D)<4*q

def sharp(k, s):
    if s == 1:
        return 3*(4**k-1)//5
    return (2*4**k+3)//5

for k in range(2,102,2):
    for s in (1,-1):
        y=sharp(k,s)
        assert (5*y+3*s)%(4**k)==0
        for j in range(2*k):
            w=shifted(y)
            assert 2*w-3*y == (s if j%2==0 else 0)
            y=w

W=0
for y in range(1024):
    for n in range(2,42):
        pwindow(y,n)
        W+=1
print("scaled window fixtures",W,"; sharp 2-cycle-prefix fixtures",100,flush=True)

N=200_000
x,y=2,3
odd=0
last=-1
length=0
runmax=[(0,0),(0,0)]
counts={}
sha=hashlib.sha256()
by=bytearray()
for n in range(N):
    assert x+1==y
    bit=x&1
    by.append(48+bit)
    if bit==last:
        length+=1
    else:
        last, length=bit,1
    runmax[bit]=max(runmax[bit],(length,-(n-length+1)))
    odd+=bit
    if n+1 in {100,1000,10000,50000,100000,N}:
        counts[n+1]=odd
    x=original(x)
    z=shifted(y)
    if n < 4096:
        assert third_shift(y) == z
    y=z
sha.update(by)
print("fixed-seed prefix: (terms, odd)",counts,"; parity ASCII SHA256",sha.hexdigest(),flush=True)
print("longest even/odd runs (length, first start index from 0)",[(l,-j) for l,j in runmax],flush=True)

n=1024
y=3
for _ in range(n):
    y=shifted(y)
m=2+(y%2)
lo,hi=Fraction((5*y-m)*2**n,5*3**n),Fraction((5*y+m)*2**n,5*3**n)
digits=50
A=int(lo*10**digits)
assert A==int(hi*10**digits)
print("theta3 first 50 decimals",str(A)[0]+"."+str(A)[1:],flush=True)
