"""Exact order checks for the eight non-Alt/Sym degree-17 types.
The completeness of the transitive-group list is Hulpke's theorem, not inferred here.
"""
from collections import deque
from math import factorial

def compose(a,b):
    return tuple(a[i] for i in b)

def card(gens):
    n=len(gens[0])
    e=tuple(range(n))
    assert all(set(g)==set(e) for g in gens)
    Q=deque([e]); G={e}
    while Q:
        x=Q.popleft()
        for a in gens:
            v=compose(a,x)
            if v not in G: G.add(v); Q.append(v)
    return len(G)

shift=tuple((x+1)%17 for x in range(17))
small=[card([shift,tuple(pow(3,16//d,17)*x%17 for x in range(17))])
       for d in (1,2,4,8,16)]
assert small==[17,34,68,136,272]

# Natural projective-line representatives over F_16, with t^4+t+1=0.
def mulf(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1
        a<<=1
        if a&16:a^=19
    return c
def powf(a,n):
    y=1
    for _ in range(n):y=mulf(y,a)
    return y
assert {powf(2,i) for i in range(15)}==set(range(1,16))
A=tuple(x^1 for x in range(16))+(16,)
B=tuple(mulf(2,x) for x in range(16))+(16,)
C=(16,)+tuple(powf(x,14) for x in range(1,16))+(0,)
frob=tuple(mulf(x,x) for x in range(16))+(16,)
large=[card([A,B,C]+extra) for extra in ([],[compose(frob,frob)],[frob])]
assert large==[4080,8160,16320]
assert all(g%18 for g in small+large)
assert factorial(17)%19 and factorial(20)//2>factorial(17)

m4=tuple(4*x%17 for x in range(17))
cts=[]; todo=set(range(17))
while todo:
    x=min(todo); C=[x]; y=m4[x]
    while y!=x:C.append(y);y=m4[y]
    cts.append(C);todo.difference_update(C)
assert cts==[[0],[1,4,16,13],[2,8,15,9],[3,12,14,5],[6,7,11,10]]
print('degree-17 non-Alt/Sym representative orders:',*(small+large))
print('none divisible by 18; 19 and >=20 orbit checks passed')
print('multiplier 4 cycles:',cts)
