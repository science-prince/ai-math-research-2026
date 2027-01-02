"""Exhaustive isolated verification of the list-colouring reductions."""
from itertools import product

C=set(range(4))
L2=[set(i for i in C if m>>i&1) for m in range(16) if m.bit_count()>=2]
L3=[q for q in L2 if len(q)>=3]
def valid(l,E,c):
    return any(all(x[u]!=x[v] for u,v in E) for x in product(*(p-{c} for p in l)))
path=[(0,1),(1,2),(2,3)]
ring=path+[(0,3)]
pair=[(0,1)]
P=Cn=I=0
for x,a,b,y in product(L2,L3,L3,L2):
    t=[x,a,b,y]
    fail={c for c in C if not valid(t,path,c)}
    assert len(fail)<=2
    if fail:
        assert len(x)==len(y)==2 and fail<=x&y
    for center in L3:
        assert center-fail
        P+=1
for t in product(L3,repeat=4):
    for c in C:
        assert valid(t,ring,c)
        Cn+=1
for A,B in product(L2,repeat=2):
    bad={c for c in C if not valid([A,B],pair,c)}
    assert bad==(A if A==B and len(A)==2 else set())
    I+=1
print('EXIT0 path/centre cases',P,'cycle choices',Cn,'pair list tables',I)
