from itertools import product
from collections import Counter
from math import comb
U=1023
S=[[x for x in range(U+1) if x.bit_count()==j] for j in range(6)]
def action(x,a=1,b=0,c=0,f=0):
    return sum(1<<(5*((i//5)^f)+(a*(i%5)+(b if i<5 else c))%5) for i in range(10) if x>>i&1)
index={}; n=0
for x in S[5]:
    if x in index: continue
    for j in range(5):
        y=action(x,b=j,c=j)
        index[y]=(n,False); index[y^U]=(n,True)
    n+=1
assert len(index)==252 and n==26
A=[]
for j in range(5):
    for t in S[j]:
        row=[0]*(n+1); base=0
        for x in S[5]:
            if x&t==t:
                i,neg=index[x]; row[i]+= -1 if neg else 1; base+=neg
        row[-1]=2*comb(10-j,5-j)-base
        A.append([c%3 for c in row])
B=[r[:] for r in A]; piv=[]
for i in range(n):
    k=len(piv)
    t=next((j for j in range(k,len(B)) if B[j][i]),None)
    if t is None: continue
    B[t],B[k]=B[k],B[t]; B[k]=[z*B[k][i]%3 for z in B[k]]
    for j in range(len(B)):
        if j!=k and B[j][i]: B[j]=[(a-B[j][i]*b)%3 for a,b in zip(B[j],B[k])]
    piv.append(i)
free=[i for i in range(n) if i not in piv]
assert len(piv)==16 and len(free)==10 and all(not any(r) for r in B[len(piv):])
def status(x,w):
    i,neg=index[x]; return bool(w[i])^neg
families={}; checks=0
for vals in product((0,1),repeat=len(free)):
    x=[0]*n
    for j,v in zip(free,vals): x[j]=v
    for k,i in enumerate(piv): x[i]=(B[k][-1]-sum(B[k][j]*x[j] for j in free))%3
    if 2 in x: continue
    assert all((sum(a*b for a,b in zip(r,x))-r[-1])%3==0 for r in A)
    F=frozenset(w for w in S[5] if status(w,x))
    assert len(F)==126 and all((w^U not in F) and action(w,b=1,c=1) in F for w in F)
    for j in range(6):
        for t in S[j]:
            for mask in range(4):
                sz=3*j+mask.bit_count()
                if sz>=16: continue
                expected,r=divmod(comb(32-sz,16-sz),17); assert r==0
                for label in (0,1):
                    got=sum((m&mask)==mask and w&t==t and ((w in F)^(m==2))==bool(label) for m in (1,2) for w in S[5])
                    assert (got-expected)%3==0
                    checks+=1
    stars=[sum(w&t==t for w in F) for t in S[4]]
    assert set(stars)<={0,3,6}
    num=stars.count(0)+stars.count(6)
    if num==30:
        extreme=[t for t,k in zip(S[4],stars) if k in (0,6)]
        assert all(sum(w&t==t for w in extreme)==1 for t in S[3])
    families[F]=num
assert Counter(families.values())=={30:20,110:2}
todo=set(families); orbit_sizes=[]
while todo:
    F=next(iter(todo)); O=set()
    for a,b,c,f in product(range(1,5),range(5),range(5),range(2)):
        G=frozenset(action(x,a,b,c,f) for x in F)
        O|={G,frozenset(S[5])-G}
    assert O<=set(families) and all(families[o]==families[F] for o in O)
    orbit_sizes.append((families[F],len(O))); todo-=O
assert sorted(orbit_sizes)==[(30,20),(110,2)]
print(n,len(A),len(piv),2**len(free),len(families),checks,sorted(orbit_sizes))
