from fractions import Fraction as F
from itertools import combinations
def c(a): return F(7,8)+F(41,8)*a
def k(a): return F(15,4)-F(3,4)*a
ts=0
for m in range(4,8):
    r=F(1,m-1); a=(m-3)*r; ratio=r/(3*(m-3))
    assert ratio*c(a)**2/(4*k(a))<=F(1,16)
    assert c(a)/k(a)<=F(4,3)
    for l in range(241):
        z=F(l,120)
        tail=z*ratio*max(F(0),c(a)-k(a)*z)
        kappa=(1-z/2)**2*(1+z/2)
        assert tail<=F(1,16)
        if tail:kappa_min=(F(1,2) if z<F(7,30) else F(1,16));assert kappa>kappa_min
        ts+=1
print("large-cluster cut checks",ts)
L=tuple(range(7))
def run(C):
    budget=[F(0)]*7
    for B in C:
        for i in B:budget[i]+=F(1,len(B)-1)
    assert budget==[F(2)]*7
    # At most one chosen label from each actual complete multipartite component.
    p=[F(0)]*128;p[0]=F(1)
    for B in C:
        q=p[:]
        for M,t in enumerate(p):
            for i in B:
                if M>>i&1==0:q[M|(1<<i)]+= t*F(1,len(B)-1)
        p=q
    a5=sum(t for M,t in enumerate(p) if M.bit_count()==5)
    a6=sum(t for M,t in enumerate(p) if M.bit_count()==6)
    assert a6>a5/4
    return a6-a5/4
print("twelve universal rainbow seven-cliques",run([L]*12))
out=[]
for m,k1 in ((3,3),(4,4)):
    for B in combinations(L,m):
        C=[tuple((i+j)%7 for i in B) for j in L]+[L]*k1
        out.append(run(C))
print("literal saturated mixed clique-component profiles",len(out),"smallest excess",min(out))

