"""Exact finite check of mismatch-orbit formulae for h=1,...,6."""
from itertools import combinations
from math import comb

def subs(n,t):
    return map(set,combinations(range(n),t))

def laps(h,up):
    P=2*h
    S=h+1
    a=[h if i in up else -h for i in range(P)]
    u=[0]
    v=[0]
    A=[0]
    for i in range(P):
        u.append(u[-1]+S-a[(i+1)%P])
        v.append(v[-1]+S+a[i])
        A.append(A[-1]+a[i]//h)
    assert u[-1]==v[-1]==P*S
    delta=tuple((q-p)//P for p,q in zip(u[:-1],v[:-1]))
    assert all(p%P==r and q%P==r for r,(p,q) in enumerate(zip(u[:-1],v[:-1])))
    assert set(delta)==set(range(min(delta),max(delta)+1))
    assert len(set(delta))==max(A)-min(A)
    return a,u[:-1],v[:-1],set(delta)

def eqs():
    count=0
    drift=None
    for h in range(1,7):
        P=2*h
        S=h+1
        L=P*S
        fcount=0
        for up in subs(P,h):
            a,u,v,delta=laps(h,up)
            X=[{(p+P*j)%L for p in u} for j in range(S)]
            Y=[{(q+P*j)%L for q in v} for j in range(S)]
            edgeX=[{i%(2*S) for i in z} for z in X]
            edgeY=[{i%(2*S) for i in z} for z in Y]
            assert all(len(e)==len(delta)+1 for e in edgeX+edgeY)
            for i in range(S):
                for j in range(S):
                    assert bool(X[i]&Y[j]) == ((i-j)%S in {d%S for d in delta})
                    assert bool(X[i]&Y[j]) == bool(edgeX[i]&edgeY[j])
            tsum=0
            for t in range(1,S//2+1):
                for J in subs(S,t):
                    Z={(j+d)%S for j in J for d in delta}
                    for I in map(set, combinations(sorted(set(range(S))-Z),t)):
                        assert len(I)==len(J)==t
                        F=set.union(*(X[i] for i in I))
                        G=set.union(*(Y[j] for j in J))
                        assert not F&G and len(F)==len(G)==t*P
                        xf=set.union(*(edgeX[i] for i in I))
                        yg=set.union(*(edgeY[j] for j in J))
                        assert not xf&yg
                        if max(len(xf),len(yg))>S and drift is None:
                            drift=(h,tuple(a),sorted(I),sorted(J),len(xf),len(yg))
                        b=[S if j in F else (-S if j in G else a[j%P]) for j in range(L)]
                        inv={ (j+z)%L:j for j,z in enumerate(b)}
                        assert len(inv)==L and sum(b)==0
                        # Direct greedy rule, independent of the orbit proof:
                        # both band and reference mid choice, plus width ±S.
                        for j,y in enumerate(b):
                            for d in (-S,a[j%P],S):
                                if d<y:
                                    m=inv[(j+d)%L]
                                    assert ((m-j-d+S)%L)-S+d<0
                        tsum=max(tsum,t)
                        fcount+=1
            assert tsum==(S-len(delta)+1)//2
        print(h,comb(P,h),fcount)
        count+=fcount
    assert drift and drift[0]==6
    print("checked",count,"nontrivial balanced assignments; first unbalanced-pure-reference",drift)

if __name__=='__main__':
    eqs()
