"""Literal verification of the all-order factorization/leave construction."""
import random
from itertools import combinations
R=random.Random(87431277)
tot=0; audits=0;triNum=0
for m in range(1,41):
    k=2*m;g=k-1;n=6*m+1;x=n-1
    for iteration in range(3):
        T=[[False]*n for _ in range(n)]
        B=[list(range(j*k,(j+1)*k)) for j in range(3)]
        highs=[];lows=[]
        for j in range(3):
            V=B[j];P=V.copy();R.shuffle(P)
            for i in range(k):
                for d in range(1,m+1):
                    if i+d<k:T[P[i]][P[i+d]]=True
                    elif i+d>=k+1:T[P[i]][P[i+d-(k+1)]]=True
            for _ in range(2*k):
                if k<3:break
                a,b,c=R.sample(V,3)
                if T[a][b]==T[b][c]==T[c][a]:
                    for u,v in ((a,b),(b,c),(c,a)):
                        T[u][v],T[v][u]=T[v][u],T[u][v]
            L=[v for v in V if sum(T[v][w] for w in V)==m-1]
            H=[v for v in V if sum(T[v][w] for w in V)==m]
            assert len(L)==len(H)==m
            R.shuffle(L);R.shuffle(H);lows.append(L);highs.append(H)
            for v in L:T[v][x]=True
            for v in H:T[x][v]=True
            for a in V:
                for b in B[(j+1)%3]:T[a][b]=True
        assert all(sum(row)==3*m for row in T)
        supplied=set(); leave=set()
        def add(a,b,c):
            assert sorted(sum(T[u][v] for v in (a,b,c)) for u in (a,b,c))==[0,1,2]
            for e in combinations(sorted((a,b,c)),2):
                assert e not in supplied
                supplied.add(e)
        for j in range(3):
            L,H=lows[j],highs[j]
            M=[z for a,b in zip(L,H) for z in (a,b)]
            factors=[[(g,c)]+[((c+d)%g,(c-d)%g) for d in range(1,m)] for c in range(g)]
            used=set();new=[]
            for v in range(m-1):
                c=((4*v+1)*((g+1)//2))%g
                assert c not in used;used.add(c)
                e=next(e for e in factors[c] if set(e)=={2*v,2*v+1})
                factors[c].remove(e);new.append(e)
            factors.append(new)
            full=0;deficit=0
            for f in factors:
                missed=set(range(k))-{u for e in f for u in e}
                if not missed:
                    t=lows[(j+1)%3][full];full+=1
                else:
                    a,= [v for v in missed if not v%2]
                    b,= [v for v in missed if v%2]
                    # Use matching high_i[b//2] -> high_{i+1}[b//2].
                    t=highs[(j+1)%3][b//2];deficit+=1
                    add(M[a],x,t)
                    leave.add(tuple(sorted((M[b],t))))
                for a,b in f:add(M[a],M[b],t)
            assert full==deficit==m
        assert len(supplied)==18*m*m and len(leave)==3*m
        assert supplied|leave==set(combinations(range(n),2)) and not supplied&leave
        assert leave=={tuple(sorted((highs[j][a],highs[(j+1)%3][a]))) for j in range(3) for a in range(m)}
        if m<=6:
            for t in combinations(range(n),3):
                if sorted(sum(T[u][v] for v in t) for u in t)==[0,1,2]:
                    val=sum(1 if x in e else 2 if e[0]//k==e[1]//k else 0 for e in combinations(t,2))
                    assert val>=2
                    audits+=1
        tot+=1;triNum+=len(supplied)//3
print('EXIT0 family instances',tot,'max_order',n,'literal TT3',triNum,'explicit dual triangle tests',audits)
