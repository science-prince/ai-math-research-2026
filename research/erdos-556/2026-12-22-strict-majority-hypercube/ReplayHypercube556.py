#!/usr/bin/env python3
"""Finite exact challenges for the planted-majority theorem with r=4,5."""
from collections import Counter, deque
from itertools import combinations, product
from random import Random

SEED=556228
R=Random(SEED)


def cube_matching(r, flips):
    p=[v^1 for v in range(1<<r)]
    for _ in range(flips):
        v=R.randrange(1<<r)
        w=p[v]
        sh=1<<R.randrange(r)
        v1,w1=v^sh,w^sh
        if v1 not in (v,w) and p[v1]==w1:
            p[v],p[v1],p[w],p[w1]=v1,v,w1,w
    ans=[(v,w) for v,w in enumerate(p) if v<w]
    assert {x for Q in ans for x in Q}==set(range(1<<r))
    assert all((v^w).bit_count()==1 for v,w in ans)
    return ans


def template(r, cells):
    N=len(cells)
    t=[[-1]*N for _ in range(N)]
    for a,b in combinations(range(N),2):
        u,v=cells[a]; x,y=cells[b]
        both=[c for c in range(r) if (u>>c&1)==(v>>c&1) != (x>>c&1)==(y>>c&1)]
        assert both
        t[a][b]=t[b][a]=R.choice(both)
    miss=[(u^v).bit_length()-1 for u,v in cells]
    assert all({t[i][j] for j in range(N) if j!=i}==set(range(r))-{miss[i]} for i in range(N))
    return t,miss


def channels(r,k,t,inner):
    N=len(t);m=2*k;p=N*m
    G=[tuple(range(m*a,m*(a+1))) for a in range(N)]
    C=[[-1]*(p+1) for _ in range(p+1)]
    for a,Q in enumerate(G):
        for u,v in combinations(Q,2):
            C[u][v]=C[v][u]=inner[a]
    for a,b in combinations(range(N),2):
        c=t[a][b]
        X,Y=list(G[a]),list(G[b])
        R.shuffle(X);R.shuffle(Y)
        for i,u in enumerate(X):
            for j,v in enumerate(Y):
                C[u][v]=C[v][u]=(c+R.randint(1,r-1))%r if (j-i)%m<k-1 else c
        for P,Q in ((X,Y),(Y,X)):
            for u in P:
                assert sum(C[u][v]!=c for v in Q)==k-1
    return C,G,p


def alternating(C,c,G,a,b,x,y,L):
    use={x,y}
    def rec(u,i):
        if i==L:
            return [y] if C[u][y]==c else None
        for v in G[(a,b)[i%2]]:
            if v not in use and C[u][v]==c and (i!=L-1 or C[v][y]==c):
                use.add(v)
                out=rec(v,i+1)
                use.remove(v)
                if out is not None:
                    return [v]+out
        return None
    out=rec(x,1)
    assert out is not None
    return [x]+out


def find_mark_path(t,cells,marks):
    N=len(t)
    options=[]
    for a,c in enumerate(marks):
        side=cells[a][0]>>c&1
        prev={a:None}
        todo=deque([a])
        while todo:
            u=todo.popleft()
            if u!=a and marks[u]==c and cells[u][0]>>c&1!=side:
                path=[u]
                while prev[path[-1]] is not None:
                    path.append(prev[path[-1]])
                options.append((c,path))
                break
            for v in range(N):
                if t[u][v]==c and v not in prev:
                    prev[v]=u
                    todo.append(v)
    assert options
    return max(options,key=lambda z:len(z[1]))


def lift_apex(C,c,G,p,k,blocks):
    a,b=blocks[:2]
    inds=[None]*len(blocks)
    inds[0],inds[-1]=G[a][0],G[blocks[-1]][0]
    ell=len(blocks)-1
    assert len(set(blocks))==len(blocks) and 1<=ell<=2*k-1 and ell%2==1
    for i in range(len(blocks)-2,0,-1):
        inds[i]=next(v for v in G[blocks[i]] if C[v][inds[i+1]]==c and
          (i!=1 or ell<2*k-1 or C[v][inds[0]]==c))
    x,y=inds[:2]; L=2*k-ell
    return [p]+alternating(C,c,G,a,b,x,y,L)+inds[2:]


def verify(C,c,cy,k):
    assert len(cy)==len(set(cy))==2*k+1
    assert all(C[u][v]==C[v][u]==c for u,v in zip(cy,cy[1:]+cy[:1]))


def main():
    lengths=Counter(); tests=cycle_edges=0
    for r in (4,5,6):
        N=1<<(r-1); k=N//2
        for trial in range(4):
            cells=cube_matching(r,250*trial)
            t,miss=template(r,cells)
            C,G,p=channels(r,k,t,miss)
            avail=[tuple(c for c in range(r) if c!=m) for m in miss]
            cases=product(*avail) if r==4 and trial==0 else (
                tuple(R.choice(a) for a in avail) for _ in range(90))
            for marks in cases:
                for a in range(N):
                    C[p][G[a][0]]=C[G[a][0]][p]=marks[a]
                c,path=find_mark_path(t,cells,marks)
                cy=lift_apex(C,c,G,p,k,path)
                verify(C,c,cy,k)
                lengths[len(path)-1]+=1
                tests+=1;cycle_edges+=len(cy)

    # A template with odd girth five in color 0 and no odd cycle in any other hue.
    r,k,N=4,4,8
    odd=[0,1,2,3,4]
    ring={tuple(sorted(x)) for x in zip(odd,odd[1:]+odd[:1])}
    t=[[-1]*N for _ in range(N)]
    for a,b in combinations(range(N),2):
        t[a][b]=t[b][a]=0 if (a,b) in ring else (a^b).bit_length()
    for a,b,c in combinations(range(N),3):
        assert not t[a][b]==t[b][c]==t[a][c]
    C,G,_=channels(r,k,t,[0]*N)
    z=[None]*len(odd)
    z[0]=G[odd[0]][0]
    for i in range(len(odd)-1,0,-1):
        v=z[(i+1)%len(odd)]
        z[i]=next(x for x in G[odd[i]] if C[v][x]==0)
    chain=alternating(C,0,G,odd[0],odd[1],z[0],z[1],2*k+2-len(odd))
    verify(C,0,chain+z[2:],k)
    print(f"higher-color saturated apex fixtures={tests}, cycle_edges={cycle_edges}, template_path_lengths={dict(sorted(lengths.items()))}")
    print("nontriangle odd-template case: 5-cycle → actual C9, replay passed")

if __name__=="__main__":
    main()
