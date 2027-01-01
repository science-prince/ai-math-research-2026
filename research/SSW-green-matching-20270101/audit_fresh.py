#!/usr/bin/env python3
"""Alternate exact small-order audit by fresh Warshall closure."""
import itertools
import sys

def scan(n):
    # All cycle arcs point forward in the fixed order. The chosen green
    # cycle edge is (n-1,0), and the two other colors may be swapped.
    tasks=[(i,i+1,True) for i in range(1,n-1)]
    cyc={tuple(sorted((i,(i+1)%n))) for i in range(n)}
    choices=[(i,j,False) for i,j in itertools.combinations(range(n),2) if (i,j) not in cyc]
    choices.sort(key=lambda item:(min((item[0]-item[1])%n,(item[1]-item[0])%n),
                                  -(item[0]+item[1])))
    tasks+=choices
    adj=[[0]*n for _ in range(3)]
    D=[[-1]*n for _ in range(n)]
    prev=[(i+n-1)%n for i in range(n)]
    assert len(tasks)==n*(n-1)//2-2
    nodes=leaves=0
    def closure(c):
        rows=[mask|(1<<i) for i,mask in enumerate(adj[c])]
        for k in range(n):
            e=1<<k
            B=rows[k]
            for i,rr in enumerate(rows):
                if rr&e: rows[i]=rr|B
        return rows
    def edge(i,j,c):
        if any(0<=D[j][k]!=D[k][i]>=0 and c not in (D[j][k],D[k][i]) for k in range(n)):
            return False
        D[i][j]=c
        adj[c][i]|=1<<j
        rows=closure(c)
        if any(rows[k]&(1<<prev[k]) for k in range(n)):
            erase(i,j,c)
            return False
        return True
    def erase(i,j,c):
        D[i][j]=-1
        adj[c][i]^=1<<j
    def explore(t,g):
        nonlocal nodes,leaves
        nodes+=1
        if t==len(tasks):
            leaves+=1
            return
        i,j,forward=tasks[t]
        mask=(1<<i)|(1<<j)
        for a,b in ((i,j),) if forward else ((i,j),(j,i)):
            for c in range(2 if g&mask else 3):
                if edge(a,b,c):
                    explore(t+1,g|mask if c==2 else g)
                    erase(a,b,c)
    assert edge(n-1,0,2) and edge(0,1,0)
    explore(0,(1<<(n-1))|1)
    assert leaves==0
    return nodes,leaves

if __name__=="__main__":
    for n in range(4,1+(int(sys.argv[1]) if len(sys.argv)>1 else 7)):
        print(n,*scan(n),flush=True)
