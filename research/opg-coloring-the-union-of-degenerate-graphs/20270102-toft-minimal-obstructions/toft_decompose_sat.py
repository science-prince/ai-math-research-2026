"""Exact SAT model for a red forest and a blue 2-degenerate graph."""
from itertools import combinations
from pathlib import Path
import json

def base(delete):
    e=[(u,v) for t in (0,5) for u,v in combinations(range(t,t+5),2)]
    e += [(u,v+5) for u in (0,1) for v in (0,1) if not (delete and u==v==0)]
    e += [(t+j,10) for t in (0,5) for j in (2,3,4)]
    return e

def graft(a,b,c):
    e=base(True)+list(combinations(range(11,16),2))
    e += [(0 if i<a else (5 if i<a+b else 10),11+i) for i in range(5)]
    return e

class Sat:
    def __init__(self):
        self.n=0
        self.c=[]
    def var(self):
        self.n+=1
        return self.n
    def ln(self,*c):
        self.c.append(c)
    def leq(self,arr,k):
        for q in combinations(arr,k+1):self.c.append(tuple(-x for x in q))
    def exact(self,arr,k):
        # Count via a simple one-hot dynamic cardinality identity.
        old=[None]*(k+1)
        old[0]=self.var();self.ln(old[0])
        for j,x in enumerate(arr):
            new=[self.var() for _ in range(min(j+1,k)+1)]
            self.leq(new,1);self.ln(*new)
            for i,v in enumerate(old):
                if v is None:break
                self.ln(-v,x,new[i])
                if i<k:self.ln(-v,-x,new[i+1])
                else:self.ln(-v,-x)
            old=new
        self.ln(old[k])
    def text(self):
        return f'p cnf {self.n} {len(self.c)}\n'+''.join(' '.join(map(str,q))+' 0\n' for q in self.c)

def create(name,n,edges,tight=True):
    s=Sat();P=list(combinations(range(n),2))
    color={e:s.var() for e in edges}
    for lay in (0,1):
        order={e:s.var() for e in P}
        def before(i,j):
            return order[i,j] if i<j else -order[j,i]
        for i,j,k in combinations(range(n),3):
            a,b,c=order[i,j],order[j,k],order[i,k]
            s.ln(-a,-b,c);s.ln(a,b,-c)
        x=[[] for _ in range(n)]
        for i,j in edges:
            y=color[i,j] if lay==0 else -color[i,j]
            for p,q in ((i,j),(j,i)):
                v=s.var();j0=before(p,q)
                s.ln(-v,y);s.ln(-v,j0);s.ln(v,-y,-j0)
                x[p].append(v)
        for arr in x:s.leq(arr,lay+1)
    if tight:
        for t in (0,5,11):
            if t+5>n:continue
            sub=[color[e] for e in color if t<=e[0] and e[1]<t+5]
            assert len(sub)==10
            s.leq(sub,4);s.leq([-x for x in sub],7)
        if n==16:
            cross=[color[e] for e in color if e[1]>=11]
            assert len(cross)==15
            s.exact(cross,5)
    Path(name+'.cnf').write_text(s.text())
    Path(name+'.json').write_text(json.dumps({'n':n,'edges':edges,'color_positions':list(color.values())})+'\n')
    print(Path(name).name,s.n,len(s.c))

if __name__=='__main__':
    for a,b,c in [(3,1,1),(1,1,3),(2,2,1),(1,2,2)]:
        create(f'toft-{a}{b}{c}',16,graft(a,b,c))
    create('old-delete',11,base(True))
