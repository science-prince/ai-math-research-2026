from pathlib import Path
from subprocess import Popen, PIPE
from fractions import Fraction as F
from collections import Counter
def verify(n,R):
    # rational row echelon reduction and exact membership of corresponding side gaps
    E={}
    for row in R:
        v=list(map(F,row))
        for i in range(2*n):
            if not v[i]:continue
            if i not in E:
                E[i]=[x/v[i] for x in v]
                break
            v=[x-v[i]*y for x,y in zip(v,E[i])]
    for i in range(n):
        v=[F(int(j==i)-int(j==i+n)) for j in range(2*n)]
        for j in sorted(E):
            v=[x-v[j]*y for x,y in zip(v,E[j])]
        assert not any(v)
    return len(E)
def replay(name):
    wd=Path(__file__).resolve().parent if '__file__' in globals() and __file__!='<stdin>' else Path.cwd()
    p=Popen([str(wd/name),'15','emit'],stdout=PIPE,text=True)
    counts=Counter()
    for line in p.stdout:
        if name=='ap4_rankmap' and line.startswith('surviving rank assignment:'):
            l=tuple(map(int,line.split(':',1)[1].split()))
            W=[[int(t<i//5) for t in range(4)]+[int(t<i%5) for t in range(4)] for i in range(25)]
            rep={}
            R=[[x-y for x,y in zip(W[i],W[rep.setdefault(a,i)])] for i,a in enumerate(l)]
            k=len(set(l))
        elif name=='frontier' and line.startswith('LEAF '):
            k=int(line.split()[1])
            R=[tuple(map(int,x.split())) for x in line.split('|')[1].split(';') if x.strip()]
        else:
            continue
        assert k in (14,15)
        d=verify(4,R)
        assert (k,d) in ((14,5),(15,4))
        counts[k]+=1
    assert p.wait()==0
    print(name,sorted(counts.items()),flush=True)
    assert counts==(Counter({14:4030,15:286}) if name=='ap4_rankmap' else Counter({14:310,15:286}))
replay('ap4_rankmap')
replay('frontier')
