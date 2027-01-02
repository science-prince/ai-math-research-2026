"""Standalone structural verification of the 176 saved positive witnesses."""
import itertools,re
from pathlib import Path

def edges(code):
    old=[]
    for group in ((0,1,2,3,4),(5,6,7,8,9)):
        old.extend(itertools.combinations(group,2))
    old.extend([(0,6),(1,5),(1,6)])
    old.extend((i,10) for i in [2,3,4,7,8,9])
    old.extend(itertools.combinations(range(11,16),2))
    old.extend(zip([0]*int(code[0])+[5]*int(code[1])+[10]*int(code[2]),range(11,16)))
    assert len(old)==44 and len(set(old))==44
    return old

files={'311','113','221','122'}
d=set()
for l in Path('toft-deletions-public.actual.log').read_text().splitlines():
    if not l.startswith('verified deletion '):continue
    z=l.split()
    k,j,x,y,v=z[2],int(z[3]),int(z[4]),int(z[5]),z[6]
    assert k in files and 0<=j<44 and (k,j) not in d
    d.add((k,j));E=edges(k)
    assert E.pop(j)==(x,y) and len(v)==43 and set(v)<={'0','1'}
    parent=list(range(16))
    B=[0]*16
    def root(a):
        while parent[a]!=a:a=parent[a]
        return a
    for (a,b),c in zip(E,v):
        if c=='1':
            p,q=root(a),root(b);assert p!=q;parent[p]=q
        else:B[a]|=1<<b;B[b]|=1<<a
    R=(1<<16)-1
    for _ in range(16):
        found=[a for a in range(16) if R>>a&1 and (R&B[a]).bit_count()<=2]
        assert found
        R^=1<<found[0]
    assert R==0
assert len(d)==4*44
print('literal independent witnesses:',len(d),'all edge deletions, four seeds, zero forest-cycle or blue degree-peeling failures')
