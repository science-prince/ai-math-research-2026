"""Trace positive RUP hints backwards from the empty clause, then renumber.
The result is rechecked independently and does not need the unused clauses."""
from pathlib import Path
import sys
a,b=sys.argv[1:3]
old=Path(a+'.cnf').read_text().splitlines()
_,fmt,nvar,nin=old[0].split()
assert fmt=='cnf' and len(old)==int(nin)+1
nin=int(nin)
der={}
final=None
for line in Path(a+'.lrat').read_text().splitlines():
    s=line.split()
    if not s or s[0]=='c' or s[1]=='d':
        continue
    i,*x=map(int,s)
    p=x.index(0)
    assert x[-1]==0 and all(0<j<i for j in x[p+1:-1])
    assert i>nin and i not in der
    der[i]=(x[:p],x[p+1:-1])
    if not x[:p]:
        final=i
assert final
pending=[final]
needed=set()
while pending:
    i=pending.pop()
    if i not in needed:
        needed.add(i)
        if i>nin:
            pending+=der[i][1]
initial=sorted(i for i in needed if i<=nin)
steps=sorted(i for i in needed if i>nin)
index={i: j for j,i in enumerate(initial+steps,1)}
Path(b+'.cnf').write_text(f'p cnf {nvar} {len(initial)}\n'+
    ''.join(old[i]+'\n' for i in initial))
Path(b+'.lrat').write_text(''.join(' '.join(map(str,
    [index[i],*der[i][0],0,*(index[j] for j in der[i][1]),0]))+'\n' for i in steps))
print(a,'from',nin,'input and',len(der),'learned to',len(initial),'input and',len(steps),'learned')
