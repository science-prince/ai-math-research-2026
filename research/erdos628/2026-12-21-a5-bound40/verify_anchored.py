from pathlib import Path
import runpy
base = Path(__file__).with_name('inventory_previous.py')
d=runpy.run_path(str(base))
s=d['survivors']; old=s.__globals__['score']
def cap(a,b,t):
    if a+b+t==4:
        return {(0,0):4,(0,1):-2,(1,1):-10}.get((a,b))
    return old(a,b,t)
s.__globals__['score']=cap
for n,want in [(38,0),(39,0),(40,70)]:
    rec=list(s(n))
    print(n,len(rec))
    assert len(rec)==want
    if n==40:
        assert all(q[2]==0 for q in rec)
