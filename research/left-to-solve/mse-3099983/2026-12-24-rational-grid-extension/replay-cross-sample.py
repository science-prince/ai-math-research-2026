from pathlib import Path
here=Path(__file__).resolve().parent
BASE=(here/'complete-base.py').read_text().split("if __name__")[0]
ALT=(here/'complete-restricted.py').read_text().split("if __name__")[0]
import json
spec=json.loads((here/'seeds.json').read_text())
SEEDS=[(n,[x*x-A[0]**2 for x in A],[y*y for y in B]) if mode=='compact' else (n,A,B) for n,A,B,mode in spec]
import json, hashlib
BA={}; RE={}
exec(BASE,BA);exec(ALT,RE)
cores=set().union(*(set(BA['cores'](A,B)) for _,A,B in SEEDS))
J=lambda z:json.dumps(z,separators=(',',':')).encode()
pick=sorted(cores,key=lambda q:hashlib.sha256(J(q)).hexdigest())[:64]
digest=hashlib.sha256();count=[0,0,0,0]
for A,B in pick:
    for S,T in ((A,B),(B,A)):
        x,v,p=BA['eligible'](S,128)
        y,w,q=RE['eligible'](S,128,T[0])
        assert x==y,(S,T,x,y)
        count=[count[0]+v,count[1]+w,count[2]+len(x),count[3]+1]
        digest.update(J([S,BA['pack'](x)])+b'\n')
print(json.dumps({'selected':len(pick),'allInitial':len(cores),'visitsAndSolutions':count,'digest':digest.hexdigest()}),flush=True)
