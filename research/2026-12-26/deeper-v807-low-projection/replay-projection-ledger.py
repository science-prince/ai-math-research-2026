from collections import Counter
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import json

P=Path(__file__).resolve().parent
R=P.parent
C=R/"20261226-deeper-v640-v650-recovered"/"20261225-deeper-a023393-H4-v633-fixed-105-low-box-high-pocket-full-certificate.json"
assert sha256(C.read_bytes()).hexdigest()=="ecdb82537aa0ef6179f70e7f4520bebc12479d0803b9e3f60e256e26908a259b"
old=json.loads(C.read_bytes())["finiteCertificate"]
a=json.loads((P/"v810-shapes-and-rows.json").read_bytes())
b=json.loads((P/"v812-seams-and-cap.json").read_bytes())
assert len(a["rows"])==len(old)==105 and len(a["plans"])==30
expected={(6,*w) for w in permutations(range(6)) if [i for i in w if i>=2]==[2,3,4,5]}
assert {tuple(q["word"]) for q in a["plans"]}==expected
kinds=Counter(q["kind"] for q in a["plans"])
assert kinds=={"bad_split":24,"across_a":2,"interior":2,"across_b":2}
for x,y in zip(a["rows"],old):
    ab,bb,tick,two,high_a,high_b=y["angles"]
    ma,mb=y["refinedMinima"]
    na,nb=y["nearTicks"]
    assert tick==202660 and na==1000000-two-bb-tick and nb==1000000-two-ab-tick
    assert x==[*y["box"],ab,bb,two,ma,mb,na+1,nb+1,high_a,high_b]
def score(row,word,cycle):
    start,es=cycle
    assert es[0][0]==start and es[-1][1]==start
    assert all(a[1]==b[0] for a,b in zip(es,es[1:]))
    assert sum(e[2] for e in es)==1
    w={"two":row[6],"aMed":row[4],"bMed":row[5],"mid":202660,"aNear":row[9],
       "bNear":row[10],"aToHigh":row[11],"bToHigh":row[12]}
    z=0
    for u,v,j,g,i in es:
        assert (word.index(u)>word.index(v))==j
        z+=w[g]-1000000*j
    return z
mins=[]
for row in a["rows"]:
    for q in a["plans"]:
        for cycle in (q["final"],*(z[1] for z in q["a"]+q["b"])):
            z=score(row,q["word"],cycle)
            assert z>0
        mins.append(score(row,q["word"],q["final"]))
assert min(mins)==15422
assert len(b["rows"])==5 and len(b["bPrograms"])==30 and len(b["wrong"])==28
assert b["wrong"]==[i for i,q in enumerate(a["plans"]) if q["kind"]!="across_b"]
assert [q["word"] for i,q in enumerate(a["plans"]) if i not in b["wrong"]] in (
    [[6,1,2,3,0,4,5],[6,2,3,0,4,5,1]],[[6,2,3,0,4,5,1],[6,1,2,3,0,4,5]])
rims=[]
for j in range(3):
    for i in b["wrong"]:
        q=a["plans"][i]
        w=q["word"]
        cycle=q["final"]
        if q["kind"]=="interior":
            old_tags={tuple(sorted((u,v))):(g,z) for u,v,_,g,z in cycle[1] if 6 in (u,v)}
            seq=[u for u in w if u!=0]
            es=[]
            for u,v in zip(seq,seq[1:]+seq[:1]):
                h=tuple(sorted((u,v)))
                g,z=old_tags[h] if 6 in h else ("bMed",h[1]) if 1 in h else ("mid",None)
                es.append([u,v,w.index(u)>w.index(v),g,z])
            cycle=[seq[0],es]
        r=b["rows"][j]
        z=score(r,w,cycle)
        assert z>0 and all(score(r,w,p)>0 for _,p in q["a"])
        if j==0: assert all(score(r,w,p)>0 for _,p in q["b"])
        rims.append(z)
bound=[]
assert [x[0] for x in b["bPrograms"]]==[q["word"] for q in a["plans"]]
for r in b["rows"][3:]:
    for w,cy in b["bPrograms"]:
        z=score(r,w,cy)
        assert z>0
        bound.append(z)
print(json.dumps(dict(stage="V807–V814 independent finite replay",rows=105,words=30,
    firstScores=len(mins),kindCounts={k:105*v for k,v in kinds.items()},firstMinimumTicks=min(mins),
    seamTests=len(rims),seamMinimumTicks=min(rims),upperBTests=len(bound),upperBMinimumTicks=min(bound),
    survivingWords=[q["word"] for i,q in enumerate(a["plans"]) if i not in b["wrong"]]),sort_keys=True))
