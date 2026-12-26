# Independent from Lean's validation: check every serialized cell equals its V766 mathematical record.
from fractions import Fraction
import hashlib,json,re,sys,time
from pathlib import Path
def digest(b):return hashlib.sha256(b).hexdigest()
def source_ints(s):return list(map(int,re.findall(r"-?[0-9]+",s)))
def intervals(L,U):
   return [(tuple(int(j==i) for j in range(len(L))),u) for i,u in enumerate(U)]+[(tuple(-int(j==i) for j in range(len(L))),-l) for i,l in enumerate(L)]
def check_corpus(source,maths):
    assert digest(maths)=="27a5cec002cc6126d85114fb8dc6910c14903f8fa01b7b5d9ac780a27d359101"
    proof=json.loads(maths)
    q=[x["result"] for x in proof["results"] if x["status"]=="closed"]
    txt=source.decode()
    rows=re.findall(r"^  ⟨#\[([^\]]+)\],\s*(\(?-?\d+\)?),\s*(\(?-?\d+\)?),\s*\[(.*) \]⟩,?$",txt,re.M)
    assert len(rows)==len(q)==52
    n=0
    for row,s in zip(rows,q):
        assert list(map(int,s["linearNum"]))==source_ints(row[0])
        assert int(s["constantNum"])==source_ints(row[1])[0]
        assert int(s["divisor"])==source_ints(row[2])[0]>0
        ts=re.findall(r"⟨(\d+),#\[([^\]]+)\],(\(?-?\d+\)?)⟩",row[3])
        assert len(ts)==len(s["domainMultiplier"])
        L,U=s["fitLo"],s["fitHi"]
        Low=intervals([x*x for x in L[:2]],[x*x for x in U[:2]])+[((-1,-1),-4000000)]
        M=intervals(L[2:6],U[2:6])+[((1,-1,0,0),0),((0,1,-1,0),0),((0,0,1,-1),0),((0,0,1,1),6376)]
        H=intervals(L[6:],U[6:])
        data=[(x+(0,)*5,b) for x,b in Low]+[((0,0)+x+(0,),b) for x,b in M]+[((0,)*6+x,b) for x,b in H]
        v=[0]*7;z=0
        for (w,p,b),(i,r) in zip(ts,s["domainMultiplier"]):
            c,d=data[i];w=int(w);assert w==int(r)>0 and tuple(source_ints(p))==c and source_ints(b)==[d]
            for j,u in enumerate(c):v[j]+=w*u
            z+=w*d
        assert all(v[j]==-int(s["linearNum"][j]) for j in range(7))
        d=int(s["constantNum"])-z
        assert d==int(s["boundNum"])>0 and Fraction(d,int(s["divisor"]))==F(s["margin"])
        n+=len(ts)
    assert n==269
    return dict(cells=len(rows),exactMultipliers=n,matchedAll=True)
F=Fraction
if __name__=="__main__":
    q=check_corpus(Path(sys.argv[1]).read_bytes(),Path(sys.argv[2]).read_bytes())
    print(json.dumps(q,sort_keys=True))
