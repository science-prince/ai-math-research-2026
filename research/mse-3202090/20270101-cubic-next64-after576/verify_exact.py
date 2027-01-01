"""Independent exact verifier of the fresh 64-lane modular packet."""
import json
from pathlib import Path
import sys

def verify(p):
    J,k,w=p["J"],p["k"],p["w"]
    assert (J,k,w)==(576,6,64)
    phases=[e for e in range(120) if e%6 in (2,4)]
    assert len(p["factors"])==w and len(p["rs"])==120 and not p["tails"]
    images={}
    indexed={}
    count=0
    for e,rs in enumerate(p["rs"]):
        for row in rs:
            assert row["e"]==e and e in phases
            ell,k0,lanes=row["ell"],row["fuel"],row["lanes"]
            assert ell>1 and len({a for a,_ in lanes})==len(lanes)
            F=images.setdefault(ell,{(a**3-a)%ell for a in range(ell)})
            for a,h in lanes:
                q0=25+24*a
                assert 0<=a<ell and h>0 and pow(q0,120*h,ell)==1
                assert all((pow(q0,e+120*t,ell)-q0)%ell not in F for t in range(h))
                indexed.setdefault(e,[]).append((ell,k0,a,h))
                count+=1
    c=0;prime=[]
    for j,f in enumerate(p["factors"]):
        q=25+24*(J+j)
        if f:
            assert 1<f<q and q%f==0
            c+=1
            continue
        assert all(q%d for d in range(2,1+__import__("math").isqrt(q)))
        prime.append(q)
        for e in phases:
            hit=[x for x in indexed[e] if (J+j)%x[0]==x[2] and J%x[0]+j<x[0]*2**x[1]]
            assert hit,(q,e)
            for ell,_,a,h in hit:
                assert pow(q,120*h,ell)==1
                assert all((pow(q,e+120*t,ell)-q)%ell not in images[ell] for t in range(h))
    assert len(prime)+c==w and len(prime)==17 and c==47 and count==399
    return dict(w=w,q_first=25+24*J,q_last=25+24*(J+w-1),primes=prime,composites=c,witnesses=count,phase_pairs=len(prime)*len(phases))

if __name__=="__main__":
    packet=json.loads(sys.argv[1]) if len(sys.argv)>1 else json.loads(Path(__file__).with_name("packet.json").read_text())
    print(json.dumps(verify(packet),ensure_ascii=False))
