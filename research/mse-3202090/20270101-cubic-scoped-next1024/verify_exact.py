"""Independent exact Python audit of composite splits, phase rows and every tail branch."""
import json,math,sys
from functools import lru_cache
from pathlib import Path

@lru_cache(None)
def image(ell):
    return {(a**3-a)%ell for a in range(ell)}

def valid(q,e,g,b,ell,h):
    assert ell>1 and h>0 and h%g==0
    return pow(q,120*h,ell)==1 and all(
        (pow(q,e+120*(b+g*r),ell)-q)%ell not in image(ell) for r in range(h//g))

def audit(x):
    J,w,k=x["J"],x["w"],x["k"]
    assert w==2**k and len(x["factors"])==w and len(x["rs"])==120
    phases=[e for e in range(120) if e%6 in (2,4)]
    rows,total={},0
    for e,rs in enumerate(x["rs"]):
        rows[e]=[]
        for item in rs:
            assert item["e"]==e and e in phases
            ell,k0,lanes=item["ell"],item["fuel"],item["lanes"]
            assert len({a for a,_ in lanes})==len(lanes)
            for a,h in lanes:
                assert a<ell and valid(25+24*a,e,1,0,ell,h)
                rows[e].append((ell,k0,a,h));total+=1
    residual=[]; composites=0; primes=[]
    for j,f in enumerate(x["factors"]):
        q=25+24*(J+j)
        if f:
            assert 1<f<q and q%f==0
            composites+=1; continue
        assert all(q%d for d in range(2,math.isqrt(q)+1))
        primes.append(q)
        for e in phases:
            witnessed=False
            for ell,k0,a,h in rows[e]:
                if (J+j)%ell==a and J%ell+j<ell*(2**k0):
                    assert valid(q,e,1,0,ell,h)
                    witnessed=True
            if not witnessed: residual.append((e,j,q))
    residual.sort()
    tails=sorted((a["e"],a["j"],a["q"],a["g"],a["ws"]) for a in x["tails"])
    assert residual==[(e,j,q) for e,j,q,_,_ in tails]
    for e,j,q,g,ws in tails:
        assert len(ws)==g and all(valid(q,e,g,b,ell,h) for b,(ell,h) in enumerate(ws))
    return dict(J=J,width=w,first_q=25+24*J,last_q=25+24*(J+w-1),primes=len(primes),
                composites=composites,witnesses=total,prime_phase_pairs=len(primes)*len(phases),
                tails=len(tails),tail_branches=sum(g for _,_,_,g,_ in tails))

def main():
    arg=sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("independent-packet.json").read_text()
    print(json.dumps(audit(json.loads(arg))))
if __name__=="__main__": main()
