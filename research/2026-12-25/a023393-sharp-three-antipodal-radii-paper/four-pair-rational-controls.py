from fractions import Fraction as F
import json

ORDERS=((0,1,2,3),(0,1,3,2),(0,2,1,3))
TRIPLES=((0,1,2),(0,1,3),(0,2,3),(1,2,3))

def perimeter_margins(caps):
    q0,q1,q2,q3=caps
    Q=q0*q1+q2*q3
    X=(1-q0*q0)*(1-q1*q1)
    Y=(1-q2*q2)*(1-q3*q3)
    M=Q*Q-X-Y
    return M, M*M-4*X*Y

def exact_four(radii):
    r=tuple(map(F,radii))
    if len(r)!=4 or any(x<1 for x in r):
        raise ValueError("four radii at least one required")
    q=lambda i,j:(r[i]**2+r[j]**2-4)/(2*r[i]*r[j])
    if any(q(i,j)<0 for i in range(4) for j in range(i)):
        return {"fits":False,"reason":"negative pair cap"}
    cap=lambda i,j:min(1,q(i,j))
    tris=[]
    for i,j,k in TRIPLES:
        a,b,c=cap(i,j),cap(j,k),cap(k,i)
        tris.append(a*a+b*b+c*c+2*a*b*c-1)
    cycles=[perimeter_margins(tuple(cap(i,j) for i,j in zip(o,o[1:]+o[:1]))) for o in ORDERS]
    return {"fits":min(tris)>=0 and any(m>=0 and n>=0 for m,n in cycles),
            "triple_margins":list(map(str,tris)),"cycle_margins":[list(map(str,c)) for c in cycles]}

def test():
    radii=[(2,2,2,2),(3,3,3,3),(1,3,3,3),(1,1,3,3)]
    got=[exact_four(x) for x in radii]
    assert [x["fits"] for x in got]==[False,True,True,False]
    assert got[0]["triple_margins"]==["0"]*4
    a,b=F(3,5),F(4,5)
    edges=((a,b,a,b),(F(1),F(0),F(1),F(0)),(a,b,a,a),(a,b,a,F(9,10)))
    cm=[perimeter_margins(x) for x in edges]
    assert cm[0]==(F(288,625),0) and cm[1]==(0,0)
    assert [m>=0 and n>=0 for m,n in cm]==[True,True,False,True]
    print(json.dumps({"radii":radii,"four_results":got,
                      "perimeter_caps":[list(map(str,x)) for x in edges],
                      "perimeter_margins":[list(map(str,x)) for x in cm]},
                     sort_keys=True))

if __name__=="__main__":
    test()
