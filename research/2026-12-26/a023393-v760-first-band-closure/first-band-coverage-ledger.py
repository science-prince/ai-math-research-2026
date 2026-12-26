# Structural first-band ledger; arithmetic comes from pinned independent receipts.
import hashlib,json,runpy,sys,time
from pathlib import Path
P=Path("lts-research-recovery/20261225-deeper-v656-paper")
B=Path("lts-research-recovery/20261225-deeper-v748-strict")
S=Path("lts-research-recovery/20261225-deeper-v753-paper")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p,h=None):
    if h is not None:assert sha(p)==h
    return json.loads(p.read_bytes())
def actual(p,h):
    wrapper=read(p,h);assert wrapper["exit_code"]==0
    return json.loads([l for l in wrapper["output"].splitlines() if l.startswith("{")][-1])
M=P/"v714r1-middle-end-to-end-incidence-cover-ledger.py"
ns=runpy.run_path(str(M))
mset,disj,flat,split,ins=map(ns.__getitem__,("mset","disj","flat","split","insert"))
uni=ns["UNIV"]; early=["v656-two-row-first-middle-signed-graph-full-certificate.json","v660-targeted-first-middle-one-cut-full-certificate.json","v662-fixed-nine-box-second-cut-certificate.json","v665-eight-box-correlated-cycle-certificate.json"]
C,A,D,E=[read(P/n,h) for n,h in zip(early,ns["H"])]
assert all(Z["priorCertificateSha256"]==h for Z,h in zip((A,D,E),ns["H"]))
log=[]
def rec(label,R,n,m):
    assert (len(R),sum(len(x[2]) for x in R.values()))==(n,m)
    log.append([label,n,m])
def modekey(r):return (r["box"],*r["mode"])
def partkey(r,p):return (*modekey(r),p["k"])
def Lsplit(L,U,k):
    l=L[:];u=U[:]
    for j in range(2,6):
        if j<2+k:u[j]=min(u[j],3013)
        else:l[j]=max(l[j],3013)
    l=[max(l[:j+1]) for j in range(7)];u=[min(u[j:]) for j in range(7)]
    return None if any(a>b for a,b in zip(l,u)) else (l,u)
def main(new):
    t=time.perf_counter()
    assert C["lowAddresses"]==[[2,0],[2,4]]
    base=[x for x in C["finiteData"] if x["band"]==0]
    assert len(base)==6
    want={(tuple([a,c,2193,2635,2828,3113,3740]),tuple([b,d,3034,3107,3195,3195,3785]))
        for a,b in ((1000,1200),(1200,1420)) for c,d in ((1414,1550),(1550,1700),(1700,1850))}
    assert {(tuple(x["lo"]),tuple(x["hi"])) for x in base}==want
    R={}
    for x in base:
        L,U=x["lo"],x["hi"];m=mset(x["survivors"]);W=mset(x["witnesses"])
        if "radial" in x:
            assert not m and not W and U[0]**2+U[1]**2<4*10**6
        else: disj(uni,W,m)
        if m:ins(R,(tuple(L),tuple(U)),(L,U,m))
    rec("V656",R,4,52);T={}
    for r in A["newProofRows"]:
        if r["band"]:continue
        k=(tuple(r["inputLo"]),tuple(r["inputHi"]))
        l,u,m=R.pop(k);assert len(m)==r["inputModes"]
        x,y,old=flat(r["baselineNormalization"],l,u,m);p=r["best"]
        if p is None:assert not old;continue
        i,c=p["axis"],p["cut"];assert c==(x[i]+y[i])//2
        for n,(L,U) in zip(("left","right"),split(x,y,i,c)):
            w,z,m=flat(p[n],L,U,old)
            if m:ins(T,(*k,n),(w,z,m))
    assert not R;rec("V660",T,5,36);Z={}
    for r in D["proofRows"]:
        if r["band"]:continue
        k=(tuple(r["ancestorLo"]),tuple(r["ancestorHi"]),r["priorLeg"])
        l,u,m=T.pop(k);assert (l,u)==(r["inputLo"],r["inputHi"])
        x,y,old=flat(r["baselineNormalization"],l,u,m);p=r["best"]
        if p is None:
            if old:ins(Z,(*k,"base"),(x,y,old))
            continue
        i,c=p["axis"],p["cut"];assert c==(x[i]+y[i])//2
        for n,(L,U) in zip(("left","right"),split(x,y,i,c)):
            w,z,m=flat(p[n],L,U,old)
            if m:ins(Z,(*k,n),(w,z,m))
    assert not T;rec("V662",Z,4,31)
    indexed={}
    for r in E["proof"]:
        if r["band"]:continue
        k=(tuple(r["ancestorLo"]),tuple(r["ancestorHi"]),r["firstLeg"],r["secondLeg"])
        x,y,m=Z.pop(k);assert (x,y)==(r["lo"],r["hi"])
        keep=mset(r["residual"]);disj(m,mset(r["certified"]),keep)
        ins(indexed,len(indexed),(x,y,keep))
    assert not Z;rec("V665",indexed,4,25)
    F=read(P/"v716-first-band-wrap-endpoint-fence-certificate.json","da6ac821d8eb5c9efa93bcaa4c6f90e3d6b2ead59cef2f225d8eb0f92e7f1a14")
    F0=actual(P/"v719-independent-four-first-band-fence-actual.json","83a1edbb593be1faf4649b8b8cd49976fd06e60c30b82af34e73ef8fb6c036de")
    G=read(P/"v720r1-first-band-ordered-acute-fixed-cycle-certificate.json","06ef5f20b649f8bfd60fb14914a567547d9b94117ed9991e05520d8ec711b175")
    G0=actual(P/"v721-independent-six-first-band-order-cycle-actual.json","227a729243491f1117419bc81cd710f7c6b8fd67c49fae8b87eacde06be8c557")
    V0={(i,*m):(l,u) for i,(l,u,M) in indexed.items() for m in M}
    V1={};closedV720=set()
    for x in G["rows"]:
        k=modekey(x);L,U=V0.pop(k);L=L[:];U=U[:]
        for r in F0["verifiedStrongestFences"]:
            if tuple(r["mode"])!=k[1:]:continue
            rule=r["excludedClosedTail"];s,j,w=rule
            match=[z for z in F["positive"] if z["mode"]==r["mode"] and z["baseLo"]==L and z["baseHi"]==U and z["rule"]==rule and z["scoreTicks"]==r["scoreTicks"]]
            if match:
                assert len(match)==1 and r["scoreTicks"]>0
                if s=="end_lower_strict":L[j]=w
                else:assert s=="end_upper_strict";U[j]=w
        L=[max(L[:i+1]) for i in range(7)];U=[min(U[i:]) for i in range(7)]
        assert (L,U)==(x["lo"],x["hi"])
        if x["closure"] is None:ins(V1,k,(L,U))
        else:closedV720.add(k)
    assert not V0 and len(V1)==19 and len(closedV720)==6
    assert closedV720=={modekey(r) for r in G0["acceptedIndependent"]}
    assert set(V1)=={(r[0],*r[1]) for r in G0["remaining"]}
    J=read(P/"v722-first-band-certificate.json","178c5d83a5e11b0278d980f83b5e49cc5117b850f743224dd754e8e88c53aa81")
    J0=actual(P/"v726-independent-fifty-five-fixed-kink-part-actual.json","633c3d2c13b30c2bd6a21bffae53d533f2cc0de34da3b553374c33afbd5775d4")
    original=set();open0={};closed0=set()
    for r in J["rows"]:
        k=modekey(r);L,U=V1.pop(k);assert (L,U)==(r["oldLo"],r["oldHi"])
        expected={i:x for i in range(5) if (x:=Lsplit(L,U,i)) is not None}
        for p in r["parts"]:
            q=partkey(r,p);i=p["k"];assert expected.pop(i)==(p["lo"],p["hi"])
            assert q not in original;original.add(q)
            if p["closure"] is None:ins(open0,q,(p["lo"],p["hi"]))
            else:closed0.add(q)
        assert not expected
    assert not V1;disj(original,closed0,set(open0))
    assert len(original)==76 and len(closed0)==55 and len(open0)==21
    assert J0["fullCoverParts"]==76 and J0["verifiedClosedParts"]==55
    assert set(open0)=={(b,*m,k) for b,m,ks in J0["residualModesAndParts"] for k in ks}
    R=read(P/"v730-fixed-acute-low-to-low-cycle-certificate.json","dfd1ed6528d61144c8a6fa5499d359c0c535fbe3aa3ce80f2cb800ead499015d")
    R0=actual(P/"v733-independent-low-arc-and-shared-rectangle-actual.json","8b6cca80b8630830e764aa495663ec7cb2ff31a37a81c174a0cbda38c2af48e4")
    V={};cl=set()
    for r in R["rows"]:
        for p in r["parts"]:
            k=partkey(r,p); assert open0.pop(k)==(p["lo"],p["hi"])
            if p["closure"] is None:ins(V,k,(p["lo"],p["hi"]))
            else:cl.add(k)
    assert not open0 and len(V)==19 and len(cl)==2
    assert cl=={tuple(x[:4]) for x in R0["verifiedPartProofs"]}
    Q0=actual(P/"v740-independent-three-box3-complete-endpoint-actual.json","024ed15ef86133de2688a54fe6b5b32e1ecd21f8bac7a95277fb4ba30ae34836")
    qk={(3,*x) for x in Q0["verifiedParts"]}
    assert qk=={k for k in V if k[0]==3} and len(qk)==3
    W={k:l for k,l in V.items() if k not in qk}
    fence=read(B/"V750-actual.json","93c5313b091418e797a20740d5417c3f290695e662e264925db3d4da2f0c730a")
    sumcap=read(B/"V752-actual.json","7a48b97c3a579967beda7066fe7d20c857897df0cdf016a076d3a2d9810734a1")
    assert sumcap["strictSumCap"]==6375 and sumcap["evenClosedCap"]==6376
    assert fence["actualStrictR4All"]==3188 and fence["actualStrictR4Shape12"]==3108 and fence["verifiedBox0Pieces"]==len(W)==16
    X=read(S/"v753-coupled-total-raw-radius-fixed-16-piece-certificate.json","3c0509b3678859df9792ddfe838731fae7c67707cf8cc8b983e85055c3bed338")
    chosen=set();keep=set()
    for r in X["rows"]:
        k=(0,*r["key"]);L,U=W.pop(k);U=U[:]
        U[4]=min(U[4],fence["actualStrictR4Shape12"] if k[1]==12 else fence["actualStrictR4All"])
        U=[min(U[i:]) for i in range(7)]
        assert (L,U)==(r["lo"],r["hi"])
        (chosen if r["chosen"] else keep).add(k)
    assert not W and len(chosen)==2 and len(keep)==14
    X0=read(S/"v755-independent-shape12-coupled-replay-actual.json","58c1f152d2982f2ad611d0499d62df4e5e0379cefb1cc1347dfa60be4ea4f3c7")
    Xr=json.loads(X0["stdout"])
    assert X0["exitCode"]==0 and chosen=={(0,*map(int,a.split(","))) for a in Xr["results"]}
    Y=new["results"];final={(0,*map(int,k.split(","))) for k in Y}
    assert final==keep and all(r["closed"]>=1 and r["unclosed"]==0 and all(z["weightedMargin"]>0 for z in r["positive"]) for r in Y.values())
    assert sum(r["closed"] for r in Y.values())==42
    done=[closed0,cl,qk,chosen,final]
    assert sum(map(len,done))==len(set().union(*done))==76 and set().union(*done)==original
    print(json.dumps(dict(earlierBoxIncidenceCounts=log,preKinkVerified=6,rowsAtKink=19,
       disjointKinkClosureCounts=[len(x) for x in done],finalOriginalKinkPieces=76,
       finalBox0OriginalPieces=16,newAdaptiveLeaves=42,newExactVertices=sum(x["vertices"] for x in Y.values()),
       newExactAngles=sum(x["angles"] for x in Y.values()),unresolved=0,band="[3.740,3.785)",
       elapsedSeconds=round(time.perf_counter()-t,6)),sort_keys=True))
if __name__=="__main__":main(json.load(sys.stdin))
