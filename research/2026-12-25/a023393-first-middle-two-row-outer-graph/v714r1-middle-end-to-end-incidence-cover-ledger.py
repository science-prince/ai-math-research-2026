# Structural audit only: checks every inherited case and closed split for
# the middle band. Exact angular proofs are the independently replayed
# immutable inputs, rather than regenerated or searched here.
from math import isqrt
from fractions import Fraction
import base64,hashlib,json,sys,time

V=("V656","V660","V662","V665","V669","V671","V676","V680","V685","V700","V703","V705","V707","V712")
H=("45e409b14fc198f8280aa692791bcb874749595e75c3ce7db906e59ca157ca47",
   "70f6328bf54a273a05e5011e995e7154c968b752716bffe815af1b5d182da2f2",
   "41af098214586e7de84fa821600b59c27ee72d5d7115f488b966d790aa2a4ae0",
   "eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25",
   "666f3064101817e2a653141fb0dbf80dbc8c0d3a710f29bd31ba98785a000447",
   "919ce9dcb2d0089994c0b6ba7d1c63d303b9b52bee41466f2b97784d42260a33",
   "e35c71ef31b5cd497fde3fe7b899f89693c5187ef17adf826bbdc597b269779b",
   "ebb5a6d4b2895b497ae25b4033b5cf18dd22ed31ffaead5bdb5c8ecaabe42add",
   "6b50d88e6f1f1bf71eaead62774873bd50d52bbcd4f659259532909b688b7dc3",
   "eeb8f26d72df502271d3b25e87f39929195e89360c41e784d2decb247cffd273",
   "3b65a5466ae4254f0ce49ba80a42376cdf5e772ad70174a5f726b462c68b095e",
   "bfda9f5d94a1d5bc45806d0fc00179bf814cb972f902c9d7886fd9495af6c5c0",
   "d25451d302b4b9ee4467aaad9aac10e28871df3f0360926bacc3fbff4112f4f1",
   "d7060363a1c73b2f6a7d907e9ff4181cd13d78fcb1bdf627462623cac5e927e9")
B="698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"
UNIV={(i,g) for i in range(18) for g in (0,4)}
log=[]

def decode(x):
    if "--lz16" not in sys.argv:
        return x
    a=base64.b64decode(x,validate=True)
    assert len(a)%2==0
    ids=[int.from_bytes(a[i:i+2],"big") for i in range(0,len(a),2)]
    D=[bytes((i,)) for i in range(256)]
    p=D[ids[0]];Y=[p]
    for k in ids[1:]:
        if k==len(D):n=p+p[:1]
        else:
            assert 0<=k<len(D)
            n=D[k]
        Y.append(n)
        D.append(p+n[:1]);p=n
    return b"".join(Y)

def mset(rows):
    s={tuple(m[:2]) for m in rows}
    assert len(s)==len(rows) and s<=UNIV
    return s

def grouped(rows):
    a=[(x["shape"],g) for x in rows for g in x["bsides"]]
    return mset(a)

def disj(old,done,held):
    assert done.isdisjoint(held) and done|held==old

def shrink(L,U):
    hi=[min(U[i:]) for i in range(7)];l=L[:]
    l[0]=max(l[0],isqrt(max(0,4_000_000-hi[1]**2)))
    l[1]=max(l[1],isqrt(max(0,4_000_000-hi[0]**2)))
    return [max(l[:i+1]) for i in range(7)],hi

def flat(C,L,U,m):
    x,y=shrink(L,U)
    assert (x,y)==(C["lo"],C["hi"])
    left=mset(C["survivors"]);W=mset(C["witnesses"])
    if "closedOrdered" in C or "closedRadial" in C:
        assert not left and not W
        if "closedOrdered" in C:
            assert C["closedOrdered"]==[k for k in range(7) if x[k]>y[k]]
        return x,y,left
    disj(m,W,left)
    return x,y,left

def split(x,y,ax,m):
    assert 0<=ax<7 and x[ax]<m<y[ax]
    L=y[:];L[ax]=m
    R=x[:];R[ax]=m
    return (x,L),(R,y)

def key(r):
    return (r["root"],r["path"])

def insert(A,k,v):
    assert k not in A
    A[k]=v

def record(n,rows,expected):
    tot=sum(len(r[2]) for r in rows.values())
    assert (len(rows),tot)==expected
    log.append([n,len(rows),tot])

def tree(cert,rootRows,kink):
    Q={(i,""):p for i,p in enumerate(rootRows)}
    pending={key(r):r for r in cert["pending"]}
    assert len(pending)==len(cert["pending"])
    inner={}
    def hand(k,x,y,m):
        p=pending.pop(k)
        assert (p["lo"],p["hi"])==(x,y) and mset(p["modes"])==m and m
        insert(inner,k,(x,y,m))
    for r in cert["rows"]:
        k=key(r);x,y,m=Q.pop(k)
        assert (r["incomingLo"],r["incomingHi"])==(x,y)
        x,y,old=flat(r["flat"],x,y,m)
        new=mset(r["retained"])
        disj(old,mset(r["correlated"]),new)
        if r["split"] is not None:
            ax,c=r["split"];assert new and not r.get("pending")
            if kink and r.get("rule")=="outer-buffer-kink":
                assert ax in (2,3) and c==3013
            else:assert c==(x[ax]+y[ax])//2
            (l,h),(u,v)=split(x,y,ax,c)
            insert(Q,(k[0],k[1]+"L"),(l,h,new))
            insert(Q,(k[0],k[1]+"R"),(u,v,new))
        elif new:
            assert r["pending"] is True
            hand(k,x,y,new)
        else:assert not r.get("pending")
    for k,(x,y,m) in Q.items():hand(k,x,y,m)
    assert not pending and len(inner)==len(cert["pending"])
    return inner

def pass_rows(prev,doc,short,group=False):
    O=dict(prev);N={}
    for r in doc["rows"]:
        k=key(r);x,y,m=O.pop(k)
        if short=="V676":
            assert (x,y)==(r["lo"],r["hi"]) and mset(r["modes"])==m
            x,y=shrink(x,y)
            assert (x,y)==(r["normalizedLo"],r["normalizedHi"])
            assert "orderedFlag" not in r and "arithmeticFlag" not in r
            survivors=mset(r["residual"])
        else:
            assert (x,y)==(r["lo"],r["hi"])
            survivors=grouped(r["unresolved"]) if group else mset(r["unresolved"])
        done=grouped(r["certified"]) if group else mset(r["certified"])
        disj(m,done,survivors)
        if survivors:insert(N,k,(x,y,survivors))
    assert not O
    return N

def unchanged(prev,doc):
    O=dict(prev)
    for r in doc["rows"]:
        x,y,m=O.pop(key(r))
        assert (r["lo"],r["hi"])==(x,y)
        assert grouped(r["modes"])==m and all(z["closed"] is None for z in r["modes"])
    assert not O and doc["counts"]["closedIncidences"]==0

def main():
    started=time.perf_counter()
    parts=decode(sys.stdin.buffer.read()).splitlines(keepends=True)
    assert len(parts)==14
    for b,h in zip(parts,H):
        assert hashlib.sha256(b).hexdigest()==h
    D=dict(zip(V,map(json.loads,parts)))
    assert D[V[0]]["basisProofSourceSha"]==B
    for n in V:assert D[n]["version"]==n
    for i in range(1,len(V)):
        assert D[V[i]]["sourceBasis"]==B and D[V[i]]["priorCertificateSha256"]==H[i-1]

    # Original six closed boxes of the middle radial band.
    bases=[r for r in D["V656"]["finiteData"] if r["band"]==1]
    assert D["V656"]["lowAddresses"]==[[2,0],[2,4]] and len(bases)==6
    expected={(tuple([a,c,2193,2635,2828,3113,3785]),
               tuple([b,d,3031,3090,3183,3183,3793]))
       for a,b in ((1000,1200),(1200,1420)) for c,d in ((1414,1550),(1550,1700),(1700,1850))}
    assert {(tuple(x["lo"]),tuple(x["hi"])) for x in bases}==expected
    R={}
    for x in bases:
        m=mset(x["survivors"]);W=mset(x["witnesses"])
        if "radial" in x:assert not m and not W
        else:disj(UNIV,W,m)
        a,b=x["lo"],x["hi"]
        if m:insert(R,(tuple(a),tuple(b)),(a,b,m))
    record("V656",R,(4,42))
    T={}
    for r in D["V660"]["newProofRows"]:
        if r["band"]!=1:continue
        k=(tuple(r["inputLo"]),tuple(r["inputHi"]))
        a,b,m=R.pop(k);assert len(m)==r["inputModes"]
        x,y,l=flat(r["baselineNormalization"],a,b,m)
        S=r["best"]
        if S is None:assert not l;continue
        u=S["axis"];c=S["cut"];assert c==(x[u]+y[u])//2
        for p,(L,U) in zip(("left","right"),split(x,y,u,c)):
            w,z,M=flat(S[p],L,U,l)
            if M:insert(T,(*k,p),(w,z,M))
    assert not R
    record("V660",T,(4,25))
    Z={}
    for r in D["V662"]["proofRows"]:
        if r["band"]!=1:continue
        k=(tuple(r["ancestorLo"]),tuple(r["ancestorHi"]),r["priorLeg"])
        a,b,m=T.pop(k);assert (a,b)==(r["inputLo"],r["inputHi"])
        x,y,l=flat(r["baselineNormalization"],a,b,m)
        S=r["best"]
        if S is None:
            if l:insert(Z,(*k,"base"),(x,y,l))
            continue
        u=S["axis"];c=S["cut"];assert c==(x[u]+y[u])//2
        for p,(L,U) in zip(("left","right"),split(x,y,u,c)):
            w,z,M=flat(S[p],L,U,l)
            if M:insert(Z,(*k,p),(w,z,M))
    assert not T
    record("V662",Z,(4,22))
    ordered=[]
    for r in D["V665"]["proof"]:
        if r["band"]!=1:continue
        k=(tuple(r["ancestorLo"]),tuple(r["ancestorHi"]),r["firstLeg"],r["secondLeg"])
        x,y,m=Z.pop(k);assert (x,y)==(r["lo"],r["hi"])
        l=mset(r["residual"]);disj(m,mset(r["certified"]),l)
        if l:ordered.append((x,y,l))
    assert not Z
    record("V665",dict(enumerate(ordered)),(4,16))
    R=tree(D["V669"],ordered,False)
    record("V669",R,(5,14))
    inherited=[R[key(r)] for r in D["V669"]["pending"]]
    R=tree(D["V671"],inherited,True)
    record("V671",R,(20,50))
    for nm,ex,gr in (("V676",(17,37),False),("V680",(8,21),False),("V685",(6,17),False),("V700",(4,14),True)):
        R=pass_rows(R,D[nm],nm,gr)
        record(nm,R,ex)
    unchanged(R,D["V703"]);unchanged(R,D["V705"])
    last={}
    for r in D["V707"]["rows"]:
        k=key(r);a,b,m=R.pop(k)
        assert (a,b)==(r["lo"],r["hi"]) and grouped(r["modes"])==m
        pending=[]
        for z in r["modes"]:
            t=z["parts"]
            assert [p["r2Interval"] for p in t]==[[a[2],3022],[3022,b[2]]]
            passes=[p["closed"] is not None for p in t]
            assert all(passes)==z["whole"]
            if not z["whole"]:pending.append(z)
        if pending:insert(last,k,(a,b,grouped(pending)))
    assert not R
    record("V707",last,(1,4))
    assert set(last)=={(3,"RRLRRLR")}
    a,b,m=last.pop((3,"RRLRRLR"))
    Z=D["V712"]["packet"];assert (a,b)==(Z["oldLo"],Z["oldHi"])
    cut=Z["bContraction"]
    x=cut["bUpperExclusive"];assert 0<cut["strictMarginTicks"] and a[1]<x<=b[1]
    C=b[:];C[1]=x
    assert (a,C)==(Z["newLo"],Z["newClosedHi"])
    assert 4*10**6-x*x==cut["acuteALowerSquare"]
    assert grouped(Z["modes"])==m
    assert all(r["whole"] and not r["parts"] and r["single"]["r2Interval"]==[a[2],b[2]]
       and Fraction(r["single"]["certificate"]["minimumTicks"])>0 for r in Z["modes"])
    assert Z["closedIncidences"]==len(m)==4 and Z["remainingIncidences"]==0 and not last
    record("V712",{},(0,0))
    print(json.dumps({"scope":"End-to-end middle geometry case COVERAGE, relying on previously independently replayed angular/mathematical certificates; no Lean or search.",
       "bandRadiusThousandths":[3785,3793],"initialBoxes":len(bases),"initialPhysicalShapeAddressCases":len(bases)*len(UNIV),
       "verifiedEvidenceHashes":H,"stageBoxIncidences":log,"uncoveredMiddleCases":0,
       "elapsedSeconds":round(time.perf_counter()-started,6)},sort_keys=True))

if __name__=="__main__":
    main()
