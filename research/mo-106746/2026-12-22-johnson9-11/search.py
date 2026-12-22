#!/usr/bin/env python3
"""Optional witness discovery using the installed libz3; not trusted by verify.py."""
import itertools as it,ctypes,sys,time,json,re
from collections import Counter
def solver(n,step,seconds=48):
    V=list(it.combinations(range(n),2)); iv={v:i for i,v in enumerate(V)}
    tr=[iv[tuple(sorted(((a+step)%n,(b+step)%n)))] for a,b in V]
    N=[[j for j,w in enumerate(V) if len(set(v)&set(w))==1] for v in V]
    E={(i,j) for i,R in enumerate(N) for j in R}
    def edges(F):
        return tuple(zip(F,F[1:]+F[:1]))
    def canon(F):
        m=F.index(min(F)); return F[m:]+F[:m]
    C=[(i,b,c) for i,A in enumerate(N) for b in A if b>i for c in A if c>b and c in N[b]]
    C+= [(i,c,b) for i,b,c in C]
    def orbits(s,op):
        s=set(s)
        while s:
            x=min(s); o=[x]; y=op(x)
            while y!=x: o.append(y); y=op(y)
            yield o
            s.difference_update(o)
    dartorb=list(orbits(E,lambda e:(tr[e[0]],tr[e[1]])))
    lookup={e:i for i,o in enumerate(dartorb) for e in o}
    var=[]
    for o in orbits(C,lambda f:canon(tuple(tr[i] for i in f))):
        used=[e for F in o for e in edges(F)]
        if len(set(used))!=len(used): continue
        var.append(o)
    X=[[] for _ in dartorb]; L={}
    for a,o in enumerate(var):
        for k in sorted({lookup[e] for F in o for e in edges(F)}): X[k].append(a)
        for F in o:
            for i,j,k in zip(F,F[1:]+F[:1],F[2:]+F[:2]): L[(i,j,k)]=a
    RR=[min(o) for o in orbits(range(len(V)),lambda v:tr[v])]
    print("setup",n,step,len(V),len(E),len(C),len(dartorb),len(var),len(RR),flush=True)
    z=ctypes.CDLL("libz3.so.4")
    def api(name,out,args):
        f=getattr(z,"Z3_"+name)
        f.restype=out;f.argtypes=args;return f
    P=ctypes.c_void_p; cp=ctypes.c_char_p
    cfg=api("mk_config",P,[])()
    ctx=api("mk_context",P,[P])(cfg)
    api("del_config",None,[P])(cfg)
    ev=api("eval_smtlib2_string",cp,[P,cp])
    def run(s):return ev(ctx,s.encode()).decode()
    def lor(xs):
        xs=list(xs);return "(assert (or "+" ".join(xs)+"))" if xs else "(assert false)"
    def f(a):return "f"+str(a)
    Cla=[f"(set-option :timeout {seconds*1000})"]
    Cla += [f"(declare-const {f(a)} Bool)" for a in range(len(var))]
    for Xy in X:
        Cla.append(lor(map(f,Xy)))
        for a,b in it.combinations(Xy,2): Cla.append(f"(assert (or (not {f(a)}) (not {f(b)})))")
    def cut(j,p):
        Q=set(p)
        Ls=sorted({L[w,j,k] for w in Q for k in N[j] if k not in Q and (w,j,k) in L})
        return lor(map(f,Ls))
    for j in RR:
        for p in it.combinations(N[j],2):Cla.append(cut(j,p))
    print("fixed constraints",len(Cla),flush=True)
    t=time.monotonic(); count=0
    while time.monotonic()-t<seconds:
        rr=run("\n".join(Cla)+f"\n(set-option :timeout {int(max(1,seconds-time.monotonic()+t)*1000)})\n(check-sat)").strip()
        if rr!="sat":
            print("DONE",n,step,rr,"rounds",count,"t",time.monotonic()-t,flush=True)
            break
        res=run("(get-value ("+" ".join(map(f,range(len(var))))+"))")
        chosen=[int(i) for i,v in re.findall(r"\(f(\d+) (true|false)\)",res) if v=="true"]
        F=[x for a in chosen for x in var[a]]
        assert Counter(e for p in F for e in edges(p))==Counter(E)
        R=[{} for _ in V]
        for Q in F:
            for a,b,c in zip(Q,Q[1:]+Q[:1],Q[2:]+Q[:2]):R[b][a]=c
        bad=[]
        for j in RR:
            for p in orbits(N[j],lambda v:R[j][v]):
                if len(p)!=len(N[j]):bad.append((j,p))
        count+=1
        if count%20==0 or count==1:print("round",count,"bad",len(bad),"t",time.monotonic()-t,flush=True)
        if not bad:
            print("CERT",json.dumps({"n":n,"step":step,"reps":[[j,[R[j][w] for w in N[j]]] for j in RR],"hex":[]}),flush=True)
            break
        Cla=sorted({cut(j,p) for j,p in bad})
    api("del_context",None,[P])(ctx)
def main():
    args=sys.argv[1:]
    if args: solver(int(args[0]),int(args[1]),int(args[2]))
    else:
        solver(11,1,30)
        solver(9,3,40)
main()
