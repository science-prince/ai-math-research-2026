#!/usr/bin/env python3
"""Independent SAT model of the uncolored-order normalized failure cycle."""
from ctypes import CDLL, c_char_p, c_void_p
from itertools import combinations, permutations
from time import monotonic
import sys

def model(n):
    lines = ["(set-option :timeout 100000)", "(set-logic QF_UF)"]
    pairs=list(permutations(range(n),2))
    def A(i,j,c):return f"a_{i}_{j}_{c}"
    def R(i,j,c):return f"r_{i}_{j}_{c}"
    def no(x):return f"(not {x})"
    def rule(*s):return f"(assert (or {' '.join(s)}))"
    for i,j in pairs:
        for c in range(3):
            a,r=A(i,j,c),R(i,j,c)
            lines.extend([f"(declare-const {a} Bool)",f"(declare-const {r} Bool)"])
    for i,j in pairs:
        for c in range(3):
            lines.append(rule(no(A(i,j,c)),R(i,j,c)))
    for i,j in combinations(range(n),2):
        a=[A(x,y,c) for x,y in ((i,j),(j,i)) for c in range(3)]
        lines.append(rule(*a))
        lines.extend(rule(no(u),no(v)) for u,v in combinations(a,2))
    for i in range(n):
        j=(i+1)%n
        lines.append(rule(*(A(i,j,c) for c in range(3))))
        lines.extend(rule(no(R(j,i,c))) for c in range(3))
    lines.extend([rule(A(0,1,0)),rule(A(1,2,1))])
    for i,j,k in permutations(range(n),3):
        for c in range(3):
            lines.append(rule(no(R(i,j,c)),no(R(j,k,c)),R(i,k,c)))
        if i<j and i<k:
            for a,b,c in permutations(range(3)):
                lines.append(rule(no(A(i,j,a)),no(A(j,k,b)),no(A(k,i,c))))
    return "\n".join(lines+["(check-sat)"]),sum(s.startswith("(assert ") for s in lines)
if __name__=="__main__":
    Z=CDLL("libz3.so.4")
    Z.Z3_mk_config.restype=c_void_p
    Z.Z3_mk_context_rc.argtypes=[c_void_p];Z.Z3_mk_context_rc.restype=c_void_p
    Z.Z3_del_config.argtypes=[c_void_p]
    Z.Z3_del_context.argtypes=[c_void_p]
    Z.Z3_eval_smtlib2_string.argtypes=[c_void_p,c_char_p]
    Z.Z3_eval_smtlib2_string.restype=c_char_p
    top = int(sys.argv[1]) if len(sys.argv)>1 else 9
    for n in range(4, 1+top):
        start=monotonic()
        cfg=Z.Z3_mk_config()
        ctx=Z.Z3_mk_context_rc(cfg)
        Z.Z3_del_config(cfg)
        script,count=model(n)
        res=Z.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip()
        Z.Z3_del_context(ctx)
        print(n,count,res,round(monotonic()-start,3),flush=True)
        if n<=9:assert res=="unsat"
