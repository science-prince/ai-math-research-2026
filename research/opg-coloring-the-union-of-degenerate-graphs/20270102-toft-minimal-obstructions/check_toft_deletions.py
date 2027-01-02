"""Try each single-edge deletion; independently verify every claimed SAT model."""
import json, os, sys, subprocess, tempfile
from pathlib import Path
from toft_decompose_sat import create,graft

def distinct_palette_model(path,out):
    jf=json.loads(Path(path).read_text())
    vs={}
    for line in out.splitlines():
        if not line.startswith('v '):continue
        for a in map(int,line.split()[1:]):
            if a:vs[abs(a)]=(a>0)
    cols=[vs[k] for k in jf['color_positions']]
    for label,d in ((True,1),(False,2)):
        H=[set() for _ in range(jf['n'])]
        for (u,v),b in zip(jf['edges'],cols):
            if b==label:H[u].add(v);H[v].add(u)
        alive=set(range(jf['n']))
        while alive:
            v=next((k for k in alive if len(H[k]&alive)<=d),None)
            if v is None:raise ValueError("solver model is not a valid composition")
            alive.remove(v)
    return ''.join('1' if x else '0' for x in cols)

def main():
    solver=str(Path(sys.argv[1]).resolve())
    mode=sys.argv[2] if len(sys.argv)>2 else 'all'
    out=sys.stdout
    allsat=allunsat=unknown=0
    with tempfile.TemporaryDirectory(prefix='toft-deletions-',dir=Path.cwd()) as T:
        for t in [(3,1,1),(1,1,3),(2,2,1),(1,2,2)]:
            m=''.join(map(str,t))
            if mode!='all' and mode!=m:continue
            edges=graft(*t)
            for j,e in enumerate(edges):
                p=str(Path(T)/'trial')
                create(p,16,[q for k,q in enumerate(edges) if k!=j],False)
                q=subprocess.run([solver,'-t','3','-q',p+'.cnf'],capture_output=True,text=True)
                if q.returncode==10 and 's SATISFIABLE' in q.stdout:
                    model=distinct_palette_model(p+'.json',q.stdout)
                    print('verified deletion',m,j,e[0],e[1],model,file=out,flush=True)
                    allsat+=1
                elif q.returncode==20:
                    print('UNSAT, not independently certified in this deletion pilot:',m,j,e,file=out,flush=True)
                    allunsat+=1
                else:
                    print('no verdict',m,j,e,q.returncode,file=out,flush=True)
                    unknown+=1
    print('summary deletion SAT verified',allsat,'UNSAT no certificate',allunsat,'unknown',unknown)
    return 0 if not allunsat and not unknown else 3

if __name__=='__main__':sys.exit(main())
