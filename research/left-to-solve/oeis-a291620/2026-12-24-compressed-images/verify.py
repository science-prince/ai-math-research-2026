#!/usr/bin/env python3
import hashlib
from math import gcd, lcm
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
def sha(data):
    return hashlib.sha256(data).hexdigest()
def run(*cmd,stdin=None):
    return subprocess.run(cmd,input=stdin,check=True,
                          stdout=subprocess.PIPE,cwd=ROOT).stdout

for line in (ROOT/'SHA256SUMS').read_text().splitlines():
    h, name=line.split('  ',1)
    assert sha((ROOT/name).read_bytes())==h,name

lean=os.environ.get('LEAN','lean')
res=run(lean,'--threads=1','--trust=0','-DautoImplicit=false',
        '-DwarningAsError=true','--stdin',stdin=(ROOT/'Support.lean').read_bytes()).decode()
audits=[x for x in res.splitlines() if 'axioms' in x]
assert len(audits)==28,res
for x in audits:
    match=re.search(r'\[(.*?)\]',x)
    if match:
        assert set(match.group(1).split(', '))<={'propext','Classical.choice','Quot.sound'},x
    else:
        assert x.endswith('does not depend on any axioms'),x
print('Lean strict: 28 declarations, standard axioms only',flush=True)

test=run(sys.executable,'-I','-B','small.py').decode()
assert 'literal row normalization checks 3200' in test,test
assert 'full two-prime CRT fixtures 18' in test and 'literal coverage transfer fixtures 156' in test,test
print(test,end='',flush=True)

def normalized(raw):
    out=[]
    for line in raw.decode().splitlines():
        x=json.loads(line)
        if x['k']<=31:
            out.append({k:x[k] for k in ['k','M','C','sha','pairs'] if k in x})
        else:
            out.append({k:x[k] for k in ['k','d','lift','T','P','U','H','loss']})
    return out

expect=json.loads((ROOT/'EXPECT.json').read_text())
for file in ['ImagePull.js','ImagePush.js']:
    data=normalized(run('node','--max-old-space-size=2500',file))
    assert data==expect,(file,[(a,b) for a,b in zip(data,expect) if a!=b][:3],len(data),len(expect))
    print(file,'certificate trace matches through step',data[-1]['k'],flush=True)

assert [x['k'] for x in expect]==list(range(3,81))
P=1
B=0
for x in expect:
    e=x['k']
    while e%2==0:
        e//=2
    P=lcm(P,e)
    B+=(e-1)//2
    assert (int(x['P']) if 'U' in x else x['M'])==P,x
assert B==1028
x29=expect[29-3]
assert 3*x29['C']<x29['M']
x80=expect[-1]
assert 1000*int(x80['U'])<303*int(x80['P'])
print('Exact upper-density inequalities: k29 < 1/3; k80 < 303/1000',flush=True)

for a,b in zip(expect,expect[1:]):
    aa,ad=(int(a['U']),int(a['P'])) if 'U' in a else (a['C'],a['M'])
    ba,bd=(int(b['U']),int(b['P'])) if 'U' in b else (b['C'],b['M'])
    assert ba*ad<=aa*bd

print('PASS. Bound is upper occupancy, not exact after step 31.')
