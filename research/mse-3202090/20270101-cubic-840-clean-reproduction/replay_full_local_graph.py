#!/usr/bin/env python3
"""Preserve the exact transitive local source dependency graph for reproducible local Lean proof replay."""
import argparse,gzip,hashlib,io,json,os,re,tarfile
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--root',action='append',required=True)
p.add_argument('--target',action='append',required=True)
p.add_argument('--archive',type=Path)
o=p.parse_args()
index={}
for root in map(Path,o.root):
    for f in root.glob('*.lean'):
        if re.fullmatch(r'\w+',f.stem): index.setdefault(f.stem,f)
foreign=re.compile(r'^(Mathlib|Init|Lean|Std|Batteries|Qq|Aesop|Plausible|ProofWidgets)(\.|$)')
imports=re.compile(r'^\s*(?:(?:public|private)[ \t]+)?import[ \t]+([\w.]+(?:[ \t]+[\w.]+)*)[ \t]*(?:--.*)?$',re.M)
seen={}; order=[]; external=set(); visiting=set()

def add(name):
    if name in seen: return
    if name in visiting: raise AssertionError(f'dependency cycle at {name}')
    src=index.get(name)
    if src is None:
        if not foreign.match(name): raise FileNotFoundError(f'missing local dependency source {name}')
        external.add(name); return
    visiting.add(name)
    data=src.read_bytes()
    dep=sorted({d for ls in imports.findall(data.decode()) for d in ls.split()})
    for d in dep: add(d)
    visiting.remove(name)
    seen[name]=dict(sha256=hashlib.sha256(data).hexdigest(),bytes=len(data),dependencies=dep)
    order.append(name)
for n in o.target: add(n)
data=dict(lean='4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
          formal_conjectures='9097e2f90e66d2f6244209cb1c07f7120d17ec53',
          mathlib='0df444a360eaa60ab8c11dca51a86af692955474',
          target=o.target,external_imports=sorted(external),local_source_count=len(order),
          source_bytes=sum(a['bytes'] for a in seen.values()),module_order=order,modules=seen)
if o.archive:
    exact=Path('Receipt840.actual.log')
    tim=Path('timing.log').read_text()
    assert 'ExactCubicH1.H1' in (Path('Receipt840.lean').read_text()) and re.search(r'^Receipt840 EXIT=0 ',tim,re.M)
    assert 'IndependentTypedReceipt840.exactFullLeaf' in exact.read_text() and 'sorryAx' not in exact.read_text()
    replay=b'''#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
export LEAN_PATH="$PWD/src${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p actual
while IFS= read -r module; do
  "$LEAN" -o "src/${module}.olean" "src/${module}.lean" > "actual/${module}.log" 2>&1 || { tail -80 "actual/${module}.log"; exit 1; }
done < module-order.txt
python - <<'CHECK'
import re, json
from pathlib import Path
p=json.loads(Path('source-manifest.json').read_text()); allowed={'propext','Classical.choice','Quot.sound'}
for t in p['target']:
 s=(Path('actual')/(t+'.log')).read_text()
 assert 'sorryAx' not in s and 'error:' not in s,t
 declarations=list(re.finditer(r"'([^']+)' (does not depend on any axioms|depends on axioms:\\s*\\[([^\\]]*)\\])",s)); assert declarations,t
 for m in declarations:
  assert {x.strip() for x in (m[3] or '').split(',') if x.strip()}<=allowed,(t,m[1])
 print(t,'accepted audit rows',len(declarations))
CHECK
'''
    notes=b'''Local research replay, not the original official stock checker. Before replay, set LEAN to the pinned Lean binary and supply the pinned Mathlib and Formal Conjectures library paths via LEAN_PATH. The script compiles every included local source in topological dependency order, stops on failure, and independently inspects terminal axiom logs. It does not install, download, or invoke another service. Official single-file source restrictions remain separate.\n'''
    with o.archive.open('wb') as dst,gzip.GzipFile(fileobj=dst,mode='wb',mtime=0,filename='') as g,tarfile.open(fileobj=g,mode='w|') as tar:
      entries=[('src/'+n+'.lean',index[n].read_bytes()) for n in order]
      licenses={'OpenMathAgents-APACHE-2.0.txt':'d645695673349e3947e8e5ae42332d0ac3164cd7',
                 'OpenMathAgents-NOTICE.txt':'e83cdb9d945c01e9eb4b08c503ca434e07ca9043'}
      for name,sha in licenses.items():
        blob=(Path('licenses')/name).read_bytes()
        assert hashlib.sha1(f'blob {len(blob)}\0'.encode()+blob).hexdigest()==sha,name
        entries.append(('licenses/'+name,blob))
      entries.append(('licenses/SOURCE-ATTRIBUTION.txt',b'''Modified local excerpt: ExactCubicH1.lean retains its upstream source attributions for the original R2/R3 reductions.
Upstream: https://github.com/lefttosolve2/open-math-agents
R2: 90911ccf1ea6ca3b6e274ce5bb3db5267db3344e
R3: f95665cffb41a1df7339fb7e8b39c790b3473124
The corresponding Open Math Agents Apache-2.0 license and NOTICE are included. Mathlib and Lean are external dependencies, not redistributed here.
'''))
      entries.extend([('module-order.txt',('\n'.join(order)+'\n').encode()),('source-manifest.json',(json.dumps(data,sort_keys=True,indent=2)+'\n').encode()),('replay.sh',replay),('README.txt',notes)])
      for name,raw in entries:
        info=tarfile.TarInfo(name); info.size=len(raw); info.mode=0o644
        tar.addfile(info,io.BytesIO(raw))
    data.update(archive=str(o.archive),archive_sha256=hashlib.sha256(o.archive.read_bytes()).hexdigest(),archive_bytes=o.archive.stat().st_size)
print(json.dumps({k:v for k,v in data.items() if k not in ('module_order','modules')},sort_keys=True))
