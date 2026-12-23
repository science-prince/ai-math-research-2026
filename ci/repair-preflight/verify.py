import os, pathlib, hashlib, json, subprocess as sp, time
base=pathlib.Path('/tmp/repair-ci-20261223');repo=base/'project';fc=repo/'.oma/formal-conjectures'
pin='27e49af5d5533844ff8ac2ad2115b78a694ce4c8'
assert sp.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()==pin
fc_pin=json.loads((repo/'data/catalog.json').read_text())['meta']['upstreamCommit']
assert fc_pin=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert sp.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip()==fc_pin
root=base/'candidates';out=base/'results';out.mkdir(exist_ok=True)
env=dict(os.environ,PATH=str(base/'lean/bin')+':'+os.environ['PATH'],OMA_FC=str(fc),OMA_CHECK_GIT_SOURCE='1',OMA_LINT_MERGED='1',LEAN_NUM_THREADS='4')
for n,x in json.loads((root/'manifest.json').read_text()).items():
 rel=x['file'];src=(root/n/rel).read_bytes();assert hashlib.sha256(src).hexdigest()==x['sha']
 p=repo/rel;prior=None
 if sp.check_output(['git','ls-tree','HEAD','--',rel],cwd=repo):
  if not x.get('baselineSha'):
   print('SKIP_ALREADY_MERGED',n,flush=True);continue
  prior=sp.check_output(['git','show','HEAD:'+rel],cwd=repo,timeout=120)
  if hashlib.sha256(prior).hexdigest()!=x['baselineSha']:
   print('SKIP_BASELINE_CHANGED',n,hashlib.sha256(prior).hexdigest(),flush=True);continue
 elif x.get('baselineSha'):
  print('SKIP_BASELINE_ABSENT',n,flush=True);continue
 p.parent.mkdir(exist_ok=True,parents=True)
 assert not p.exists() or p.read_bytes()==prior
 p.write_bytes(src)
 print('CHECK_START',n,rel,x['sha'],flush=True);t=time.monotonic()
 report=out/(n+'.json');log=out/(n+'.log')
 with log.open('w') as f:
  proc=sp.run(['bash','tools/check.sh',rel,str(report)],cwd=repo,env=env,stdout=f,stderr=sp.STDOUT)
 print('CHECK_EXIT',n,proc.returncode,round(time.monotonic()-t,2),flush=True)
 if report.exists(): print(report.read_text(),flush=True)
 print(log.read_text()[-12000:],flush=True)
 if prior is None:p.unlink(missing_ok=True)
 else:p.write_bytes(prior)
 if '429' in log.read_text() or (report.exists() and 'HTTP 429' in report.read_text()):
  print('STOP_RATE_LIMIT',flush=True); break
print('CI_REPAIR_CHECKS_FINISHED',flush=True)
