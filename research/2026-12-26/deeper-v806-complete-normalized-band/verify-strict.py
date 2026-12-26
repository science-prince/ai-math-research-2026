from pathlib import Path
import os,sys,json,subprocess,resource,time,hashlib,tempfile
P=Path('lts-research-recovery');Q=P/'20261226-deeper-v788-unified-arc-dispatch';S=P/'20261226-deeper-v791-earlier-literal-tables';D=P/'20261226-deeper-v806-complete-normalized-band'
T=P/'toolchain'; F=T/'formal-conjectures'; B=T/'lean-4.33.1-linux/bin/lean'
D.mkdir(exist_ok=True)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(B)=='e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
def head(x):return subprocess.check_output(['git','--no-optional-locks','-C',str(x),'rev-parse','HEAD'],text=True).strip()
assert head(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and head(F/'.lake/packages/mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
packs=[F]
for rr in json.loads((F/'lake-manifest.json').read_text())['packages']:
 if rr['type']=='git':
  pk=F/'.lake/packages'/rr['name'];assert head(pk)==rr['rev'];packs.append(pk)
ov=(P/'20261226-deeper-v785-exact-piecewise-overlay').resolve()
assert sha(ov/'Mathlib/Analysis/Convex/Piecewise.olean')=='502ea2c5f241f4f8697545b1331f37d2b6c4ef5f5490341311409afbe41f4d6f'
env={'PATH':str(B.resolve().parent)+':/usr/bin:/bin','LEAN_PATH':str(D.resolve())+':'+str(Q.resolve())+':'+str(S.resolve())+':'+':'.join(str((P/y).resolve()) for y in ['20261226-deeper-v805-refit','20261226-deeper-v799-nineteen-original-roots','20261226-deeper-v792-earlier-exact-links','20261226-deeper-v789-fourteen-normalized-pieces'])+':'+str((P/'20261226-deeper-v803-exact-coarse-cover').resolve())+':'+str((P/'20261226-deeper-v800-coarse-flat').resolve())+':'+str((P/'20261226-deeper-v795-exact-kink-boundary').resolve())+':'+str((P/'20261226-deeper-v796-exact-outer-sum').resolve())+':'+str(ov)+':'+':'.join(str((x/'.lake/build/lib/lean').resolve())for x in packs),'LANG':'C.UTF-8','GIT_CONFIG_NOSYSTEM':'1','GIT_TERMINAL_PROMPT':'0'}
want=os.environ.get('V791','').split(',') if os.environ.get('V791') else ['V806CoarseCore',*[f'V806Residual{i}' for i in range(4)],'V806CompleteNormalizedBand']
for name in want:
 p=(D/(name+'.lean')).resolve();o=p.with_suffix('.olean'); receipt=D/(name+'-strict.json')
 if receipt.exists():
  z=json.loads(receipt.read_bytes())
  if z['exit']==0 and z['sha']==sha(p) and o.exists() and z['oleanSHA256']==sha(o): 
   print('UNCHANGED',name,flush=True);continue
 avail=next(int(r.split()[1]) for r in Path('/proc/meminfo').read_text().splitlines() if r.startswith('MemAvailable:'))
 assert avail>=6200000,(name,avail)
 active=subprocess.check_output(['ps','-eo','comm='],text=True).split()
 assert not any(x in {'lean','lake'} for x in active),'another local Lean process already active'
 cpu=str(min(os.sched_getaffinity(0)))
 st=time.perf_counter()
 with tempfile.TemporaryFile(dir=D) as rr, tempfile.TemporaryFile(dir=D) as ee:
  a=subprocess.Popen(['nice','-n','19','taskset','-c',cpu,'timeout','99s',str(B.resolve()),'-j','1','--trust=0','-M','3850','-DwarningAsError=true','-o',str(o),p.name],cwd=str(D),env=env,stdout=rr,stderr=ee)
  _,status,usage=os.wait4(a.pid,0)
  a.returncode=os.waitstatus_to_exitcode(status)
  rr.seek(0);ee.seek(0);out=rr.read().decode();err=ee.read().decode()
 obj=dict(module=name,sha=sha(p),bytes=p.stat().st_size,preflightKiB=avail,exit=a.returncode,elapsed=round(time.perf_counter()-st,6),stdout=out,stderr=err,peakKiB=usage.ru_maxrss)
 if a.returncode==0:
  assert o.exists();obj.update(oleanSHA256=sha(o),oleanBytes=o.stat().st_size)
 receipt.write_text(json.dumps(obj,sort_keys=True)+'\n')
 print(json.dumps(obj,sort_keys=True),flush=True)
 if a.returncode: sys.exit(a.returncode)
