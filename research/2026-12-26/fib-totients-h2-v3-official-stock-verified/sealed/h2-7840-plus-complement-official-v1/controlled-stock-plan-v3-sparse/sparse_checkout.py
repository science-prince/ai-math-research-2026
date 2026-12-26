"""Prepare/verify the exact public Git tree for the private V3 stock check."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import shutil
import subprocess

P=Path(__file__).resolve().parent
ORIGIN='https://github.com/lefttosolve2/open-math-agents.git'
OFFICIAL='c5f83d399c2309dfdad4a4c00bcf8e110110b6b4'
PINS_SHA='65bd72f7b0fad2ad923d277ec5b1ef50348d9e1dc262dc369055bd66d70804ac'
ROOTS=('data','tools','content/proposals','content/physics/problems')
STANDALONE=('VERIFY.md',)

def pinplan():
    text=(P/'PINS.json').read_bytes()
    assert hashlib.sha256(text).hexdigest()==PINS_SHA
    plan=json.loads(text)
    assert plan['officialMain']==OFFICIAL and len(plan['ancestors'])==11 and len(plan['checkerSource'])==6
    return plan

def sparse_inputs(plan):
    direct=STANDALONE+tuple(z['path'] for z in plan['ancestors'])
    assert all(re.fullmatch(r'[a-zA-Z0-9_.-]+(?:/[a-zA-Z0-9_.-]+)*',s) for s in direct)
    return direct

def pattern_bytes(plan):
    return ('\n'.join(['/'+s+'/' for s in ROOTS]+['/'+s for s in sparse_inputs(plan)])+'\n').encode('ascii')

def baseenv(W,network):
    out={k:os.environ[k] for k in ('PATH','LANG','LC_ALL','TZ') if k in os.environ}
    out.update(HOME=str(W/'credential-free-home'),GIT_TERMINAL_PROMPT='0',
        GIT_CONFIG_NOSYSTEM='1',GIT_CONFIG_GLOBAL='/dev/null',GIT_CONFIG_SYSTEM='/dev/null',
        GIT_ALLOW_PROTOCOL='https' if network else '',GIT_NO_LAZY_FETCH='0' if network else '1',
        GIT_LFS_SKIP_SMUDGE='1',GIT_HTTP_MAX_REQUESTS='2')
    return out

def git(R,W,args,*,network=False,data=None,timeout=30):
    cmd=['git','--no-optional-locks','-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false','-c','credential.helper=',*args]
    completed=subprocess.run(cmd,cwd=R,env=baseenv(W,network),input=data,
                             stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=timeout)
    if completed.returncode!=0:
        raise RuntimeError(f"Git {shlex.quote(args[0])}: exit {completed.returncode}: "+completed.stderr.decode(errors='replace')[-1000:])
    if network and re.search(rb'(?i)429|retry-after|rate limit|throttl',completed.stderr):
        raise RuntimeError('Git reported a service limit; stop, do not retry automatically.')
    return completed.stdout

def selected_tree(R,W,rev,plan):
    names=(*ROOTS,*sparse_inputs(plan))
    rows=git(R,W,['--literal-pathspecs','ls-tree','-r','-z','--full-tree',rev,'--',*names],timeout=50)
    out={}
    for z in rows.split(b'\0'):
        if not z:continue
        meta,name=z.split(b'\t',1)
        mode,kind,blob=meta.decode('ascii').split(' ')
        name=name.decode('utf-8')
        p=PurePosixPath(name)
        assert not p.is_absolute() and '..' not in p.parts and name not in out
        assert mode in ('100644','100755') and kind=='blob' and re.fullmatch(r'[0-9a-f]{40}',blob),name
        out[name]=[mode,blob]
    return out

def blob_and_sha(p):
    assert p.is_file() and not p.is_symlink(),str(p)
    size=p.stat().st_size
    a=hashlib.sha1(f'blob {size}\0'.encode('ascii'))
    b=hashlib.sha256()
    with p.open('rb') as f:
        for x in iter(lambda:f.read(1<<20),b''):a.update(x);b.update(x)
    return size,a.hexdigest(),b.hexdigest()

def inventory(R,W,plan):
    assert R.is_dir() and not R.is_symlink()
    assert git(R,W,['rev-parse','--verify','HEAD']).decode().strip()==OFFICIAL
    assert git(R,W,['status','--porcelain','--untracked-files=no'],timeout=60)==b''
    selected=selected_tree(R,W,OFFICIAL,plan)
    assert {'data/catalog.json','data/extra2.json','tools/check.sh','tools/lint.py','tools/oma_stage.lean','VERIFY.md'}<=set(selected)
    assert selected['data/catalog.json'][1]==plan['catalogGitBlob']
    mandatory={z['path']:z for z in plan['ancestors']+plan['checkerSource']}
    assert set(mandatory)<=set(selected)
    assert git(R,W,['--literal-pathspecs','ls-tree','-z','--name-only',OFFICIAL,'--',plan['candidate'][0]])==b''
    output={}
    for name,(mode,git_blob) in sorted(selected.items()):
        path=R/name
        assert path.resolve().is_relative_to(R),name
        size,actual_blob,sha=blob_and_sha(path)
        assert actual_blob==git_blob,name
        if name in mandatory:
            a=mandatory[name]
            assert (size,actual_blob,sha)==(a['size'],a['gitBlob'],a['sha256']),name
        output[name]=[size,actual_blob,sha]
    up=json.loads((R/'data/catalog.json').read_bytes())['meta']['upstreamCommit']
    assert up==plan['formalConjecturesHead']
    return {'scope':'Readback of exact selected tracked public Git blobs; no linter, compiler, official verdict, or private transfer.',
            'officialMain':OFFICIAL,'formalConjecturesHead':up,'selectionRules':pattern_bytes(plan).decode().splitlines(),
            'files':output,'count':len(output),'selectedTreeDigest':hashlib.sha256(json.dumps(output,sort_keys=True).encode()).hexdigest(),
            'officialCheckerGitSourceMode':True,'gitNoNetworkDuringInventory':True}

def main():
    a=argparse.ArgumentParser()
    a.add_argument('action',choices=('patterns','verify','checkout'))
    a.add_argument('--workspace',type=Path)
    a.add_argument('--allocated',choices=('checkout',))
    x=a.parse_args()
    plan=pinplan()
    if x.action=='patterns':
        print(pattern_bytes(plan).decode(),end='')
        return
    assert x.workspace is not None
    W=x.workspace.resolve(strict=True)
    assert W.is_dir() and W!=Path('/') and not x.workspace.is_symlink()
    R=W/'open-math-agents'
    home=W/'credential-free-home'
    assert not home.is_symlink()
    if x.action=='checkout':
        assert x.allocated=='checkout' and not R.exists() and not R.is_symlink()
        assert shutil.disk_usage(W).free>=4*2**30
        home.mkdir(mode=0o700,exist_ok=True)
        R.mkdir(mode=0o700)
        git(R,W,['init','--object-format=sha1'])
        git(R,W,['remote','add','origin',ORIGIN])
        git(R,W,['config','remote.origin.promisor','true'])
        git(R,W,['config','remote.origin.partialclonefilter','blob:none'])
        # Fetch the immutable commit once, with no blob history. Checkout uses normal partial-clone materialization.
        git(R,W,['-c','protocol.version=2','fetch','--depth=1','--no-tags','--filter=blob:none','origin',OFFICIAL],network=True,timeout=210)
        assert git(R,W,['rev-parse','--verify','FETCH_HEAD']).decode().strip()==OFFICIAL
        git(R,W,['sparse-checkout','set','--no-cone','--stdin'],data=pattern_bytes(plan))
        git(R,W,['checkout','--detach',OFFICIAL],network=True,timeout=210)
    print(json.dumps(inventory(R,W,plan),sort_keys=True))

if __name__=='__main__':main()
