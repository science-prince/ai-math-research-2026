"""Read-only reference collection; no tokens are stored in outputs."""
import base64
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

CASE = Path(__file__).resolve().parent
OUT = CASE / 'comparison'
UP = CASE.parent.parent / '_manager/upstream'
REPO = 'lefttosolve2/open-math-agents'
OUT.mkdir(exist_ok=True)


def api(endpoint):
    try:
        cp = subprocess.run(['gh', 'api', endpoint], capture_output=True, encoding='utf-8', errors='replace', timeout=35)
        if cp.returncode:
            return {'error': cp.stderr[:1000], 'response': cp.stdout[:1000]}
        return json.loads(cp.stdout)
    except Exception as ex:
        return {'error': str(ex)}


def save(name, data):
    (OUT / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


def main():
    main_ref = api(f'repos/{REPO}/commits/main')
    save('main-commit.json', main_ref)
    sha = main_ref.get('sha')
    local_sha = subprocess.check_output(['git', '-C', str(UP), 'rev-parse', 'HEAD'], text=True).strip()
    paths = subprocess.check_output(['git', '-C', str(UP), 'ls-tree', '-r', 'HEAD', '--name-only'], text=True).splitlines()
    paths = [p for p in paths if p.startswith(('proofs/Erdos242.erdos_242.', 'reductions/Erdos242.erdos_242.'))
             and 'schinzel' not in p]
    local = OUT / 'local-main'
    local.mkdir(exist_ok=True)
    for path in paths:
        payload = subprocess.check_output(['git', '-C', str(UP), 'show', f'HEAD:{path}'])
        (local / Path(path).name).write_bytes(payload)
    index = {'checked_at': datetime.now(timezone.utc).isoformat(), 'local_main': local_sha,
             'live_main': sha, 'local_paths': paths, 'live_files': []}
    if sha:
        def fetch(path):
            data = api(f'repos/{REPO}/contents/{path}?ref={sha}')
            item = {'path': path, 'commit': sha}
            if 'content' in data:
                payload = base64.b64decode(data['content'])
                dest = OUT / 'live-main' / Path(path).name
                dest.parent.mkdir(exist_ok=True)
                dest.write_bytes(payload)
                item.update(blob=data['sha'], sha256=hashlib.sha256(payload).hexdigest(), bytes=len(payload))
            else:
                item['error'] = data
            return item
        with ThreadPoolExecutor(max_workers=3) as pool:
            index['live_files'] = list(pool.map(fetch, paths))
    for number in [143311, 111249, 110455, 14203, 45104, 5710, 23571, 30150, 147974]:
        meta = api(f'repos/{REPO}/pulls/{number}')
        save(f'pr-{number}.json', meta)
        if 'number' in meta:
            files = api(f'repos/{REPO}/pulls/{number}/files?per_page=30')
            save(f'pr-{number}-files.json', files)
            print(f'PR {number}: {meta.get("state")} merged={meta.get("merged")} head={meta.get("head",{}).get("sha")}')
        else:
            print(f'PR {number}: API read failed')
    save('source-index.json', index)
    print(json.dumps({'local_main': local_sha, 'live_main': sha, 'local_files': len(paths),
                      'live_read': sum('sha256' in x for x in index['live_files']),
                      'live_failed': sum('error' in x for x in index['live_files'])}, indent=2))


if __name__ == '__main__':
    main()
