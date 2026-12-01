"""Archive only relevant proof sources from the isolated read-only reference clone."""
import hashlib
import json
from pathlib import Path
import subprocess

CASE = Path(__file__).resolve().parent
REF = CASE.parent / 'upstream-reference'
OUT = CASE / 'comparison'


def git(*args):
    return subprocess.check_output(['git', '-C', str(REF), *args])


def main():
    sha = git('rev-parse', 'HEAD').decode().strip()
    paths = git('ls-tree', '-r', 'HEAD', '--name-only').decode().splitlines()
    selected = [p for p in paths if p.startswith(('proofs/Erdos242.erdos_242.', 'reductions/Erdos242.erdos_242.'))]
    # Fetch all relevant blobs together, keeping shared source/cache untouched.
    git('sparse-checkout', 'set', '--no-cone', *selected)
    git('checkout', 'HEAD')
    records = []
    dest = OUT / 'current-main'
    dest.mkdir(exist_ok=True)
    for path in selected:
        data = git('show', f'HEAD:{path}')
        (dest / Path(path).name).write_bytes(data)
        records.append({'path': path, 'blob': git('rev-parse', f'HEAD:{path}').decode().strip(),
                        'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)})
    (OUT / 'current-main-index.json').write_text(json.dumps({'commit': sha, 'files': records}, indent=2) + '\n', encoding='utf-8')
    print(f'Archived {len(records)} related files at {sha}')
    # One pending reduction relevant to a possible general factor criterion.
    number = 143311
    cp = subprocess.run(['git', '-C', str(REF), 'fetch', '--depth=1', 'origin',
                         f'pull/{number}/head:refs/remotes/origin/pr-{number}'], capture_output=True,
                        encoding='utf-8', errors='replace', timeout=90)
    if cp.returncode:
        (OUT / f'pr-{number}-git-error.txt').write_text(cp.stdout + cp.stderr, encoding='utf-8')
        print('PR reference fetch failed')
        return
    ref = f'refs/remotes/origin/pr-{number}'
    prsha = git('rev-parse', ref).decode().strip()
    prpaths = git('ls-tree', '-r', ref, '--name-only').decode().splitlines()
    prpaths = [p for p in prpaths if 'Erdos242.erdos_242.R1.H1.R2' in p]
    prrecords = []
    for path in prpaths:
        data = git('show', f'{ref}:{path}')
        (OUT / f'pr-{number}-{Path(path).name}').write_bytes(data)
        prrecords.append({'path': path, 'sha256': hashlib.sha256(data).hexdigest()})
    (OUT / f'pr-{number}-git-index.json').write_text(json.dumps({'number': number, 'head': prsha,
                                                              'files': prrecords}, indent=2) + '\n', encoding='utf-8')
    print(f'Archived PR {number}, head={prsha}, files={len(prrecords)}')


if __name__ == '__main__':
    main()
