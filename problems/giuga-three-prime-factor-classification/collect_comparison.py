"""Read-only source comparison. Authentication is scoped to this process."""
import base64
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import requests

CASE = Path(__file__).resolve().parent
OUT = CASE / 'sources'
REPO = 'lefttosolve2/open-math-agents'
MAIN = 'c39483cf38c9c3f0aec840c77459a097ca32cb3e'
token = subprocess.check_output(['gh', 'auth', 'token', '--hostname', 'github.com',
                                 '--user', 'science-prince'], text=True).strip()
headers = {'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json'}
jobs = [
 ('main-weak-criterion', f'repos/{REPO}/contents/proofs/AgohGiuga.isWeakGiuga_iff_sum_primeFactors.lean?ref={MAIN}'),
 ('main-1000-digit', f'repos/{REPO}/contents/proofs/AgohGiuga.agoh_giuga.variants._1000_le_digits_length_of_isStrongGiuga.lean?ref={MAIN}'),
 ('pr-122571', f'repos/{REPO}/pulls/122571'),
 ('pr-787', f'repos/{REPO}/pulls/787'),
]

def fetch(job):
    name, endpoint = job
    rec = dict(endpoint=endpoint, checked_at=datetime.now(timezone.utc).isoformat())
    try:
        response = requests.get('https://api.github.com/' + endpoint, headers=headers, timeout=45)
        rec['http_status'] = response.status_code
        try:
            data = response.json()
        except ValueError:
            data = {'response_prefix': response.text[:800]}
        rec['data'] = data
        if response.status_code == 200 and data.get('encoding') == 'base64':
            payload = base64.b64decode(data['content'])
            (OUT / (name + '.lean.txt')).write_bytes(payload)
            rec['sha256'] = hashlib.sha256(payload).hexdigest()
        (OUT / (name + '-receipt.json')).write_text(json.dumps(rec, ensure_ascii=False, indent=2), encoding='utf-8')
        return dict(name=name, status=response.status_code, sha256=rec.get('sha256'),
                    head=data.get('head', {}).get('sha'), merged=data.get('merged'))
    except Exception as error:
        rec['error'] = str(error)
        (OUT / (name + '-receipt.json')).write_text(json.dumps(rec, indent=2), encoding='utf-8')
        return dict(name=name, error=str(error))

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=2) as pool:
        for result in pool.map(fetch, jobs):
            print(json.dumps(result), flush=True)
