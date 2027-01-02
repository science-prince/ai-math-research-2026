#!/usr/bin/env python3
"""Rebuild the namespaced old proof sources from their public, pinned Git blobs."""
from hashlib import sha1
import json
from pathlib import Path
from urllib.parse import quote
from urllib.request import urlopen
P=Path('.')
data=json.loads((P/'archived-source-ids.json').read_text())
base='https://raw.githubusercontent.com/science-prince/ai-math-research-2026/f5ca7d3b50ae9322fcc18fbc009433d8d94f7731/'
for r in data:
    raw=urlopen(base+quote(r['path'],safe='/'),timeout=15).read()
    assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==r['git_blob']
    lead=b'import Init\n'; assert raw.startswith(lead)
    name=('CubicReplay'+r['name']).encode()
    (P/('Prefix'+r['name']+'.lean')).write_bytes(lead+b'namespace '+name+b'\n'+raw[len(lead):]+b'\nend '+name+b'\n')
