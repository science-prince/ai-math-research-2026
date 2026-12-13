"""Check all prior depth-nine residues against direct integer iteration."""
from pathlib import Path
from hashlib import sha1, sha256
from collections import Counter
import json, re, sys

source = Path(sys.argv[1]).read_bytes()
assert sha1(b'blob ' + str(len(source)).encode() + b'\0' + source).hexdigest() == 'e18199ea3d6fccbe322226573d7a15fee96a05ca'
lists = re.findall(r'^private def L([1-4]) : List ℕ := (\[.*\])$', source.decode('utf8'), re.M)
assert [j for j, _ in lists] == ['1', '2', '3', '4']
listed = [n for _, row in lists for n in json.loads(row)]
assert len(listed) == len(set(listed)) == 1024

def survived(n):
    c = 3*n + 1
    for _ in range(13):
        if c % 3 == 0:
            return False
        c = (4*c + 2)//3
    return True

computed = [27*i + r for i in range(3**9) for r in (2, 3) if survived(27*i+r)]
assert computed == sorted(listed)
counts = Counter(n % 27 for n in computed)
assert counts == {2: 512, 3: 512}
print(json.dumps(dict(prior_pr=182940, prior_sha256=sha256(source).hexdigest(), depth=9, steps=13,
                      tested=2*3**9, matches=len(listed), by_progression=counts, mismatches=0),indent=2))
