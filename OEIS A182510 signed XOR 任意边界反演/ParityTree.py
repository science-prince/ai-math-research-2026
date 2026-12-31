import hashlib, json
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

getcontext().prec = 30
def lines(p):
    return Path(p).read_text().splitlines()
S = {line.split()[1] for line in lines("ParityPoly.log") if line.startswith("TRIPLES ")}
assert len(S) == 1
s = next(iter(S))
assert len(s) == 513 and set(s) <= set("1247")
old = [line for line in lines("BitParallel.log") if line.startswith("RESIDUES 166 sha ")]
assert len(old) >= 2
oldres = json.loads(old[0].split(" ",4)[4])
newlog = lines("GlobalSweep34.log")
new = [line for line in newlog if line.startswith("FULL 34 ")]
assert len(new) == 1 and any(line.startswith("W 26 ") and old[0].split()[3] in line for line in newlog)
newres = json.loads(new[0].split(" ",2)[2])
digest = lambda R: hashlib.sha256(json.dumps(R,separators=(",",":")).encode()).hexdigest()
assert all(json.loads(line.split(" ",4)[4]) == oldres for line in old)
assert digest(oldres) == "ac3ecb1740e5eece84978b16b3bc07f1966c6a5ffec18f56de08a4bcb28ff093"
assert digest(newres) == "6f45b2e0ce8ed73c62570e2604c855a57e5c1211d9e1890c4babaf6efa5fadcb"
seed_classes = (
    {0,36,1179684,1966068,1966080,2359332,3375360,3538980,4161792,5505012,5505024,5898228,5898240,6291444},
    {983038,1572862,2555902,3145726},
    {49139,380915,933875,1413107,1622003,3145715},
)
periods = (6291456,3145728,3145728)
for w,R in [(26,oldres),(34,newres)]:
    assert sorted(set(R)) == R and 0 <= min(R) <= max(R) < 3*2**w
    ts = tuple(sum((int(z) >> p) & 1 for z in s[w:]) for p in range(3))
    for restrict in [False, True]:
        cs = tuple(sum(n%3==p and (not restrict or n%periods[p] in seed_classes[p]) for n in R) for p in range(3))
        D = 3*2**(w+max(ts))
        N = sum(cs[p]*2**(max(ts)-ts[p]) for p in range(3))
        print(w, "leaf" if restrict else "all", cs, ts, N, "over 3*2^" + str(w+max(ts)),
              Fraction(N,D), Decimal(N)/Decimal(D))
