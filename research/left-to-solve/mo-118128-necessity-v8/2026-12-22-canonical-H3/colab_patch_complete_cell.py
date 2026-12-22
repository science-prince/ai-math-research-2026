from pathlib import Path
from hashlib import sha256
P = Path("/content/mo-118128.R1.H3.lean")
s = P.read_bytes()
assert sha256(s).hexdigest() == "83338c65be6fc91c795da4e1a564935fbdc4d164b25b6cc01301b2211eee284c"
a = s.splitlines(keepends=True)
for j in [1115,1118,2367,4882,4885]:
    a[j-1] = a[j-1].replace(b";exact",b" <;> exact")
for j in [1571,1646,2489,4492]:
    a[j-1],a[j] = a[j-1].rstrip(b"\n")+b" <;> "+a[j].lstrip(), b""
for j,x,y in [(2808,b"r<i",b"r < i"),(6275,b"0<m",b"0 < m"),
              (6606,b"0<inverse",b"0 < inverse"),(6691,b"0<inverse",b"0 < inverse"),
              (6695,b"0<incl",b"0 < incl")]:
    a[j-1] = a[j-1].replace(x,y)
for j in (439,977):
    assert a[j-1] == b"      ac_rfl\n"
    a[j-1] = b"      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]\n"
t = b"".join(a)
assert sha256(t).hexdigest() == "f0d62fe95b59cacda86721b921ae74df4b6781ac369940235d957fa98826a674"
P.parent.joinpath("mo-118128.R1.H3.repaired.lean").write_bytes(t)
print(len(t),sha256(t).hexdigest(), "new patched candidate written")
