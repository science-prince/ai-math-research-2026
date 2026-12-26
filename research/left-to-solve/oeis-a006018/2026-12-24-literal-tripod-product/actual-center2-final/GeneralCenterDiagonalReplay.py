
"""Check the general-center low-corner parity theorem by literal mex."""
from hashlib import sha256
def corner(c):
    columns=[set() for _ in range(c+1)]
    out=[]
    for a in range(c+1):
        used=set()
        row=[]
        for b in range(c+1):
            if a==0 or b==0:
                j=a+b
                v=c if j==0 else 0 if j==c else j
            else:
                v=0
                while v in used or v in columns[b]:
                    v+=1
            assert v not in used and v not in columns[b]
            used.add(v)
            columns[b].add(v)
            row.append(v)
        out.append(row)
    return out
def run():
    cells=0
    dig=sha256()
    for c in range(1,129):
        A=corner(c)
        d=A[c][c]
        z=c+1
        expected=min(c,z & -z)
        assert d==expected
        hits={}
        for a in range(c+1):
            for b in range(c+1):
                assert A[a][b]==A[b][a]
                if a<c and b<c and (a or b):
                    assert A[a][b]==a^b
                if a and A[a][b]==b:
                    hits.setdefault(a,set()).add(b)
                cells+=1
        expected_hits={}
        expected_hits.setdefault(c,set()).add(0)
        expected_hits.setdefault(d,set()).add(c)
        assert hits==expected_hits
        dig.update(f"{c},{d}\n".encode())
    print("General centers 1–128:",cells,"literal mex corners/diagonal cells, all matched.")
    print("SHA256 of center,diagonal table:",dig.hexdigest())
if __name__=="__main__":
    run()
