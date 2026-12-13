"""Regenerate the first twenty least positive lengths in OEIS A086447."""
from math import isqrt
from pathlib import Path
import re


def primes():
    found = []
    for x in range(2, 458):
        if all(x % q != 0 for q in found if q <= isqrt(x)):
            found.append(x)
    return found


def rows():
    ps = primes()
    assert len(ps) == 88 and ps[-1] == 457
    for n in range(1, 21):
        p = ps[n - 1]
        total = 0
        for k, term in enumerate(ps[n:], 1):
            total += term
            if total % p == 0:
                yield n, p, k, n + k, total, total // p
                break
        else:
            raise ValueError(f'Need more terms for n={n}')


if __name__ == '__main__':
    table = list(rows())
    values = [r[2] for r in table]
    print('n,p_n,k,n+k,sum,quotient')
    for row in table:
        print(*row, sep=',')
    proof = Path(__file__).with_name('oeis-a086447.R1.H1.lean')
    if proof.exists():
        data = re.search(r'def k .*?:=\s*\[(.*?)\]', proof.read_text(encoding='utf-8'), re.S)
        assert data and list(map(int, data.group(1).split(','))) == [0] + values
