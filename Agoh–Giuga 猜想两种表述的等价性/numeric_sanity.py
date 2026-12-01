"""Finite exact-arithmetic sanity check; this is not the general proof."""
from fractions import Fraction
from pathlib import Path
import json
import sys

EXPECTED = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
if Path(sys.executable).resolve() != EXPECTED.resolve():
    raise RuntimeError('Use the Anaconda selfcontrol environment.')

def bernoulli_plus(n):
    # Akiyama-Tanigawa produces B_1 = +1/2, as Lean bernoulli'.
    values = []
    result = []
    for m in range(n + 1):
        values.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            values[j - 1] = j * (values[j - 1] - values[j])
        result.append(values[0])
    return result

def main():
    bound = 120
    bernoulli = bernoulli_plus(bound - 1)
    assert bernoulli[1] == Fraction(1, 2)
    assert bernoulli[2] == Fraction(1, 6)
    assert bernoulli[4] == Fraction(-1, 30)
    rows = []
    for n in range(2, bound + 1):
        q = bernoulli[n - 1]
        a = (n * q.numerator + q.denominator) % (n * n) == 0
        g = (1 + sum(pow(j, n - 1, n) for j in range(1, n))) % n == 0
        rows.append({'n': n, 'agoh_congruence': a, 'giuga_congruence': g, 'equal': a == g})
    assert all(row['equal'] for row in rows)
    assert all(not row['agoh_congruence'] for row in rows if row['n'] > 2 and row['n'] % 2 == 0)
    report = {'scope': 'finite exact-rational sanity check only; not a proof of the equivalence or either primality conjecture',
              'range': [2, bound], 'cases': len(rows), 'bernoulli_convention': 'B_1 = +1/2',
              'equal_in_all_checked_cases': True, 'rows': rows}
    dest = Path(__file__).resolve().parent / 'verification/numeric-sanity.json'
    dest.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(rows)} finite exact-arithmetic checks, n=2..{bound}. This is not the Lean proof.')

if __name__ == '__main__':
    main()
