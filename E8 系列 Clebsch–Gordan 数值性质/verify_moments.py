"""Exact tests for MO 130830. Uses only the standard library. No root search."""
from fractions import Fraction as Q
from itertools import product


def family(k, t):
    """A rational test family. The two input parameters fix all dimensions and weights."""
    k, t = Q(k), Q(t)
    n = 2 * (t+k) * (5*t-6) / (k*(t+6))
    d = n*t / (t+2*k-2)
    x, y = k/t, -(t+6)/(6*t)
    s = (n+2)*(n-1)/2
    a = ((n+2)/2 - s*y) / (x-y)
    b, c = s-a, n*(n-1)/2-d
    return n, a, b, c, d, x, y


def root(n, a, b, c, d, x, y):
    """Evaluate the signed root with the four hypotheses of moment_identity."""
    if 2*(a+b) != (n+2)*(n-1) or 2*(c+d) != n*(n-1):
        raise ValueError('dimension split')
    if 2*(a*x+b*y) != n+2 or 4*d*(a*x*x+b*y*y+1) != 3*n*n:
        raise ValueError('moments')
    return 2*a*b*d*(x-y)


def check(k, t):
    row = family(k, t)
    n, a, b, c, d, x, y = row
    w = root(*row)
    if (min(row[:5]) <= 0 or n*n != a+b+c+d+1 or
            w*w != 3*(n+2)*n*a*b*c*d or w != -root(n,b,a,c,d,y,x)):
        raise ArithmeticError((k,t))
    return row, w


if __name__ == '__main__':
    expected = {
        (2,30): (128,6435,1820,8008,120,749548800),
        (1,30): (248,27000,3875,30380,248,12108600000),
    }
    samples = [(2,3), (2,12), (2,18), (2,30), (1,4), (1,6), (1,9), (1,12), (1,18), (1,30)]
    print('k t n a b c d x y root')
    for pair in samples:
        row, w = check(*pair)
        if any(q.denominator != 1 for q in (*row[:5], w)):
            raise ArithmeticError(pair)
        if pair in expected and (*row[:5],w) != expected[pair]:
            raise ArithmeticError('target mismatch')
        print(*pair, *row, w)
    # Change just the printed E8 dimension back to 3785. It must fail.
    try:
        root(248,27000,3785,30380,248,Q(1,30),Q(-1,5))
    except ValueError as e:
        if str(e) != 'dimension split':
            raise
    else:
        raise ArithmeticError('invalid E8 row accepted')
    # Includes both tabulated cases. These are arithmetic tests, not classifications.
    cases = set()
    for pair in product(range(1,21),range(3,103)):
        row, w = check(*pair)
        cases.add(row)
    print(len(cases), 'distinct rational rows passed, 3785 rejected')
