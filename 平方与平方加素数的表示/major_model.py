"""Finite test of the square-sum replacement in MAJOR.md. Requires NumPy and SciPy."""
import json
from math import isqrt, pi, sqrt
import numpy as np
from scipy.special import fresnel
from experiment import prime_table


def major_frequencies(n):
    L = 2*n + 1
    B = isqrt(isqrt(isqrt(n)))
    reps = {}
    for q in range(1, B+1):
        for h in range(q+1):
            for a in range(max(0, (h*L - B + q - 1)//q), min(L - 1, (h*L+B)//q) + 1):
                if a not in reps:
                    reps[a] = (h, q, q*a-h*L)
    return reps


def square_model(n,h,q,d):
    r = np.arange(q)
    g = np.exp((2j*pi/q) * (h*r*r % q)).mean()
    if not d:
        return g * sqrt(n)
    beta = abs(d) / (q * (2*n + 1))
    s,c = fresnel(2*sqrt(n*beta))
    return g*(c + 1j*np.sign(d)*s)/(2*sqrt(beta))


def sample(n,prime):
    L = 2*n + 1
    B = isqrt(isqrt(isqrt(n)))
    reps = major_frequencies(n)
    idx = np.arange(L)
    mask = np.zeros(L,dtype=bool)
    for q in range(1,B+1):
        mask |= np.minimum((q*idx) % L, (-q*idx) % L) <= B
    assert set(reps) == set(np.flatnonzero(mask))
    assert len(reps) <= 3*B**2
    k2 = np.arange(isqrt(n)+1)**2
    prime_sum = np.fft.ifft(prime[:n+1], L)
    total = model = worst = 0.
    for a,(h,q,d) in reps.items():
        assert abs(d) <= B
        w = prime_sum[a] * np.exp((-2j*pi/L) * (a*n % L))
        exact = np.exp((2j*pi/L) * ((a*k2) % L)).sum()
        approx = square_model(n,h,q,d)
        worst = max(worst, abs(exact-approx))
        total += (w*exact).real
        model += (w*approx).real
    assert worst <= 2*(1+pi)*B + 1e-8
    assert abs(total-model) <= 3*(1+pi)*B**3 + 1e-8
    return dict(n=n,B=B,terms=len(reps),major=round(float(total),8),
                model=round(float(model),8),max_square_error=round(float(worst),8),
                aggregate_error=round(float(abs(total-model)),8))


if __name__ == '__main__':
    ns = list(range(1, 513)) + [1024,4095,6561,16384,21679,65535,65536,65537,99999,262145,390625,500000]
    prime = prime_table(max(ns))
    data = [sample(n,prime) for n in ns]
    print(json.dumps(dict(cases=len(ns), terms=sum(d['terms'] for d in data),
        max_error_case=max(data,key=lambda d:d['aggregate_error']),samples=data[-12:]),indent=2))
