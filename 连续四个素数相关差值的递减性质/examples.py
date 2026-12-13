"""Check the difference identity and examples. This finite calculation cannot prove infinitude."""
from math import isqrt
import json

def compute(bound=10_000_000):
    sieve = bytearray([1]) * (bound+1)
    sieve[:2] = bytes(2)
    for p in range(2,isqrt(bound)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound-p*p)//p+1)
    ps = [p for p,ok in enumerate(sieve) if ok]
    drops, first, largest, run, longest = 0, None, 0, 0, 0
    best_start, record = 0, 0
    for i in range(len(ps)-4):
        a,b,c,d,e = ps[i:i+5]
        old,new = a+b+c-d,b+c+d-e
        delta = old-new
        if delta != (e-d)-((b-a)+(c-b)+(d-c)) or delta != a+e-2*d:
            raise ArithmeticError(i+1)
        if delta > 0:
            if not first:
                first = dict(n=i+1, primes=[a,b,c,d,e], current=old, following=new)
            drops += 1
            run += 1
            if run > longest:
                longest, best_start = run, i+2-run
            if delta > largest:
                largest, record = delta, i+1
        else:
            run=0
    return dict(max_fifth_prime=bound,prime_count=len(ps),windows=len(ps)-4,
                decreases=drops,first=first,max_drop=largest,first_max_index=record,
                longest_decreasing_run_steps=longest,first_run_start_index=best_start,
                run_primes=ps[best_start-1:best_start+longest+3])

if __name__ == '__main__':
    print(json.dumps(compute(),indent=2))
