#!/usr/bin/env python3
"""Independent, stdlib-only finite prime-gap certificates. No Lean is run."""
from __future__ import annotations

import argparse
from array import array
from collections import Counter
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path
import platform
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def small_primes(n):
    """Ordinary full-integer Eratosthenes sieve for small base primes."""
    b = bytearray(b'\x01') * (n + 1)
    b[:min(2, n + 1)] = b'\x00' * min(2, n + 1)
    for p in range(2, isqrt(n) + 1):
        if b[p]:
            b[p*p::p] = b'\x00' * ((n - p*p)//p + 1)
    return [i for i in range(2, n + 1) if b[i]]


def odd_segment(lo, hi, bases):
    """Primary sieve: store only odd integers; strike odd multiples."""
    start = max(3, lo | 1)
    b = bytearray(b'\x01') * max(0, (hi - start)//2 + 1)
    for p in bases:
        if p == 2:
            continue
        if p*p > hi:
            break
        m = max(p*p, ((start + p - 1)//p)*p)
        if m % 2 == 0:
            m += p
        if m <= hi:
            k = (m - start)//2
            b[k::p] = b'\x00' * ((len(b) - 1 - k)//p + 1)
    values = array('Q', [2] if lo <= 2 <= hi else [])
    j = b.find(b'\x01')
    while j >= 0:
        values.append(start + 2*j)
        j = b.find(b'\x01', j + 1)
    return values


def trial_bases(n):
    """Independent base-prime construction: trial divide by ALL integers."""
    return [x for x in range(2, n + 1)
            if all(x % d for d in range(2, isqrt(x) + 1))]


def full_segment(lo, hi, bases):
    """Verifier sieve: full integers, including even composites."""
    b = bytearray(b'\x01') * (hi - lo + 1)
    for p in bases:
        if p*p > hi:
            break
        m = max(p*p, ((lo + p - 1)//p)*p)
        if m <= hi:
            b[m-lo::p] = b'\x00' * ((hi-m)//p + 1)
    values = array('Q')
    j = b.find(b'\x01')
    while j >= 0:
        values.append(lo + j)
        j = b.find(b'\x01', j + 1)
    return values


def prime_hash(values):
    if sys.byteorder != 'little':
        values = array('Q', values)
        values.byteswap()
    require(values.itemsize == 8, 'uint64 storage width')
    return sha256(values.tobytes()).hexdigest()


def scan(max_gap, cap, span):
    bases = small_primes(isqrt(cap))
    first, ledger, hist = {}, [], Counter()
    count, previous = 0, None
    for lo in range(2, cap + 1, span):
        hi = min(cap, lo + span - 1)
        primes = odd_segment(lo, hi, bases)
        before = count
        for q in primes:
            if previous is not None:
                gap = q - previous
                hist[gap] += 1
                if gap % 2 == 0 and gap <= max_gap and gap not in first:
                    first[gap] = dict(gap=gap, p=previous, q=q,
                        index_zero_based=count - 1, prime_index_one_based=count)
            previous = q
            count += 1
        ledger.append(dict(lo=lo, hi=hi, prime_count=len(primes),
            count_before=before, count_after=count,
            first_prime=int(primes[0]) if primes else None,
            last_prime=int(primes[-1]) if primes else None,
            prime_stream_uint64le_sha256=prime_hash(primes)))
        print(f'sieved [2,{hi}]: pi={count}, gaps found={len(first)}/{max_gap//2}',
              flush=True)
        if len(first) == max_gap//2:
            break
    missing = sorted(set(range(2, max_gap + 1, 2)) - first.keys())
    require(not missing, f'cap reached; missing gaps {missing}; no complete certificate written')
    return dict(max_gap=max_gap, search_cap=cap, segment_span=span,
        sieve_limit_inclusive=hi, base_sieve_limit_inclusive=isqrt(cap),
        prime_count=count, consecutive_gap_count=count-1,
        gap_histogram={str(k): v for k, v in sorted(hist.items())},
        segments=ledger), [first[k] for k in sorted(first)]


def factors(n, bases):
    result = []
    for p in bases:
        if p*p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            result.append([p, e])
    if n > 1:
        result.append([n, 1])
    return result


def make_local_certificates(rows):
    maximum = max(r['q'] for r in rows)
    bases = small_primes(isqrt(maximum))
    nodes = {'2': dict(n=2, kind='base')}

    def certify(n):
        if str(n) in nodes:
            return
        fs = factors(n-1, bases)
        for q, _ in fs:
            certify(q)
        a = 2
        while True:
            rs = [pow(a, (n-1)//q, n) for q, _ in fs]
            if pow(a, n-1, n) == 1 and all(gcd(r-1, n) == 1 for r in rs):
                break
            a += 1
            require(a < n, f'no Lucas witness for {n}')
        nodes[str(n)] = dict(n=n, kind='lucas_full_n_minus_one', factors=fs,
            a=a, fermat_residue=1, quotient_residues=rs)

    for row in rows:
        certify(row['p'])
        certify(row['q'])
        interior = []
        for offset in range(1, row['gap']):
            n = row['p'] + offset
            d = next((d for d in bases if n % d == 0), None)
            require(d is not None and 1 < d < n, f'interior {n} not composite')
            interior.append([offset, d, n//d])
        row['interior_offset_divisor_cofactor'] = interior
    return {str(n): nodes[str(n)] for n in sorted(map(int, nodes))}


def verify_local(data):
    rows, nodes = data['witnesses'], data['primality_certificates']
    require([r['gap'] for r in rows] == list(range(2, data['scan']['max_gap']+1, 2)),
            'exact gap coverage')
    certified, pow_count, multiplications = set(), 0, 0
    for key in sorted(nodes, key=int):
        c, n = nodes[key], int(key)
        require(c['n'] == n and n >= 2, 'node identity')
        if n == 2:
            require(c == dict(n=2, kind='base'), 'base node')
        else:
            fs, a = c['factors'], c['a']
            require(c['kind'] == 'lucas_full_n_minus_one' and 1 < a < n, 'node kind/base')
            require(fs and fs == sorted(fs) and len({q for q, e in fs}) == len(fs),
                    'sorted distinct factorization')
            require(all(q in certified and e > 0 for q, e in fs), 'factor certificates')
            require(prod(q**e for q, e in fs) == n-1, 'complete n-1 factorization')
            exponents = [n-1] + [(n-1)//q for q, _ in fs]
            rs = [pow(a, e, n) for e in exponents]
            require(rs[0] == c['fermat_residue'] == 1, 'Fermat condition')
            require(rs[1:] == c['quotient_residues'], 'stored residues')
            require(all(gcd(r-1, n) == 1 for r in rs[1:]), 'Lucas conditions')
            pow_count += len(exponents)
            multiplications += sum(2*e.bit_length() for e in exponents)
        certified.add(n)
    checks = 0
    endpoints = set()
    for row in rows:
        g, p, q = row['gap'], row['p'], row['q']
        require(q-p == g and p in certified and q in certified, 'endpoints/gap')
        require(row['prime_index_one_based'] == row['index_zero_based'] + 1, 'index convention')
        require(row['index_zero_based'] >= 1, 'positive even gap starts after 2')
        triples = row['interior_offset_divisor_cofactor']
        require([t[0] for t in triples] == list(range(1, g)), 'complete open interval')
        for offset, d, cofactor in triples:
            require(1 < d < p+offset and cofactor > 1 and d*cofactor == p+offset,
                    'interior product certificate')
            checks += 1
        endpoints.update([p, q])
    divisions = 0
    for p in sorted(endpoints):
        for d in range(2, isqrt(p)+1):
            divisions += 1
            require(p % d != 0, 'independent endpoint trial division')
    return dict(local_certificates_valid=True, witness_count=len(rows),
        unique_endpoint_count=len(endpoints), primality_node_count=len(nodes),
        modular_exponentiation_count=pow_count,
        binary_modular_multiplication_upper_bound=multiplications,
        interior_product_checks=checks, endpoint_trial_division_checks=divisions)


def verify_prefix(data):
    s = data['scan']
    bases = trial_bases(isqrt(s['sieve_limit_inclusive']))
    first, hist, count, previous, next_lo = {}, Counter(), 0, None, 2
    for segment in s['segments']:
        lo, hi = segment['lo'], segment['hi']
        require(lo == next_lo and lo <= hi <= s['sieve_limit_inclusive'], 'segment coverage')
        require(hi-lo+1 <= s['segment_span'], 'segment size')
        values = full_segment(lo, hi, bases)
        require(prime_hash(values) == segment['prime_stream_uint64le_sha256'], 'prime stream hash')
        require(segment['prime_count'] == len(values) and segment['count_before'] == count,
                'segment counts')
        require(segment['first_prime'] == (int(values[0]) if values else None), 'first prime')
        require(segment['last_prime'] == (int(values[-1]) if values else None), 'last prime')
        # Count the crossing gap AND all internal gaps using a different code path.
        if values:
            deltas = ([values[0]-previous] if previous is not None else [])
            deltas += [b-a for a, b in zip(values, values[1:])]
            hist.update(deltas)
            first_right_index_one_based = count+1 if previous is not None else 2
            for j, g in enumerate(deltas):
                if g % 2 == 0 and g <= s['max_gap'] and g not in first:
                    right_index = first_right_index_one_based+j
                    q = values[j] if previous is not None else values[j+1]
                    first[g] = (q-g, q, right_index-2, right_index-1)
            previous = values[-1]
        count += len(values)
        require(segment['count_after'] == count, 'cumulative prime count')
        next_lo = hi+1
    require(next_lo == s['sieve_limit_inclusive']+1, 'entire prefix covered')
    require(count == s['prime_count'] and count-1 == s['consecutive_gap_count'], 'total counts')
    require({str(k):v for k,v in sorted(hist.items())} == s['gap_histogram'], 'gap histogram')
    require(sum(hist.values()) == count-1 and sum(k*v for k,v in hist.items()) == previous-2,
            'gap-count and telescoping identities')
    for r in data['witnesses']:
        require(first[r['gap']] == (r['p'], r['q'], r['index_zero_based'],
                                    r['prime_index_one_based']), 'first occurrence and index')
    return dict(independent_full_prefix_valid=True, checked_inclusive=[2,next_lo-1],
                independently_counted_primes=count, checked_consecutive_gaps=count-1,
                base_primes_rebuilt_by='trial division by every integer <= sqrt(candidate)')


def cost_rows(data):
    result, all_nodes = [], data['primality_certificates']

    def selected_cost(rows):
        wanted = set()
        def visit(n):
            if n in wanted:
                return
            wanted.add(n)
            for q, e in all_nodes[str(n)].get('factors', []):
                visit(q)
        for r in rows:
            visit(r['p']); visit(r['q'])
        calls = sum(1+len(all_nodes[str(n)]['factors']) for n in wanted if n != 2)
        return dict(witness_count=len(rows),
            largest_endpoint=max(r['q'] for r in rows),
            largest_index_zero_based=max(r['index_zero_based'] for r in rows),
            interior_product_checks=sum(r['gap']-1 for r in rows),
            interior_even_numbers=sum(r['gap']//2 for r in rows),
            interior_odd_composites=sum(r['gap']//2-1 for r in rows),
            unique_primality_nodes=len(wanted), modular_exponentiations=calls,
            endpoint_bit_length=max(r['q'].bit_length() for r in rows))

    for bound in [100, 110, 120, 128, 150, 200]:
        if bound > data['scan']['max_gap']:
            continue
        rows = [r for r in data['witnesses'] if r['gap'] <= bound]
        item = dict(max_gap=bound, **selected_cost(rows))
        extension = [r for r in rows if r['gap'] > 100]
        if extension:
            item['new_above_100'] = selected_cost(extension)
        result.append(item)
    return result


def self_test(data):
    reference = [n for n in range(2, 1002)
                 if all(n % d for d in range(2, isqrt(n)+1))]
    for span in [1, 2, 3, 7, 16, 31, 1000]:
        for sieve in [odd_segment, full_segment]:
            got = []
            for lo in range(2, 1002, span):
                got.extend(sieve(lo, min(1001, lo+span-1), small_primes(32)))
            require(got == reference, 'tiny segmentation regression')
    bad_cases = []
    d = deepcopy(data); d['witnesses'][-1]['interior_offset_divisor_cofactor'].pop(); bad_cases.append(d)
    d = deepcopy(data); d['witnesses'][0]['q'] += 2; bad_cases.append(d)
    d = deepcopy(data); d['primality_certificates']['3']['fermat_residue'] = 0; bad_cases.append(d)
    for d in bad_cases:
        try:
            verify_local(d)
        except ValueError:
            continue
        raise ValueError('malformed certificate accepted')
    fixture = deepcopy(data)
    fixture['scan'], fixture['witnesses'] = scan(2, 100, 7)
    verify_prefix(fixture)
    bad_prefix = deepcopy(fixture)
    bad_prefix['scan']['segments'][0]['lo'] += 1
    bad_index = deepcopy(fixture)
    bad_index['witnesses'][0]['index_zero_based'] += 1
    for d in [bad_prefix, bad_index]:
        try:
            verify_prefix(d)
        except ValueError:
            continue
        raise ValueError('malformed prefix/index accepted')
    return dict(tiny_sieve_variants_passed=14, malformed_local_certificates_rejected=len(bad_cases),
                malformed_prefix_or_index_rejected=2)


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-gap', type=int, default=128)
    parser.add_argument('--search-cap', type=int, default=20_000_000)
    parser.add_argument('--segment-span', type=int, default=200_000)
    parser.add_argument('--verify-only', action='store_true')
    args = parser.parse_args()
    require(args.max_gap >= 2 and args.max_gap % 2 == 0, 'positive even maximum gap')
    require(args.segment_span >= 1 and args.search_cap >= 5, 'positive segment / useful cap')
    start = perf_counter()
    if args.verify_only:
        data = json.loads((HERE/'certificates.json').read_text(encoding='utf-8'))
        generated_seconds = None
    else:
        scan_data, rows = scan(args.max_gap, args.search_cap, args.segment_span)
        nodes = make_local_certificates(rows)
        data = dict(schema='topic16.prime-gap-finite-certificate.v1',
            claim_scope='Finite computation only; not a Lean proof or a proof of the universal conjecture.',
            source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
            index_convention='p=Nat.nth Nat.Prime n with n=index_zero_based; prime 2 has n=0.',
            scan=scan_data, witnesses=rows, primality_certificates=nodes)
        data['lean_cost_structural_counts'] = cost_rows(data)
        generated_seconds = perf_counter()-start
        write_json(HERE/'certificates.json', data)
        lines = ['gap,p,q,index_zero_based,prime_index_one_based']
        lines.extend(','.join(str(r[k]) for k in
                     ['gap','p','q','index_zero_based','prime_index_one_based']) for r in rows)
        (HERE/'witnesses.csv').write_text('\n'.join(lines)+'\n', encoding='utf-8')
    # Always verify the serialized file, rather than just the in-memory object.
    data = json.loads((HERE/'certificates.json').read_text(encoding='utf-8'))
    require(data['source_sha256'] == sha256(Path(__file__).read_bytes()).hexdigest(), 'source digest')
    local_start = perf_counter()
    local = verify_local(data)
    local_seconds = perf_counter()-local_start
    prefix_start = perf_counter()
    prefix = verify_prefix(data)
    prefix_seconds = perf_counter()-prefix_start
    require(data['lean_cost_structural_counts'] == cost_rows(data), 'derived cost summary')
    regressions = self_test(data)
    report = dict(status='PASS', timestamp_utc=datetime.now(timezone.utc).isoformat(),
        python_executable=sys.executable, python_version=sys.version, platform=platform.platform(),
        dependencies='Python standard library only',
        certificate_sha256=sha256((HERE/'certificates.json').read_bytes()).hexdigest(),
        source_sha256=data['source_sha256'], generation_seconds=generated_seconds,
        local_verification_seconds=local_seconds, independent_prefix_seconds=prefix_seconds,
        total_seconds=perf_counter()-start, local=local, prefix=prefix, self_tests=regressions,
        lean_executed=False)
    write_json(HERE/('verification-only.json' if args.verify_only else 'verification.json'), report)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    print('gap,p,q,index_zero_based,prime_index_one_based')
    for r in data['witnesses']:
        print(','.join(str(r[k]) for k in ['gap','p','q','index_zero_based','prime_index_one_based']))


if __name__ == '__main__':
    main()
