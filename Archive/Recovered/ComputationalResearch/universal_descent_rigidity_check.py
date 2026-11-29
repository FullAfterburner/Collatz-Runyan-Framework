#!/usr/bin/env python3
"""Exact checks of the distinct-odd-visit sixth-power envelope.
A finite experiment, not a proof of universal descent.
"""
import argparse
from math import prod

def check(limit=10000, cap=1000):
    prefixes = descents = new_cert = old_cert = new_only = old_only = unfinished = 0
    example = None
    max_depth = 0
    for n in range(2, limit+1):
        x, a, U, V = n, 0, 1, 1
        seen = set()
        for k in range(1, cap+1):
            if x in seen:
                raise AssertionError((n, k, 'repeat before descent'))
            seen.add(x)
            assert x >= n
            if x & 1:
                assert (3*x+1)**6*(x-1) <= (3*x)**6*(x+1)
                a += 1
                U *= 3*x+1
                V *= 3*x
                x = (3*x+1)//2
            else:
                x //= 2
            M, A = 2**k, 3**a
            assert M*x*V == A*n*U
            assert (n-1)*U**6 <= (n+2*a-1)*V**6
            new = M**6*(n-1) > A**6*(n+2*a-1)
            old = M*(3*n)**a > A*(3*n+1)**a
            assert not (new or old) or x<n
            prefixes += 1
            if x<n:
                descents += 1
                new_cert += new
                old_cert += old
                new_only += new and not old
                old_only += old and not new
                if new and not old and example is None:
                    example = (n,k,a,x)
                max_depth = max(max_depth,k)
                break
        else:
            unfinished += 1
    print(f'Starts: {limit-1}; cap: {cap} shortcut steps per start')
    print(f'Prefixes checked: {prefixes}')
    print(f'First descents observed: {descents}; unfinished: {unfinished}')
    print(f'Maximum first descent depth: {max_depth}')
    print(f'Distinct-visit sixth-power certificates at first descent: {new_cert}')
    print(f'Ordinary constant-floor certificates at first descent: {old_cert}')
    print(f'New only: {new_only}; old only: {old_only}')
    print(f'First new-only example (n,k,a,endpoint): {example}')
    print('All exact assertions passed.')

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--limit',type=int,default=10000)
    p.add_argument('--cap',type=int,default=1000)
    args=p.parse_args()
    check(args.limit,args.cap)
