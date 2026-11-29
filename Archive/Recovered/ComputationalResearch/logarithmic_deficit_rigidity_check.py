#!/usr/bin/env python3
"""Exact finite tests of the coprime-to-six ranked correction envelope.
No claim of universal descent. Only starts n>=4 with 3 not dividing n
are used for the new certificate; the endpoint may be below n.
"""
import argparse
from math import gcd

def check(limit=10000, cap=1000):
    starts = prefixes = completed = unfinished = six = nine = nine_only = six_only = 0
    examples = []
    for n in range(4, limit+1):
        if n % 3 == 0:
            continue
        starts += 1
        x, U, V, a = n, 1, 1, 0
        seen, odds = set(), []
        for k in range(1, cap+1):
            assert x >= n and x not in seen and x % 3 != 0
            seen.add(x)
            if x % 2:
                assert gcd(x,6)==1
                assert (3*x+1)**9*(x-2) <= (3*x)**9*(x+1)
                odds.append(x)
                a += 1
                U *= 3*x+1
                V *= 3*x
                x = (3*x+1)//2
            else:
                x //= 2
            for j,y in enumerate(sorted(odds)):
                assert y >= n+3*j-1
            A,M = 3**a,2**k
            assert M*x*V == A*n*U
            assert (n-3)*U**9 <= (n+3*a-3)*V**9
            assert (n-1)*U**6 <= (n+2*a-1)*V**6
            c9 = M**9*(n-3) > A**9*(n+3*a-3)
            c6 = M**6*(n-1) > A**6*(n+2*a-1)
            assert not (c9 or c6) or x<n
            prefixes += 1
            if x<n:
                completed += 1
                six += c6; nine += c9
                nine_only += c9 and not c6
                six_only += c6 and not c9
                if c9 != c6: examples.append((n,k,a,x,c6,c9))
                break
        else:
            unfinished += 1
    print(f'Eligible starts: {starts}; range 4..{limit}, n not divisible by 3')
    print(f'Prefixes checked: {prefixes}; cap {cap} steps per start')
    print(f'First descents: {completed}; unfinished: {unfinished}')
    print(f'Sixth-power certificates: {six}; ninth-power certificates: {nine}')
    print(f'Ninth only: {nine_only}; sixth only: {six_only}')
    print(f'Differing examples (n,k,a,endpoint,six,nine): {examples[:20]}')
    print('All exact assertions passed.')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--limit',type=int,default=10000)
    p.add_argument('--cap',type=int,default=1000)
    args=p.parse_args(); check(args.limit,args.cap)
