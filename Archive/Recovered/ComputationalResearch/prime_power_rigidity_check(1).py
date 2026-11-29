"""Exact finite checks for the uniform-gap Collatz obstruction.
Counts odd-first parity words (not rotation classes), with length 2..18.
No assertion about untested words or global Collatz convergence.
"""
from math import gcd
from functools import reduce
import argparse

def data(gaps):
    M, B = 1, 0
    for g in gaps:
        B = 3*B + M
        M *= 2**g
    a = len(gaps)
    D = M-3**a
    H = reduce(gcd, (abs(2**g-3) for g in gaps))
    assert D % H == 0
    assert gcd(H, B) == gcd(H, a)
    return D, B, H

def valuation(n, p):
    assert n != 0
    r = 0
    while n % p == 0:
        n //= p
        r += 1
    return r

def main(max_k):
    total = restricted = excluded = prime_only = 0
    for k in range(2, max_k+1):
        c = h = e = 0
        # Bit 0 is odd; later odd positions come from the mask.
        for mask in range(1 << (k-1)):
            a = mask.bit_count()+1
            if 3**a >= 2**k:
                continue
            pos = [0] + [j+1 for j in range(k-1) if (mask >> j) & 1] + [k]
            gaps = [v-u for u,v in zip(pos, pos[1:])]
            D,B,H = data(gaps)
            c += 1
            if H > 1:
                h += 1
                if a % H:
                    e += 1
                    assert B % D != 0
                    # A prime-power certificate can be stronger than testing
                    # only the prime divisors of H, without their multiplicities.
                    radical = 1
                    t = H
                    p = 2
                    while p*p <= t:
                        if t%p == 0:
                            radical *= p
                            while t%p == 0: t //= p
                        p += 1
                    if t > 1: radical *= t
                    if a % radical == 0:
                        prime_only += 1
        total += c; restricted += h; excluded += e
        print(f'k={k:2}: candidates={c:6} H>1={h:5} excluded={e:5}')
    print(f'TOTAL candidates={total}, H>1={restricted}, excluded={excluded}, higher-power-only={prime_only}')
    gaps = [7,7,7,7,27]
    D,B,H = data(gaps)
    print(f'gaps={gaps}; D={D}; B={B}; H={H}; v5(D)={valuation(D,5)}; v5(B)={valuation(B,5)}')
    assert D%25 == 0 and B%5 == 0 and B%25 != 0
    print('All exact integer assertions passed.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-k', type=int, default=18)
    main(parser.parse_args().max_k)
