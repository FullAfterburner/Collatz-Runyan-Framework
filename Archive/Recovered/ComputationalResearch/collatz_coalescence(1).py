"""Exact finite residue sieve. No assumption of Collatz convergence.
For each n = 2**k*q + r, q >= 1, certify ordinary descent or
coalescence with a strictly smaller positive integer. Standard library only.
"""
import argparse


def smaller(A, c, N, r):
    # Linear inequalities hold for every integer q >= 1.
    return 0 < A and 0 < A+c < N+r and A <= N


def forward(A, c):
    assert A % 2 == 0
    return (3*A//2, (3*c+1)//2) if c % 2 else (A//2, c//2)


def reverse_certificate(A, c, N, r, limit):
    # Each state is an integer affine form U*q+v; inverse edges are exact.
    layer = {(A, c)}
    seen = set(layer)
    for _ in range(limit):
        nxt = set()
        for U, v in layer:
            candidates = [(2*U, 2*v)]
            if U % 3 == 0 and v % 3 == 2:
                candidates.append((2*U//3, (2*v-1)//3))
            for u, w in candidates:
                if smaller(u, w, N, r):
                    return (u, w)
                if (u, w) not in seen:
                    nxt.add((u, w))
        if not nxt:
            break
        seen.update(nxt)
        layer = nxt
    return None


def sieve(k):
    N = 2**k
    forward_count = merge_count = 0
    unresolved = []
    for r in range(N):
        A, c = N, r
        for _ in range(k):
            A, c = forward(A, c)
            if smaller(A, c, N, r):
                forward_count += 1
                break
        else:
            cert = reverse_certificate(A, c, N, r, k+2)
            if cert is not None:
                merge_count += 1
            else:
                unresolved.append(r)
    assert forward_count + merge_count + len(unresolved) == N
    return forward_count, merge_count, unresolved


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('depths', type=int, nargs='*', default=[6, 8, 10, 12])
    args = parser.parse_args()
    print('k,modulus,descent,additional_merge,unresolved')
    for k in args.depths:
        d, m, u = sieve(k)
        print(f'{k},{2**k},{d},{m},{len(u)}', flush=True)
        if k <= 6:
            print('Unresolved residues:', u, flush=True)
