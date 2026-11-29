"""Exact parity-prefix reconstruction, exhaustive finite test."""
from itertools import product


def step(n):
    return (3*n+1)//2 if n%2 else n//2


def reconstruct(bits):
    r, y, A, M = 0, 0, 1, 1
    for b in bits:
        e = (b-y) % 2
        r += e*M
        z = y+e*A
        assert z%2 == b
        y = step(z)
        A *= 3 if b else 1
        M *= 2
        assert 0 <= r < M
    return r, y


def parity(n, k):
    bits = []
    for _ in range(k):
        bits.append(n%2)
        n = step(n)
    return tuple(bits), n


def first_descent(n):
    x = n
    for j in range(1, 10000):
        x = step(x)
        if x < n:
            return j, x
    return None

if __name__ == '__main__':
    count = 0
    for k in range(1, 15):
        seen = set()
        for bits in product((0, 1), repeat=k):
            r, y = reconstruct(bits)
            assert parity(r, k) == (bits, y)
            assert r not in seen
            seen.add(r)
            count += 1
        assert len(seen) == 2**k
    print('Parity words checked:', count)
    for n in (27, 59, 6171, 77031):
        print(n, 'bit length:', n.bit_length(), 'first descent:', first_descent(n))
