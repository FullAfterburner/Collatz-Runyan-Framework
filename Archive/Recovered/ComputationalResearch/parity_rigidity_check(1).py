"""Exact arithmetic checks for parity block repetition rigidity.
No third-party dependencies. Tests finite cases, not universal convergence.
"""
import argparse


def block(n, d):
    """Return parity word, endpoint, multiplier A, offset B."""
    A, B, M = 1, 0, 1
    bits = []
    x = n
    for _ in range(d):
        bit = x % 2
        bits.append(bit)
        if bit:
            A, B = 3 * A, 3 * B + M
            x = (3 * x + 1) // 2
        else:
            x //= 2
        M *= 2
    assert M * x == A * n + B
    return tuple(bits), x, A, B


def v2(n):
    n = abs(n)
    assert n != 0
    return (n & -n).bit_length() - 1


def check(n, d):
    w, y, A, B = block(n, d)
    M = 1 << d
    D = (A - M) * n + B
    if D == 0:
        assert y == n
        return None
    predicted = v2(D) // d
    assert predicted >= 1
    # Check that the first predicted blocks match, and the next does not.
    x = y
    for _ in range(1, predicted):
        w2, x, _, _ = block(x, d)
        assert w2 == w, (n, d, predicted)
    assert block(x, d)[0] != w, (n, d, predicted)
    assert (1 << (d * predicted)) <= abs(D)
    return predicted


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-n', type=int, default=10000)
    p.add_argument('--max-d', type=int, default=16)
    args = p.parse_args()
    if args.max_n < 1 or args.max_d < 1:
        p.error('bounds must be positive')
    count = returns = max_run = 0
    for n in range(1, args.max_n + 1):
        for d in range(1, args.max_d + 1):
            r = check(n, d)
            count += 1
            if r is None:
                returns += 1
            else:
                max_run = max(max_run, r)
    print(f'Starting integers: 1..{args.max_n}')
    print(f'Block lengths: 1..{args.max_d}')
    print(f'Pairs tested: {count:,}')
    print(f'Exact finite repetition predictions: {count - returns:,}')
    print(f'Zero-discriminant returns: {returns:,}')
    print(f'Largest finite repetition count: {max_run}')
    print('All assertions passed.')
    print('Examples for W = 110:')
    for n in (3, 59, 507, 4091, 32763):
        w, _, A, B = block(n, 3)
        print(f'n={n:,}, block={"".join(map(str,w))}, D={(A-8)*n+B:,}, repeats={check(n, 3)}')


if __name__ == '__main__':
    main()
