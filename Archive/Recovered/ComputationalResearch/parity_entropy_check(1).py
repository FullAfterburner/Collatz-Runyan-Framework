"""Exact finite local parity bounds; no convergence assumptions."""
from collections import Counter


def shortcut(n):
    return (3*n+1)//2 if n & 1 else n//2


def admissible_word_counts(max_length):
    counts = Counter({0: 1})
    yield 0, 1
    for k in range(1, max_length+1):
        next_counts = Counter()
        for a, count in counts.items():
            for bit in (0, 1):
                if 5*(a+bit) > 3*k:
                    next_counts[a+bit] += count
        counts = next_counts
        yield k, sum(counts.values())


def check(k):
    survivors = 0
    for n in range(6, 1 << k):
        x, a = n, 0
        for j in range(1, k+1):
            a += x & 1
            x = shortcut(x)
            if x < n:
                break
            assert 5*a > 3*j, (n, j, a, x)
        else:
            survivors += 1
    return survivors


if __name__ == '__main__':
    bounds = dict(admissible_word_counts(20))
    print('length | admissible words | actual survivors | starts tested')
    for k in (5, 10, 15, 20):
        survivors = check(k)
        assert survivors <= bounds[k]
        print(k, bounds[k], survivors, (1 << k)-6, sep=' | ')
