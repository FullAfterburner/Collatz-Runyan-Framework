"""Exact first coefficient-crossing obstruction bounds for shortcut Collatz.
No convergence assumption; does not search for or prove infinite stopping times.
Python standard library, arbitrary-precision integers.
"""
import argparse


def crossing_bounds(max_depth):
    """Yield (k, a, maximal additive numerator B, floor(B/(2**k-3**a))).

    The j-th odd step of a first-crossing word is at zero-based position
    at most floor(log2(3**(j-1))). Delaying every odd step to that bound
    maximizes B, and gives an admissible first-crossing word.
    """
    a, power, B = 0, 1, 0
    while True:
        k = power.bit_length()  # 2**k is the least power of two > power
        if k > max_depth:
            return
        yield k, a, B, B // ((1 << k) - power)
        B = 3*B + (1 << (k-1))
        a += 1
        power *= 3


def brute_crossing_bounds(depth):
    """Independently enumerate all first-crossing words through depth."""
    frontier = [(1, 0, 0)]  # (A, B, odd count)
    results = {}
    words = 0
    for k in range(1, depth+1):
        M = 1 << k
        next_frontier = []
        for A, B, a in frontier:
            for p, b, c in [(A, B, a), (3*A, 3*B+(M >> 1), a+1)]:
                if p < M:
                    words += 1
                    key = k, c
                    results[key] = max(results.get(key, 0), b)
                else:
                    next_frontier.append((p, b, c))
        frontier = next_frontier
    expected = {(k, a): B for k, a, B, _ in crossing_bounds(depth)}
    assert results == expected, (results, expected)
    return words, len(results)


def shortcut(n):
    return (3*n+1)//2 if n % 2 else n//2


def check_trajectories(limit, max_steps):
    checked = 0
    not_crossed = 0
    max_delay = 0
    bounds = {(k,a): H for k,a,_,H in crossing_bounds(max_steps)}
    for n in range(2, limit+1):
        x, A, B, a = n, 1, 0, 0
        first_descent = None
        for k in range(1, max_steps+1):
            if x % 2:
                a += 1
                A *= 3
                B = 3*B + (1 << (k-1))
            x = shortcut(x)
            M = 1 << k
            assert M*x == A*n+B
            if x < n and first_descent is None:
                first_descent = k
            if A < M:
                assert B // (M-A) <= bounds[k,a]
                if x >= n:
                    assert n <= bounds[k,a]
                    max_delay += 1
                else:
                    assert first_descent == k
                checked += 1
                break
        else:
            not_crossed += 1
    return checked, not_crossed, max_delay


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--depth', type=int, default=100000)
    p.add_argument('--brute-depth', type=int, default=18)
    p.add_argument('--trajectory-limit', type=int, default=100000)
    args = p.parse_args()
    records = [10,100,1000,10000,100000,1000000]
    checkpoints = [d for d in records if d <= args.depth]
    if args.depth not in checkpoints:
        checkpoints.append(args.depth)
    best = (-1,0,0) # H,k,a
    count = 0
    index = 0
    print('depth,max_exception_start,attained_at_depth,odd_count,crossing_lengths')
    for k,a,B,H in crossing_bounds(args.depth):
        while index < len(checkpoints) and checkpoints[index] < k:
            print(f'{checkpoints[index]},{best[0]},{best[1]},{best[2]},{count}')
            index += 1
        if H > best[0]:
            best = H,k,a
        count += 1
    while index < len(checkpoints):
        print(f'{checkpoints[index]},{best[0]},{best[1]},{best[2]},{count}')
        index += 1
    words, lengths = brute_crossing_bounds(args.brute_depth)
    print(f'Brute-force cross-check: {words} first-crossing words, {lengths} distinct lengths, exact agreement.')
    checked, unresolved, exceptions = check_trajectories(args.trajectory_limit, 1000)
    print(f'Trajectory checks: {checked} first crossings, {unresolved} not crossed by 1000, {exceptions} crossings without strict descent.')
