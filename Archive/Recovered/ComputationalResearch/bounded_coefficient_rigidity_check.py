#!/usr/bin/env python3
"""Exact checks for finite, distinct shortcut Collatz prefixes.
No claim about infinite orbits or universal convergence.
"""
from fractions import Fraction
import argparse


def run(limit):
    prefixes = records = transitions = reached_one = 0
    max_steps = 0
    for n in range(2, limit + 1):
        x, k, a = n, 0, 0
        M, A = 1, 1
        product = Fraction(1)
        peak = 0
        best = Fraction(0)
        seen = set()
        while x >= 2 and x not in seen:
            # The product includes x_0,...,x_{k-1}, not the endpoint.
            assert x**3 * M**3 * product.denominator <= n**3 * A**3 * product.numerator
            assert product <= max(1, peak)
            c = Fraction(A, M)
            best = max(best, c)
            if x > peak:
                assert x*x * M**3 <= (A*n)**3
                records += 1
                peak = x
            assert k <= peak
            assert k*k * best.denominator**3 <= (n*best.numerator)**3
            prefixes += 1
            seen.add(x)
            product *= Fraction(x, x-1)
            if x % 2:
                assert (3*x+1)**3 * (x-1) <= (3*x)**3*x
                x = (3*x+1)//2
                a += 1
                A *= 3
            else:
                x //= 2
            k += 1
            M *= 2
            transitions += 1
        reached_one += x == 1
        max_steps = max(max_steps, k)
    print(f'Starting integers: 2 through {limit} ({limit-1})')
    print(f'Distinct prefixes with endpoint >= 2 checked: {prefixes}')
    print(f'Record maxima (including initial values) checked: {records}')
    print(f'Shortcut transitions executed: {transitions}')
    print(f'Trajectories reaching 1: {reached_one}')
    print(f'Maximum transitions before stopping: {max_steps}')
    print('Failed assertions: 0')
    print('All comparisons use exact integer or rational arithmetic.')
    print('Finite experiments do not establish the universal Collatz conjecture.')

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--limit', type=int, default=10000)
    run(p.parse_args().limit)
