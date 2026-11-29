"""Exact rational certificate for a 50-billion-step first-crossing bound.
No floating point and no enumeration of parity words. The proof uses
ln(x)=2*sum_{i>=0} t^(2i+1)/(2i+1), t=(x-1)/(x+1), x>1.
The omitted positive tail is at most a geometric series with its first
omitted denominator. Published verification below 2^71 is external.
"""
from fractions import Fraction as F
from math import gcd


def log_bounds(x, terms=64):
    t = F(x-1, x+1)
    s = 2 * sum((t**(2*i+1)/ (2*i+1) for i in range(terms)), F(0))
    tail = 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return s, s+tail


def main():
    K = 50_000_000_000
    # At a crossing 3^a < 2^k; 3^2 > 2^3 gives 3a < 2k for a>0.
    A = 2*K//3
    p, q = 217_976_794_617, 137_528_045_312
    l2,u2 = log_bounds(2)
    l3,u3 = log_bounds(3)
    lo,hi = l3/u2, u3/l2
    assert l2 > F(2,3)
    assert gcd(p,q) == 1 and 0 < A < q
    assert F(p,q)-F(1,A*q) < lo <= hi < F(p,q)
    assert 65470613321*p - 103768467013*q == 1
    # For 1<=a<=A, z=q*k-p*a>-1 and z != 0 at a crossing.
    # Thus z>=1 and delta=(k-a*ln(3)/ln(2))*ln(2)>2/(3*q).
    # Nondescending first crossing implies 3*n*delta<=a.
    # Therefore 2*n<a*q<=A*q; the largest possible integer n is:
    cap=(A*q-1)//2
    assert cap < 2**71
    print('All exact rational comparisons passed.')
    print(f'Maximum first crossing depth: {K:,}')
    print(f'Odd-count upper bound: {A:,}')
    print(f'Rational approximant: {p}/{q}')
    print(f'Exception cap: {cap:,}')
    print(f'Published convergence verification threshold: {2**71:,}')
    print('No convergence claim for seeds outside the published range.')

if __name__ == '__main__':
    main()
