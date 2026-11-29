"""Exact rational/integer certificate for the refined first-crossing depth.
The external premise n >= 2**71 for a least counterexample comes from
Barina (2025). This script neither tests every seed nor proves convergence.
"""
from fractions import Fraction as F


def log_bounds(x, terms=64):
    t = F(x-1, x+1)
    s = 2 * sum((t**(2*i+1)/(2*i+1) for i in range(terms)), F(0))
    tail = 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return s, s+tail


def main():
    p, q = 217_976_794_617, 137_528_045_312
    u, v = 65_470_613_321, 103_768_467_013
    K, B = 114_208_327_604, 2**71
    A = q-u
    l2, u2 = log_bounds(2)
    l3, u3 = log_bounds(3)
    lo, hi = l3/u2, u3/l2
    assert l2 > F(2,3)
    assert F(p,q)-F(1,K*q) < lo <= hi < F(p,q)
    assert u*p-v*q == 1
    assert q*K-p*A == 1
    assert 0 < K < q
    # For a first crossing with 0 < a <= k < K,
    # z=qk-pa > -1, hence z>=0. Also delta > 2*z/(3*q)
    # (including z=0). Nondescending implies 3*n*delta<=a,
    # hence 2*n*z<=a*q. Thus a<A and z<=2.
    assert q*(K-1) < p*A
    assert A*q < 6*B
    # w=uk-va obeys q*w=a+uz. 0<a<A, 0<=z<=2 => w=1.
    assert A+2*u < 2*q
    # z=0,1 give a>=A. z=2 gives a=q-2u, incompatible with
    # 2*n*z<=a*q since n>=B.
    assert 0 < q-2*u < A
    assert (q-2*u)*q < 4*B
    for z in range(3):
        a = q-u*z
        assert a >= A or 2*B*z > a*q
    print('All exact rational and integer certificate checks passed.')
    print(f'No nondescending first crossing at depth k < {K:,} for n >= {B:,}.')
    print('This does not establish that a first coefficient crossing exists.')

if __name__ == '__main__':
    main()
