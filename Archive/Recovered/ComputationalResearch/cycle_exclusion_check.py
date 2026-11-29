"""Exact certificate for a conditional Collatz cycle run-count bound.
No assumptions about convergence beyond the explicitly external published
finite verification threshold. Does not exclude arbitrary cycles.
"""
from fractions import Fraction as F


def log_bounds(x, terms=96):
    t = F(x-1, x+1)
    s = 2*sum((t**(2*i+1)/(2*i+1) for i in range(terms)), F(0))
    tail = 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return s, s+tail


def main():
    p,q = 8_573_543_875_303,5_409_303_924_479
    u,v = 753_110_839_881,1_193_652_440_098
    A,M = 10**12,2**71
    l2,h2 = log_bounds(2)
    l3,h3 = log_bounds(3)
    lo,hi = l3/h2,h3/l2
    assert F(2,3) < l2
    assert F(p,q)-F(1,A*q) < lo <= hi < F(p,q)
    assert u*p-v*q == 1
    assert A+5*u < q
    # 0<a<=A and k/a>log2(3) imply z=q*k-p*a>=0.
    # q*(u*k-v*a)=a+u*z, so z<=5 is impossible.
    # delta> (2/3)*z/q >= 4/q; delta<r/m => r>4*M/q.
    bound = 4*M//q+1
    assert bound == 1_746_016_327
    assert (bound-1)*q <= 4*M < bound*q
    checked = 0
    for n in range(1,10001,2):
        x, product, steps = n, F(1), 0
        while x%2:
            y=(3*x+1)//2
            product *= F(3*x+1,3*x)
            x=y
            steps+=1
            assert product == F(n+1,n)*F(x,x+1)
            assert 2**steps*(x+1)==3**steps*(n+1)
            assert product < F(n+1,n)
            checked+=1
    print(f'Exact logarithmic and integer grid comparisons passed.')
    print(f'Odd-run prefix identities checked: {checked:,}.')
    print(f'Conditional minimum odd runs for a <= {A:,}: {bound:,}.')
    print('The condition m >= 2**71 is external; no universal cycle exclusion is claimed.')

if __name__=='__main__':
    main()
