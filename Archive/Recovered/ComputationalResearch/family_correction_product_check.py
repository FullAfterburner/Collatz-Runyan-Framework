"""Exact rational checks for the elementary block proof, not a Lean audit."""
from fractions import Fraction as F
from math import prod

def allowed(x):
    return x >= 5 and x%2 != 0 and x%3 != 0 and (x == 5 or x%24 != 5) and x%96 != 85

def c(x):
    return F(3*x+1,3*x)

residues = [r for r in range(96) if r%2 and r%3 and r%24 != 5 and r != 85]
assert len(residues) == 27
p = F(1)
prefix = [p]
for r in range(1, 288):
    if allowed(r):
        p *= c(r)
    prefix.append(p)
    assert p**32 <= r**3
assert prefix[95]**32 <= 40**3
intervals = [(1,4),(5,12),(13,30),(31,72),(73,174),(175,287)]
for a,b in intervals:
    assert prefix[b]**32 <= a**3
for q in range(1,101):
    assert all(allowed(96*q+r)==(r in residues) for r in range(96))
    block = prod((c(96*q+r) for r in residues), start=F(1))
    uniform = 1+F(1,288*q)
    ratio = F(2*q+1,2*q-1)
    assert block <= uniform**27
    assert uniform**288 <= ratio
    assert block**32 <= ratio**3
    if q>=3:
        assert 40*(2*q+1)<=96*q
print('Allowed residues:',len(residues))
print('First block certificate: passed')
print('Small record checks:',287)
print('Interval certificates:',len(intervals))
print('Positive block certificates:',100)
print('All exact rational tests passed.')
