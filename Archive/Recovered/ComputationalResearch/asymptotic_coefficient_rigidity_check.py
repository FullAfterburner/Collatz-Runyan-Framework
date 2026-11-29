"""Finite exact-rational checks of local and contiguous-tail product bounds.
Not a test of the infinite injectivity hypothesis or a proof of convergence.
"""
from fractions import Fraction as Q

rates = [Q(101,100), Q(21,20), Q(11,10), Q(4,3)]
counts = dict.fromkeys(rates, 0)
steps = 0
for n in range(2, 1002):
    x = n
    seen = set()
    products = dict.fromkeys(rates, Q(1))
    envelopes = dict.fromkeys(rates, Q(1))
    while x not in seen:
        seen.add(x)
        c = Q(1) if x % 2 == 0 else Q(3*x+1,3*x)
        assert c >= 1
        y = x//2 if x % 2 == 0 else (3*x+1)//2
        factor = Q(1,2) if x % 2 == 0 else Q(3,2)
        assert y == factor*x*c
        for q in rates:
            if 3*x*(q-1) >= 1:
                assert c <= q
                products[q] *= c
                envelopes[q] *= q
                assert products[q] <= envelopes[q]
                counts[q] += 1
            else:
                products[q] = envelopes[q] = Q(1)
        steps += 1
        x = y
        if steps > 1000000:
            raise RuntimeError('Test cap reached')
print('Starting integers: 1000')
print(f'Exact step identities: {steps}')
for q, count in counts.items():
    print(f'Local and contiguous-tail checks at q={q}: {count}')
print(f'Total local and tail checks: {sum(counts.values())}')
print('All finite checks passed.')
