"""Exact finite checks of modular weight cancellation. Not a Collatz proof."""
from collections import Counter
from itertools import combinations
from math import gcd

MODULI = (5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 49, 125)
MAX_LENGTH = 18

def run():
    counts = Counter()
    examples = {}
    for k in range(2, MAX_LENGTH+1):
        for a in range(1,k+1):
            D = 2**k-3**a
            if D <= 0:
                break
            qs = [q for q in MODULI if D%q == 0]
            for tail in combinations(range(1,k),a-1):
                positions=(0,)+tail
                counts['words'] += 1
                B=sum(3**(a-1-i)*2**s for i,s in enumerate(positions))
                if B%D==0 and B!=D:
                    counts['nontrivial_integer_words'] += 1
                for q in qs:
                    counts['modular_tests'] += 1
                    weights=[pow(2,s,q)*pow(3,-i,q)%q for i,s in enumerate(positions)]
                    assert all(gcd(w,q)==1 for w in weights)
                    assert (sum(weights)*pow(3,a-1,q)-B)%q==0
                    c=Counter(weights)
                    pairs=sum(min(c[t],c[q-t]) for t in range(1,(q+1)//2))
                    if pairs:
                        counts['tests_with_opposite_pairs'] += 1
                        for t in range(1,(q+1)//2):
                            n=min(c[t],c[q-t]); c[t]-=n; c[q-t]-=n
                        residual=sum(t*n for t,n in c.items())
                        assert sum(weights)==pairs*q+residual
                        if sum(c.values())==1:
                            counts['single_residue_exclusions']+=1
                            assert B%q!=0
                        if 0<residual<q:
                            counts['small_residual_exclusions']+=1
                            assert B%q!=0
                    if all(w in (1,q-1) for w in weights):
                        counts['signed_tests']+=1
                        delta=weights.count(1)-weights.count(q-1)
                        assert (delta*pow(3,a-1,q)-B)%q==0
                        if 0<abs(delta)<q:
                            counts['signed_count_exclusions']+=1
                            assert B%q!=0
                        if a%2 and a<q:
                            counts['odd_signed_exclusions']+=1
                            assert B%q!=0
    D=5; B=19; weights=[1,4,1]
    sums=[sum(t*w%D for w in weights) for t in range(1,D)]
    assert sums==[6,7,8,9] and B%D!=0
    print('Moduli:',MODULI,'maximum length:',MAX_LENGTH)
    for key,value in sorted(counts.items()): print(f'{key}: {value}')
    print('Full-denominator minimization counterexample: D=5, B=19, sums=',sums)
    print('All assertions passed.')

if __name__=='__main__':
    run()
