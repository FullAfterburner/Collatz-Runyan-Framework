"""Exact finite checks, not a proof of Collatz. Python 3, standard library only."""
from collections import Counter
from itertools import combinations

MODULI = (5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 49, 125)
MAX_LENGTH = 18

def run():
    counts = Counter()
    by_r = Counter()
    excluded_by_r = Counter()
    bounded_by_r = Counter()
    example = None
    for k in range(2, MAX_LENGTH + 1):
        M = 1 << k
        for a in range(1, k+1):
            A = 3**a
            if A >= M:
                break
            D = M-A
            qs = [q for q in MODULI if D % q == 0]
            for tail in combinations(range(1,k), a-1):
                positions = (0,)+tail
                gaps = tuple(y-x for x,y in zip(positions,positions[1:]+(k,)))
                B = sum((1<<pos)*3**(a-1-i) for i,pos in enumerate(positions))
                counts['words'] += 1
                if B % D == 0 and B != D:
                    counts['nontrivial_integer_words'] += 1
                for q in qs:
                    counts['modular_tests'] += 1
                    inv3 = pow(3,-1,q)
                    w, S = 1,0
                    for g in gaps:
                        S = (S+w)%q
                        w = (w*pow(2,g,q)*inv3)%q
                    assert w == 1 and (S*pow(3,a-1,q)-B)%q == 0
                    r = gaps.count(1)
                    exceptions = [i for i,g in enumerate(gaps) if g != 1 and pow(2,g,q) != 3%q]
                    if r < 2 or len(exceptions)!=1:
                        continue
                    counts['restricted_tests'] += 1
                    by_r[r] += 1
                    # Rotate so the unique non-unit exceptional gap is last.
                    e = exceptions[0]
                    rot = gaps[e+1:]+gaps[:e+1]
                    t = [0]*(r+1)
                    j = 0
                    for g in rot:
                        t[j]+=1
                        if g==1:
                            j+=1
                    assert j==r
                    W = sum(tj*2**j*3**(r-j) for j,tj in enumerate(t))
                    assert a*2**r <= W <= a*3**r
                    assert (W%q==0)==(B%q==0)
                    if W%q:
                        excluded_by_r[r]+=1
                        counts['restricted_excluded']+=1
                    if q > a*3**r:
                        assert W%q
                        bounded_by_r[r]+=1
                        counts['bound_excluded']+=1
                    if example is None and W%q:
                        example = dict(k=k,a=a,q=q,gaps=rot,t=t,W=W,D=D,B_original=B)
    print('moduli:', MODULI)
    print('maximum length:', MAX_LENGTH)
    print('counts:', dict(counts))
    print('restricted tests by number of unit gaps:', dict(sorted(by_r.items())))
    print('excluded tests by number of unit gaps:', dict(sorted(excluded_by_r.items())))
    print('size-bound exclusions by number of unit gaps:', dict(sorted(bounded_by_r.items())))
    print('first restricted exclusion:', example)
    print('All exact identity assertions passed.')

if __name__ == '__main__':
    run()
