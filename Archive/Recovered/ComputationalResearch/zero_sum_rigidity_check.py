"""Exact finite checks of ordered modular zero-sum blocks. Not a Collatz proof."""
from itertools import combinations
from collections import Counter
from math import gcd

MODULI = (5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 49, 125)
MAX_LENGTH = 16

def numerator(pos):
    return sum(3**(len(pos)-1-i)*2**s for i,s in enumerate(pos))

def run():
    counts = Counter()
    for k in range(2, MAX_LENGTH+1):
        for a in range(1,k+1):
            D=2**k-3**a
            if D <= 0: break
            qs=[q for q in MODULI if D%q==0]
            for tail in combinations(range(1,k),a-1):
                pos=(0,)+tail
                B=numerator(pos)
                counts['words']+=1
                if B%D==0 and B!=D: counts['nontrivial_integer_words']+=1
                gaps=tuple(y-x for x,y in zip(pos,pos[1:]+(k,)))
                primitive=not any(gaps==gaps[:d]*(a//d) for d in range(1,a) if a%d==0)
                for q in qs:
                    counts['word_modulus_tests']+=1
                    w=[pow(2,s,q)*pow(3,-i,q)%q for i,s in enumerate(pos)]
                    assert (sum(w)%q==0)==(B%q==0)
                    if B%q==0:
                        counts['balanced_tests']+=1
                    proper=False
                    for j in range(1,a):
                        t=pos[j]
                        b1=numerator(pos[:j]); b2=numerator(tuple(s-t for s in pos[j:]))
                        A2=3**(a-j); M1=2**t
                        assert B==A2*b1+M1*b2
                        assert (sum(w[:j])%q==0)==(b1%q==0)
                        assert (sum(w[j:])%q==0)==(b2%q==0)
                        counts['split_tests']+=1
                        if B%q==0:
                            assert (b1%q==0)==(b2%q==0)
                            if b1%q==0:
                                counts['balanced_zero_splits']+=1
                                assert b1>=q and b2>=q and B>=q*(A2+M1)
                    for i in range(a):
                        for j in range(i+1,a+1):
                            if j-i==a: continue
                            block=numerator(tuple(s-pos[i] for s in pos[i:j]))
                            assert (sum(w[i:j])%q==0)==(block%q==0)
                            if sum(w[i:j])%q==0: proper=True
                    if primitive and B%q==0 and proper:
                        counts['primitive_balanced_with_proper_zero_segment']+=1
    # Primitive counterexample: (1,2,3,2), q=7.
    pos=(0,1,3,6); D=175; B=numerator(pos); q=7
    w=[pow(2,s,q)*pow(3,-i,q)%q for i,s in enumerate(pos)]
    assert B==133 and w==[1,3,4,6] and sum(w[1:3])==7
    assert gcd(B,D)==7 and D//gcd(B,D)==25
    print('Maximum parity length:',MAX_LENGTH,'moduli:',MODULI)
    for name,count in sorted(counts.items()): print(f'{name}: {count}')
    print('Counterexample:',D,B,w,'reduced denominator',D//gcd(B,D))
    print('All assertions passed.')

if __name__=='__main__':run()
