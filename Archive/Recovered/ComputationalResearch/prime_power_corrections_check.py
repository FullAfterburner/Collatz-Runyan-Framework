"""Finite exact checks of a two-exception modular Collatz cycle criterion.
Words are odd-first gap sequences; cyclic rotations are NOT deduplicated.
Only moduli listed below and total gap lengths <= max_k are checked.
"""
from argparse import ArgumentParser
from collections import Counter

MODULI = (5, 11, 13, 19, 23, 25, 31, 49, 121, 125)

def affine(gaps):
    M, B = 1, 0
    for g in gaps:
        B = 3*B + M
        M *= 2**g
    return M-3**len(gaps), B

def check(max_k):
    totals = Counter()
    per_q = {q: Counter() for q in MODULI}
    examples = {}
    for k in range(2, max_k+1):
        M = 2**k
        for mask in range(1 << (k-1)):
            a = mask.bit_count()+1
            if M <= 3**a:
                continue
            pos = [0]+[i+1 for i in range(k-1) if mask >> i & 1]+[k]
            gaps = [v-u for u,v in zip(pos,pos[1:])]
            if 1 not in gaps:
                continue
            D,B = affine(gaps)
            totals['words_with_gap_one'] += 1
            hit = False
            for q in MODULI:
                if D % q:
                    continue
                exc = [i for i,g in enumerate(gaps) if pow(2,g,q) != 3%q]
                if len(exc) != 2:
                    continue
                start = gaps.index(1)
                assert start in exc
                other = next(i for i in exc if i != start)
                L = (other-start) % a
                assert (2*pow(2,gaps[other],q)-9)%q == 0
                assert (B%q == 0) == ((3*a-L)%q == 0), (gaps,q,D,B,L)
                per_q[q]['tested'] += 1
                totals['word_modulus_pairs'] += 1
                if (3*a-L)%q:
                    assert B%D != 0
                    per_q[q]['excluded'] += 1
                    totals['excluded_pairs'] += 1
                    hit = True
                    examples.setdefault(q,(gaps,D,B,L))
            totals['excluded_words'] += hit
    print('Totals:', dict(totals))
    for q,c in per_q.items():
        print(q,dict(c),'example:',examples.get(q))
    gaps=[1,13]
    D,B=affine(gaps)
    assert D==16375 and B==5 and D%25==0 and B%5==0 and B%25!=0
    print('Higher-power example:',gaps,D,B)
    print('All exact assertions passed.')

if __name__ == '__main__':
    p=ArgumentParser();p.add_argument('--max-k',type=int,default=18)
    check(p.parse_args().max_k)
