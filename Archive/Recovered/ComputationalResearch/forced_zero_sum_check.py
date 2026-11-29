"""Exact checks for the forced-zero-sum barrier; no Collatz proof claimed.
The large-a denominator comparison uses Rhin's external separation bound.
"""
from itertools import combinations
from math import gcd
from fractions import Fraction


def affine(gaps):
    A, M, B = 1, 1, 0
    for g in gaps:
        A, M, B = 3*A, (2**g)*M, 3*B+M
    return A,M,B


def main():
    N=1024
    assert 3**N > 4096*N**15
    assert 3*N**15 > (N+1)**15
    for a in range(2,N):
        A=3**a
        assert 2**A.bit_length()-A > a
    print('Denominator > odd count: 1022 finite exponent minima checked; tail base and ratio checked.')
    g=(1,5)
    A,M,B=affine(g)
    D=M-A; q=gcd(D,B)
    x=Fraction(B,D); y=(3*x+1)/2
    assert (D,B,q,x,y)==(55,5,5,Fraction(1,11),Fraction(7,11))
    assert (3*y+1)/32 == x
    assert (2*1-3*4)%5 == (32*4-3*1)%5 == 0
    assert (1+4)%5==0 and 1%5 and 4%5
    print('Explicit rational counterexample: PASS')
    words=balanced=proper=nosplit=splits=0
    for k in range(2,17):
        for a in range(2,k):
            A=3**a; M=2**k; D=M-A
            if D<=0 or k>2*a: continue
            for cuts in combinations(range(1,k),a-1):
                g=tuple(v-u for u,v in zip((0,)+cuts,cuts+(k,)))
                if any(a%j==0 and g==g[:j]*(a//j) for j in range(1,a)): continue
                words+=1
                _,_,B=affine(g)
                q=gcd(D,B)
                if not 1<q<D: continue
                balanced+=1
                w=1; s=0; prefix=[0]
                for step in g:
                    s=(s+w)%q
                    w=w*2**step*pow(3,-1,q)%q
                    prefix.append(s)
                assert w==1 and prefix[-1]==0
                collision=len(set(prefix[:-1]))<a
                if collision: proper+=1
                else: nosplit+=1
                if a>q: assert collision
                if q*q*2**a>M*A: assert not collision
                for j in range(1,a):
                    A1,M1,b1=affine(g[:j]); A2,M2,b2=affine(g[j:])
                    assert B==A2*b1+M1*b2
                    assert (prefix[j]==0)==(b1%q==0)==(b2%q==0)
                    if b1%q==0:
                        splits+=1
                        assert q*q*2**a<=M*A
    print('Primitive ordered contracting gap sequences (2 <= a, k <= 16, k <= 2a):',words)
    print('Balanced at maximal proper divisor q=gcd(D,B)>1:',balanced)
    print('With proper consecutive zero-sum block modulo q:',proper)
    print('Without proper consecutive zero-sum block modulo q:',nosplit)
    print('Initial proper zero-sum splits checked:',splits)
    print('All assertions passed.')

if __name__=='__main__': main()
