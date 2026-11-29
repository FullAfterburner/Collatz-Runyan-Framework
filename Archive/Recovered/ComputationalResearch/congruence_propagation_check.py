"""Exact rational-core shadows modulo 6^d, primitive contracting words.
Counts cyclic rotation classes; not a proof of universal Collatz exclusion.
"""
from math import gcd, prod
from collections import Counter
import argparse


def necklaces(n):
    a=[0]*(n+1)
    def gen(t,p):
        if t>n:
            if p==n: yield tuple(a[1:])
        else:
            a[t]=a[t-p]
            yield from gen(t+1,p)
            for j in range(a[t-p]+1,2):
                a[t]=j
                yield from gen(t+1,t)
    yield from gen(1,1)


def runs(w):
    i=next(i for i,b in enumerate(w) if b and not w[i-1]); w=w[i:]+w[:i]
    h,t=[],[]; j=0
    while j<len(w):
        s=j
        while j<len(w) and w[j]: j+=1
        h.append(j-s); s=j
        while j<len(w) and not w[j]: j+=1
        t.append(j-s)
    return h,t


def numerators(A,P,C):
    D=prod(P)-prod(A)
    ns=[]
    for i in range(len(A)):
        B,M=0,1
        for s in range(len(A)):
            j=(i+s)%len(A)
            B=A[j]*B+M*C[j]; M*=P[j]
        ns.append(B)
    return D,ns


def main(limit):
    counts=Counter()
    for k in range(2,limit+1):
        row=Counter()
        for w in necklaces(k):
            a=sum(w)
            if not 0<a<k or 2**k<=3**a: continue
            h,t=runs(w); r=len(h)
            A=[3**x for x in h]; P=[2**(t[i]+h[(i+1)%r]) for i in range(r)]; C=[2**x-1 for x in t]
            D,ns=numerators(A,P,C)
            assert D==2**k-3**a and gcd(D,6)==1
            assert all(P[i]*ns[(i+1)%r]==A[i]*ns[i]+D*C[i] for i in range(r))
            row['patterns']+=1
            if all(N%D==0 for N in ns):
                row['integral_patterns']+=1
            for depth in (1,2,4,8,12):
                Q=6**depth; inv=pow(D,-1,Q)
                x=[N*inv%Q for N in ns]
                assert all((P[i]*x[(i+1)%r]-A[i]*x[i]-C[i])%Q==0 for i in range(r))
                row['shadow_systems']+=1
                for N,X in zip(ns,x):
                    if Q>N and N%D:
                        assert D*X>=Q+N
                        row['separation_checks']+=1
        counts.update(row)
    print('TOTAL:',dict(counts))
    print('Example: rational core 3/11, h=2,t=4')
    for d in (1,2,3,4,5,6):
        Q=6**d; X=3*pow(11,-1,Q)%Q
        print(f'depth={d}, modulus={Q}, least residue={X}, defect={11*X-3}')

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--limit',type=int,default=16)
    main(p.parse_args().limit)
