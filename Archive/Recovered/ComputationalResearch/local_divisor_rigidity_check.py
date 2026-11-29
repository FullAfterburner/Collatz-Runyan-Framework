"""Exact adjacent-edge CRT sieve for primitive contracting shortcut words.
Standalone; no external bounds beyond minimum >= 3. Counts necklaces, not cycles.
"""
from math import gcd, prod
from functools import reduce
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


def crt(a,m,b,n):
    assert gcd(m,n)==1
    return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n)


def lift(r,m,L):
    return r+m*((L-r+m-1)//m)


def local_bounds(h,t):
    A=[3**x for x in h]; P=[2**(t[i]+h[(i+1)%len(h)]) for i in range(len(h))]; C=[2**x-1 for x in t]
    old=[]; incoming=[]; outgoing=[]; joint=[]
    for i,hi in enumerate(h):
        L=3 if hi==1 else 1
        # Previous edge modulo A[i-1]; current edge modulo 2P[i]
        # since the next core is odd. Both conditions are necessary.
        m=A[i-1]; n=2*P[i]
        alpha=C[i-1]*pow(P[i-1],-1,m)%m
        beta=(P[i]-C[i])*pow(A[i],-1,n)%n
        old.append(lift(crt(alpha%3,3,1,2),6,L))
        incoming.append(lift(crt(alpha,m,1,2),2*m,L))
        outgoing.append(lift(beta,n,L))
        R=crt(alpha,m,beta,n)
        j=lift(R,m*n,L); joint.append(j)
        assert j>=max(old[-1],incoming[-1],outgoing[-1])
        assert (P[i-1]*j-C[i-1])%m==0 and (A[i]*j+C[i]-P[i])%n==0 and j%2==1
    return old,incoming,outgoing,joint


def envelope(h,t,L):
    left=2**sum(t)*prod(2**x*u-1 for x,u in zip(h,L))
    right=prod(3**x*u-1 for x,u in zip(h,L))
    return left<=right,left,right


def main(limit):
    totals=Counter(); example=None
    for k in range(2,limit+1):
        row=Counter()
        for w in necklaces(k):
            a=sum(w)
            if not 0<a<k or 2**k<=3**a: continue
            row['contracting']+=1
            # Independently check exact fixed-point integrality before filtering.
            i=next(i for i,b in enumerate(w) if b and not w[i-1]); wr=w[i:]+w[:i]
            A,B,M=1,0,1
            for b in wr: A=3**b*A; B=3**b*B+b*M; M*=2
            integral=B%(M-A)==0 and B//(M-A)>1
            if integral: row['nontrivial_integer_fixed_points']+=1
            if 2**k*3**a>10**a:
                assert not integral
                continue
            h,t=runs(w); bounds=local_bounds(h,t)
            ok=[envelope(h,t,L)[0] for L in bounds]
            assert not ok[3] or all(ok[:3])
            if integral: assert ok[3], (w,B,M-A)
            if not ok[0]: continue
            row['old']+=1
            for key,yes in zip(('incoming','outgoing','joint'),ok[1:]): row[key]+=yes
            if reduce(gcd,t)==1:
                row['gcd1_old']+=1; row['gcd1_joint']+=ok[3]
                if ok[1] and ok[2] and not ok[3] and example is None:
                    example=(h,t,bounds,[envelope(h,t,L) for L in bounds])
        totals.update(row); print(k,dict(row))
    print('TOTAL',dict(totals));print('joint-only gcd-one example:',example)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--max-length',type=int,default=18);main(p.parse_args().max_length)
