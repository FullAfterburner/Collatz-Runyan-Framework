"""Exact integer common-offset sieve for primitive contracting parity words.
No external computational bounds. Nontrivial cycles require minima >= 3.
"""
from math import gcd, prod
from functools import reduce
from collections import Counter


def necklaces(n):
    a = [0]*(n+1)
    def gen(t,p):
        if t > n:
            if p == n: yield tuple(a[1:])
        else:
            a[t] = a[t-p]
            yield from gen(t+1,p)
            for j in range(a[t-p]+1,2):
                a[t] = j
                yield from gen(t+1,t)
    yield from gen(1,1)


def runs(w):
    i = next(i for i,b in enumerate(w) if b and not w[i-1])
    w = w[i:]+w[:i]
    h,t=[],[]
    j=0
    while j<len(w):
        start=j
        while j<len(w) and w[j]: j+=1
        h.append(j-start); start=j
        while j<len(w) and not w[j]: j+=1
        t.append(j-start)
    return h,t


def lower_core(h,tprev,q=1):
    # q is odd. When 3 divides q, the congruence requires residue zero.
    u=q
    for _ in range(4):
        if (1<<h)*u-1>=3 and ((1<<tprev)*((1<<h)*u-1)+1)%3==0:
            return u
        u+=2*q
    raise AssertionError((h,tprev,q))


def envelope(h,t,q=1):
    c=[lower_core(hi,t[i-1],q) for i,hi in enumerate(h)]
    return (1<<sum(t))*prod((1<<hi)*u-1 for hi,u in zip(h,c)) <= prod(3**hi*u-1 for hi,u in zip(h,c))


def numerators(h,t):
    a=[3**hi for hi in h]; p=[2**(ti+h[(i+1)%len(h)]) for i,ti in enumerate(t)]; c=[2**ti-1 for ti in t]
    D=prod(p)-prod(a)
    M=1; B=0
    for Ai,Pi,Ci in zip(a,p,c):
        B=Ai*B+M*Ci; M*=Pi
    N=[B]
    for Ai,Pi,Ci in zip(a,p,c):
        z=Ai*N[-1]+D*Ci
        assert z%Pi==0
        N.append(z//Pi)
    assert N[-1]==B
    return D,N[:-1],c


def main(max_length=18):
    total=Counter(); first=None
    for k in range(2,max_length+1):
        row=Counter()
        for w in necklaces(k):
            a=sum(w)
            if not 0<a<k or 2**k<=3**a: continue
            row['contracting']+=1
            h,t=runs(w)
            D,N,c=numerators(h,t)
            Q=reduce(gcd,c)
            assert Q==2**reduce(gcd,t)-1
            assert all(n%Q==0 for n in N)
            G=reduce(gcd,N)
            assert (D*Q)%G==0
            row['exact_identity_checks']+=1
            q=Q//gcd(Q,D)
            if all(n%D==0 for n in N):
                U=[n//D for n in N]; GU=reduce(gcd,U)
                assert Q%GU==0 and GU%q==0
                assert (gcd(Q,D)!=1 or GU==Q)
            if 2**k*3**a>10**a: continue
            if not envelope(h,t): continue
            row['old_survivors']+=1
            if q>1: row['nonunit_common_lower']+=1
            if envelope(h,t,q): row['new_survivors']+=1
            else:
                row['additional_exclusions']+=1
                if first is None: first=(h,t,D,Q,q)
        total.update(row)
        print(k, dict(row))
    print('total',dict(total));print('first additional exclusion',first)

def example():
    h,t=(3,3,9),(3,3,3)
    D,N,c=numerators(h,t)
    Q=reduce(gcd,c); q=Q//gcd(Q,D)
    assert (D,Q,q)==(2428309,7,7)
    assert envelope(h,t) and not envelope(h,t,q)
    print('length-24 strict refinement example:',h,t,D,Q,q)
    for u in (1,7):
        lhs=2**sum(t)*prod(2**hi*u-1 for hi in h)
        rhs=prod(3**hi*u-1 for hi in h)
        print('core',u,'LHS',lhs,'RHS',rhs)

if __name__=='__main__':
    main()
    example()
