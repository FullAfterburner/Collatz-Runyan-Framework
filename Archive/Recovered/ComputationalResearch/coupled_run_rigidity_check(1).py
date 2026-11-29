"""Exact coupled-core sieve for primitive contracting shortcut parity necklaces.
Python 3, standard library only.  No floating point or external cycle bounds.
Tests individual fixed patterns, not all Collatz cycles.
"""
from collections import Counter
from math import prod


def necklaces(n):
    a = [0]*(n+1)
    def gen(t,p):
        if t > n:
            if p == n:
                yield tuple(a[1:])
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


def lower_core(h,tprev,refined=True):
    u=1
    while (1<<h)*u-1<3 or (refined and ((1<<tprev)*((1<<h)*u-1)+1)%3):
        u+=2
    return u


def envelope(h,t,L):
    return (1<<sum(t))*prod((1<<hi)*u-1 for hi,u in zip(h,L)) <= prod(3**hi*u-1 for hi,u in zip(h,L))


def ceildiv(a,b):
    assert b>0
    return -((-a)//b)


def coefficients(h,t):
    r=len(h)
    return [(3**h[i],2**(t[i]+h[(i+1)%r]),2**t[i]-1) for i in range(r)]


def update(L,base,edges,backward=True):
    r=len(L); nextL=L.copy()
    for i,(A,P,C) in enumerate(edges):
        j=(i+1)%r
        nextL[j]=max(nextL[j],ceildiv(A*L[i]+C,P))
        if backward:
            nextL[i]=max(nextL[i],ceildiv(P*L[j]-C,A))
    return [c+6*ceildiv(v-c,6) for c,v in zip(base,nextL)]


def solve(h,t,backward=True,limit=1000):
    base=[lower_core(hi,t[i-1]) for i,hi in enumerate(h)]
    L=base.copy(); edges=coefficients(h,t)
    for n in range(1,limit+1):
        new=update(L,base,edges,backward)
        assert all(x<=y for x,y in zip(L,new))
        if not envelope(h,t,new): return 'excluded',n,L,new
        if new==L:
            if backward:
                assert all(P*L[(i+1)%len(L)]==A*L[i]+C for i,(A,P,C) in enumerate(edges))
            return 'stable',n,L,new
        L=new
    return 'limit',limit,L,L


def numerator(w):
    A,B,M=1,0,1
    for b in w:
        A=3**b*A; B=3**b*B+b*M; M*=2
    return B,M-A


def main(max_length=18):
    totals=Counter(); rounds=Counter(); forward=Counter(); example=None
    for k in range(2,max_length+1):
        counts=Counter()
        for w in necklaces(k):
            a=sum(w)
            if not 0<a<k or 2**k<=3**a: continue
            counts['contracting']+=1
            if 2**k*3**a>10**a: continue
            counts['coarse']+=1
            h,t=runs(w)
            if not envelope(h,t,[lower_core(hi,t[i-1],False) for i,hi in enumerate(h)]): continue
            counts['plain']+=1
            if not envelope(h,t,[lower_core(hi,t[i-1]) for i,hi in enumerate(h)]): continue
            counts['refined']+=1
            B,D=numerator(w)
            if B%D==0 and B//D>1: counts['integer_cycle']+=1
            result,n,L,new=solve(h,t)
            counts[result]+=1; rounds[n]+=1
            assert result!='excluded' or B%D!=0 or B//D<=1
            f,fn,_,_=solve(h,t,False); forward[f]+=1
            if example is None and result=='excluded': example=(h,t,L,new,n)
        totals.update(counts)
    print('totals',dict(totals))
    print('bidirectional rounds',dict(sorted(rounds.items())))
    print('forward-only outcomes',dict(forward))
    print('first exclusion (h,t,old,new,round)',example)
    # Demonstrate a forward-only fixed point that is not an exact solution, if any.
    print('All checks passed.')

if __name__=='__main__':
    import sys
    main(int(sys.argv[1]) if len(sys.argv)>1 else 18)
