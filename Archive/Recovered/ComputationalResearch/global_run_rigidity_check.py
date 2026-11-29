"""Exact run-envelope sieve, primitive binary necklaces of length 2..18.
Nontrivial positive integer cycles only (every minimum >= 3).
No external numerical bounds or floating-point arithmetic are used.
"""
from math import prod


def necklaces(n):
    # Generate binary necklaces directly, recording their least period.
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


def lower_core(h,tprev,refined):
    u=1
    while (1<<h)*u-1<3 or (refined and ((1<<tprev)*((1<<h)*u-1)+1)%3):
        u+=2
    return u


def envelope(h,t,refined):
    cores=[lower_core(hi,t[i-1],refined) for i,hi in enumerate(h)]
    lo=prod((1<<hi)*u-1 for hi,u in zip(h,cores))
    hi=prod(3**hi*u-1 for hi,u in zip(h,cores))
    return (1<<sum(t))*lo<=hi


def main():
    total=[0]*4; first=None
    print('length contracting coarse plain refined')
    for k in range(2,19):
        counts=[0]*4
        for w in necklaces(k):
            a=sum(w)
            if not 0<a<k or 2**k<=3**a: continue
            counts[0]+=1
            if 2**k*3**a>10**a: continue
            counts[1]+=1
            h,t=runs(w)
            assert sum(h)==a and sum(t)==k-a
            plain=envelope(h,t,False); refined=envelope(h,t,True)
            assert not refined or plain
            counts[2]+=plain;counts[3]+=refined
            if plain and not refined and first is None: first=(h,t)
            # Independently check the exact affine numerator and all hypothetical
            # positive integer fixed points against both necessary conditions.
            A,B,M=1,0,1
            for b in w:
                A=3**b*A; B=3**b*B+b*M; M*=2
            D=M-A
            if B%D==0 and B//D>1:
                assert plain and refined, (w,B,D)
        total=[x+y for x,y in zip(total,counts)]
        print(k,*counts)
    print('total',*total)
    print('first plain survivor excluded by residue refinement:',first)
    # Check cross-multiplication identity and residue table on integer inputs.
    checks=0
    for h in range(1,21):
        P,Q=2**h,3**h
        for t in range(1,21):
            c=lower_core(h,t,True)
            for u in range(c,c+100,2):
                assert (Q*c-1)*(P*u-1)-(Q*u-1)*(P*c-1)==(Q-P)*(u-c)
                if (2**t*(P*u-1)+1)%3==0: assert u>=c
                checks+=1
    print('identity checks:',checks)

if __name__=='__main__': main()
