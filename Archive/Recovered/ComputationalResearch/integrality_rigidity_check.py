"""Exact finite experiment for two-sided Collatz integrality certificates.
Enumerates primitive cyclic gap classes with 2 <= a, sum(gaps) <= 16,
3**a < 2**k <= 4**a. No floating point or external packages.
This is a finite sieve, not a proof of the conjecture.
"""
from functools import lru_cache
from collections import Counter
from math import gcd


def compositions(n, a):
    if a == 1:
        yield (n,)
    else:
        for g in range(1, n-a+2):
            for tail in compositions(n-g, a-1):
                yield (g,) + tail


def rotations(gs):
    return [gs[i:] + gs[:i] for i in range(len(gs))]


@lru_cache(None)
def affine(gs):
    A, M, B = 1, 1, 0
    for g in gs:
        A, M, B = 3*A, M << g, 3*B+M
    return A, M, B


def crt_residues(past, future):
    A, M, B = affine(past)
    C, N, E = affine(future)
    # Incoming block: M*x = A*u + B.
    r3 = B*pow(M,-1,A) % A
    # Outgoing block: N*v = C*x + E, with v odd.
    L = 2*N
    r2 = (N-E)*pow(C,-1,L) % L
    assert gcd(A,L)==1
    R = (r2 + L*((r3-r2)*pow(L,-1,A) % A)) % (A*L)
    assert R % A == r3 and R % L == r2
    return r3, A, r2, L, R, A*L


def least_at_least(r, modulus, lower):
    return lower + (r-lower)%modulus


@lru_cache(None)
def minimum_upper(k,a):
    """Largest nonnegative integer m satisfying the cycle product bound."""
    def ok(m):
        return (1 << k)*m**a <= (3*m+1)**a
    lo,hi=0,1
    while ok(hi):
        lo,hi=hi,2*hi
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid): lo=mid
        else: hi=mid
    assert ok(lo) and not ok(lo+1)
    return lo


def main():
    counts=Counter(); example=None; strongest=None
    for k in range(2,17):
        for a in range(2,k+1):
            if not 3**a < 2**k <= 4**a: continue
            U=minimum_upper(k,a)
            for gs in compositions(k,a):
                rots=rotations(gs)
                if gs != min(rots) or len(set(rots))!=a: continue
                counts['classes']+=1
                A,M,B=affine(gs); D=M-A
                integer=B%D==0
                counts['integer']+=integer
                # Minimum > 1 in a nontrivial cycle; its outgoing gap is 1,
                # incoming gap >=2. These are necessary, not sufficient.
                eligible=[g for g in rots if g[0]==1 and g[-1]>=2]
                if U<3 or not eligible: continue
                counts['baseline_survivors']+=1
                for d in (1,2,3):
                    h=min(d,a)
                    survivors=[False,False,False]
                    details=[]
                    for rot in eligible:
                        r3,Q,r2,L,R,P=crt_residues(rot[-h:],rot[:h])
                        values=(least_at_least(r3,Q,3),least_at_least(r2,L,3),least_at_least(R,P,3))
                        details.append((rot,values))
                        for j,v in enumerate(values): survivors[j] |= v<=U
                    for j,name in enumerate(('backward','forward','joint')):
                        counts[f'{name}_{d}_survivors']+=survivors[j]
                    if integer: assert all(survivors)
                    if d==1 and survivors[0] and survivors[1] and not survivors[2] and example is None:
                        example=(gs,k,a,U,details)
                    if d==3 and survivors[2] and strongest is None:
                        strongest=(gs,k,a,U,details)
    print(dict(counts))
    print('Joint-only exclusion example:',example)
    print('Depth-three survivor example:',strongest)

if __name__=='__main__': main()
