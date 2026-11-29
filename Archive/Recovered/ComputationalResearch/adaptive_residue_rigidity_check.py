"""Exact experiment and fixed-depth counterexamples for the two-sided sieve.
No external packages. The candidates are gap words, not actual integer cycles.
"""
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def affine(gs):
    A,M,B=1,1,0
    for g in gs:
        A,M,B=3*A,M<<g,3*B+M
    return A,M,B

def compositions(k,a):
    if a==1:
        yield (k,)
    else:
        for g in range(1,k-a+2):
            for tail in compositions(k-g,a-1):
                yield (g,)+tail

@lru_cache(None)
def upper(k,a):
    M=1<<k
    def ok(x): return M*x**a <= (3*x+1)**a
    lo,hi=0,1
    while ok(hi): lo,hi=hi,hi*2
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid): lo=mid
        else: hi=mid
    return lo

def least_joint(past,future,L=3):
    A,M,B=affine(past)
    C,N,E=affine(future)
    Q=2*N
    r3=B*pow(M,-1,A)%A
    r2=(N-E)*pow(C,-1,Q)%Q
    R=(r2+Q*((r3-r2)*pow(Q,-1,A)%A))%(A*Q)
    return L+(R-L)%(A*Q)

def finite_sieve():
    count=Counter(); last=[]
    for k in range(2,17):
        for a in range(2,k+1):
            if not 3**a<2**k<=4**a: continue
            U=upper(k,a)
            for gs in compositions(k,a):
                rots=[gs[i:]+gs[:i] for i in range(a)]
                if len(set(rots))!=a or gs!=min(rots): continue
                count['classes']+=1
                A,M,B=affine(gs)
                assert B%(M-A)!=0, 'Unexpected integer fixed point'
                eligible=[w for w in rots if w[0]==1 and w[-1]>=2]
                if U<3 or not eligible: continue
                count[0]+=1
                survived=True
                for d in range(1,9):
                    h=min(d,a)
                    ok=any(least_joint(w[-h:],w[:h])<=U for w in eligible)
                    assert survived or not ok, 'Nested constraints must not revive a candidate'
                    count[d]+=ok
                    survived=ok
                if survived: last.append(gs)
    print('Primitive classes:',count['classes'])
    print('Survivors by depth:',[count[d] for d in range(9)])
    print('Remaining at depth 8:',last)

def fixed_depth_examples():
    print('d, R, a, k, b, c')
    for d in range(1,6):
        R=least_joint((2,)*d,(1,)*d)
        assert R>1 and R%3**d==1 and (R+1)%2**(d+1)==0
        # Verify local chains, including exact divisibility and oddness.
        x=R
        for _ in range(d):
            x,rem=divmod(4*x-1,3)
            assert rem==0 and x%2==1 and x>R
        x=R
        for _ in range(d):
            x,rem=divmod(3*x+1,2)
            assert rem==0 and x%2==1 and x>R
        a=9*R
        A=3**a
        k=A.bit_length()+1
        b,c=2*a-k,k-a
        M=1<<k
        assert b>=d and c>=d and 2*A<M<4*A
        # R passes the necessary product bound; a itself fails it.
        assert M*R**a <= (3*R+1)**a
        assert M*a**a > (3*a+1)**a
        # Full outgoing run forces x >= 2**(b+1)-1 > a.
        assert (1<<(b+1))-1>a
        print(d,R,a,k,b,c)

if __name__=='__main__':
    finite_sieve()
    fixed_depth_examples()
