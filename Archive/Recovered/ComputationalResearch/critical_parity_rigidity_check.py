#!/usr/bin/env python3
"""Exact checks for the greedy critical parity schedule; not a Collatz proof."""
import argparse

def shortcut(n):
    return n//2 if n%2 == 0 else (3*n+1)//2

def run(depth):
    # State before the next step: 2^k, 3^a, a, B and the least residue.
    M,A,a,B,r=1,1,0,0,0
    bits=[]
    states=[(M,A,a,B,r)]
    for k in range(depth):
        assert M <= A < 3*M
        assert a*A <= 6*B and 3*B <= a*A
        bit=int(A<2*M)
        # Both lifts have the old parity prefix. Their endpoints differ by A,
        # which is odd, so exactly one lift has the required next parity.
        assert (A*r+B)%M==0
        y=(A*r+B)//M
        if y%2!=bit:
            r+=M
            y+=A
        assert y%2==bit
        bits.append(bit)
        if bit:
            B=3*B+M
            A*=3
            a+=1
        M*=2
        assert 0<=r<M and (A*r+B)%M==0
        assert M <= A < 3*M
        assert a*A <= 6*B and 3*B <= a*A
        states.append((M,A,a,B,r))
    assert all(sum(bits[j:j+2])>=1 for j in range(depth-1))
    assert all(sum(bits[j:j+3])<=2 for j in range(depth-2))
    checks=0
    distinct_prefixes=0
    for k in range(1,depth+1):
        M,A,a,B,r=states[k]
        # Test the canonical positive representative and two further lifts.
        for n in (r or M,r+M,r+2*M):
            x=n
            seen={n}
            distinct=True
            for j in range(k):
                assert x%2==bits[j]
                x=shortcut(x)
                if x in seen:
                    distinct=False
                seen.add(x)
                _,_,aj,_,_=states[j+1]
                assert 6*n+aj<=6*x and x<=3*n+aj
                checks+=1
            assert M*x==A*n+B
            if distinct:
                assert k<=2*n+a
                distinct_prefixes+=1
    print(f'Critical depth: {depth}')
    print(f'Exact window/offset prefix checks: {depth+1}')
    print(f'Positive starting-value prefix tests: {3*depth}')
    print(f'Actual shortcut transition checks: {checks}')
    print(f'Distinct prefix tests: {distinct_prefixes}')
    print('First 60 bits:', ''.join(map(str,bits[:60])))
    print('k, odd count, least nonnegative residue')
    for k in [j for j in (8,16,32,64,128,256,512) if j<=depth]:
        print(k,states[k][2],states[k][4])
    # Explicit supercritical finite prefixes (110)^r, density 2/3.
    for blocks in range(1,65):
        n=8**blocks-5
        x=n
        for j in range(3*blocks):
            assert x%2==(1,1,0)[j%3]
            x=shortcut(x)
            assert x>=n
        assert x==9**blocks-5
    print('Supercritical repeat blocks tested: 1 through 64')
    print('Failed assertions: 0')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--depth',type=int,default=512)
    run(p.parse_args().depth)
