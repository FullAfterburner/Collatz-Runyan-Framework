"""Exact arithmetic: rotation and two-position swap certificates.
Finite experiment, not a proof of universal cycle exclusion.
"""
from itertools import product
from math import gcd

def affine(w):
    A,M,B=1,1,0
    for bit in w:
        B=(3 if bit else 1)*B+bit*M
        A*=3 if bit else 1
        M*=2
    return A,M,B

def rotations(w):
    return [w[i:]+w[:i] for i in range(len(w))]

def main(limit=16):
    print('k primitive_contracting direct_integer two_position_excluded unexcluded_by_two_position')
    totals=[0]*4
    checks=0
    for k in range(2,limit+1):
        stats=[0]*4
        for w in product((0,1),repeat=k):
            if not w[0] or not (0<sum(w)<k): continue
            A,M,B=affine(w)
            D=M-A
            if D<=0: continue
            rs=rotations(w)
            if w!=max(rs) or len(set(rs))!=k: continue
            stats[0]+=1
            bs=[affine(v)[2] for v in rs]
            for i,bit in enumerate(w):
                assert 2*bs[(i+1)%k]==(3 if bit else 1)*bs[i]+bit*D
                assert gcd(D,bs[i])==gcd(D,B)
            if B%D==0: stats[1]+=1
            excluded=False
            for s in range(1,k):
                v=rs[s]
                diff=[i for i in range(k) if w[i]!=v[i]]
                # Any pair of rotations can be rotated to compare w with v.
                if len(diff)!=2: continue
                # Rotate both to put the first mismatch at position zero.
                # The middle block can be arbitrary.
                i,j=diff
                U=w[i+1:j]
                AU,MU,BU=affine(U)
                H=2*MU-AU+4*BU
                factor=2**i*3**sum(w[j+1:])
                assert abs(B-bs[s])==factor*H
                assert H>0
                assert (D!=0 and (B-bs[s])%D==0)==(H%D==0)
                checks+=1
                if H%D: excluded=True
            if excluded:
                assert B%D!=0
                stats[2]+=1
            else: stats[3]+=1
        print(k,*stats)
        totals=[a+b for a,b in zip(totals,stats)]
    print('TOTAL',*totals)
    print('Two-position identity checks:',checks)

if __name__=='__main__': main()
