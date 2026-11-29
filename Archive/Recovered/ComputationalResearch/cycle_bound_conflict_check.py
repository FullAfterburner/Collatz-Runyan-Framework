"""Exact finite checks for the full-denominator split obstruction.
The analytic tail uses the external Rhin/Simons-de Weger bound.
No assertion here proves the external logarithmic inequality.
"""
from itertools import combinations

N = 1024
C = 4096


def affine(gaps):
    A, M, B = 1, 1, 0
    for g in gaps:
        assert g >= 1
        A, M, B = 3*A, 2**g*M, 3*B+M
        assert 0 < B
    a = len(gaps)
    assert 2**a*B <= M*(3**a-2**a)
    return A, M, B


def main():
    # Base and monotonic ratio for all a >= N:
    # C^2 a^28 (2/3)^a < 1.
    assert C*C*N**28*2**N < 3**N
    assert 2*(N+1)**28 < 3*N**28
    print('Analytic tail integer base and ratio checks: PASS')
    survivors = []
    tested = 0
    for a in range(2,N):
        A = 3**a
        # All possible k for a positive integer cycle satisfy k <= 2a.
        for k in range(A.bit_length(),2*a+1):
            M=2**k
            D=M-A
            tested += 1
            if D*D*2**a <= M*A:
                survivors.append((a,k,D))
    assert survivors == [(3,5,5),(5,8,13)], survivors
    print('Finite exponent pairs checked:',tested)
    print('Survivors (a,k,D):', survivors)
    splits = words = 0
    for a,k,D in survivors:
        for cuts in combinations(range(1,k),a-1):
            gaps=tuple(y-x for x,y in zip((0,)+cuts,cuts+(k,)))
            words+=1
            A,M,B=affine(gaps)
            assert M-A == D
            for l in range(1,a):
                A1,M1,B1=affine(gaps[:l])
                A2,M2,B2=affine(gaps[l:])
                assert B==A2*B1+M1*B2
                assert B1*B2*2**a <= M*A
                assert B1%D or B2%D, (gaps,l,B1,B2)
                splits+=1
    print('Gap sequences checked:',words)
    print('Proper splits checked:',splits)
    print('Surviving full-denominator splits: 0')
    print('All exact finite checks passed; logarithmic bound remains an external input.')

if __name__=='__main__':
    main()
