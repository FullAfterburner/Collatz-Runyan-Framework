"""Independent facet enumeration and a flat 4D diffusion control."""
import numpy as np
from itertools import combinations
from collections import defaultdict
from scipy.sparse import csr_matrix
from scipy.stats import linregress
from runyan_continuum_test import forest,dual

def facet_dual(w):
    stack=[tuple(j for j in range(6) if j!=i) for i in range(5,-1,-1)]
    leaves=[]; new=6
    for b in w:
        simplex=stack.pop()
        if b:
            children=[simplex[:i]+(new,)+simplex[i+1:] for i in range(5)]
            stack.extend(children[::-1]); new+=1
        else: leaves.append(simplex)
    facets=defaultdict(list)
    for i,s in enumerate(leaves):
        for f in combinations(sorted(s),4): facets[f].append(i)
    edges=[]
    for v in facets.values():
        assert len(v)==2
        edges.extend([(v[0],v[1]),(v[1],v[0])])
    a,b=np.array(edges).T
    return csr_matrix((np.ones(len(a)),(a,b)),shape=(len(leaves),len(leaves)))
rng=np.random.default_rng(29)
for k in [1,2,8,64,256]:
    for _ in range(5):
        w=forest(k,rng); assert (facet_dual(w)!=dual(w)).nnz==0
print('Independent vertex/facet enumeration agrees for all 25 control forests.')
# Exact Fourier eigenvalues of P=(I+A/8)/2 on a periodic four-dimensional lattice.
L=48; c=np.cos(2*np.pi*np.arange(L)/L)
p=.5+(c[:,None,None,None]+c[None,:,None,None]+c[None,None,:,None]+c[None,None,None,:])/8
steps=np.array([4,8,16,32,64,128,256,512]); ret=np.array([np.mean(p**int(t)) for t in steps]); del p
print('4D periodic lattice L=48, steps:',steps)
print('return probabilities:',ret)
print('local ds:',-2*np.diff(np.log(ret))/np.diff(np.log(steps)))
print('fit ds 32..256:',-2*linregress(np.log(steps[3:7]),np.log(ret[3:7])).slope)
