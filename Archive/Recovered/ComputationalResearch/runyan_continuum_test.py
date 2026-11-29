"""Fixed-size ordered refinement forests and simplex dual-graph diffusion."""
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path
from scipy.stats import linregress
from math import pi,acos,sqrt,comb
from pathlib import Path
import json
OUT=Path(__file__).resolve().parent

def forest(k,rng):
    w=np.r_[np.ones(k,int),np.zeros(4*k+6,int)]; rng.shuffle(w)
    S=np.r_[0,np.cumsum(5*w-1)]
    p=np.r_[np.inf,np.minimum.accumulate(S[:-2])]
    s=np.r_[np.minimum.accumulate(S[-2:0:-1])[::-1],np.inf]
    valid=np.flatnonzero((S[:-1]<p)&(s>S[:-1]-6)); assert len(valid)==6
    w=np.roll(w,-rng.choice(valid)); assert min(6+np.cumsum(5*w-1)[:-1])>0
    return w

def dual(w):
    k=int(w.sum()); nbr=np.full((6+5*k,5),-1,int)
    for i in range(6): nbr[i]=[j for j in range(6) if j!=i]
    stack=list(range(5,-1,-1)); leaves=[]; nxt=6
    for internal in w:
        x=stack.pop()
        if not internal: leaves.append(x); continue
        ch=np.arange(nxt,nxt+5); nxt+=5; old=nbr[x].copy()
        for i,c in enumerate(ch):
            nbr[c]=ch; nbr[c,i]=old[i]
            port=np.flatnonzero(nbr[old[i]]==x); assert len(port)==1
            nbr[old[i],port[0]]=c
        stack.extend(ch[::-1])
    assert not stack and nxt==len(nbr)
    idx=np.full(len(nbr),-1); idx[leaves]=np.arange(len(leaves)); adj=idx[nbr[leaves]]; N=len(leaves)
    assert N==6+4*k and adj.min()>=0
    A=csr_matrix((np.ones(5*N),(np.repeat(np.arange(N),5),adj.ravel())),shape=(N,N))
    assert (A!=A.T).nnz==0 and A.diagonal().sum()==0 and np.all(A.sum(1).A1==5)
    return A

def diffusion(A,rng,steps):
    # E[||P^s z||^2]/N = tr(P^(2s))/N, P=(I+A/5)/2, Rademacher probes.
    Z=rng.choice([-1.,1.],size=(A.shape[0],8)); out=[]
    for s in range(1,max(steps)+1):
        Z=.5*Z+.1*(A@Z)
        if s in steps: out.append(float(np.mean(Z*Z)))
    return out

def fit(x,y): return linregress(np.log(x),np.log(y)).slope

def main():
    rng=np.random.default_rng(20261124)
    import itertools
    for k in (1,2):
        count=0
        for loc in itertools.combinations(range(5*k+6),k):
            w=np.zeros(5*k+6,int); w[list(loc)]=1
            if min(6+np.cumsum(5*w-1)[:-1])>0: count+=1; dual(w)
        assert count==6*comb(5*k+6,k)//(5*k+6)
    steps=np.array([2,4,8,16,32,64,128,256]); ks=[64,256,1024,4096,8192]; reps=12; rows=[]
    for k in ks:
        for i in range(reps):
            A=dual(forest(k,rng)); N=A.shape[0]
            dist=shortest_path(A,directed=False,indices=rng.choice(N,12,replace=False),unweighted=True)
            assert np.isfinite(dist).all()
            row={'k':k,'N':N,'sample':i,'mean_distance':float(dist.sum()/(12*(N-1)))}
            if k>=4096 and i<4: row['return']=diffusion(A,rng,steps)
            rows.append(row)
        print('finished',k,flush=True)
    means=np.array([np.mean([r['mean_distance'] for r in rows if r['k']==k]) for k in ks]); Ns=4*np.array(ks)+6
    slope=fit(Ns[-3:],means[-3:]); boots=[]
    for _ in range(1000):
        m=[np.mean(rng.choice([r['mean_distance'] for r in rows if r['k']==k],reps)) for k in ks[-3:]]
        boots.append(fit(Ns[-3:],m))
    lo,hi=np.percentile(boots,[2.5,97.5]); print('N, mean distance:',list(zip(Ns,means)))
    print('last 3 slope',slope,'bootstrap 95%',lo,hi,'effective dH',1/slope,'CI',1/hi,1/lo)
    print('all 5 slope',fit(Ns,means))
    result={'sizes':Ns.tolist(),'mean_distances':means.tolist(),'slope_last3':slope,'slope_ci':[lo,hi],'dH_eff':1/slope,'diffusion_steps':(2*steps).tolist(),'rows':rows}
    for k in ks[-2:]:
        avg=np.mean([r['return'] for r in rows if r['k']==k and 'return'in r],0)
        ds=-2*np.diff(np.log(avg))/np.diff(np.log(2*steps)); print('N',4*k+6,'P',avg,'local ds',ds)
        print('fit ds steps 32..256:',-2*fit(2*steps[3:7],avg[3:7]))
    curvature=2*(sqrt(3)/4)*(20*pi-40*acos(.25))/(4*sqrt(5)/96)
    print('dimensionless mean Regge scalar curvature large volume',curvature)
    result['curvature_a2_limit']=curvature
    (OUT/'runyan_continuum_test_data.json').write_text(json.dumps(result,indent=2))
if __name__=='__main__': main()
