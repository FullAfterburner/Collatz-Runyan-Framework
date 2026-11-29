"""Pell lattice modular consistency experiment. Requires numpy."""
import numpy as np

def theta(D,tau,N=16):
    k=np.arange(-N,N+1)
    a=np.arange(2)[:,None]/2
    b=np.arange(2*D)[:,None]/(2*D)
    left=np.exp(2j*np.pi*tau*(k+a)**2).sum(axis=1)
    right=np.exp(-2j*np.pi*tau.conjugate()*D*(k+b)**2).sum(axis=1)
    return np.outer(left,right).ravel()

def eta_abs(tau,N=100):
    q=np.exp(2j*np.pi*tau)
    return abs(np.exp(2j*np.pi*tau/24)*np.prod(1-q**np.arange(1,N+1)))

def run(D):
    a,b=np.indices((2,2*D)).reshape(2,-1)
    S=np.exp(-2j*np.pi*(np.outer(a,a)/2-np.outer(b,b)/(2*D)))/np.sqrt(4*D)
    t=np.exp(2j*np.pi*(a*a/4-b*b/(4*D)))
    ST=S*t
    C=np.eye(4*D)[((-a)%2)*(2*D)+(-b)%(2*D)]
    err=lambda x: np.max(np.abs(x))
    print(f'D={D}, sectors={4*D}, S^2-C={err(S@S-C):.3e}, (ST)^3-C={err(ST@ST@ST-C):.3e}, unitarity={err(S@S.conj().T-np.eye(4*D)):.3e}')
    tau=.23+1.17j
    # Signature (1,1): theta transforms with absolute weight |tau|.
    print('theta S error',err(theta(D,-1/tau)-abs(tau)*S@theta(D,tau)), 'theta T error',err(theta(D,tau+1)-t*theta(D,tau)))
    # Pair equal residues a,b in left and right? The sum of squared
    # normalized characters is invariant but represents a doubled system.
    def Z(z): return np.sum(np.abs(theta(D,z)/eta_abs(z)**2)**2)
    print('doubled partition Z, S(Z), T(Z):',Z(tau),Z(-1/tau),Z(tau+1))
    print('Pell-sector examples:',[(x,y) for y in range(1,100) for x in range(1,2000) if x*x-D*y*y==6][:5])
if __name__=='__main__':
    print('Pell checks:',73**2-37*12**2,6083073**2-137*519712**2)
    for D in (3,37,137): run(D)
