"""Arithmetic Lorentz group, holonomy and conditional GR benchmarks.
Requires sympy, mpmath, scipy. No continuum emergence claimed.
Metric signature -+++; natural units in symbolic curvature calculations.
"""
import sympy as s
import mpmath as mp
from scipy.special import exp1
from math import pi,exp,sqrt
mp.mp.dps=70
eta=s.diag(-1,1,1,1)
D_data=[(3,2,1),(37,73,12),(137,6083073,519712)]
print('Pell boosts: D, rapidity, gamma, v/c')
for D,x,y in D_data:
    assert x*x-D*y*y==1
    B=s.eye(4); B[0,0]=B[3,3]=x; B[0,3]=B[3,0]=y*s.sqrt(D)
    assert B.T*eta*B==eta and B.det()==1
    print(D,mp.nstr(mp.log(x+y*mp.sqrt(D)),15),x,mp.nstr(y*mp.sqrt(D)/x,18))
a=mp.log(2+mp.sqrt(3)); b=mp.log(73+12*mp.sqrt(37))
# Continued fraction convergents p/q to a/b: q*a-p*b -> 0.
x=a/b; p0,p1,q0,q1=0,1,1,0
print('\nNear-identity arithmetic boosts and normalized commutator residuals')
Kx=mp.matrix(4); Kx[0,1]=Kx[1,0]=1
Kz=mp.matrix(4); Kz[0,3]=Kz[3,0]=1
J=Kx*Kz-Kz*Kx
for i in range(24):
    c=int(mp.floor(x)); p=c*p1+p0; q=c*q1+q0
    p0,p1,q0,q1=p1,p,q1,q; x=1/(x-c)
    e=q*a-p*b
    if abs(e)<mp.mpf('.1'):
        H=mp.expm(e*Kx)*mp.expm(e*Kz)*mp.expm(-e*Kx)*mp.expm(-e*Kz)
        err=mp.norm((H-mp.eye(4))/(e*e)-J)
        print(f'p={p} q={q} epsilon={mp.nstr(e,12)} error={mp.nstr(err,10)}')
        assert err<4*abs(e)
assert abs(e)<mp.mpf('.001')
# Symbolic Einstein tensor from metric, not from assumed vacuum equations.
def tensors(metric,coords):
    N=len(coords); inv=metric.inv(); simp=s.simplify
    C=[[[simp(sum(inv[i,l]*(s.diff(metric[l,k],coords[j])+s.diff(metric[l,j],coords[k])-s.diff(metric[j,k],coords[l]))/2 for l in range(N))) for k in range(N)] for j in range(N)] for i in range(N)]
    Ric=s.Matrix(N,N,lambda j,k:simp(sum(s.diff(C[i][j][k],coords[i])-s.diff(C[i][j][i],coords[k])+sum(C[i][i][l]*C[l][j][k]-C[i][k][l]*C[l][j][i] for l in range(N)) for i in range(N))))
    R=simp(s.trace(inv*Ric)); Ein=(Ric-metric*R/2).applyfunc(simp)
    return C,Ric,R,Ein
T,r,th,ph=s.symbols('t r theta phi',real=True); mu,L=s.symbols('mu Lambda',real=True)
f=s.Function('f')(r)
g=s.diag(-f,1/f,r*r,r*r*s.sin(th)**2)
C,Ric,R,G=tensors(g,[T,r,th,ph]); mixed=(g.inv()*G).applyfunc(s.simplify)
assert s.simplify(mixed[0,0]-(r*s.diff(f,r)+f-1)/r**2)==0
assert mixed[0,0]==mixed[1,1]
print('\nSpherical ansatz G^t_t =',mixed[0,0])
sol=1-2*mu/r-L*r*r/3
assert (mixed.subs(f,sol).doit()+L*s.eye(4)).applyfunc(s.simplify)==s.zeros(4)
print('Schwarzschild-de Sitter G^mu_nu + Lambda delta^mu_nu = 0 (symbolic).')
X,Y,Z=s.symbols('x y z',real=True); a=s.Function('a')(T)
g=s.diag(-1,a*a,a*a,a*a); _,_,_,G=tensors(g,[T,X,Y,Z])
assert s.simplify(G[0,0]-3*(s.diff(a,T)/a)**2)==0
assert s.simplify(G[1,1]+2*a*s.diff(a,T,2)+s.diff(a,T)**2)==0
print('Flat FLRW G_00 =',G[0,0],'; G_11 =',G[1,1])
# Previous one-loop matched-sector proper-time coefficient, E_UV=1.
q=.01; xi=1/6
I=sum(exp(-x)-x*exp1(x) for x in [(q*(sqrt(234)-10))**2,(q*(sqrt(234)+10))**2])
Gind=2*pi/((1-4*xi)*I)
print('\nG_ind E_UV^2 =',Gind)
assert abs(Gind-10.6055879306862)<1e-10
# Standard GR phenomenology using measured representative inputs, not predictions of masses or G.
c=299792458.; GM=1.3271244e20; RSun=6.957e8; aM=5.790905e10; ecc=.20563; period=87.9691
arc=180/pi*3600
print('Solar limb deflection (arcsec):',4*GM/(c*c*RSun)*arc)
print('Mercury perihelion (arcsec/Julian century):',6*pi*GM/(aM*(1-ecc*ecc)*c*c)*arc*(36525/period))
print('Scope: standard GR metric ansatz, continuum and EH dynamics assumed; arithmetic group closure and local holonomy are kinematic. No independent c, G, Lambda or proof of emergent manifold.')
print('All implemented assertions passed.')
