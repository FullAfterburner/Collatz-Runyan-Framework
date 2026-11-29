"""Leading Gildener-Weinberg benchmark; not a full RG or pole-mass calculation."""
import math
import sympy as sp
h,s,v,w,L=sp.symbols('h s v w L', positive=True)
V=L*(h*h-v*v*s*s/w**2)**2/4
H=sp.hessian(V,(h,s)).subs({h:v,s:w})
assert sp.simplify(H.det())==0
assert all(sp.simplify(x)==0 for x in H*sp.Matrix([v,w]))
assert sp.simplify(sp.trace(H)-2*L*v*v*(1+v*v/w**2))==0
print('Exact flat-direction Hessian checks passed.')
v=246.22; mh=125.25; mw=80.377; mz=91.1876; mt=172.5
sm=6*mw**4+3*mz**4-12*mt**4
Q=sm+mh**4
print(f'Inputs GeV: v={v}, mh={mh}, mW={mw}, mZ={mz}, mt={mt}; lighter fermions neglected')
print(f'Gauge/top fourth moment {sm:.12g} GeV^4; minimal moment {Q:.12g} GeV^4')
print(f'Extra real scalar threshold {(-Q)**.25:.12g} GeV')
print('w, lambdaH, lambdaHS, lambdaS, doublet fraction heavy, minimal scalon mass^2')
for w in (500.,1000.,3000.,10000.):
 r2=v*v+w*w; p=-mh*mh/(2*r2); l=-p*w*w/v**2; ls=-p*v*v/w**2
 print(w,l,p,ls,w*w/r2,Q/(8*math.pi**2*r2))
print('Extended model: one Z2-odd real X with mX^2=lambdaXS*w^2, w=1000 GeV')
w=1000.; r=math.hypot(v,w); p=-mh**2/(2*r*r); l=-p*w*w/v**2; ls=-p*v*v/w**2
for mx in (300.,350.,400.,500.,700.):
 q=Q+mx**4; B=q/(64*math.pi**2*r**4); ms2=8*B*r*r
 print(f'mX={mx:.1f} lambdaXS={mx**2/w**2:.6g} B={B:.9g} scalon_m2={ms2:.9g} scalon_m={math.sqrt(ms2) if ms2>0 else float("nan"):.9g} Vmin={-B*r**4/2:.9g}')
# Alternative identify observed 125 GeV state with radiatively lifted scalon.
for w in (0.,100.,1000.):
 r=math.hypot(v,w); heavy=(8*math.pi**2*r*r*mh**2-sm)**.25
 print(f'125 GeV scalon branch w={w}: orthogonal scalar={heavy:.9g} GeV, doublet fraction={v*v/r**2:.9g}')
# Example matched arithmetic fields (4 reals vs one Dirac per eigenmode)
y=.01; M=y*1000; a=M*(math.sqrt(234)-10); b=M*(math.sqrt(234)+10)
assert abs(a*b-134*M*M)<1e-8
print(f'Illustrative y={y}, w=1000: matched masses {a:.12g}, {b:.12g} GeV; fourth moments cancel exactly')
# One-loop GW vacuum relative to origin, with no additive vacuum term.
mx=500.; q=Q+mx**4; ms2=q/(8*math.pi**2*r*r) # r reset below
r=math.hypot(v,1000.); ms2=q/(8*math.pi**2*r*r)
Vmin=-q/(128*math.pi**2)
assert math.isclose(Vmin,-ms2*r*r/16)
print(f'500 GeV X example: vacuum magnitude/dark energy (2.6e-47 GeV^4)={abs(Vmin)/2.6e-47:.12g}')
# Proper-time induced gravity at conformal coupling, using previously chosen M/EUV=.01.
from scipy.special import exp1
xi=1/6; ratio=.01
I=sum(math.exp(-z*z)-z*z*exp1(z*z) for z in (ratio*(math.sqrt(234)-10),ratio*(math.sqrt(234)+10)))
Gdim=2*math.pi/((1-4*xi)*I)
print(f'Induced gravity G*EUV^2={Gdim:.12g} (matched sectors only); if EUV=w and w=1000 GeV, G={Gdim/1e6:.12g} GeV^-2')
print(f'Cutoff needed for observed G~6.708e-39 GeV^-2: {math.sqrt(Gdim/6.708e-39):.12g} GeV (matching, not prediction)')
