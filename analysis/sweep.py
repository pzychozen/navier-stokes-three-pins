"""A continuously shrinking, precessing rigid three-pin observer. No time solver.

The dynamic control is an exact periodic solution. The paired snapshot tests are
whole-space initial data. Use --write only to replace the numerical reference.
"""
from pathlib import Path
from math import pi, sqrt
import csv
import argparse
import numpy as np
import sympy as sp

Q = 0.84
TILT = np.arcsin(2/sqrt(15))
NU = .1


def symbolic():
    # Both cross moments vanish after angular integration. Divide the integrals
    # by Gamma(7/2+j)/4^(7/2+j), j=0,1.
    s = sp.symbols('s')
    p = 1 - 16*s/7 + 64*s**2/63
    for j in [0, 1]:
        a = sp.Rational(7, 2) + j
        assert sum(coef*sp.rf(a, k)/4**k
                   for (k,), coef in sp.Poly(p, s).terms()) == 0
    # Derive the spin-diffusion weights on an arbitrary cubic velocity jet.
    # Test all horizontal component monomials. The vertical component has zero
    # weight on either side. The 6 equally spaced angles work at any origin.
    x,y,z = sp.symbols('x y z')
    coords = [x,y,z]
    zero = dict.fromkeys(coords, 0)
    total = 0
    for comp in (0,1):
        for i in range(4):
            for j in range(4-i):
                for k in range(4-i-j):
                    f = x**i*y**j*z**k
                    omega = (-f.diff(y) if comp == 0 else f.diff(x))/2
                    lap = sum(omega.diff(t, 2) for t in coords)
                    def avg(h):
                        values = []
                        for m in range(6):
                            c,b = sp.cos(m*sp.pi/3),sp.sin(m*sp.pi/3)
                            amp = -b if comp == 0 else c
                            pt = [h*c,h*b,h*sp.Rational(1,2)]
                            a1 = f.subs(dict(zip(coords,pt)))
                            a2 = f.subs(dict(zip(coords,[-v for v in pt])))
                            values.append(amp*(a1-a2)/(2*h))
                        return sum(values)/6
                    a,b = avg(1),avg(sp.Rational(1,2))
                    assert (4*b-a)/3 == omega.subs(zero)
                    assert 8*(a-b)*4/3 == lap.subs(zero)
                    total += 1
    print('Exact cubic monomial tests:',total,'and both whole-space moment cancellations')


def frame(turn, beta=TILT, phase=0.):
    """A, B, C are actual unit directions, 120 degrees apart. Shape (...,3,3)."""
    a = 2*pi*turn + phase
    x,y = np.cos(a),np.sin(a)
    h = np.stack((x,y,0*x),-1)
    v = np.stack((-y*np.cos(beta),x*np.cos(beta),np.sin(beta)+0*x),-1)
    return np.stack((h,-.5*h+sqrt(.75)*v,-.5*h-sqrt(.75)*v),-2)


def velocity(name, pos, t):
    x,y,z = np.moveaxis(pos,-1,0)
    if name == 'shear':
        # u=(0,2 sin x cos(2z) exp(-5 nu t),0). p constant.
        return np.stack((x*0, 2*np.sin(x)*np.cos(2*z)*np.exp(-5*NU*t), x*0),-1)
    s = x*x+y*y+z*z
    e = np.exp(-s)
    if name.startswith('plane'):
        d = 5*z*z*(1-16*s/7+64*s*s/63)*e**3
    elif name.startswith('shell'):
        a,b = -222867752118994416/206833077323150545,50557812962716608/206833077323150545
        d = s*(1-s)**2*(1-s/Q**2)**2*(1+a*s+b*s*s)*e**3
    else:
        raise KeyError(name)
    w = e + (d if name.endswith('+') else -d)
    radial = -.5*(1-2*z*z)*e
    return np.stack((radial*x-w*y,radial*y+w*x,z*(1-x*x-y*y)*e),-1)


def scan(name, length, period, turns, beta=TILT, phase=0., q=Q, ticks=6, paired=False):
    """Only contemporaneous antipodal velocities enter the measurements."""
    tau = np.arange(turns)[:,None] + np.arange(ticks)[None,:]/ticks
    pos = length*q**tau[...,None,None] * frame(tau,beta,phase)
    r = np.linalg.norm(pos[...,:2], axis=-1)
    angle = np.arctan2(pos[...,1],pos[...,0])
    tangent = np.stack((-np.sin(angle),np.cos(angle),0*angle),axis=-1)
    # Optional design change: a second moving frame with length q times the
    # first, sampled at the same time. No information from its future.
    if paired and turns != 2:
        raise ValueError('paired observer requires exactly two synchronized radii')
    t = period*(tau[:1] if paired else tau)[...,None]
    reads = np.sum((velocity(name,pos,t)-velocity(name,-pos,t))*tangent,-1)/(2*r)
    # Pair the same bearing before averaging. A is an equatorial control.
    rd = reads[...,1:]
    denom = (1-q*q)**(turns-1)*r[0,:,1:]**2
    if turns == 2:
        c = (rd[0]-rd[1])/denom
    elif turns == 3:
        c = (rd[0]-2*rd[1]+rd[2])/denom
    else:
        raise ValueError(turns)
    # Exact initial stretching supplied to isolate the viscous measurement.
    return (0 if name == 'shear' else 1) + 8*NU*c.mean()


def checks():
    f = frame(np.arange(31)/31)
    np.testing.assert_allclose(f@f.swapaxes(-1,-2),
        np.broadcast_to(1.5*np.eye(3)-.5,(31,3,3)),atol=1e-14)
    np.testing.assert_allclose(f[:,1:,2]**2, .2, atol=1e-14)
    for h in (1., Q):
        x = h*frame(np.arange(121)/121)
        np.testing.assert_allclose(velocity('shell+',x,0), velocity('shell-',x,0),atol=2e-15)
    x = np.geomspace(.001,1,600)[:,None,None]*frame(np.arange(600)/71,0)
    np.testing.assert_array_equal(velocity('plane+',x,0),velocity('plane-',x,0))
    # Uniform angular coverage at fixed radius, not a set of staggered times.
    j = np.linspace(.30,1,200001)
    v = velocity('shell+',np.stack((j,0*j,0*j),-1),0)
    dv = v-velocity('shell-',np.stack((j,0*j,0*j),-1),0)
    for lo in [.30,.84]:
        d = np.linalg.norm(dv,axis=-1)*(j>=lo)
        i = np.argmax(d)
        print('Largest sampled shell-pair velocity difference from',lo,'to 1:',d[i],'at',j[i])
    for start in [0., .4, .91, 1.43, pi, 2*pi-.01]:
        assert abs(scan('shear',.005,0.,2,phase=start)+.5)<.00001
        assert abs(scan('shear',.005,.005**2,3,phase=start)+.5)<.0004


def data():
    for h in 2.**(-np.arange(0,10)):
        for name in ('shell+','shell-','plane+','plane-','shear'):
            exact = -.5 if name=='shear' else (1 if name.endswith('+') else -1)
            for mode,beta in [('flat',0.), ('inclined',TILT)]:
                for kind,dt,turns in [('snapshot',0.,2)] + ([
                    ('snapshot',0.,3),('live_fixed',.001,2),('live_fixed',.001,3),
                    ('live_scaled',h*h,2),('live_scaled',h*h,3),
                    ('synchronized',h*h,2)] if name=='shear' else []):
                    estimate = scan(name,h,dt,turns,beta,paired=(kind=='synchronized'))
                    if h==1/512 and mode=='inclined':
                        if kind=='snapshot':
                            assert abs(estimate-exact)<.0002
                        if kind=='synchronized':
                            assert abs(estimate-exact)<.00001
                        if kind=='live_scaled':
                            if turns==3:
                                assert abs(estimate-exact)<.0001
                            else:
                                assert estimate>0.
                    yield name,mode,kind,turns,h,dt,exact,estimate,abs(estimate-exact)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args = ap.parse_args()
    symbolic()
    checks()
    path = Path(__file__).with_name('sweep.csv')
    rows = list(data())
    if args.write:
        with path.open('w',newline='',encoding='ascii') as f:
            w = csv.writer(f,lineterminator='\n')
            w.writerow('field geometry history scales H period exact estimate abs_error'.split())
            for row in rows:
                w.writerow([*row[:4],*(f'{x:.14g}' for x in row[4:])])
    with path.open(encoding='ascii') as f:
        old = list(csv.reader(f))[1:]
    for r,e in zip(rows,old,strict=True):
        assert list(map(str,r[:4]))==e[:4]
        np.testing.assert_allclose(r[4:],np.array(e[4:],float),rtol=1e-8,atol=2e-8)
    print('Checked',len(rows),'measurements.')


if __name__ == '__main__':
    main()
