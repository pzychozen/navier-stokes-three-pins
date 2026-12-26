"""Optional cross-check with Research 031, public toy-kernel revision 80ba94c.

Only the historical table of neutral samples is needed. With no file, test the
response to each unit mode. The manufactured flow is a measurement control.
"""
from pathlib import Path
import argparse
import csv
import numpy as np

POWER = np.array([6,8])
OFFSETS = {'first':[0], 'six_pair':[0,30], 'crossed':[0,30,22.5,52.5]}


def moments(path):
    with path.open('r',encoding='utf8') as f:
        rows = list(csv.DictReader(f))
    angles = np.array([[r[k] for k in ('theta1','theta2','theta3')] for r in rows],float)
    assert len(angles)==9087 and np.all(abs(np.exp(1j*angles).sum(axis=1))<.30)
    z = np.exp(1j*angles[:,:,None]*POWER).mean(axis=1)
    np.testing.assert_allclose(1-z.real, np.array([[r['d6'],r['d8']] for r in rows],float),
                               rtol=0,atol=2e-14)
    return z


def response(q, n, offsets, m=POWER):
    # Smooth stream function psi_m = Re[Z_m (x-iy)^m] exp(-r^2-z^2).
    # Its tangential velocity divided by r at z=r/2 is proportional to
    # (m-2r²)r^(m-2) exp(-1.25 r²). At r=0.6 normalize this factor to 1.
    # Follow a given inclined pin and its opposite. Even modes give the
    # same signed reading at both ends. Repeat at registered angular offsets.
    tau = np.arange(n)[:,None,None]/n
    angle = 2*np.pi*tau + np.radians(offsets)[None,:,None]
    def amp(r):
        return (m-2*r*r)*r**(m-2)*np.exp(-1.25*r*r)
    weight = amp(.6*q**tau)/amp(.6)
    return (weight*np.exp(-1j*m*angle)).mean(axis=(0,1))


def run(z):
    rows=[]
    for q in [1., .84]:
        for n,key in [(6,'first'),(8,'first'),(12,'first'),(6,'six_pair'),(6,'crossed')]:
            w = response(q,n,OFFSETS[key])
            if q==1.:
                expected = {'first': (POWER%n==0).astype(float),
                            'six_pair':np.zeros(2),'crossed':np.zeros(2)}
                np.testing.assert_allclose(w, expected[key],atol=8e-15)
            if key=='crossed':
                assert np.max(abs(w))<8e-15
            if q==.84 and key=='six_pair':
                assert abs(w[0])<1e-14 and abs(w[1])>.01
            if z is None:
                continue
            err = abs((z*w).sum(axis=1).real)
            rows.append([q,n,key,len(OFFSETS[key])*n,abs(w[0]),abs(w[1]),
                         err.mean(),np.percentile(err,95),err.max()])
    # An omitted mode is not magically suppressed by four copies.
    assert abs(response(1.,6,OFFSETS['crossed'],np.array([48]))[0]-1)<1e-13
    return rows


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('neutral',type=Path,nargs='?')
    ap.add_argument('--write',action='store_true')
    args = ap.parse_args()
    if args.write and not args.neutral:
        ap.error('Supply the Research 031 table to regenerate the record.')
    rows = run(moments(args.neutral) if args.neutral else None)
    print('Angular unit modes and omitted-mode counterexample passed.')
    if args.neutral:
        dest = Path(__file__).with_name('water_scan.csv')
        if args.write:
            with dest.open('w',encoding='ascii',newline='') as f:
                w=csv.writer(f,lineterminator='\n')
                w.writerow('q phases offsets total_pairs response_6 response_8 mean_absolute p95_absolute max_absolute'.split())
                for row in rows:
                    w.writerow(row[:4]+[f'{v:.12g}' for v in row[4:]])
        with dest.open(encoding='ascii') as f:
            expected=list(csv.reader(f))[1:]
        for row,ref in zip(rows,expected,strict=True):
            assert list(map(str,row[:4]))==ref[:4]
            np.testing.assert_allclose(row[4:],np.array(ref[4:],float),rtol=1e-10,atol=1e-13)
        print('Verified all 9,087 neutral triplets under',len(rows),'conditions.')
