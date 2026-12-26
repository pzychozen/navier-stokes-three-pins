"""Continuous rocking of the Paper III frame. Replay with python analysis/tilt.py.
The angular checks use the original opposing endpoints. The live counterexample
uses an exact periodic shear, no time integrator, and a separate analytic bound.
"""
from math import asin, pi, sqrt, exp
from pathlib import Path
import argparse
import csv
import numpy as np
import sweep

NU = sweep.NU
Q = sweep.Q
START = Path(__file__).resolve().parent
LEVELS = (8, 12, 16, 20, 24, 28, 36, 44, 52)
BETA = {'flat': 0., 'moderate': asin(2/3), 'full': pi/2}


def tilt(tau, mode):
    return BETA[mode]*np.sin(12*pi*tau)


def trajectory(tau, mode):
    tau = np.asarray(tau)
    return Q**tau[..., None, None]*sweep.frame(tau, tilt(tau, mode))


def bands(field, H, mode, timing, phase=0.):
    """Return eight times the low and high means of the differenced coefficients."""
    turns = 3 if timing == 'three' else 2
    tau = np.arange(turns)[:, None] + np.arange(24)[None, :]/24
    pos = H*Q**tau[..., None, None]*sweep.frame(tau, tilt(tau, mode), phase)
    radius = np.linalg.norm(pos[..., :2], axis=-1)
    tangent = np.stack((-pos[..., 1], pos[..., 0], 0*radius), axis=-1)/radius[..., None]
    if timing == 'snapshot':
        t = 0.
    elif timing == 'paired':
        t = H*H*tau[:1, :, None]
    elif timing in ('two', 'three'):
        t = H*H*tau[..., None]
    else:
        raise ValueError(timing)
    delta = sweep.velocity(field, pos, t) - sweep.velocity(field, -pos, t)
    y = np.sum(tangent*delta, axis=-1)/(2*radius)
    numerator = y[0]-y[1] if turns == 2 else y[0]-2*y[1]+y[2]
    estimates = 8*numerator/((1-Q*Q)**(turns-1)*radius[0]**2)
    low, high = estimates[::2, 1:].mean(), estimates[1::2, 1:].mean()
    return low, high


def local_rows():
    for field, exact in [('plane+', 1.), ('plane-', -1.), ('shear', -.5)]:
        for timing in (['snapshot', 'two', 'three', 'paired'] if field == 'shear' else ['snapshot']):
            for mode in ('moderate', 'full'):
                w = .5 if mode == 'moderate' else 1/12
                for i in range(10):
                    H = 2.**(-i)
                    low, high = bands(field, H, mode, timing)
                    stretch = float(field != 'shear')
                    equal = stretch+NU*(low+high)/2
                    weighted = stretch+NU*((1-w)*low+w*high)
                    if i == 9 and timing != 'two':
                        assert abs(weighted-exact) < .0002
                        if mode == 'full' and field == 'shear':
                            assert abs(equal+2.5) < .0003
                    yield field, timing, mode, H, w, low, high, equal, weighted, exact


def checks():
    tau = np.arange(12001)/12000
    for mode in BETA:
        f = sweep.frame(tau, tilt(tau, mode))
        np.testing.assert_allclose(f@f.swapaxes(-1, -2),
            np.broadcast_to(1.5*np.eye(3)-.5, (len(tau), 3, 3)), atol=2e-15)
        assert np.max(np.abs(f[..., 2])) <= sqrt(.75)+1e-14
        np.testing.assert_allclose(trajectory(tau+1, mode), Q*trajectory(tau, mode), atol=2e-14)
    for mode, slope2 in [('moderate', .5), ('full', 3.)]:
        t = np.arange(24)/24
        z = sweep.frame(t, tilt(t, mode))[:, 1, 2]
        np.testing.assert_allclose(z*z/(1-z*z), slope2*(np.arange(24)%2), atol=3e-14)
        for phase in (0., .3, 1.19):
            d, h = bands('shear', 1/512, mode, 'snapshot', phase)
            # The origin has Ω = cos x cos 2z. Recover both second derivatives.
            np.testing.assert_allclose([d, (h-d)/(4*slope2)], [-1., -4.], atol=.0001)


def kernel(a, x, images=3):
    """Mean-one circle heat kernel and its z derivative, shortest images first.
    Arguments below have |x| < pi and a < .17. The tail is below double precision.
    """
    assert np.max(abs(x)) <= pi and np.max(a) < .17
    v, g = 0., 0.
    for j in range(-images, images+1):
        r = x+2*pi*j
        term = np.sqrt(pi/a)*np.exp(-r*r/(4*a))
        v += term
        g -= term*r/(2*a)
    return v, g


def heat_checks():
    # Independent Fourier normalization and gradient check at resolved widths.
    for a in (.003, .011, .08):
        k = np.arange(1, 400)
        w = np.exp(-a*k*k)
        for z in (0., .24, .91, -2.92):
            v, g = kernel(a, z)
            np.testing.assert_allclose([v, g],
                [1+2*w@np.cos(k*z), -2*(k*w)@np.sin(k*z)], atol=2e-12)
        assert abs(2*(w@w)/(kernel(2*a, 0.)[0]-1)-1) < 1e-12


def first_crossing():
    """First contact with z = 1/2, measured in turns, on the rising part."""
    lo, hi = 0., 1/24
    for _ in range(60):
        mid = (lo+hi)/2
        if trajectory(mid, 'full')[1, 2] < .5:
            lo = mid
        else:
            hi = mid
    assert abs(trajectory(hi, 'full')[1, 2]-.5) < 1e-14
    return hi


def live(level, n, mode='full'):
    # Box [0,2π]^3, normalized volume. No use of future states.
    s = 2.**(-level)
    c = 1/sqrt(kernel(2*s, 0.)[0]-1)
    t = np.arange(n+1)/n
    def readings(times):
        z = trajectory(times, mode)[..., 2]
        x = np.concatenate([z, -z], axis=1)-.5
        values, derivs = kernel(s+NU*times[:, None], x)
        return [c*np.max(np.abs(v), axis=1) for v in (values-1, derivs)]

    # The gradient peak can be narrow. Independently refine each grid maximum.
    peaks = []
    for i, values in enumerate(readings(t)):
        t0 = t[np.argmax(values)]
        fine = np.clip(t0+np.linspace(-1, 1, 1025)/n, 0., 1.)
        peaks.append(readings(fine)[i].max())
    speed, gradient = peaks
    # Lower bound for the true initial L3 using just |z-z0| ≤ sqrt(s).
    lower = (sqrt(s)/pi)**(1/3)*c*(sqrt(pi/s)*exp(-.25)-1)
    # Bounds from the manuscript for ALL t ≥ 0, independent of grid density.
    a0, d = NU/256, .25
    max_a = 2.**(-8)+a0
    upper_v = c*max(1+4*sqrt(pi*max_a)*(d**-2+4/pi**2), sqrt(pi/a0))
    upper_g = c*max(32*sqrt(pi*max_a)*(d**-3+4/pi**3), 1/a0+sqrt(pi/a0))
    assert speed <= upper_v and gradient <= upper_g
    # Idealized positive control. The receiver is supplied s for this comparison.
    tau = first_crossing()
    initial = c*(kernel(s, 0.)[0]-1)
    regular = c*(kernel(s+NU*tau, 0.)[0]-1)
    fast = c*(kernel(s*(1+tau), 0.)[0]-1)
    assert fast > .99*initial and 0 < regular <= speed*(1+1e-7)
    return (level, sqrt(s), c, lower, speed, gradient, upper_v, upper_g,
            initial, regular/initial, fast/initial)


def live_rows():
    old = None
    for level in LEVELS:
        row = live(level, 65536)
        coarse = live(level, 32768)
        np.testing.assert_allclose(row, coarse, rtol=1e-8, atol=1e-12)
        if old:
            assert row[3] > old[3] and row[4] < old[4]
            # The first narrowing increases the peak gradient. It then drops.
            assert (row[5] > old[5]) if level == 12 else (row[5] < old[5])
        old = row
        yield row


def record(name, fields, data, keys, write):
    rows = list(data)
    path = START/name
    if write:
        with path.open('w', encoding='ascii', newline='') as f:
            w = csv.writer(f, lineterminator='\n')
            w.writerow(fields.split())
            for row in rows:
                w.writerow([*row[:keys], *(f'{v:.12g}' for v in row[keys:])])
    with path.open(encoding='ascii') as f:
        expected = csv.reader(f)
        assert next(expected) == fields.split()
        for row, ref in zip(rows, expected, strict=True):
            assert list(map(str, row[:keys])) == ref[:keys]
            np.testing.assert_allclose(row[keys:], np.asarray(ref[keys:], float), rtol=1e-8, atol=2e-7)
    print(name, len(rows), 'rows verified')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true', help='Refresh both reference tables')
    args = p.parse_args()
    checks()
    heat_checks()
    record('tilt.csv', 'field timing mode H high_weight low_lap high_lap equal_rate weighted_rate exact',
           local_rows(), 3, args.write)
    record('tilt_heat.csv', 'level width normalization initial_L3_lower tip_max gradient_max all_time_tip_upper all_time_gradient_upper initial_peak regular_fraction fast_fraction',
           live_rows(), 1, args.write)
