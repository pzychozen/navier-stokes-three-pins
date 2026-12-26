"""Research 047 sensor paths in the decaying ABC flow. Replay or --write."""
import argparse
from math import gcd, pi, sqrt

import numpy as np

from clock import check_csv
from seeds import abc

R = 2 / sqrt(6)
r = (1 / sqrt(2) + .5) / 3


def surface(q, turns):
    """Outer half of the torus, starting at upper A. Turns are relative to A."""
    rho = R + r*np.sin(pi*q)
    theta = pi/2 + 2*pi*turns
    return np.column_stack((rho*np.cos(theta), rho*np.sin(theta), r*np.cos(pi*q)))


def flight(w, m):
    """The 047 path on its middle 80%, spin in 120-degree steps = 3*w."""
    j = np.arange(m+1)
    x = surface(j/m, (j*w % m)/m)
    np.testing.assert_allclose(x[[0, -1]], [[0, R, r], [0, R, -r]], atol=1e-14)
    return x


def nearest(grid, x):
    # Euclidean 3-D distance. Break numerical ties in favor of the earlier visit.
    idx = []
    for chunk in np.array_split(grid, 16):
        d2 = sum((chunk[:, j, None]-x[:, j])**2 for j in range(3))
        idx.append(np.argmax(d2 <= d2.min(axis=1, keepdims=True) + 1e-12, axis=1))
    idx = np.concatenate(idx)
    return idx, np.linalg.norm(grid - x[idx], axis=1)


def study(n=48):
    q, a = np.indices((n, 2*n)).reshape(2, -1) + .5
    grid = surface(q/n, a/(2*n))
    area = R + r*np.sin(pi*q/n)
    rows = []
    # Exact sample collisions, including observation times for equal durations.
    np.testing.assert_array_equal(flight(8, 256), flight(264, 256))
    np.testing.assert_array_equal(flight(0, 256), flight(256, 256))
    for mode, w, speed, hz in (
        [('fixed_time', w, w, 256) for w in (1, 2, 4, 6, 7, 8, 9, 12, 16, 32, 64, 128, 255, 256, 264)] +
        [('fixed_rate', 8, v, 256) for v in (1, 2, 4, 8, 16, 32, 64, 128, 256)] +
        [('matched', 8, v, 32*v) for v in (1, 2, 4, 8, 16, 32, 64, 128, 256)] +
        [('joint', w, w**2, 4*w**3) for w in (1, 2, 4, 8, 16, 32)]
    ):
        assert hz*w % speed == 0
        m = hz*w//speed
        duration = w/speed
        x = flight(w, m)
        t = duration*(1/8 + np.arange(m+1)/m)
        idx, dist = nearest(grid, x)
        if m % w == 0:
            # Match nearest sampled bearing, then nearest visit at that bearing.
            assert dist.max() <= pi*r/w + pi*(R+r)*w/m + 1e-10
        for sign in (-1, 1):
            ref = abc(grid, np.zeros(len(grid)), sign)
            measured = abc(x, t, sign)
            registered = measured*np.exp(.1*t[:, None])
            np.testing.assert_allclose(registered, abc(x, 0*t, sign), atol=1e-14)

            def norm2(y):
                return np.sum(area[:, None]*y**2)

            def relative(y):
                return sqrt(norm2(y-ref)/norm2(ref))

            lag = sqrt(norm2((measured-registered)[idx])/norm2(ref))
            raw, corrected = relative(measured[idx]), relative(registered[idx])
            assert abs(raw-corrected) <= lag + 1e-12
            bound = sqrt(3.08)*dist + sqrt(6.16)*.1*t[idx]
            assert np.all(np.linalg.norm(measured[idx]-ref, axis=1) <= bound + 1e-12)
            rows.append((mode, w, speed, hz, duration, m+1, m//gcd(m, w), sign,
                         dist.max(), raw, corrected, lag))
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    fields = ('mode', 'turns', 'turns_per_time', 'samples_per_time', 'middle_time',
              'samples', 'bearings', 'helicity', 'grid_max_distance', 'raw', 'registered', 'lag')
    check_csv('torus_spin.csv', fields, study(), args.write)
