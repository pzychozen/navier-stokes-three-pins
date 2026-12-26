"""One retimed torus sample, equal elapsed duration and sample count."""
import argparse
from math import gcd, pi

import numpy as np

from clock import check_csv
from seeds import abc
from torus_spin import R, r, flight, surface

M, BASE, TEST = 256, 8, 128


def path(w, a=0, b=1):
    # Each vector entry is a separate possible location of the ONE retimed sample.
    k = np.arange(M, dtype=int)*b+a
    q = k/(M*b)
    return surface(q, (k*w % (M*b))/(M*b)), .125+q


def field(x, t, h):
    # Independent component implementation for cross-checking the repository model.
    a, b, c = x.T
    return np.exp(-.1*t[:, None])*np.column_stack((
        h*np.sin(c)+1.2*np.cos(b), .8*h*np.sin(a)+np.cos(c),
        1.2*h*np.sin(b)+.8*np.cos(a)))


def check():
    times = .125+np.arange(M+1)/M
    ref, twin = (flight(w, M) for w in (BASE, BASE+M))
    np.testing.assert_array_equal(ref, twin)
    for w in (BASE, BASE+M):
        # Raw angles computed without modular reduction have roundoff.
        q = times-.125
        x = surface(q, q*w)
        np.testing.assert_allclose(x, ref, rtol=0., atol=5e-13)
        for h in (-1, 1):
            np.testing.assert_array_equal(abc(ref, times, h), abc(twin, times, h))
            np.testing.assert_allclose(field(x, times, h), abc(ref, times, h), atol=5e-13)

    # Directly replace one reading in each experimental tape. No extra reading.
    a, t = path(BASE, 1, 2)
    b, t2 = path(BASE+M, 1, 2)
    np.testing.assert_array_equal(t, t2)
    new_times = times.copy()
    new_times[TEST] = t[TEST]
    assert len(new_times) == 257 and np.all(np.diff(new_times) > 0)
    assert new_times[0] == times[0] and new_times[-1] == times[-1]
    ref[TEST], twin[TEST] = a[TEST], b[TEST]
    for h in (-1, 1):
        v = field(ref, new_times, h)-field(twin, new_times, h)
        assert np.flatnonzero(np.linalg.norm(v, axis=1) > 1e-12).tolist() == [TEST]
        assert abs(np.linalg.norm(v[TEST])-2.1189719) < 1e-7

    # In an exact even shear the position changes, but the velocity remains identical.
    xy = np.exp(-.1*t)
    np.testing.assert_allclose(xy*np.cos(a[:, 0]), xy*np.cos(b[:, 0]), atol=1e-14)
    assert abs(xy[TEST]*(np.sin(a[TEST, 0])-np.sin(b[TEST, 0]))) > .2

    # Combining two fractional offsets multiplies the repeat period only
    # for coprime denominators. Use distinct interior sample slots.
    for k in range(1, 25):
        hits = []
        for j, offset in [(64, 2), (128, 3), (192, 12)]:
            left = path(BASE, 1, offset)[0][j]
            right = path(BASE+M*k, 1, offset)[0][j]
            hits.append(np.array_equal(left, right))
        assert all(hits[:2]) == (k % 6 == 0)
        assert all(hits) == (k % 12 == 0)


def run():
    check()
    for a, b in ((0, 1), (1, 2), (1, 3), (1, 5), (1, 12), (5, 12)):
        assert gcd(a, b) == 1
        x, t = path(BASE, a, b)
        for k in range(1, 25):
            y, other_t = path(BASE+M*k, a, b)
            np.testing.assert_array_equal(t, other_t)
            same = k % b == 0
            assert np.array_equal(x, y) == same
            chord = np.linalg.norm(x-y, axis=1)
            rho = R+r*np.sin(pi*(t-.125))
            expected = 2*rho*abs(np.sin(pi*(k*a % b)/b))
            np.testing.assert_allclose(chord, expected, rtol=0., atol=2e-14)
            for h in (-1, 1):
                vector = field(x, t, h)-field(y, t, h)
                delta = np.linalg.norm(vector, axis=1)
                np.testing.assert_allclose(vector, abc(x, t, h)-abc(y, t, h), atol=1e-14)
                if same:
                    assert not np.any(delta)
                else:
                    assert np.all(delta > 1e-7)
                if b == 2 and not same:
                    formula = h*np.exp(-.1*t[:, None])*np.column_stack((
                        np.zeros(M), 1.6*np.sin(x[:, 0]), 2.4*np.sin(x[:, 1])))
                    np.testing.assert_allclose(vector, formula, atol=1e-14)
                    assert min(delta) >= 3.2*R*np.exp(-.1125)/pi
                    assert np.flatnonzero(delta.round(3) == 2.119).tolist() == [128, 142]
                # Conservative radius per reading for nearest-template discrimination.
                yield (a, b, k, BASE+M*k, h, int(same), float(chord[TEST]),
                       float(delta[TEST]), int(delta.argmin()), float(delta.min()),
                       float(np.median(delta)), int(delta.argmax()), float(delta.max()),
                       float(.5*delta.min()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    check_csv('offbeat.csv', ('a', 'b', 'alias_index', 'other_turns', 'helicity', 'same',
              'chord128', 'delta128', 'min_j', 'delta_min', 'delta_median', 'max_j',
              'delta_max', 'noise_radius_exclusive'), list(run()), args.write)
