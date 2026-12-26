"""Dual shrinking hinged frames in exact Navier–Stokes flows. Replay or --write."""
import argparse
from math import pi, sqrt

import numpy as np

from clock import check_csv
from seeds import abc
from sweep import frame, Q

R = pi/4
NU = .1


def visit(passes, m, M, block, inner, crossed):
    """One half-rock of one of the two clocks. Both antipodes are sampled."""
    i = np.arange(m*M+1)
    f = i/(m*M)
    s = (block+f)/(2*passes)
    beta = (f-.5)*pi*(-1)**block
    axes = frame((i % M)/M, beta)
    if inner and crossed:  # proper rotation taking local z into world x
        axes = axes[..., [2, 0, 1]]
    np.testing.assert_allclose(np.sum(axes, axis=1), 0., atol=1e-14)
    np.testing.assert_allclose(np.linalg.norm(axes, axis=-1), 1., atol=1e-14)
    np.testing.assert_allclose((axes[:, 1]*axes[:, 2]).sum(axis=-1), -.5, atol=1e-14)
    unit = np.concatenate([axes, -axes], axis=1).reshape(-1, 3)
    h = R * Q**(2*s-1.5+int(inner))
    return unit, np.repeat(h, 6), np.repeat(s, 6)


def windows(K, m, M, crossed):
    assert K > 0 and K % 2 == 1 and m >= 3 and M > 0
    a = visit(K, m, M, (K-1)//2, True, crossed)
    b = visit(K, m, M, (3*K-1)//2, False, crossed)
    return tuple(np.concatenate(pair) for pair in zip(a, b))


def targets(n):
    # Nearly equal-area directions plus all six poles for the max diagnostics.
    i = np.arange(n)
    z = 1 - 2*(i+.5)/n
    phi = pi*(3-sqrt(5))*i
    r = np.sqrt(1-z*z)
    return np.vstack([np.column_stack((r*np.cos(phi), r*np.sin(phi), z)),
                      np.eye(3), -np.eye(3)])


def closest(grid, unit):
    # Break ties within 1e-13 in dot product by record order.
    indices = []
    for start in range(0, len(grid), 64):
        scores = np.einsum('ij,kj->ik', grid[start:start+64], unit)
        indices.append(np.argmax(scores >= scores.max(axis=1, keepdims=True)-1e-13, axis=1))
    idx = np.concatenate(indices)
    angle = 2*np.arcsin(np.minimum(1., np.linalg.norm(grid-unit[idx], axis=1)/2))
    return idx, angle


def derivative_interval(unit, y, delta, B):
    """Use only pin B on the two passes. Its directions alone attain delta."""
    # In this scalar shear the spherical second derivative along any unit
    # great circle is at most R²(1-z²) + R|z| <= R² + 1/4.
    H = R**2 + .25
    a = min(1., sqrt(3*delta))
    assert 0 < delta < a and a+delta < pi/2
    b = unit[1::6]
    values = y[1::6]
    best = 0.
    for start in range(0, len(b), 64):
        block = b[start:start+64]
        close = np.einsum('ij,kj->ik', block, b) >= np.cos(2*(a+delta))
        gap = values[start:start+len(block), None]-values
        best = max(best, np.max(gap, where=close, initial=0.))
    D = best/(2*a)
    lo = max(0., (D-B/a)/(1+delta/a))
    hi = (D+H*a/2+B/a)/(1-delta/a)
    return lo, hi


def study(n=2048):
    grid = targets(n)
    rows = []
    for K, m, M in [(1, 3, 6), (3, 6, 12), (5, 12, 24), (11, 24, 48),
                    (23, 48, 96), (1, 48, 96), (23, 48, 1)]:
        T = 1/K
        delta = pi/M + sqrt(3)*pi/(4*m)
        radial = R*(Q**(-.5/K)-1)
        lag = T*(1+1/K)/4
        allowance = sqrt(3.08)*radial + .1*sqrt(6.16)*lag
        for crossed in (False, True):
            unit, h, s = windows(K, m, M, crossed)
            assert np.max(abs(h-R)) <= radial + 1e-14
            assert np.max(abs(s*T-T/2)) <= lag + 1e-14
            idx, angle = closest(grid, unit)
            if crossed:
                assert angle.max() <= delta + 1e-10
            else:
                assert angle[-4] >= pi/6-1e-10  # +z is inaccessible
            points = unit*h[:, None]
            spin = 2*K*m/T
            # The x-component of a smooth shear, scored against its exact
            # range at the target radius and middle time.
            observed = np.sin(points[:, 2])*np.exp(-NU*s*T)
            true_range = 2*np.sin(R)*np.exp(-NU*T/2)
            if crossed:
                assert abs(np.ptp(observed)-true_range) <= 2*(R*delta+radial+NU*lag)+1e-10
            L = R*np.exp(-NU*T/2)
            lo = hi = -1.
            if crossed and delta < .5:
                lo, hi = derivative_interval(unit, observed, delta, radial+NU*lag)
                assert lo <= L <= hi
            for sign in (-1, 1):
                actual = abc(R*grid, np.full(len(grid), T/2), sign)
                found = abc(points, s*T, sign)[idx]
                errors = np.linalg.norm(actual-found, axis=1)
                assert np.max(errors-R*sqrt(3.08)*angle) <= allowance + 1e-12
                relative = np.linalg.norm((actual-found)[:n])/np.linalg.norm(actual[:n])
                rows.append(('crossed' if crossed else 'aligned', K, m, M, sign,
                             T, spin, 2*K*m*M+1, len(unit), np.degrees(angle.max()),
                             relative, errors.max(), np.ptp(observed), true_range, lo, hi, L))
    return rows


def hidden_shear(N):
    """Numerical witness, independent of the dimension argument in the note."""
    K, m, M, T = 1, 3, 2, 1e-6
    records = []
    for inner in (False, True):
        for j in (0, 1):
            d, h, s = visit(K, m, M, j, inner, True)
            # Discard seam duplicates and opposite signs by shear parity.
            for tick in range(int(j == 1), m*M+1):
                ids = slice(tick*6, tick*6+3)
                records.extend(zip(h[ids]*d[ids, 2], T*s[ids]))
    z, t = np.array(records).T
    k = 8*np.arange(N, N+2*len(z)+1)
    damp = np.exp(-NU*np.outer(t, k*k))
    data = np.vstack([np.sin(np.outer(z, k))*damp,
                      np.cos(np.outer(z, k))*damp*k])
    coeff = np.linalg.svd(data/k.max(), full_matrices=True)[2][-1]*sqrt(2)
    assert abs(np.dot(coeff, coeff)/2-1) < 1e-12
    residual = np.max(abs(data@coeff))
    assert residual < 1e-8
    midband_rms = np.linalg.norm(k*coeff)/sqrt(2)
    assert midband_rms >= 8*N-1e-9
    print(f'Hidden shear k >= {N}, {data.shape[0]} constraints, '
          f'max absolute residual {residual:.2g}, angular lower bound {pi*sqrt(3)*N:.2f}')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true')
    a = p.parse_args()
    for low in (1, 128, 1024):
        hidden_shear(low)
    fields = ('axes', 'K', 'turns_per_pass', 'intervals_per_turn', 'helicity',
              'duration', 'turns_per_time', 'clock_epochs', 'window_tips',
              'grid_max_degrees', 'abc_relative', 'abc_max_abs', 'shear_range', 'exact_range',
              'angular_lower', 'angular_upper', 'angular_exact')
    check_csv('dual_sweep.csv', fields, study(), a.write)
