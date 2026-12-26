"""Replan four Research 047 flights from readings that got home. Run or --write."""
from itertools import permutations, product
from math import gcd, pi
import argparse
import json
from pathlib import Path

import numpy as np

from clock import check_csv
from seeds import abc, additional, ledger
from torus_spin import R, r, surface

# Each transit lasts 12 ticks, separated by two ticks going through the center.
# A signed speed is measured in thirds of a turn per middle segment.
SPINS = np.array([-7, -5, 5, 7])
PLANS = np.array([(5, *tuple(w*s for w, s in zip(seq, signs)))
                  for seq in sorted(set(permutations((5, 7, 7))))
                  for signs in product([-1, 1], repeat=3)])
N = len(PLANS)
OFFSETS = np.array(list(product(range(8), repeat=4)))
ALWAYS = 7       # +5,+5,+7,+7
BACK = 2         # +5,-5,+7,-7
assert N == 24 and np.array_equal(PLANS[ALWAYS], [5, 5, 7, 7])
assert np.array_equal(PLANS[BACK], [5, -5, 7, -7])
# Relative gap labels index the actual sequence of departure points.
START = (np.cumsum(PLANS, axis=1)-PLANS) % 3
PATH = (np.arange(4) % 2 * 3 + START)*4 + np.searchsorted(SPINS, PLANS)
Q = np.arange(13)/12
AT = (.02*(1 + np.arange(4)[:, None]*14 + 12*(.1+.8*Q))).ravel()
assert all(gcd(abs(int(s)), 36) == 1 for s in SPINS)


def routes():
    """A starts on top. Other initial positions are rigid transforms of these."""
    xyz = []
    for i, j, s in product(range(2), range(3), SPINS):
        pts = surface(Q if i == 0 else 1-Q, (j+s*Q)/3)
        xyz.append(pts)
    xyz = np.array(xyz)
    for row in PATH:
        np.testing.assert_allclose(xyz[row[:-1], -1], xyz[row[1:], 0], atol=1e-14)
    np.testing.assert_allclose(xyz[PATH[BACK, 0]], xyz[PATH[BACK, 1], ::-1], atol=1e-14)
    np.testing.assert_allclose(xyz[PATH[BACK, 2]], xyz[PATH[BACK, 3], ::-1], atol=1e-14)
    return xyz


XYZ = routes()


def stencil(n, loss):
    """Geometry only. Each flight loses a contiguous block of samples."""
    q, a = np.indices((n, 2*n)).reshape(2, -1) + .5
    grid = surface(q/n, a/(2*n))
    area = R+r*np.sin(pi*q/n)
    area /= area.sum()
    d2 = sum((XYZ[:, :, i, None]-grid[None, None, :, i])**2 for i in range(3))
    ix, dist = [], []
    for start in range(8):
        ok = (np.arange(13)-start) % 13 >= loss
        assert ok.sum() == 13-loss
        values = np.where(ok[None, :, None], d2, np.inf)
        nearest = np.argmax(values <= values.min(axis=1, keepdims=True)+1e-12, axis=1)
        ix.append(nearest)
        dist.append(np.take_along_axis(values, nearest[:, None], 1)[:, 0, :])
    return grid, area, np.stack(ix, axis=1), np.stack(dist, axis=1)


def costs(st):
    """Exact enumeration of the discrete geometry score for each route/mask."""
    _, area, _, d = st
    out = []
    for row in PATH:
        d0, d1, d2, d3 = d[row]
        x = np.minimum(d0[:, None], d1)
        y = np.minimum(d2[:, None], d3)
        best = np.minimum(x[:, :, None, None], y)
        out.append((best * area).sum(axis=-1).ravel())
    return np.array(out)


def policy(losses):
    """At depth k we may consume only the first k return reports."""
    def solve(choices, k):
        if k == 4:
            assert len(choices) == 1
            return losses[choices[0]], np.full(len(OFFSETS), choices[0], int)
        values, rules = [], []
        for spin in sorted(set(PLANS[choices, k])):
            subset = choices[PLANS[choices, k] == spin]
            cost, rule = solve(subset, k+1)
            values.append(cost.reshape(-1, 8).mean(axis=1))
            rules.append(rule)
        values = np.array(values)
        optimum = values.min(axis=0)
        # Quantize ties below the score resolution, favor the smaller signed speed.
        chosen = np.argmax(values <= optimum + 1e-12, axis=0)
        rule = np.array(rules)[np.repeat(chosen, 8**(4-k)), np.arange(len(OFFSETS))]
        return values[chosen, np.arange(len(chosen))], rule

    expected, route = solve(np.arange(N), 0)
    for k in range(4):
        decisions = PLANS[route, k].reshape(8**k, -1)
        assert (decisions == decisions[:, :1]).all()
    score = losses[route, np.arange(len(route))].mean()
    assert abs(expected[0]-score) < 1e-11
    assert losses.min(axis=0).mean()-1e-11 <= score <= losses.mean(axis=1).min()+1e-11
    return route


def population():
    # Preserve every launch, including the simultaneous AB pairs.
    return [(seed, i, tick, channel, 1 if channel == 2 or np.sin(phi) >= 0 else -1)
            for seed, rows in [(24, ledger()), *additional()]
            for i, (tick, channel, phi, *_) in enumerate(rows, 1)]


def transform(x, angle, zsign):
    """Rotate gap A to the launch channel and match the vertical direction."""
    c, s = np.cos(angle), np.sin(angle)
    return np.stack((x[..., 0]*c - x[..., 1]*s, x[..., 0]*s + x[..., 1]*c,
                     x[..., 2]*zsign), -1)


def score(st, pop, schedules, masks):
    """Independent scoring grid. Only the scoring code can read the field."""
    grid, area, index, d = st
    amp = np.exp(-.1*AT)
    result = np.empty((len(pop), 5))
    for channel, sign in product(range(3), [1, -1]):
        subset = np.flatnonzero((pop[:, 3] == channel) & (pop[:, 4] == sign))
        if not len(subset):
            continue
        def pose(x):
            return transform(x, 2*pi*channel/3, sign)
        x = pose(XYZ[PATH]).reshape(-1, 3)
        errors = []
        for helicity in [1, -1]:
            ref = abc(pose(grid), np.zeros(len(grid)), helicity)
            norm = (area[:, None]*ref**2).sum()
            raw = abc(x, np.tile(AT, N), helicity).reshape(N, 52, 3)
            for reading in [raw, raw / amp[None, :, None]]:
                err = sum((reading[:, :, i, None]-ref[:, i])**2 for i in range(3))
                errors.append(err * (area/norm))
        coord = np.arange(len(grid))
        for start in range(0, len(subset), 128):
            sel = subset[start:start+128]
            ids = schedules[sel]
            key = (PATH[ids], masks[sel])
            distances = d[key]
            lap = np.argmax(distances <= distances.min(axis=1, keepdims=True) + 1e-12, 1)
            local = index[key][np.arange(len(sel))[:, None], lap, coord]
            j = lap*13+local
            result[sel, 0] = (distances.min(axis=1)*area).sum(axis=1)
            for f, err in enumerate(errors, 1):
                result[sel, f] = err[ids[:, None], j, coord].sum(axis=1)
    return result


def preview(data, write):
    text = 'globalThis.ScanPolicy = ' + json.dumps(data, separators=(',', ':')) + ';\n'
    path = Path(__file__).resolve().parents[1]/'examples'/'return-scan-data.js'
    if write:
        path.write_text(text, encoding='utf-8', newline='\n')
    else:
        assert path.read_text(encoding='utf-8') == text


def run(write=False, n=19):
    pop = np.array(population(), int)
    assert len(pop) == 7026 and np.sum(pop[:, 0] == 24) == 1227
    rng = np.random.default_rng(271047)
    cases = rng.integers(len(OFFSETS), size=len(pop))
    rows = []
    data = dict(plans=PLANS.tolist(), rules={})
    # If a fault persists, the first returned report identifies it.
    repeated = OFFSETS[:, 0]*585  # base 8, all four digits equal
    for loss in (0, 3, 6):
        loss2 = costs(stencil(12, loss))
        score_grid = stencil(n, loss)
        shifts = policy(loss2)
        persists = policy(loss2[:, repeated])
        for mode in (['shift', 'repeat'] if loss else ['shift']):
            actual = np.arange(len(shifts)) if mode == 'shift' else repeated
            full = loss2[:, actual]
            fixed = int(np.argmax(full.mean(axis=1) <= full.mean(axis=1).min()+1e-12))
            rule = shifts if mode == 'shift' else persists
            misspecified = persists if mode == 'shift' else shifts[actual]
            prob = np.bincount(rule, minlength=N)/len(rule)
            assert np.all(rule.reshape(-1, 8) == rule[::8, None])
            data['rules'][mode+str(loss)] = dict(fixed=fixed, rule=rule[::8].tolist())
            for label, choice in [
                ('backtrack', np.full(len(rule), BACK)),
                ('forward', np.full(len(rule), ALWAYS)),
                ('best_fixed', np.full(len(rule), fixed)),
                ('shuffled', rule),
                ('returned', rule),
                ('wrong_law', misspecified),
                ('oracle', np.argmax(full <= full.min(axis=0, keepdims=True)+1e-12, axis=0)),
            ]:
                assigned = choice[cases]
                exact = full[choice, np.arange(len(rule))].mean()
                if label == 'shuffled':
                    exact = prob @ full.mean(axis=1)
                    assigned = rng.permutation(assigned)
                if label == 'returned' and mode == 'repeat':
                    assert abs(exact - full.min(axis=0).mean()) < 1e-11
                measurements = score(score_grid, pop, assigned, OFFSETS[actual[cases]])
                for seed in [0, 24, -1]:
                    active = pop[:, 0] == 24 if seed == 24 else (
                        pop[:, 0] != 24 if seed == -1 else np.ones(len(pop), bool))
                    rows.append((mode, loss, label, seed, int(active.sum()), 4*(13-loss),
                                 len(set(choice)), np.mean(abs(PLANS[choice, 2]) == 7),
                                 np.sqrt(exact), *np.sqrt(measurements[active].mean(0))))
    preview(data, write)
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    check_csv('return_scan.csv', ('mode', 'lost', 'rule', 'group', 'births', 'readings', 'plans',
              'third_fast_fraction', 'design_rms', 'grid_rms', 'raw_plus', 'registered_plus',
              'raw_minus', 'registered_minus'), run(args.write), args.write)
