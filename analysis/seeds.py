"""SeedWorld as a population of moving probes. No kernel or Lab writes."""
from pathlib import Path
from math import pi, sqrt
import argparse
import json
import numpy as np

from clock import check_csv
from sweep import frame

HERE = Path(__file__).resolve().parent
BAND = sqrt(.75)
Q = .84
AXES = {
    'z': np.eye(3),
    'balanced': np.array([[1,-1,0], [1,1,-2], [1,1,1]])/np.sqrt([[2],[6],[3]])
}
for basis in AXES.values():
    np.testing.assert_allclose(basis @ basis.T, np.eye(3), atol=1e-14)


def offline(filename, variable):
    """Decode only the JSON payload; no browser or external Lab is needed."""
    src = (HERE.parent / 'examples' / filename).read_text(encoding='utf-8').strip()
    prefix = f'globalThis.{variable} = '
    if not src.startswith(prefix) or not src.endswith(';'):
        raise ValueError(f'Unexpected ledger format in {filename}')
    return json.loads(src[len(prefix):-1])


def ledger():
    return offline('seed-data.js', 'SEED_DATA')


def additional():
    groups = offline('seed-more.js', 'SEED_MORE')
    seeds = range(25, 37)
    if set(groups) != set(map(str, seeds)):
        raise ValueError('Expected exactly the twelve additional preparations')
    for seed in seeds:
        yield seed, groups[str(seed)]


def lanes(channel, phase):
    v = np.eye(3)[channel]
    v[v == 0] = (.10*np.stack((np.cos(phase), np.sin(phase)), -1)).ravel()
    return v / sqrt(1.01)


def time_at(radius):
    """Age at a radial crossing on the linearly interpolated SeedWorld path."""
    assert 0 < radius <= 1
    return radius/.98 if radius <= .98 else 1+(radius-.98)/(.98**2)


def error(d, pins):
    """Chord to nearest signed tip."""
    # Subtract vectors directly near exact alignment to avoid cancellation.
    a = d[:, None, :]
    return np.minimum(np.linalg.norm(a-pins, axis=2), np.linalg.norm(a+pins, axis=2)).min(axis=1)


def steer(d, groups, aim, rate, stop=1.):
    """Outer frame steered by two inner shell crossings. No reset between ticks.

    One command per occupied tick. Aim at B, or the nearest B latitude.
    All simultaneous arrivals are scored against the same six tips.
    """
    early, late = .42*stop, .84*stop
    measured = (late-early)/(time_at(late)-time_at(early))
    predicted = (stop-late)/measured
    actual = time_at(stop)-time_at(late)
    assert 0 < predicted <= actual+1e-13 and actual < 1.
    # For the straight rays, the normalized difference of the two
    # sensor positions is exactly their unit direction. In the controls
    # the supplied instruction is the recorded Z direction instead.
    h = aim.copy()
    beta = np.arcsin(np.clip(h[:, 2]/BAND, -1., 1.))
    alpha = np.arctan2(h[:, 1], h[:, 0])-np.arctan2(BAND*np.cos(beta), -.5)
    targets = np.stack((alpha, beta), -1)
    pose = np.zeros(2)
    path = []
    available = np.sum(h*h, axis=1) > .5
    for goal, ok in zip(targets, available, strict=True):
        if ok:
            delta = (goal-pose+pi) % (2*pi)-pi
            # Clip each joint, then hold on completing the predicted turn.
            limit = 2*pi*rate*predicted
            pose = pose + np.clip(delta, -limit, limit)
        path.append(pose)
    angles = np.asarray(path)[groups]
    return error(d, frame(angles[:, 0]/(2*pi), angles[:, 1]))


def assess(seed, records):
    """All births, including missing or zero Z, remain in the denominator."""
    values = np.asarray(records, float).reshape(-1, 13)
    step, ch = values[:, :2].T.astype(int)
    assert len(set(zip(step, ch))) == len(step) and np.all(np.diff(step) >= 0)
    rays = lanes(ch, values[:, 2])
    ticks, first, groups = np.unique(step, return_index=True, return_inverse=True)
    groups = groups.ravel()
    assert np.all((ch >= 0) & (ch <= 2))
    assert np.allclose(np.linalg.norm(rays, axis=1), 1)
    stats = dict(seed=seed, births=len(rays), ticks=len(ticks),
                 A=sum(ch == 0), B=sum(ch == 1), C=sum(ch == 2),
                 positive_J=sum(values[:, 3] > 0), negative_J=sum(values[:, 3] < 0))
    marks = {}
    for j, key in enumerate(('combined', 'chiral', 'macro')):
        z = values[:, 4+3*j:7+3*j]
        mag = np.linalg.norm(z, axis=1)
        live = mag > 1e-12
        marks[key] = z/np.where(live, mag, 1.)[:, None]*live[:, None]
        stats[key+'_resolved'] = sum(live)
        stats[key+'_047'] = sum((abs(z[:, 2]) > 1e-9) & (np.linalg.norm(z[:, :2], axis=1) > 1e-9))
    # No a priori exclusion of births. In particular we never deduplicate AB.
    errors = {}
    for axis, basis in AXES.items():
        d = rays @ basis.T
        in_band = abs(d[:, 2]) <= BAND
        assert np.array_equal(in_band, ch != 2 if axis == 'z' else np.ones(len(ch), bool))
        stats[axis+'_in_band'] = sum(in_band)
        turn = (step+time_at(1))/12
        errors[axis+'_spin'] = error(d, frame(turn, pi/2*np.sin(12*pi*turn)))
        for rate in (.5, 1., 2., 4.):
            key = axis+'_rate_'+str(rate).rstrip('0').rstrip('.').replace('.', 'p')
            errors[key] = steer(d, groups, d[first], rate) if len(first) else np.array([])
        if axis == 'balanced' and len(first):
            # Two *independent* hinges. The first ray of the group is served
            # at r=.84, the second at r=1. No duplication of a birth in scores.
            order = np.arange(len(d))-first[groups]
            second = np.zeros_like(d[first])
            second[groups[order == 1]] = d[order == 1]
            for rate in (1., 2., 4.):
                inner = steer(d, groups, d[first], rate, Q)
                outer = steer(d, groups, second, rate)
                errors['duo_'+str(int(rate))] = np.where(order == 0, inner,
                                                        np.where(order == 1, outer, 2.))
        elif axis == 'balanced':
            for rate in (1, 2, 4):
                errors['duo_'+str(rate)] = np.array([])
        if axis == 'balanced':
            for key, v in marks.items():
                errors[key+'_aim'] = steer(d, groups, v[first] @ basis.T, 4.) if len(first) else np.array([])
    # Independent fixed channel ports, not a rigid coplanar triad.
    errors['axis_ports'] = error(rays, np.broadcast_to(np.eye(3), (len(step), 3, 3)))
    for key, err in errors.items():
        for radius, label in ((.1, 'wide'), (.05, 'tight')):
            hits = int(sum(err <= radius))
            stats[key+'_'+label] = hits
            if key != 'axis_ports' and not key.startswith('duo_'):
                assert hits <= len(first)
    stats['triple_ticks'] = int(sum(np.bincount(groups) == 3))
    assert stats['balanced_rate_4_tight'] == len(first)
    assert stats['duo_4_tight'] == len(records)-stats['triple_ticks']
    assert stats['axis_ports_wide'] == len(step) and stats['axis_ports_tight'] == 0
    return stats, rays, errors, marks


def abc(x, t, handedness):
    """Exact Beltrami velocity. Time in Lab units. Column order x, y, z."""
    v = np.array([.8, 1.2, 1.])
    a = np.roll(np.sin(x)*v, 1, axis=1)
    b = np.roll(np.cos(x)*v, -1, axis=1)
    return np.exp(-.1*t[:, None])*(handedness*a+b)


def gradient(seed, records, rays, err, marks):
    """Use the entire emitted ensemble to measure a 3D test flow."""
    step = np.array([r[0] for r in records])
    keep = dict(all=np.ones(len(step), bool), z_visible=np.abs(rays[:, 2]) <= BAND,
                combined_nonzero=np.linalg.norm(marks['combined'], axis=1) > .5,
                single_frame=err['balanced_rate_4'] <= .1)
    for h in (1., .1, .01):
        for sign in (-1, 1):
            exact = sign*np.array([[0., 0., 1.], [.8, 0., 0.], [0., 1.2, 0.]])
            def difference(r):
                t = .02*(step + time_at(r))
                y = abc(r*rays, t, sign)-abc(0.*rays, t, sign)
                return y/r, np.exp(.1*t[:, None])*y/r
            raw, outer = difference(h)
            _, inner = difference(Q*h)
            paired = (inner-Q*outer)/(1-Q)
            for name, active in keep.items():
                d = rays[active]
                singular = np.linalg.svd(d, compute_uv=False)
                rank = int(np.sum(singular > 1e-10))
                row = [seed, h, sign, name, len(d), rank]
                if rank < 3:
                    yield (*row, -1., -1., -1., -1.)
                    continue
                def relative(y):
                    fit = np.linalg.lstsq(d, y[active], rcond=None)[0].T
                    return np.linalg.norm(fit-exact)/np.linalg.norm(exact)
                yield (*row, singular[0]/singular[-1], relative(raw), relative(outer), relative(paired))


def study(population, prefix, write):
    summary, flows = [], []
    for seed, records in population:
        stats, rays, errors, marks = assess(seed, records)
        summary.append(tuple(map(int, stats.values())))
        flows.extend(gradient(seed, records, rays, errors, marks))
        if seed == 24:
            assert summary[-1][:7] == (24,1227,825,407,404,416,0)
            flights = [(row[0], row[1], *ray, *(e[i] for e in errors.values()))
                       for i, (row, ray) in enumerate(zip(records, rays, strict=True))]
            check_csv('seed_flights.csv', ('step','channel','dx','dy','dz',*errors), flights, write)
    check_csv(prefix+'counts.csv', tuple(stats), summary, write)
    check_csv(prefix+'gradients.csv',
              ('seed','radius','helicity','selection','n','rank','condition','raw','registered','paired'),
              flows, write)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--lab', type=Path, help='Optional trusted toy-kernel repository for fresh runs')
    args = parser.parse_args()
    study([(24, ledger())], 'seed_', args.write)
    if args.lab:
        from seed_extract import fresh
        population = fresh(args.lab)
    else:
        population = additional()
    study(population, 'fresh_', args.write)
