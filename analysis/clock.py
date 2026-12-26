"""A pair of rigid probes in an exact periodic heat shear.

One scout trajectory, an optional alarm and one causal speed decision.
Only the simulator, scorer and explicitly informed controls have the truth.
Run python analysis/clock.py to replay. Use --write to refresh the CSVs.
"""
import argparse
import csv
from dataclasses import dataclass, replace
from math import log, pi, sqrt
from pathlib import Path

import numpy as np

import tilt

NU = tilt.NU
Q = tilt.Q
CAP = 4096.
GOAL = .90
PLAN = .92
END = .019
COUNT = 304
DTURN = END/COUNT
TURNS = np.arange(COUNT+1)*DTURN
OUTER = tilt.trajectory(TURNS, 'full')[:, 1, 2]
INNER = Q*OUTER
ROOT = Path(__file__).resolve().parent
assert np.all(np.diff(INNER) > 0) and INNER[-1] > .57


def phase(height):
    """Recover the first *geometric* turn fraction, without any velocity data."""
    lo, hi = 0., END
    for _ in range(46):
        m = (lo+hi)*.5
        z = Q**(1+m)*sqrt(.75)*np.sin(pi/2*np.sin(12*pi*m))
        lo, hi = (m, hi) if z < height else (lo, m)
    return hi


@dataclass(frozen=True)
class Move:
    alarm: float = END
    switch: float = END
    speed: float = CAP
    width2: float = 0.
    center: float = 0.
    uncertainty: float = 0.


def clock(move, scout, angle):
    """Elapsed time and integral of speed squared in time (per turn travelled)."""
    first = min(move.alarm, move.switch, angle)
    boost = max(0., min(angle, move.switch)-first)
    last = max(0., angle-move.switch)
    return (first/scout + boost/CAP + last/move.speed,
            (first*scout + boost*CAP + last*move.speed)/angle)


def contrasts(y1, y2, base, epsilon, gap):
    """Log secant and an absolute error allowance. No absolute-level input."""
    a, b = y1-base, y2-base
    if a*b <= 0 or min(abs(a), abs(b)) <= 4*epsilon:
        return None
    # 2*epsilon includes uncertainty in the negative tip used for the baseline.
    # Extra slack is a model allowance, not a general guarantee on mixtures.
    ea = -log(1-2*epsilon/abs(a))
    eb = -log(1-2*epsilon/abs(b))
    return log(abs(a/b))/gap, (ea+eb+1e-4)/gap


def infer(early, late, check):
    """Recover heat age at launch and target position from two secants.
    The middle observation is a consistency check, not a fitting input.
    """
    d0, e0, m0, t0 = early
    d1, e1, m1, t1 = late
    den = abs(d0-d1)-e0-e1
    if den <= 0:
        return None
    s = ((m1-m0)/2 + NU*(t1*d1-t0*d0))/(d0-d1)
    if s <= 0:
        return None
    z = m1+2*(s+NU*t1)*d1
    ds = ((s+NU*t0)*e0 + (s+NU*t1)*e1)/den
    dz = 2*((abs(d1)+e1)*ds+(s+NU*t1)*e1)
    if ds > .10*s or dz > .01:
        return None
    d, e, m, t = check
    if abs(z-m-2*(s+NU*t)*d) > dz+2*((abs(d)+e)*ds+(s+NU*t)*e):
        return None
    return s, z, ds, dz


def temporal(history, z, now, diff, epsilon):
    """Single-tip comparison. Pair successive visits as if at their mean time.

    Their gains and widths can differ, so this is only a local approximation.
    """
    if abs(diff) <= 4*epsilon or (history and history[-1][2]*diff < 0):
        history.clear()
    if abs(diff) <= 4*epsilon:
        return
    history.append((z, now, diff, -log(1-2*epsilon/abs(diff))))
    for lag in (1, 2, 4, 8, 16, 32, 64):
        if 3*lag >= len(history):
            break
        def pair(k):
            o, t1, a, ea = history[-1-k*lag]
            i, t0, b, eb = history[-1-(k+1)*lag]
            return log(abs(a/b))/(o-i), (ea+eb+1e-4)/(o-i), (o+i)/2, (t1+t0)/2
        yield infer(pair(2), pair(0), pair(1))


def paired(visits, sec, mid, now):
    if sec is not None:
        visits.append((*sec, mid, now))
        for span in (2, 4, 8, 16, 32, 64, 128):
            if span >= len(visits):
                break
            yield infer(visits[-1-span], visits[-1], visits[-1-span//2])


def policy(stream, scout, epsilon, rule):
    """Generator receives only visited positions' noisy velocities and times.

    Each yield requests the next speed. A return commits to one speed for
    the rest of the fixed horizon. No input exposes peak, location or width.
    """
    visits = []
    alarm = END
    for k, (now, outer, inner, minus_outer, minus_inner) in enumerate(stream):
        p, o, i = TURNS[k], OUTER[k], INNER[k]
        if rule == 'inner_alarm':
            detect = abs(inner-minus_inner) > 8*epsilon
        else:
            detect = abs(outer-minus_outer) > 8*epsilon
        if rule in ('inner_alarm', 'outer_alarm', 'relay') and detect and alarm == END:
            alarm = p
            if rule != 'relay':
                return Move(alarm=alarm)
        if rule in ('inner_alarm', 'outer_alarm') or i < .13:
            yield CAP if alarm < END else scout
            continue
        if rule == 'inner_history':
            estimates = temporal(visits, i, now, inner-minus_inner, epsilon)
        elif rule == 'outer_history':
            estimates = temporal(visits, o, now, outer-minus_outer, epsilon)
        else:
            sec = contrasts(outer, inner, minus_outer, epsilon, o-i)
            estimates = paired(visits, sec, (i+o)/2, now)
        for est in estimates:
            if est is None:
                continue
            s, z, ds, dz = est
            if not (i < z-dz and z+dz <= INNER[-1]):
                continue
            remaining = phase(z+dz)-p
            time_left = (s-ds)*(PLAN**-2-1)/NU-now
            v = CAP if time_left <= 0 else min(CAP, max(1., remaining/time_left))
            return Move(alarm, p, v, s, z, ds)
        yield CAP if alarm < END else scout
    return Move(alarm=alarm)


class Readings:
    """Observation-only interface. Each requested turn is consumed once."""
    def __init__(self, rows):
        self._rows = iter(rows)
        self.expected = 0.

    def __iter__(self):
        for row in self._rows:
            assert abs(row[0]-self.expected) < 1e-14
            yield row


def choose(rows, scout, epsilon, rule):
    obs = Readings(rows)
    agent = policy(obs, scout, epsilon, rule)
    try:
        while True:
            request = next(agent)
            obs.expected += DTURN/request
    except StopIteration as end:
        return end.value


@dataclass(frozen=True)
class Truth:
    s: float
    center: float
    gain: float
    offset: float
    noise: np.ndarray


def cases(seed, count, lane='main'):
    rng = np.random.default_rng(seed)
    for _ in range(count):
        level = rng.uniform(8., 20.) if lane == 'main' else rng.uniform(22., 44.)
        yield Truth(2.**(-level), rng.uniform(.35, .57), rng.choice([-1., 1.])*2**rng.uniform(-1, 1),
                    rng.uniform(-2., 2.), rng.uniform(-1, 1, (COUNT+1, 5)))


def sensors(case, times, epsilon, mixed=False):
    """B_outer, B_inner and their opposites. A fifth noise draw is reserved for A."""
    z = np.stack((OUTER, INNER, -OUTER, -INNER), axis=1)
    a = case.s + NU*times[:, None]
    def component(center):
        return tilt.kernel(a, z-center, images=1)[0]-1
    profile = component(case.center)
    if mixed:
        # A nuisance component with its own age, same normalizer as the target.
        shift, age, amplitude = mixed
        profile += amplitude*(tilt.kernel(age*case.s + NU*times[:, None],
                                          z-case.center+shift, images=1)[0]-1)
    c = 1/sqrt(tilt.kernel(2*case.s, 0.)[0]-1)
    y = case.offset+case.gain*c*profile+epsilon*case.noise[:, :4]
    return np.column_stack((times, y))


def observe(case, scout, epsilon, mixed=False):
    assert 1. <= scout <= CAP and epsilon > 0.
    # Precompute each possible scout prefix. The streaming controller cannot
    # inspect future rows. An alarm changes the timestamps of the later samples.
    rows = sensors(case, TURNS/scout, epsilon, mixed)
    outer = choose(rows, scout, epsilon, 'outer_alarm')
    turns = np.minimum(TURNS, outer.alarm)/scout+np.maximum(TURNS-outer.alarm, 0.)/CAP
    boosted = sensors(case, turns, epsilon, mixed)
    relay = choose(boosted, scout, epsilon, 'relay')
    assert relay.alarm == outer.alarm or relay.switch < outer.alarm
    moves = dict(scales=choose(rows, scout, epsilon, 'scales'), relay=relay,
                 outer_alarm=outer, inner_alarm=choose(rows, scout, epsilon, 'inner_alarm'),
                 inner_history=choose(rows, scout, epsilon, 'inner_history'),
                 outer_history=choose(rows, scout, epsilon, 'outer_history'))
    # First validated estimate wins. Both candidate prefixes run at scout speed.
    moves['race'] = min((moves['scales'], moves['outer_history']), key=lambda m: m.switch)
    # Follow-up after the equal-width distractor test. Use the inferred age,
    # but budget enough time to reach the end of the entire search arc.
    lead = moves['outer_history']
    if lead.width2:
        left = (lead.width2-lead.uncertainty)*(PLAN**-2-1)/NU-lead.switch/scout
        speed = CAP if left <= 0 else min(CAP, max(1., (END-lead.switch)/left))
        assert speed >= lead.speed-1e-8
        moves['guard'] = replace(lead, speed=speed)
    else:
        moves['guard'] = lead
    return moves


def fixed(v):
    return Move(switch=0., speed=float(v))


PLANS = ('scales', 'relay', 'inner_history', 'outer_history', 'race', 'guard')
FIELDS = ('case', 'rule', 's', 'z', 'cross', 'switch', 's_hat', 'z_hat', 'post_speed',
          'arrival', 'fraction', 'effort', 'hit', 'before', 'alarm_before', 'ds',
          'alarm', 'sampled', 'sample_hit', 'budget_possible')
STATS = ('suite', 'rule', 'count', 'hit', 'sample_hit', 'committed_before', 'within_10pct',
         'mean_fraction', 'mean_effort', 'median_s_error', 'fixed_budget_possible', 'alarm_before')


def peak(s, t):
    return tilt.kernel(s+NU*t, 0., images=1)[0]-1


def sample_peak(case, move, scout):
    """Largest original-component fraction on the actual 305 observation turns."""
    start = min(move.alarm, move.switch)
    times = (np.minimum(TURNS, start)/scout +
             np.clip(TURNS-start, 0., move.switch-start)/CAP +
             np.maximum(TURNS-move.switch, 0.)/move.speed)
    assert abs(times[-1] - clock(move, scout, END)[0]) < 1e-14
    return np.max(tilt.kernel(case.s+NU*times, INNER-case.center, images=1)[0]-1)


def run(samples, scout, epsilon, mixed=False):
    decisions = [observe(c, scout, epsilon, mixed) for c in samples]
    for name in PLANS:
        costs = [clock(d[name], scout, END)[1] for d in decisions]
        same_cost = float(np.mean(costs))
        for j, d in enumerate(decisions):
            d['matched_'+name] = fixed(same_cost)
            d['case_'+name] = fixed(costs[j])
            other = decisions[(j+1) % len(samples)][name]
            d['shifted_'+name] = replace(other, width2=0., center=0., uncertainty=0.)
    for j, (d, case) in enumerate(zip(decisions, samples, strict=True)):
        cross = phase(case.center)
        d.update(scout=fixed(scout), cap=fixed(CAP), informed=fixed(np.clip(NU/case.s, 1., CAP)),
                 deadline=fixed(np.clip(NU*cross/(case.s*(PLAN**-2-1)), 1., CAP)))
        initial = peak(case.s, 0.)
        if not mixed:
            for name in ('scales', 'relay'):
                fit = d[name]
                if fit.width2:
                    assert abs(fit.width2-case.s) <= fit.uncertainty + 1e-12
        for rule, move in d.items():
            t, effort = clock(move, scout, cross)[0], clock(move, scout, END)[1]
            assert 1.-1e-9 <= effort <= CAP+1e-9 and t >= cross/CAP-1e-15
            ratio = peak(case.s, t)/initial
            observed = sample_peak(case, move, scout)/initial
            # A common per-case effort allowance must also cover the remaining
            # arc at speed >= 1. This bound is on center crossing, not sampling.
            lower = max(cross/CAP, cross**2/(END*effort-(END-cross)))
            assert t >= lower-1e-13
            yield (j, rule, case.s, case.center, cross, move.switch, move.width2, move.center,
                   move.speed, t, ratio, effort, int(ratio >= GOAL), int(move.width2 > 0 and move.switch < cross),
                   int(move.alarm < cross), move.uncertainty, move.alarm, observed, int(observed >= GOAL),
                   int(peak(case.s, lower)/initial >= GOAL))


def summary(suite, data):
    table = {}
    for rule in sorted({r[1] for r in data}):
        a = np.array([r[2:] for r in data if r[1] == rule])
        c = dict(zip(FIELDS[2:], a.T, strict=True))
        before = c['before'] > 0
        errors = abs(c['s_hat'][before]/c['s'][before]-1)
        table[rule] = (suite, rule, len(a), int(sum(c['hit'])), int(sum(c['sample_hit'])),
                       int(sum(before)), int(sum(errors <= .1)), np.mean(c['fraction']),
                       np.mean(c['effort']), np.median(errors) if len(errors) else -1.,
                       int(sum(c['budget_possible'])), int(sum(c['alarm_before'])))
    for name in PLANS:
        for prefix in ('matched_', 'case_', 'shifted_'):
            assert abs(table[name][8]-table[prefix+name][8]) < 1e-9
        assert table[name][3] <= table['cap'][3]
    return list(table.values())


def checks():
    # Arbitrary gain and pedestal at each visit. Equal slopes demand refusal.
    s, z = .002, .42
    def visit(t, m, gain, base):
        def u(x):
            return base+gain*np.exp(-(x-z)**2/(4*(s+NU*t)))
        d, _ = contrasts(u(m+.01), u(m-.01), base, 0., .02)
        return d, 1e-9, m, t
    a, b, c = visit(0., .26, 8., 1.), visit(.003, .32, -3., -2.), visit(.001, .28, .3, 1.)
    np.testing.assert_allclose(infer(a, b, c)[:2], (s, z), rtol=1e-10)
    assert infer(a, a, c) is None and contrasts(1., 1., 1., .01, .02) is None
    np.testing.assert_allclose(INNER[::8], [Q**(1+t)*sqrt(.75)*np.sin(pi/2*np.sin(12*pi*t))
                                           for t in TURNS[::8]], atol=2e-15)
    # A hard stop immediately after deciding must preserve that decision.
    count = 0
    for case in cases(834, 8):
        rows = sensors(case, TURNS/256, 1e-4)
        for name in ('scales', 'outer_history', 'inner_history'):
            plan = choose(rows, 256, 1e-4, name)
            if plan.switch < END:
                prefix = rows[:round(plan.switch/DTURN)+1]
                assert plan == choose(prefix, 256, 1e-4, name)
                count += 1
    assert count >= 8


def check_csv(name, fields, data, write):
    path = ROOT/name
    if write:
        with path.open('w', newline='', encoding='utf-8') as out:
            w = csv.writer(out, lineterminator='\n')
            w.writerow(fields)
            w.writerows(data)
    else:
        with path.open(newline='', encoding='utf-8') as src:
            rows = csv.reader(src)
            assert tuple(next(rows)) == fields
            loaded = list(rows)
        assert len(loaded) == len(data)
        for field, stored, new in zip(fields, zip(*loaded, strict=True), zip(*data, strict=True), strict=True):
            if isinstance(new[0], (int, str)):
                assert stored == tuple(map(str, new)), (name, field)
            else:
                np.testing.assert_allclose(np.array(stored, float), new, rtol=2e-7, atol=2e-9,
                                           err_msg=name+' '+field)
    print(name, len(data), 'rows', flush=True)


def main(write):
    checks()
    main_cases = list(cases(260271, 512))
    fine = list(cases(260272, 256, 'thin'))
    fresh = list(cases(260273, 512))
    pinned = [Truth(2.**-n, .5, 1., 0., np.zeros((COUNT+1, 5))) for n in tilt.LEVELS]
    total, evidence = [], []
    for suite, samples, scout, epsilon, mixed in [
            ('base', main_cases, 256, 1e-4, False),
            ('fast', main_cases, 4096, 1e-4, False),
            ('medium', main_cases, 1024, 1e-4, False),
            ('slow', main_cases, 32, 1e-4, False),
            ('quiet', main_cases, 256, 1e-8, False),
            ('noisy', main_cases, 256, .01, False),
            ('mixed', main_cases, 4096, 1e-4, (.12, 1., .4)),
            ('new_single', fresh, 4096, 1e-4, False),
            ('new_equal', fresh, 4096, 1e-4, (.09, 1., .6)),
            ('new_narrow', fresh, 4096, 1e-4, (.09, .5, .6)),
            ('new_wide', fresh, 4096, 1e-4, (.09, 2., .6)),
            ('thin', fine, 4096, 1e-4, False),
            ('pinned', pinned, 4096, 1e-4, False)]:
        data = list(run(samples, scout, epsilon, mixed))
        total.extend(summary(suite, data))
        if suite in ('base', 'fast', 'mixed', 'pinned', 'new_equal', 'new_wide', 'new_narrow'):
            evidence.extend((suite, *r) for r in data if r[1] in ('guard', 'outer_history')
                            or (suite in ('base', 'fast', 'mixed') and r[1] in ('cap', 'scales'))
                            or suite == 'pinned')
        print(suite, 'complete', flush=True)
    check_csv('clock_summary.csv', STATS, total, write)
    check_csv('clock_cases.csv', ('suite', *FIELDS), evidence, write)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
