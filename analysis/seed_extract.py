"""Optional provenance check for the seed ledger. Requires a trusted toy Lab checkout.

From this repository, using the toy Lab's environment:
    python -B analysis/seed_extract.py ../tri-octagon-toy-kernel [--more] [--write]

Check the public seed-24 trace and welded shell. Add --more to include
preparations 25–36. Only --write changes the offline assets. Neither mode
starts a Lab server or writes Lab results.
"""
import argparse
import csv
import json
from pathlib import Path
import re
import sys

import numpy as np

OUT = Path(__file__).resolve().parents[1] / 'examples' / 'seed-data.js'
RUN = '20261224-221506-46baac'
FIELDS = ['phase', 'J_eff'] + [
    f'{key}{j}' for key in ('Z_vec', 'Z_chiral', 'Z_macro') for j in range(3)
]


def setup(root):
    lab = Path(root).resolve() / 'notebook' / 'TriOcta_Lab'
    run = lab / 'runs' / RUN
    params = json.loads((run / 'config.json').read_text(encoding='utf-8'))['params']
    sys.path.insert(0, str(lab))
    import experiment
    if Path(experiment.__file__).resolve().parent != lab:
        raise RuntimeError('A different Lab was imported. Start in a fresh process.')
    return run, params, experiment


def observations(p, h, lab, trace=None):
    """Observe as Lab experiment.observe does, without its filesystem writes."""
    from diagnose_bottom_lid import summarize_run

    n = int(summarize_run(h)['finite_last_step']) + 1
    if n < 1 or (trace is not None and n != len(trace)):
        raise ValueError(f"Seed {p['seed']}: unexpected finite prefix {n}")
    if trace is not None and (p['emission_mode'] != 'partial' or p['require_coherence']):
        raise ValueError('The reference check assumes the seed-24 partial gates')
    gates = [lab.GapGate(
        n_sectors=p['n_sectors'], gap_center_deg=p[f'gap_center{j}'],
        gap_width_deg=p['gap_width_deg'], require_coherence=p['require_coherence'],
        coherence_min=p['coherence_min'], mode=p['emission_mode']
    ) for j in range(3)]
    jeff = lab.compute_jeff_series({'Omega': h['Omega'][:n]})
    rows = []
    for i in range(n):
        om = h['Omega'][i]
        _, phase, _ = lab.triad_coherence(om)
        state = lab.ModelState(om, phi_index=int(h['phi_index'][i]))
        # The initial row has no prior update and is never an emission.
        mask = sum(1 << j for j, gate in enumerate(gates)
                   if i and j in lab.check_emission(state, gate)['channels'])
        if trace is not None:
            record = trace[i]
            # Also derive the mask from the CSV alone. The gates use 24 sectors,
            # whereas the macro vector below uses the 12-position phase counter.
            counter = int(record['phi_index'])
            az = 360 * counter / p['n_sectors']
            csv_mask = sum(
                1 << j for j in range(3) if i and
                abs((az + np.degrees(float(record[f'arg{j}'])) -
                     p[f'gap_center{j}'] + 180) % 360 - 180) <= p['gap_width_deg']
            )
            if counter != state.phi_index or int(record['emission']) != mask or csv_mask != mask:
                raise ValueError(f'Gate disagreement at tick {i}')
            # Check the two chirality observables separately. Row zero precedes update_z.
            a, b, c = om
            ch = np.imag([b.conjugate()*c, c.conjugate()*a, a.conjugate()*b])
            theta = 2*np.pi*state.phi_index/p['d24_steps']
            k = np.linalg.norm(om)
            z = (p['lambda_vp']*(k/(1+k))*np.cos(3*(theta-p['theta_lock']))
                 * np.exp(-p['gamma']*h['t'][i]))
            macro = z*np.array([np.cos(theta), np.sin(theta), 1.])
            if not i:
                ch[:] = macro[:] = 0.
            zvec = p['z_alpha']*macro + p['z_beta']*ch
            expected = [phase, np.imag(a*b.conjugate()*c), *zvec, *ch, *macro]
            values = [float(record[key]) for key in FIELDS]
            # Preserve even the sub-threshold entries verbatim. They do not
            # thereby become reliable directions.
            if values[2:] != [*h['Z_vec'][i], *h['Z_chiral'][i], *h['Z_macro'][i]]:
                raise ValueError(f'Trace and saved Z history disagree at tick {i}')
            if not np.allclose(values, expected, rtol=2e-13, atol=1e-15):
                raise ValueError(f'Observable disagreement at tick {i}')
        elif mask:
            values = list(map(float, [phase, jeff[i], *h['Z_vec'][i],
                                      *h['Z_chiral'][i], *h['Z_macro'][i]]))
        if mask:
            if not np.isfinite(values).all():
                raise ValueError(f"Seed {p['seed']}: nonfinite emission at tick {i}")
            rows.extend([i, j, *values] for j in range(3) if mask & (1 << j))
    return rows


def check_world(rows):
    """Compare the lane formula at several ages with the actual decoupled SeedWorld."""
    from seed_entities import SeedWorld

    world = SeedWorld(dt=1., drag=.02)
    for tick, j, phase, *_ in rows:
        v = np.eye(3)[j]
        v[np.arange(3) != j] = .1*np.array([np.cos(phase), np.sin(phase)])
        world.spawn(tick, j, np.zeros(3), v/np.linalg.norm(v))
    v0 = np.array([e.vel0 for e in world.entities])
    # Cohort replay by age. Patch 39 calls step() on the birth tick.
    for age in range(1, 33):
        world.step()
        if age in (1, 2, 8, 32):
            np.testing.assert_allclose([e.pos for e in world.entities],
                                       v0*(.98*(1-.98**age)/.02), rtol=1e-13, atol=1e-14)


def fresh(root):
    """Yield (preparation seed, all per-channel births) for 25 through 36."""
    _, base, lab = setup(root)
    for seed in range(25, 37):
        p = dict(base, seed=seed)
        with np.errstate(over='ignore', invalid='ignore', divide='ignore'):
            rows = observations(p, lab.trajectory(p), lab)
        yield seed, rows


def shell(root):
    """Extract panel and gap vertex IDs directly, without executing JavaScript."""
    notebook = Path(root) / 'notebook'
    geometry = json.loads((notebook / '043_Monster_Cube' / 'geometry.json').read_text(encoding='utf-8'))
    flow = (notebook / 'TriOcta_Lab' / 'web' / 'return-flow.js').read_text(encoding='utf-8')
    match = re.search(r'export\s+const\s+gaps\s*=\s*([\[\]\s,\d]+)', flow)
    if not match:
        raise ValueError('Missing TriOcta Lab gap definition')
    upper, lower = json.loads(match[1])
    gaps = upper + lower  # Upper A, B, C and lower A, B, C.
    points, panels = geometry['shell'], geometry['faces']
    xyz = np.array(points)
    if (xyz.shape != (18, 3) or np.unique(xyz, axis=0).shape != xyz.shape
            or np.shape(panels) != (3, 8) or np.shape(gaps) != (6, 3)
            or set(sum(panels, [])) != set(range(18)) or sorted(sum(gaps, [])) != list(range(18))):
        raise ValueError('Unexpected shell topology')
    # Research 047: centroid azimuths 90°, 210°, 330° on each side.
    angle = np.deg2rad([90, 210, 330] * 2)
    rho = 1 / np.sqrt(6)
    z = (1/np.sqrt(2) + .5)/3
    expected = np.column_stack((rho*np.cos(angle), rho*np.sin(angle), [z]*3 + [-z]*3))
    np.testing.assert_allclose(xyz[gaps].mean(axis=1), expected, atol=2e-15, rtol=0)
    return dict(points=points, panels=panels, gaps=gaps)


def compact(data):
    return json.dumps(data, separators=(',', ':'), allow_nan=False)


def array(rows):
    return '[\n' + ',\n'.join(map(compact, rows)) + '\n]' if rows else '[]'


def asset(path, name, body, write):
    data = f'globalThis.{name} = {body};\n'
    if write:
        path.write_text(data, encoding='utf-8', newline='\n')
    if path.read_text(encoding='utf-8') != data:
        raise ValueError(f'{path.name} differs from checked source')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path, help='tri-octagon-toy-kernel checkout')
    parser.add_argument('--write', action='store_true', help='refresh the offline assets')
    parser.add_argument('--more', action='store_true', help='also run preparations 25–36')
    args = parser.parse_args()
    run, params, lab = setup(args.root)
    with (run / 'trace.csv').open(encoding='utf-8', newline='') as f:
        trace = list(csv.DictReader(f))
    with np.load(run / 'history.npz', allow_pickle=False) as archive:
        h = {k: archive[k] for k in archive.files}
    rows = observations(params, h, lab, trace)
    check_world(rows)
    counts = [sum(r[1] == j for r in rows) for j in range(3)]
    ticks = len({r[0] for r in rows})
    if ticks != 825 or counts != [407, 404, 416]:
        raise ValueError(f'Unexpected ledger: {ticks} ticks, {counts} births by channel')
    asset(OUT, 'SEED_DATA', array(rows), args.write)
    asset(OUT.with_name('torus-shell.js'), 'TORUS_SHELL', compact(shell(args.root)), args.write)
    print(f'Checked {len(trace)} observations, {ticks} emitting ticks, '
          f'{len(rows)} births {counts}, SeedWorld replay and six gap centroids.')
    if args.more:
        more = dict(fresh(args.root))
        groups = [f'"{seed}":{array(records)}' for seed, records in more.items()]
        asset(OUT.with_name('seed-more.js'), 'SEED_MORE', '{\n' + ',\n'.join(groups) + '\n}', args.write)
        print(f'Checked {len(more)} new preparations, {sum(map(len, more.values()))} births.')


if __name__ == '__main__':
    main()
