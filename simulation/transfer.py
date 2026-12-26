"""Dyadic fluxes in the projected periodic equation. Positive is outward."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
import numpy as np

from vortices import Box, Case, HERE, FINAL, compare, save

STEPS = 36
CASES = [Case("co"), Case("matchE", sign=-1, match="energy"),
         Case("compress", axial=-1)]


def balance(box, u, case, step):
    # Positive k_z frequencies represent a conjugate pair. Nyquist is masked.
    weight = np.where(box.k[2] == 0, 1., 2.)
    dot = lambda v: weight*np.sum((u.conj()*v).real, axis=0)
    twice = dot(u)
    nonlinear = dot(box.rhs(u, 0.))
    diss = case.nu*box.k2*twice
    derivative = dot(box.rhs(u, case.nu))
    fields = [twice/2, nonlinear, diss, derivative]
    checks = box.observe(u, case.nu, FINAL/STEPS)
    references = [checks["energy"], 0., 2*case.nu*checks["enstrophy"],
                  -2*case.nu*checks["enstrophy"]]
    # The k²-weighted sum of all nonlinear transfers gives mean stretching.
    np.testing.assert_allclose((box.k2*nonlinear).sum(), checks["production"],
                               rtol=0, atol=1e-13)
    prev, covered = 0, np.zeros_like(box.keep)
    summed = np.zeros(4)
    rows = []
    # Last radius contains the corners of the retained cube on both meshes.
    for radius in (1, 2, 4, 8, 16, 64):
        low = box.keep & (box.k2 <= radius**2)
        shell = low & ~covered
        if not shell.any() or np.any(covered & ~low):
            raise ArithmeticError("Broken shell partition")
        covered |= shell
        increments = np.array([field[shell].sum() for field in fields])
        summed += increments
        direct = np.array([field[low].sum() for field in fields])
        np.testing.assert_allclose(summed, direct, rtol=0, atol=1e-13)
        energy, transfer, loss, rate = increments
        flux = -direct[1]
        np.testing.assert_allclose([rate, direct[3]], [transfer-loss, -flux-direct[2]],
                                   rtol=0, atol=1e-13)
        rows.append(dict(case=case.name, n=box.n, time=step*(FINAL/STEPS),
                         lower=prev, upper=radius, band_energy=energy,
                         band_transfer=transfer, band_dissipation=loss,
                         band_rate=rate, flux=flux, low_energy=direct[0],
                         low_dissipation=direct[2], low_rate=direct[3]))
        prev = radius
    np.testing.assert_array_equal(covered, box.keep)
    np.testing.assert_allclose(summed, references, rtol=0, atol=1e-13)
    return rows


def worker(job):
    case, n = job
    box = Box(n)
    u = box.initial(case)
    rows = []
    for step in range(STEPS+1):
        if step % 12 == 0:
            rows.extend(balance(box, u, case, step))
        if step < STEPS:
            u = box.step(u, case.nu, FINAL/STEPS)
    print(case.name, n, [f"{r['flux']:.6g}" for r in rows[-6:]], flush=True)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        rows = [row for result in pool.map(worker, [(case, n) for n in (72, 48)
                                                     for case in CASES]) for row in result]
    # Flipping meridional velocity changes the initial sign of cubic transfer.
    for n in (48, 72):
        flux = lambda label: np.array([r["flux"] for r in rows if r["case"] == label
                                       and r["time"] == 0 and r["n"] == n])
        np.testing.assert_allclose(flux("co"), -flux("compress"), rtol=0, atol=1e-13)
    path = HERE/"transfer.csv"
    if args.write:
        save(rows, path)
    with path.open(encoding="ascii") as f:
        compare(rows, list(csv.DictReader(f)))
    print("Verified", len(rows), "shells")


if __name__ == "__main__":
    main()
