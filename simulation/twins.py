"""Periodic twins with matched two-radius measurements in free space."""
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor
import argparse
import csv
import numpy as np
from vortices import Box, HERE, compare, save

F = Fraction(-222867752118994416, 206833077323150545)
G = Fraction(50557812962716608, 206833077323150545)
Q = Fraction(21, 25)
NU = .1
END = .04


def polynomial():
    # P(s) exp(-3s) is the additional angular speed. Check both moments.
    p = np.array([0, Fraction(1)], dtype=object)
    for b in (1, 1, 1/Q**2, 1/Q**2):
        p = np.convolve(p, [1, -b])
    p = np.convolve(p, [1, F, G])
    m = [Fraction(1)]
    for n in range(len(p)):
        m.append(m[-1]*(5+2*n)/8)
    for j in range(2):
        if sum(c*m[n+j] for n, c in enumerate(p)) != 0:
            raise ArithmeticError("Whole-space moment mismatch")
    return p.astype(float)


def initial(box, sign, coeff=None):
    x, y, z = box.k
    # E=exp(-s) corresponds to a Gaussian of width 1/sqrt(2).
    base = np.exp(-box.k2/4)/(4*np.pi)**1.5
    a = base/8
    b = base/2
    # Fourier transform of (-y,x,0) s^j exp(-3s) via (-d/dλ)^j.
    t = box.k2/12
    past, now, weight = 0., 1., 1.
    total = np.zeros_like(t)
    for j, c in enumerate(polynomial() if coeff is None else coeff):
        total += c*weight*now
        past, now = now, ((2*j + 2.5 - t)*now - (j+1.5)*past)/(j+1)
        weight *= (j+1)/3
    b += sign*total*np.exp(-t)/(6*(12*np.pi)**1.5)
    u = 1j*box.keep*np.stack((x*z*z*a+y*b, y*z*z*a-x*b, -z*(x*x+y*y)*a))
    return u


def pin_readings(box, u):
    # Six endpoints for each of the two radii, no interpolation on the grid.
    kx, ky, kz = box.k
    horizontal = np.sum(u*np.where(kz == 0, 1, 2), axis=3)
    readings = []
    for r in (1., float(Q)):
        for angle in np.arange(6)*np.pi/3:
            phase = kx[:, :, 0]*r*np.cos(angle) + ky[:, :, 0]*r*np.sin(angle)
            readings.append(np.sum(horizontal*np.exp(1j*phase), axis=(1, 2)).real)
    return np.array(readings)


def physical_speed(s, sign, f, g):
    p = s*(1-s)**2*(1-s/float(Q)**2)**2*(1+f*s+g*s*s)
    return np.exp(-s) + sign*p*np.exp(-3*s)


def image_check(box, u, sign, f=float(F), g=float(G)):
    # Reference values from direct summation at 3 off-axis grid points.
    samples = box.physical(u)
    shifts = np.array(list(np.ndindex(5, 5, 5))) - 2
    errors = []
    for idx in [(3, 4, 1), (11, 15, 2), (box.n-1, 2, 3)]:
        x, y, z = (2*np.pi*(shifts + np.array(idx)/box.n)).T
        r2 = x*x+y*y
        s = r2+z*z
        b = physical_speed(s, sign, f, g)
        c = -.5*(1-2*z*z)*np.exp(-s)
        ref = np.array([c*x-b*y, c*y+b*x, z*(1-r2)*np.exp(-s)]).sum(axis=1)
        errors.append(np.linalg.norm(ref-samples[(slice(None), *idx)]))
    return max(errors)


def worker(job):
    n, steps = job
    box = Box(n)
    h = END/steps
    pair = {}
    for name, sign in (("plus", 1), ("minus", -1), ("plain", 0)):
        if sign == 0 and (n, steps) != (72, 8):
            continue
        u = initial(box, sign)
        defect = image_check(box, u, sign)
        for i in range(steps+1):
            if i % (steps//2) == 0:
                out = box.observe(u, NU, h)
                if n >= 72 and i == 0:
                    if max(defect, abs(out["spin"]-1), abs(out["spin_rate"]-sign)) > 1e-6:
                        raise ArithmeticError("Projected starting data exceed tolerance")
                row = dict(case=name, n=n, steps=steps, time=i*h, image_error_t0=defect,
                           **out)
                pair[name, i] = (row, pin_readings(box, u))
            if i < steps:
                u = box.step(u, NU, h)
    for (name, i), (row, pins) in pair.items():
        reference, base = pair["plus", i]
        for field in ("energy", "enstrophy", "spin", "spin_rate"):
            row[field+"_vs_plus"] = row[field] - reference[field]
        row["pin_gap_vs_plus"] = np.max(np.linalg.norm(pins-base, axis=1))
        if n >= 72 and i == 0 and row["pin_gap_vs_plus"] > 1e-8:
            raise ArithmeticError("Pin disagreement")
    print(n, steps, *(pair[c, steps][0]["spin"] for c in ("plus", "minus")), flush=True)
    return [row for row, pins in pair.values()]


def rematched():
    """Static periodic control. Null the discrete cross terms at the retained modes."""
    box = Box(90)
    base = initial(box, 0)
    core = np.array([0., 1.])
    for b in (1, 1, float(Q)**-2, float(Q)**-2):
        core = np.convolve(core, [1., -b])
    weight = np.where(box.k[2] == 0, 1, 2)*base.conj()
    columns = []
    for j in range(3):
        mode = initial(box, 1, np.pad(core, (j, 0))) - base
        contraction = np.sum((weight*mode).real, axis=0)
        columns.append([contraction.sum(), (box.k2*contraction).sum()])
    moment = np.array(columns).T
    f, g = np.linalg.solve(moment[:, 1:], -moment[:, 0])
    print("Discrete coefficients:", f, g)
    p = np.convolve(core, [1., f, g])
    rows = []
    for sign in (1, -1):
        u = initial(box, sign, p)
        obs = box.observe(u, NU, END/8)
        pins = pin_readings(box, u)
        if sign == 1:
            ref, ref_pins = obs, pins
        row = dict(case="fitPlus" if sign == 1 else "fitMinus", n=90, steps=0, time=0.,
                   image_error_t0=image_check(box, u, sign, f, g), **obs)
        for field in ("energy", "enstrophy", "spin", "spin_rate"):
            row[field+"_vs_plus"] = obs[field]-ref[field]
        row["pin_gap_vs_plus"] = np.max(np.linalg.norm(pins-ref_pins, axis=1))
        if max(abs(row[key]) for key in ("energy_vs_plus", "enstrophy_vs_plus",
                                          "pin_gap_vs_plus", "spin_vs_plus")) > 1e-12:
            raise ArithmeticError("Periodic control mismatch")
        if abs(obs["spin_rate"]-sign) > 1e-10:
            raise ArithmeticError("Periodic control spin derivative mismatch")
        rows.append(row)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    jobs = [(90, 8), (72, 16), (72, 8), (60, 8), (48, 8)]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        rows = [r for results in pool.map(worker, jobs) for r in results]
    rows.extend(rematched())
    path = HERE/"twins.csv"
    if args.write:
        save(rows, path)
    with path.open(encoding="ascii") as f:
        compare(rows, list(csv.DictReader(f)))
    print("Verified", len(rows), "observations")


if __name__ == "__main__":
    main()
