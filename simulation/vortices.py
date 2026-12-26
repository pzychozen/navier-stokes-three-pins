"""Small finite-time simulation. Periodic box of side 2π, zero mean, no forcing."""
from __future__ import annotations
import argparse
import csv
import math
from dataclasses import dataclass
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
AXES = (1, 2, 3)
WIDTH = 0.90
FINAL = 0.6


def cross(a, b):
    return np.stack((a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
                     a[0]*b[1]-a[1]*b[0]))


def swirl_inner(s, t, moment=0):
    """Box mean dot product of the two unit swirls or of their curls.

    In the infinite Fourier sum the tensor factors separate. Terms beyond 40
    underflow or are negligible at the widths used here.
    """
    k2 = np.arange(-40, 41, dtype=float)**2
    w = np.exp(-0.5*(s*s+t*t)*k2)
    i0, i2, i4 = w.sum(), (w*k2).sum(), (w*k2*k2).sum()
    factor = (s*t)**5/(2*np.pi)**3
    if moment == 0:
        return factor*2*i2*i0**2
    return factor*(2*i4*i0**2 + 4*i2**2*i0)


@dataclass(frozen=True)
class Case:
    name: str
    ratio: float = 0.78
    sign: int = 1
    match: str = "raw"
    axial: int = 1
    nu: float = 0.04
    reverse: int = 1

    def gain(self):
        if self.match == "raw":
            return 1.
        s, t = WIDTH, WIDTH*self.ratio
        m = {"energy": 0, "enstrophy": 1}[self.match]
        aa = 0.75**2*swirl_inner(s, s, m) + swirl_inner(t, t, m)
        ab = 1.5*swirl_inner(s, t, m)
        return math.sqrt((aa+ab)/(aa+self.sign*ab))


class Box:
    def __init__(self, n):
        self.n = n
        self.cut = (n-1)//3
        f = np.rint(np.fft.fftfreq(n)*n)
        g = np.rint(np.fft.rfftfreq(n)*n)
        self.k = np.meshgrid(f, f, g, indexing="ij", sparse=True)
        self.k2 = sum(ki**2 for ki in self.k)
        self.keep = np.logical_and.reduce(np.broadcast_arrays(
            *(abs(ki) <= self.cut for ki in self.k)))
        self.inv = 1/np.where(self.k2 == 0, 1, self.k2)
        self.shape = (n,)*3

    def physical(self, v):
        return np.fft.irfftn(v, s=self.shape, axes=AXES, norm="forward")

    def spectral(self, v):
        return np.fft.rfftn(v, axes=AXES, norm="forward")

    def curl(self, v):
        return 1j*cross(self.k, v)

    def project(self, v):
        q = sum(ki*vi for ki, vi in zip(self.k, v))*self.inv
        for j, kj in enumerate(self.k):
            v[j] = (v[j] - kj*q)*self.keep
        v[:, 0, 0, 0] = 0.
        return v

    def initial(self, case):
        # Exact Fourier coefficients of the Gaussian image sum, then truncate.
        x, y, z = self.k
        a, b = 0., 0.
        for width, spin in [(WIDTH, .75), (WIDTH*case.ratio, case.sign)]:
            g = (width/math.sqrt(2*np.pi))**3*np.exp(-.5*width**2*self.k2)
            a += 0.5*case.axial*width**4*g
            b += spin*case.reverse*case.gain()*width**2*g
        return 1j*self.keep*np.stack((x*z*z*a + y*b, y*z*z*a - x*b,
                                     -z*(x*x+y*y)*a))

    def rhs(self, u, nu):
        v = self.physical(u)
        w = self.physical(self.curl(u))
        return self.project(self.spectral(cross(v, w))) - nu*self.k2*u

    def step(self, u, nu, h):
        k1 = self.rhs(u, nu)
        k2 = self.rhs(u + h/2*k1, nu)
        k3 = self.rhs(u + h/2*k2, nu)
        k4 = self.rhs(u + h*k3, nu)
        return u + h/6*(k1+2*k2+2*k3+k4)

    def observe(self, u, nu, h):
        # Use a separate physical-space strain contraction to audit the RHS.
        v = self.physical(u)
        omega = self.curl(u)
        w = self.physical(omega)
        du = self.rhs(u, nu)
        dv, dw = self.physical(du), self.physical(self.curl(du))
        lap_w = self.physical(-self.k2*omega)
        div = np.zeros(self.shape)
        stretch = np.zeros(self.shape)
        for j in range(3):
            col = self.physical(1j*self.k[j]*u)
            div += col[j]
            stretch += w[j]*np.sum(w*col, axis=0)
        mean = lambda a, b: np.sum(a*b)/self.n**3
        center = (2, 0, 0, 0)
        spin = w[center]/2
        axial = col[center]
        diffusion = nu*lap_w[center]/2
        vortex = np.max(np.linalg.norm(w, axis=0))
        e, z = mean(v, v)/2, mean(w, w)/2
        s, d = np.mean(stretch), -nu*mean(w, lap_w)
        out = dict(energy=e, enstrophy=z, production=s, dissipation=d,
                   peak_vorticity=vortex, spin=spin, axial_strain=axial,
                   spin_rate=dw[center]/2, spin_diffusion=diffusion,
                   spin_defect=dw[center]/2-axial*spin-diffusion,
                   div_max=np.max(abs(div)), energy_error=abs(mean(v, dv)+2*nu*z),
                   enstrophy_error=abs(mean(w, dw)-s+d),
                   advective_step=h*self.cut*sum(np.max(abs(vj)) for vj in v))
        if not np.isfinite(list(out.values())).all():
            raise ArithmeticError("Nonfinite field")
        if max(out[k] for k in ("div_max", "energy_error", "enstrophy_error")) > 1e-10:
            raise ArithmeticError("Continuity or instantaneous balance failure")
        if out["advective_step"] > 2 or h*3*nu*self.cut**2 > 2.5:
            raise ArithmeticError("Reduce the time step")
        return out


def run(case, n, steps, checkpoints=3):
    box = Box(n)
    u = box.initial(case)
    h = FINAL/steps
    previous = math.inf
    rows = []
    if steps % checkpoints:
        raise ValueError("Output times must lie on the time grid")
    for i in range(steps+1):
        if i % (steps//checkpoints) == 0:
            out = box.observe(u, case.nu, h)
            if out["energy"] > previous + 1e-13:
                raise ArithmeticError("Energy increased")
            previous = out["energy"]
            rows.append(dict(case=case.name, ratio=case.ratio, nu=case.nu,
                             gain=case.gain(), n=n, cut=box.cut, steps=steps,
                             time=i*h, **out))
        if i < steps:
            u = box.step(u, case.nu, h)
    return rows


def cases():
    return [
        Case("co"), Case("counter", sign=-1),
        Case("matchE", sign=-1, match="energy"),
        Case("matchZ", sign=-1, match="enstrophy"),
        Case("invert", reverse=-1), Case("compress", axial=-1),
        Case("co84", ratio=.84), Case("matchE84", ratio=.84, sign=-1, match="energy"),
        Case("coLow", nu=.01), Case("matchELow", sign=-1, match="energy", nu=.01),
        Case("coHigh", nu=.08), Case("matchEHigh", sign=-1, match="energy", nu=.08),
    ]


def jobs():
    study = cases()
    # Long refinements first for a balanced process pool.
    for n, steps in [(72, 36), (48, 72), (48, 36), (36, 36)]:
        selection = study if n in (48, 72) and steps == 36 else study[:3:2]
        for c in selection:
            yield c, n, steps


def worker(job):
    c, n, steps = job
    rows = run(c, n, steps)
    print(f"{c.name:12} n={n} steps={steps:2} spin={rows[-1]['spin']:.9f}", flush=True)
    return rows


def compare(actual, reference):
    if len(actual) != len(reference):
        raise ArithmeticError("Row count differs")
    for row, ref in zip(actual, reference):
        if row.keys() != ref.keys() or row["case"] != ref["case"]:
            raise ArithmeticError("Incompatible table")
        for k in row.keys() - {"case"}:
            if not math.isclose(row[k], float(ref[k]), abs_tol=1e-10, rel_tol=1e-9):
                raise ArithmeticError(f"{row['case']} at t={row['time']} disagrees on {k}")


def save(rows, path):
    with path.open("w", newline="", encoding="ascii") as fp:
        w = csv.DictWriter(fp, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        for row in rows:
            w.writerow({k: f"{v:.12g}" if isinstance(v, float) else v for k, v in row.items()})


def main():
    from concurrent.futures import ProcessPoolExecutor
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--write", action="store_true", help="regenerate the evidence table")
    args = parser.parse_args()
    if args.workers == 1:
        rows = [row for job in jobs() for row in worker(job)]
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            rows = [row for batch in pool.map(worker, jobs()) for row in batch]
    path = HERE/"vortices.csv"
    if args.write:
        save(rows, path)
    with path.open(encoding="ascii") as fp:
        compare(rows, list(csv.DictReader(fp)))
    print(f"Verified {len(rows)} observations")


if __name__ == "__main__":
    main()
