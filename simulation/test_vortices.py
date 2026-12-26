"""Fast controls. Run directly from any working directory."""
import csv
import unittest
import numpy as np

from vortices import Box, Case, HERE, run, jobs, compare


def read_table():
    with (HERE/"vortices.csv").open(encoding="ascii") as f:
        return [{k: (v if k == "case" else float(v)) for k, v in row.items()}
                for row in csv.DictReader(f)]


class Operators(unittest.TestCase):
    def setUp(self):
        self.box = Box(18)

    def test_initial_velocity_and_projection(self):
        b = self.box
        u = b.initial(Case("co"))
        points = np.arange(b.n)*2*np.pi/b.n
        x, y, z = np.meshgrid(points, points, points, indexing="ij")
        gradient = np.stack((np.cos(x+y-z), np.cos(x+y-z), -np.cos(x+y-z)))
        np.testing.assert_allclose(b.project(u+b.spectral(gradient)), u, atol=1e-15)
        np.testing.assert_allclose(b.spectral(b.physical(u)), u, atol=1e-15)

    def test_periodized_profiles_in_physical_space(self):
        # Independent check of direction, normalization, and stream function.
        box = Box(48)
        offsets = np.array(list(np.ndindex(5, 5, 5))) - 2
        for sign in (1, -1):
            grid = box.physical(box.initial(Case("check", sign=sign)))
            for idx in [(4, 6, 7), (45, 47, 4), (23, 0, 8), (1, 5, 35)]:
                x, y, z = (2*np.pi*(offsets+np.array(idx)/48)).T
                r2 = x*x+y*y
                expected = np.zeros(3)
                for s, b in [(.9, .75), (.9*.78, sign)]:
                    g = np.exp(-(r2+z*z)/(2*s*s))
                    c = -.5*(1-z*z/(s*s))
                    expected += np.array([c*x-b*y, c*y+b*x, .5*z*(2-r2/(s*s))]) @ g
                np.testing.assert_allclose(grid[(slice(None), *idx)], expected,
                                           rtol=0., atol=1e-12)

    def test_two_waves_at_cutoff(self):
        # u_y=cos(K x), u_z=sin(K(x+y)). Only the z component remains.
        # -K cos(K x) cos(K(x+y)) projects to -K/2 cos(K y).
        # The 2K mode must disappear. Both factors have nonzero gradients.
        b = self.box
        k = b.cut
        a = np.zeros((3, 18, 18, 10), dtype=complex)
        a[1, k, 0, 0] = a[1, -k, 0, 0] = .5
        a[2, k, k, 0], a[2, -k, -k, 0] = -.5j, .5j
        expected = np.zeros_like(a)
        expected[2, 0, k, 0] = expected[2, 0, -k, 0] = -k/4
        np.testing.assert_allclose(b.rhs(a, 0.), expected, atol=1e-14)

    def test_viscous_decay(self):
        # (sin 2z, cos 2z, 0) has curl 2u. The nonlinear term vanishes.
        b = self.box
        a = np.zeros((3, 18, 18, 10), dtype=complex)
        a[:2, 0, 0, 2] = [-.5j, .5]
        np.testing.assert_allclose(b.curl(a), 2*a, atol=1e-15)
        errors = []
        for steps in (6, 12, 24):
            u = a.copy()
            for _ in range(steps):
                u = b.step(u, 0.8, .3/steps)
            errors.append(np.max(abs(u-a*np.exp(-4*.8*.3))))
        for coarse, fine in zip(errors, errors[1:]):
            self.assertGreater(coarse/fine, 15.)
            self.assertLess(coarse/fine, 19.)

    def test_runtime_central_spin_and_balances(self):
        b = Box(48)
        u = b.initial(Case("co"))
        obs = b.observe(u, .04, 1/60)
        self.assertAlmostEqual(obs["axial_strain"], 2., places=6)
        self.assertAlmostEqual(obs["spin"], 1.75, places=6)
        self.assertLess(abs(obs["spin_defect"]), 1e-8)
        self.assertGreater(obs["spin_rate"], 2.9)
        self.assertLess(obs["production"], 0)

    def test_spin_reflection_at_every_step(self):
        # Reflect y, including the y component. This changes the swirl sign.
        b = self.box
        u = b.initial(Case("co"))
        reverse = b.initial(Case("invert", reverse=-1))
        for _ in range(6):
            expected = u[:, :, (-np.arange(b.n)) % b.n, :].copy()
            expected[1] *= -1
            np.testing.assert_allclose(expected, reverse, atol=1e-14)
            u, reverse = b.step(u, .04, .02), b.step(reverse, .04, .02)


class Evidence(unittest.TestCase):
    def test_evidence_accounting_and_convergence(self):
        rows = read_table()
        key = lambda r: (r["case"], r["n"], r["steps"], round(r["time"], 2))
        index = {key(r): r for r in rows}
        expected = {(case.name, n, steps, t)
                    for case, n, steps in jobs() for t in (0., .2, .4, .6)}
        self.assertEqual(set(index), expected)
        self.assertEqual(len(rows), len(index))
        for r in rows:
            self.assertTrue(all(np.isfinite(v) for k, v in r.items() if k != "case"))
            for field in ("div_max", "energy_error", "enstrophy_error"):
                self.assertLess(r[field], 1e-10)
        main = lambda c, t: index[c, 72, 36, t]
        for t in (0., .2, .4, .6):
            for field in ("energy", "enstrophy", "production", "axial_strain"):
                self.assertAlmostEqual(main("co", t)[field], main("invert", t)[field])
            self.assertAlmostEqual(main("co", t)["spin"], -main("invert", t)["spin"])
        self.assertAlmostEqual(main("co", 0)["energy"], main("matchE", 0)["energy"])
        self.assertAlmostEqual(main("co", 0)["enstrophy"], main("matchZ", 0)["enstrophy"])
        for c in ("co", "matchE"):
            at = lambda n: index[c, n, 36, .6]["spin"]
            self.assertLess(abs(at(72)-at(48)), abs(at(48)-at(36)))
            self.assertLess(abs(at(48)-index[c, 48, 72, .6]["spin"]), 1e-5)

    def test_recompute_coarse_case(self):
        rows = [r for r in read_table() if (r["case"], r["n"]) == ("co", 36)]
        compare(run(Case("co"), 36, 36), rows)


if __name__ == "__main__":
    unittest.main()
