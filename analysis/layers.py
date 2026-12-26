"""Critical norms of smooth whole-space initial data. This is not an integrator."""
from pathlib import Path
from math import pi, log, sqrt, isclose
import csv
import argparse
import numpy as np


def profile(q, size, pattern, density):
    # u_theta = r sum_j gamma_j / L_j^2 exp(-rho^2 / L_j^2).
    # Use log-radius quadrature. Bounded integration variable, even at layer 128.
    j = np.arange(size)
    g = {"same":np.ones(size), "alternate":(-1.)**j,
         "decay":1/np.sqrt(1+j)}[pattern]
    alpha = np.exp(-2*j*log(q))
    left, right = (size-1)*log(q)-14, 2.5
    count = int((right-left)*density)+1
    dx = (right-left)/count
    log_r = left+(np.arange(count)+.5)*dx
    x = np.exp(2*log_r[:, None])*alpha[None, :]
    weighted = np.sum(x*np.exp(-x)*g[None,:], axis=1)  # rho² times W
    # Energy is checked independently by the integrated Gaussian products.
    S = alpha[:, None]+alpha[None, :]
    factor = (alpha*g)[:, None]*(alpha*g)[None, :]
    exact = pi**1.5/2*np.sum(factor*S**(-2.5))
    energy = 4*pi/3*dx*np.sum(np.exp(log_r)*weighted**2)
    assert isclose(energy,exact,rel_tol=2e-10,abs_tol=1e-13)
    cube = 3*pi**2/4*dx*np.sum(abs(weighted)**3)
    # Mean-free angular motion can cancel strongly. Test the signed integral for
    # positive layers by integrating the product of three Gaussian profiles.
    if pattern != "alternate":
        signed = 3*pi**2/4*sum(np.sum(factor*h/(S+t)**3)
                                for h,t in zip(alpha*g,alpha))
        assert isclose(signed,cube,rel_tol=5e-11)
    return energy,cube


def run():
    rows=[]
    for q in [.5,.78,.84]:
        for pattern in ["same","alternate","decay"]:
            for n in [1,2,4,8,16,32,64,128]:
                coarse=profile(q,n,pattern,80)
                k,cube=profile(q,n,pattern,160)
                assert isclose(coarse[1],cube,rel_tol=4e-6,abs_tol=1e-10)
                if n==1:
                    assert isclose(cube,pi**2/36,rel_tol=1e-12)
                    assert isclose(k,pi**1.5/(8*sqrt(2)),rel_tol=1e-12)
                rows.append([q,pattern,n,k,cube,cube**(1/3),abs(coarse[1]-cube)])
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    rows=run()
    path=Path(__file__).with_name("layers.csv")
    if args.write:
        with path.open("w",newline="",encoding="ascii") as f:
            w=csv.writer(f,lineterminator="\n")
            w.writerow(["q","pattern","layers","kinetic_energy","L3_cubed","L3","abs_quad_difference"])
            for row in rows:
                w.writerow([*row[:3],*(f"{x:.12g}" for x in row[3:])])
    with path.open(encoding="ascii") as f:
        saved=list(csv.reader(f))[1:]
    for row,old in zip(rows,saved,strict=True):
        assert list(map(str,row[:3]))==old[:3]
        np.testing.assert_allclose(row[3:],np.array(old[3:],float),rtol=1e-9,atol=1e-10)
    print(f"Verified {len(rows)} nested profiles")


if __name__=="__main__":
    main()
