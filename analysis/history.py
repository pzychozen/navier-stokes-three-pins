"""Periodic shear pairs. Run python analysis/history.py from the repository root."""
import math
import numpy as np


def signs(n):
    p = q = np.ones(1)
    while len(p) < n:
        p, q = np.r_[p, q], np.r_[p, -q]
    assert len(p) == n
    return p


def spectrum(sigma):
    # Sine coefficients of sin(z)^2 times the signed sum, divided by sqrt(n).
    n = len(sigma)
    k = 8 * np.arange(1, n + 1)
    b = np.zeros(8 * n + 3)
    b[k] = sigma / (2 * math.sqrt(n))
    b[k - 2] = b[k + 2] = -b[k] / 2
    return b


def cube_y(b):
    # Mean |sin y + b sin(2y)|^3. Substitute x = cos y and split at the
    # possible sign change. Three Gaussian nodes integrate each degree-5 piece.
    c = 2 * abs(b)
    boundary = -1 / np.maximum(1.0, c)
    total = np.zeros_like(c)
    for left, right in ((-1, boundary), (boundary, 1)):
        half = (right - left) / 2
        mid = (right + left) / 2
        for node, weight in ((-math.sqrt(.6), 5/9), (0, 8/9), (math.sqrt(.6), 5/9)):
            x = mid + half * node
            total += half * weight * (1 - x*x) * abs(1 + c*x)**3
    return total / math.pi


def initial(b, size, bounded):
    g = np.fft.irfft(-.5j*b, n=size, norm="forward")
    if bounded:
        assert max(abs(g)) <= math.sqrt(2) + 1e-12
    energy = (1 + np.mean(g*g)) / 4
    assert abs(energy - 19/64) < 1e-12
    return np.mean(cube_y(g))**(1/3)


def diagnostic(n):
    pair = spectrum(np.ones(n)), spectrum(signs(n))
    # Equal squared Fourier coefficients give equal energy histories.
    np.testing.assert_array_equal(pair[0]**2, pair[1]**2)
    norms = []
    for i, b in enumerate(pair):
        coarse = initial(b, 256*n, i == 1)
        fine = initial(b, 512*n, i == 1)
        assert abs(fine - coarse) < 1e-6
        norms.append(fine)
    # Plane velocity perturbations vanish exactly since every z mode is a sine.
    # Maximize the remaining derivative gap over y, sample tau = viscosity*time.
    k = np.arange(len(pair[0]), dtype=float)
    weights = k * (pair[0] - pair[1])
    rates = k*k + 4
    times = np.r_[0, np.geomspace(1e-4/(8*n+2)**2, 1, 201)]
    gap = max(abs(np.sum(weights * np.exp(-tau*rates))) for tau in times)
    assert gap <= 5 / math.sqrt(n) + 1e-9
    return norms[0], norms[1], gap


if __name__ == "__main__":
    print("N       aligned L3     balanced L3     sampled gradient gap")
    for count in (4, 16, 64, 256, 1024, 4096):
        large, small, gap = diagnostic(count)
        print(f"{count:4}    {large:.6f}       {small:.6f}        {gap:.7f}")
