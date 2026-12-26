# Exact checks and a sweep through 128 scales

[Paper II](../paper/spin.md) · [Symbolic checks](check.py) · [Scale sweep](layers.py) · [72 observations](layers.csv)

Run the following from the repository root with NumPy and SymPy installed.

~~~sh
python analysis/check.py
python analysis/layers.py
~~~

The first command checks the cylindrical change of variables with arbitrary second derivatives, the Gaussian ring, angular powers 0 through 6, the radial derivative identity with a symbolic degree, and the matched initial data at three sets of radii. The proof for all degrees is in the paper. The second command checks an independent set of smooth whole-space initial data. Pass `--write` to regenerate its table.

## Does reversing every other layer stop growth?

Take N concentric swirls of radii $L_j=q^j$ starting with j = 0, with strengths 1, alternating ±1, or $1/\sqrt{1+j}$. Write $\rho$ for spherical radius, $r$ for cylindrical radius, and $s=\rho^2$. In each trial set

$$
u_\theta=r W(s),\qquad W(s)=\sum_j\gamma_j L_j^{-2}e^{-s/L_j^2}.
$$

The scale sweep compares different initial conditions. It does not impose a change of scale in a simulated trajectory. In particular, the energy of each initial condition can be small even when its critical norm is large.

| Layers at q = 0.84 | Same sign, cubed L³ | Alternating, cubed L³ | Decaying, cubed L³ |
|---:|---:|---:|---:|
| 8 | 84.8561 | 0.0539599 | 13.7473 |
| 32 | 793.1654 | 0.0707232 | 28.3240 |
| 128 | 3715.1684 | 0.0707281 | 34.0995 |

The alternating column almost stops changing. For these particular Gaussian profiles Sections 18 and 19 give a lower bound proportional to the number of equal-magnitude layers for **any** choice of signs at fixed q. The constant can be very small. For a quantitative check, put $h=-\log q$ and $Y=\pi^2/(2h)$. The minimum of the squared single-profile transform on the frequency interval $[-\pi/h,\pi/h]$ is $Y/(4\sinh Y)$ by the [gamma magnitude identity](https://dlmf.nist.gov/5.4.E3) and [recurrence](https://dlmf.nist.gov/5.5.E1).

With F as in Section 18, applying Plancherel on this interval and integrating the orthogonal exponentials gives

$$
\int |F|^2\,dx\ \geq\ \frac{N}{h}\frac{Y}{4\sinh Y}.
$$

For unit signs the squared integral outside $[0,Nh]$ is bounded independently of N, since both tails of the single profile are at least exponentially decreasing. Hölder inside the interval gives

$$
\liminf_{N\to\infty}\frac{\|u\|_3^3}{N}
\geq \frac{3\pi^2}{4h^2}\left(\frac{Y}{4\sinh Y}\right)^{3/2}.
$$

This lower bound is about 0.00238 for q = 0.5 and only 4.73 × 10⁻¹⁵ for q = 0.84. It is an asymptotic lower bound, so it does not predict the observed increments at 128 layers.

## Numerical checks

Midpoint integration in log radius uses 80 and 160 points per natural log unit. The last column records the absolute difference. Both use the same finite domain. We cross-check kinetic energy by integrating pairwise Gaussian products exactly up to floating-point evaluation. For positive profiles we also check the cubic integral using every triple product. The single-layer controls have energy $\pi^{3/2}/(8\sqrt{2})$ and cubed L³ norm $\pi^2/36$. The script tests all three ratios 0.50, 0.78 and 0.84.
