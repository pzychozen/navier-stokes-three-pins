# Identical pin readings, opposite spin rates

[Recorded runs](twins.csv) · [Source](twins.py) · [Box solver and conventions](README.md)

**One center speeds up while the other slows down.** In the finest periodic simulation, the initial endpoint velocities differed by less than $2\times10^{-16}$ at all twelve sample points. At time 0.04 the two central angular velocities differed by 0.05169. The full initial fields were distinct throughout this test.

## Initial data

Use $s=r^2+z^2$, $E=\exp(-s)$, $q=21/25$, $\nu=0.1$ and

$$
\psi=\tfrac12 r^2 z E,\quad u_\theta=r(E\pm D),\quad
D=s(1-s)^2(1-s/q^2)^2(1+fs+gs^2)\exp(-3s).
$$

The meridional components are $u_r=-r(1-2z^2)E/2$ and $u_z=z(1-r^2)E$. Take $f=-222867752118994416/206833077323150545$ and $g=50557812962716608/206833077323150545$. The code checks both free-space moments $\int_0^\infty s^{3/2+j} E D\,ds=0$ for $j=0,1$ using rational arithmetic after removing one common Gaussian factor. These cancel the cross terms in kinetic energy and enstrophy on the whole space.

At the origin both have axial strain 1 and spin $\Omega=\omega_z/2=1$. For swirl $rB(s)$, one has $\omega_z/2=B+r^2 B'$ and thus $\Delta(\omega_z/2)(0)=10B'(0)$. The center stretching contribution to the spin rate is 1. Diffusion contributes 0 for plus and −2 for minus. The unperturbed control $B=E$ has zero initial total rate.

## Separate the errors

Sum periodic images in a box of side $2\pi$. The initial modes are evaluated analytically. For the monomial angular speed $s^j\exp(-3s)$, multiply the pure Gaussian swirl coefficient by

$$
j!\,3^{-j}L_j^{3/2}(|k|^2/12).
$$

This follows by differentiating the Gaussian transform $j$ times with respect to minus the exponent parameter, then setting the parameter to 3. A three-term Laguerre recurrence implements this multiplication. Direct image sums at three grid points check the resulting field. Evaluate the velocity at $z=0$, $r=1,q$ and azimuths $m\pi/3$ for $m=0,\ldots,5$ by Fourier summation. The pin gap is the maximum Euclidean velocity difference over those endpoints.

| Grid | Initial pin gap | Initial plus rate error | Plus spin at 0.04 | Minus spin at 0.04 |
|---:|---:|---:|---:|---:|
| 48³ | 8.24 × 10⁻⁵ | 0.00509 | 1.02373120 | 0.97090119 |
| 60³ | 2.77 × 10⁻⁸ | 0.000233 | 1.02316809 | 0.97146510 |
| 72³ | 2.63 × 10⁻¹³ | 1.48 × 10⁻⁷ | 1.02316310 | 0.97146995 |
| 90³ | 1.76 × 10⁻¹⁶ | < 4 × 10⁻¹⁴ | 1.02316303 | 0.97146994 |

These runs use eight Runge–Kutta steps. Halving the step at 72³ changed the final spins by less than $1.62\times10^{-8}$. The 72³ plain control ended at 0.99731712. This refinement comparison supports a short-time difference in the periodic approximation. It supplies no rigorous bound on continuum evolution.

**Periodization matters.** At 90³, initial box mean energy and enstrophy differences (minus less plus) were $4.39\times10^{-11}$ and $-2.19\times10^{-9}$. Free-space moment cancellation does not remove all interactions with translated copies. To test that mismatch, the last two rows use a separate instantaneous control. Solve for $f,g$ by setting the real Fourier inner products of the retained base velocity and the perturbation to zero with weights 1 and $|k|^2$. The new coefficients were approximately −1.077527472 and 0.244438804. Both differences fell below $4\times10^{-18}$ and the opposite rates survived to within $4\times10^{-14}$. Those two refitted fields were evaluated only at time zero.

## Replay

Use NumPy and the same environment as the box study. From the repository root run

~~~sh
python simulation/twins.py --workers 3
~~~

The command checks 35 rows including the two static controls. Use `--write` to regenerate. The fields ending in `_vs_plus` compare to plus at the same grid, time and step count, or to fitPlus in the fitted control. The comparisons are signed differences except for the nonnegative pin gap. The static control uses 0.005 solely for the step diagnostic.
