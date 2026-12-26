# Two nested vortices in a periodic box

**The center spun faster while the box lost enstrophy.** In the co-rotating run the center angular velocity rose from 1.75 to 2.565 over 0.6 time units. Mean enstrophy fell from 0.08271 to 0.06275. By the last checkpoint the center rate had also turned negative. The axial flow was still stretching the vortex there, but viscosity had become stronger.

[Full table of 112 observations](vortices.csv) · [Simulator](vortices.py) · [Tests](test_vortices.py)

## Repeat the experiment

From the repository root, use Python with NumPy. The recorded run used CPython 3.11.15 and NumPy 2.4.4. The fast suite replays one coarse case, checks the saved table and exercises operators independently. The full replay computes all 28 integrations and compares each field with the recorded output to absolute tolerance 1e−10 or relative tolerance 1e−9.

~~~sh
python -m pip install numpy==2.4.4
python simulation/test_vortices.py
python simulation/vortices.py --workers 3
~~~

Omit the worker flag for a serial run. Add `--write` to regenerate the CSV. Time and length are dimensionless. All geometry here is a choice of initial velocity for an unforced periodic fluid. The native Tri-Octagon equations play no part in the evolution.

## Construct the two layers

Take a box of side $2\pi$. First build a single profile in free space, with cylindrical radius $r$, axial coordinate $z$, Gaussian $g_s=\exp(-(r^2+z^2)/(2s^2))$, stream function $\psi=a r^2 z g_s$ and swirl coefficient $b$. The convention $u_r=-\partial_z\psi/r$, $u_z=\partial_r\psi/r$ gives

$$
(u_r,u_\theta,u_z)=g_s\left(-a r(1-z^2/s^2),\ b r,\ a z(2-r^2/s^2)\right).
$$

Before periodization, the upper and lower meridional cells have centers at $r=\sqrt{2}s$ and $z=\pm s$. Rotating the closed stream function contours around the axis gives toroidal surfaces. Radial inflow near the waist reverses above and below it. The axial outflow reverses outside $r=\sqrt{2}s$. These surfaces describe the single starting profile. Superposition and time evolution can move them.

Sum all images of the velocity translated by the period in each coordinate. This gives a smooth, divergence-free, zero-mean periodic field. Its Fourier coefficients follow by differentiating the transform of the Gaussian. For integer wave vector $k=(k_x,k_y,k_z)$ set $k_h^2=k_x^2+k_y^2$ and $G_s=(s/\sqrt{2\pi})^3\exp(-s^2|k|^2/2)$. Then

$$
\widehat u_s(k)=iG_s\left[a s^4(k_x k_z^2,k_y k_z^2,-k_h^2 k_z)+b s^2(k_y,-k_x,0)\right].
$$

Each bracketed vector is perpendicular to $k$. The two vectors are also perpendicular to each other for each mode. Consequently the meridional and swirl parts are orthogonal in energy and enstrophy. The two swirls overlap with each other.

Use widths 0.90 and $0.90q$, with $q=0.78$ unless the case name ends in 84. Both layers have $a=0.5$ except in the axial compression control, where both have $a=-0.5$. The default swirl coefficients are $(0.75,1)$. Reversing the inner swirl alone changes the initial energy. For a fairer comparison multiply both coefficients $(0.75,-1)$ by a common gain to equal the original **swirl** norm. The meridional flow stays fixed. Match either the velocity norm (matchE) or curl norm (matchZ) using a separable Fourier sum through mode 40 in each direction. The two comparisons control different quantities. Neither isolates sign independently of local amplitude. At $q=0.78$ the gains are 3.91226 and 4.24910 respectively.

## Evolve and measure

With $\omega=\nabla\times u$, evolve the projected equation

$$
\partial_t u=P_K P(u\times\omega)+\nu\Delta u .
$$

Here $P$ removes the component parallel to each nonzero wave vector, and the zero mode stays zero. Keep only $|k_j|\le K=\lfloor(N-1)/3\rfloor$. The strict inequality $3K<N$ prevents quadratic aliases reaching the retained modes. Use Fourier differentiation, physical-space products and classical fourth-order Runge–Kutta. Every run starts afresh from the analytic coefficients on its own grid. The reported results use $N=72$, $K=23$, 36 steps and $\nu=0.04$ unless specified.

Central inversion keeps $u(0)=0$. Quarter-turn symmetry about z keeps the center vorticity axial. With $\Omega=\omega_z(0)/2$ and $A=\partial_z u_z(0)$, the continuum equation therefore gives $\dot\Omega=A\Omega+\nu\Delta\omega_z(0)/2$. The table evaluates the actual spin rate from the curl of the projected right hand side. Its difference from this local formula measures the omitted nonlinear modes at the center. The scheme preserves those discrete symmetries without imposing full axial symmetry.

| Time | Center spin | Axial strain | Spin rate | Viscous part | Enstrophy | Mean stretching |
|---:|---:|---:|---:|---:|---:|---:|
| 0.0 | 1.75000 | 2.00000 | +2.90897 | −0.59103 | 0.08271 | −0.00589 |
| 0.2 | 2.24213 | 1.36660 | +1.92826 | −1.13584 | 0.07419 | +0.00505 |
| 0.4 | 2.50935 | 0.87940 | +0.76148 | −1.44525 | 0.06799 | +0.01044 |
| 0.6 | 2.56501 | 0.51744 | −0.14402 | −1.47126 | 0.06275 | +0.01166 |

Changing only the sign of **both** swirl coefficients is a reflection across the xz plane. This reverses signed center spin and preserves the energy and enstrophy histories. Changing the **relative** sign has a different effect, even at matched initial energy.

| Run | Center spin at 0 | Center spin at 0.6 | Enstrophy at 0.6 |
|---|---:|---:|---:|
| co | +1.75000 | +2.56501 | 0.06275 |
| invert both swirls | −1.75000 | −2.56501 | 0.06275 |
| compress along z | +1.75000 | +0.47256 | 0.06514 |
| counter | −0.25000 | −0.26618 | 0.02923 |
| matchE | −0.97807 | −1.02262 | 0.05254 |
| matchZ | −1.06227 | −1.10679 | 0.05701 |
| co84 | +1.75000 | +2.63233 | 0.07278 |
| matchE84 | −1.60299 | −1.99710 | 0.07064 |
| coLow, ν = 0.01 | +1.75000 | +3.26030 | 0.08175 |
| matchELow, ν = 0.01 | −0.97807 | −1.95306 | 0.07046 |
| coHigh, ν = 0.08 | +1.75000 | +1.94401 | 0.04604 |
| matchEHigh, ν = 0.08 | −0.97807 | −0.40840 | 0.03829 |

The lower viscosity co-rotating case still had positive center spin rate (+0.889) and positive enstrophy rate (+0.00740) at the end. No inference about their long-time signs follows from these samples.

## Controls and limits

| Grid | Steps | Final co spin | Final matchE spin |
|---:|---:|---:|---:|
| 36³ | 36 | 2.565621435 | −1.019688381 |
| 48³ | 36 | 2.565042123 | −1.022674353 |
| 48³ | 72 | 2.565042132 | −1.022674355 |
| 72³ | 36 | 2.565013523 | −1.022624354 |

The spatial change from 48³ to 72³ exceeds the step-halving change in both cases. The largest 48³ to 72³ change in final spin across the twelve settings was 0.000841 in the low-viscosity matched run. These are empirical differences, with no rigorous continuum error bound.

- Energy and enstrophy are box means of $|u|^2/2$ and $|\omega|^2/2$. Production is mean $\omega^\top(\nabla u)\omega$. Dissipation is mean $-\nu\omega\cdot\Delta\omega$. Peak vorticity is a grid maximum.
- The two balance errors compare inner products with the numerical derivative against $-2\nu$ times enstrophy and production minus dissipation, respectively. The maximum absolute residual across the saved checkpoints was below $3\times10^{-17}$, and maximum divergence was below $9\times10^{-16}$. These instantaneous identities audit the discretized vector field. They do not bound the time integration error.
- The center spin defect for co at 0.6 was about $-6.05\times10^{-7}$ on 72³. In matchELow it reached about $-4.03\times10^{-4}$ there. The advective diagnostic is the time step times the cutoff times the sum of componentwise maximum speeds, sampled only at checkpoints.
- Fast controls check the initial profiles against direct spatial image sums, a known gradient removed by the pressure projection, an interacting pair of modes at the cutoff, fourth-order decay of a Beltrami wave, the initial center formula, full-field reflection, table consistency and a coarse replay.

This is a finite-dimensional approximation on one short interval. A true singularity or a global regularity bound would require estimates that survive removal of the cutoff.
