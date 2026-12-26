# Can a continuously tilting clock close the gap?

[Interactive experiment](../examples/tilt.html) · [Local rates](tilt.csv) · [Heat layers](tilt_heat.csv) · [Paper III](../paper/sweep.md) · [Proof index](../PROOFS.md)

Hilmir suggested letting the inner Tri-Octagon tilt continuously as it spins and shrinks. Here the frame is an observer in the inertial coordinates of Paper III. The angular schedules, weights and comparison clocks are choices for this test. The native dynamics have no new force or update.

**Result.** Rocking the pins separates two second derivatives that a single combined reading cannot distinguish. It can recover their sum with a calibrated weight. Even with arbitrary freedom to turn the frame, a continuous one-pass spiral with finitely many tips does not bound the volume concentration of a general snapshot. In an exact evolving shear, a thin layer can spread out before the first visit. These statements address the measurement route to regularity.

## 1. The rigid frame and the region it can reach

Use turns $\tau$, azimuth $\alpha=2\pi\tau$, and length $h=Hq^\tau$ with $q=0.84$. Choose a smooth rocking law $\beta=\beta_{\max}\sin(12\pi\tau)$. The frame completes six rocking cycles per turn. Define

$$
A=(\cos\alpha,\sin\alpha,0),\qquad
V=(-\sin\alpha\cos\beta,\cos\alpha\cos\beta,\sin\beta).
$$

$$
B=-A/2+\sqrt{3}V/2,\qquad C=-A/2-\sqrt{3}V/2.
$$

The six sample positions are the three directions multiplied by either signed length. The unit directions sum to zero and stay 120° apart. Even permitting every tilt about A, each tip satisfies

$$
|z|/h\leq\sqrt{3}/2,\qquad z^2\leq3(x^2+y^2).
$$

The two caps within 30° of the vertical poles remain inaccessible. Together they occupy fraction $1-\sqrt{3}/2$, about **13.40%** of the directional area. This is a minimum excluded area. A moving trajectory visits only part of the permitted band.

At a point of spherical radius h the squared distance to $(0,0,2)$ is at least $h^2+4-2\sqrt{3}h=(h-\sqrt{3})^2+1$. Equality at distance one occurs for a vertical frame, on B with $h=\sqrt{3}$. This proves a clearance statement over all radii. Section 3 removes the hinge restriction and places the obstruction inside a prescribed measured annulus.

## 2. A better local measurement

At one frozen instant let $\Omega=(\nabla\times u)_z/2$. Write $r$ for horizontal radius and $b=z/r$ for signed slope. Compare antipodal velocities on the same tangent as in [Paper III, Sections 04–05](../paper/sweep.md). Difference the two radii along each direction before averaging. A group of six bearings at equal 60° steps and one slope measures, in the shrinking limit,

$$
D(b)=8\langle C_{\mathrm{Taylor}}\rangle=
(\partial_{xx}+\partial_{yy})\Omega +4b^2\partial_{zz}\Omega .
$$

It follows that $D(0)$ measures horizontal curvature and $[D(b)-D(0)]/(4b^2)$ measures vertical curvature for $b\neq 0$. For multiple groups the two conditions for an unbiased Laplacian on arbitrary local cubic data are

$$
\sum_j w_j=1,\qquad \sum_j w_j b_j^2=1/4.
$$

We read the continuously moving frame at $\tau=k/24$ during a turn. Fixing k modulo four gives six visits with the same signed tilt, 60° apart. Groups can have different starting bearings. Sampling repeats at the same directions each turn. For B and C the two level groups have $b=0$. The two steep groups have opposite slopes. Their squared slope is

$$
d^2=\frac{3\sin^2\beta_{\max}}{4-3\sin^2\beta_{\max}}.
$$

Thus the **total** steep weight is $1/(4d^2)$ with the rest assigned to the level groups. A 41.8103° swing gives $d^2=1/2$ and equal weights. The full 90° swing gives $d^2=3$. The level and steep weights are then **11/12 and 1/12**. Equal weights at full swing multiply the desired vertical contribution by six. The correction refers to these groups and this target. It does not prescribe the fraction of time that a real device should spend at each angle.

### Exact control

For the periodic solution $u=(0,2\sin x\cos(2z)e^{-t/2},0)$ at viscosity 0.1 the initial horizontal and vertical spin curvatures at the origin are −1 and −4. Stretching is zero, so the exact spin rate is −0.5. Here $H=1/512$, period $H^2$, except for the snapshot. Synchronized frames take a pair of radii at each instant. Sequential visits use the two- or three-turn formula of Paper III.

| Full swing | Equal weights | Calibrated |
|---|---:|---:|
| Frozen | −2.499996 | −0.499999 |
| Two successive turns | +1.560313 | +1.521150 |
| Three successive turns | −2.499988 | −0.499990 |
| Two synchronized frames | −2.499994 | −0.499999 |

The frozen readings infer −0.99999977 horizontally and −3.99999383 vertically. The wrong sign from two successive turns survives angular calibration because temporal drift and angular bias are separate errors. The numerical table also includes the matched opposing vortices, both rocking amplitudes and ten starting lengths. The local theorem assumes the Taylor bounds, repeated bearings and sufficient measurement accuracy.

## 3. Beyond the hinge

Suppose each tip is now free to turn in any direction. Take a compact scan interval and finitely many continuous tip paths with each tip's distance from the origin strictly monotone. Fix any interior radius in the target annulus. Each tip meets its sphere at most once, so there is an equatorial point y on that sphere missed by all tips. The union of paths is compact. A sufficiently small ball around y misses the entire scan and stays inside the annulus. A finite number of monotone passes gives the same conclusion by treating each pass as one more path.

Choose a smooth nonzero divergence-free seed v supported in the open unit ball, for instance $v=(\partial_y\psi,-\partial_x\psi,0)$ for a radial smooth bump with nonzero derivative somewhere. Place a copy there with

$$
v_\ell(x)=\ell^{-3/2}v((x-y)/\ell),\qquad
\|v_\ell\|_2^2=\|v\|_2^2,\qquad
\|v_\ell\|_3=\ell^{-1/2}\|v\|_3.
$$

For sufficiently small positive $\ell$, the entire set of tip readings and their local derivatives is identically zero while the cubic norm can exceed any specified value. Even the choice to tilt adaptively cannot distinguish these **snapshots** if the deterministic controller sees only the same zero transcript, has the same energy information, and its resulting zero-data path satisfies the hypotheses. Nothing here excludes a dense set of directions obtained from infinitely many revisits.

## 4. A live test that the probe really crosses

The preceding construction holds at an instant. For a separate live test, take the periodic cube of side $2\pi$ with mean-volume norms, no forcing, viscosity $\nu>0$ and constant pressure. Define the circle heat kernel with mean one, for $a>0$,

$$
K_a(x)=\sqrt{\pi/a}\sum_{j\in\mathbb{Z}}e^{-(x+2\pi j)^2/(4a)}
=1+2\sum_{k\geq 1}e^{-ak^2}\cos(kx).
$$

The Fourier coefficients follow by unfolding the integral over the line and evaluating the Gaussian integral. On compact positive a-intervals, polynomial factors from differentiation are dominated by summable Gaussian tails. Either representation gives $\partial_a K_a=\partial_{xx} K_a$.

For a small positive s, use

$$
c_s=(K_{2s}(0)-1)^{-1/2},\qquad
u_s=(c_s[K_{s+\nu t}(z-z_{\star})-1],0,0).
$$

Divergence and transport vanish because the field is independent of x and has only an x component. It solves the unforced equations exactly. The mean is zero. Orthogonality gives $\langle(K_s-1)^2\rangle=K_{2s}(0)-1$, fixing the initial mean squared speed at one. Hence $c_s\sim(2s/\pi)^{1/4}$. The central image on $|z-z_{\star}|\leq\sqrt{s}$ alone proves

$$
\|u_s(0)\|_3\geq(\sqrt{s}/\pi)^{1/3} c_s
\left(\sqrt{\pi/s}\,e^{-1/4}-1\right).
$$

This lower bound grows like $s^{-1/12}$. The same rate of growth holds for a lower bound at positive times $t=s/\nu$ by using $2s$ in the kernel. These times approach zero. Every individual solution remains smooth and decays.

### Why all readings can become small

Fix any finite set of continuous tip trajectories starting at time zero, independent of s. Choose the layer height different modulo $2\pi$ from every initial tip height. Continuity gives a time $t_0>0$ and a distance d from the layer for all the tips up to that time.

For a single Gaussian image $G_a(x)=\sqrt{\pi/a}\exp(-x^2/(4a))$, use $e^{-v}\leq 1/v$ and $e^{-v}\leq 4/v^2$ for $v>0$. Then

$$
G_a(x)\leq4\sqrt{\pi a}/|x|^2,\qquad
|G'_a(x)|\leq32\sqrt{\pi a}/|x|^3.
$$

For the nearest representative $|x|\in[d,\pi]$, the other distances are at least $\pi |j|$ for nonzero j. Summing the inverse powers costs at most $d^{-p}+4/\pi^p$ for p equal to two or three. For $t\geq t_0$ instead use the Fourier representation with $a_0=\nu t_0$,

$$
|K_a-1|\leq\sqrt{\pi/a_0},\qquad
|K_a'|\leq 1/a_0+\sqrt{\pi/a_0}.
$$

For the derivative, bound $k e^{-a_0 k^2}$ by the integral of $(x+1)e^{-a_0x^2}$ from $k-1$ to k. The bounds in both intervals are independent of small s. Multiplication by $c_s$ sends the supremum over **all** tip velocities and first spatial gradients, for **all** times, to zero. Thus any fixed absolute tolerance can hide arbitrarily large initial cubic concentration even for this family of exact solutions. The readings are generally nonzero at infinite precision. The instability belongs to the inverse measurement. The fluid equations here have explicit smooth solutions.

### Reaching the right height too late

We set $z_{\star}=1/2$, $\nu=0.1$ and $H=1$. The full swing starts horizontal. For $0\leq t\leq 1/256$ with unit period, $|z|\leq(\sqrt{3}/2)6\pi^2 t<1/4$ so $d=1/4$ works. The first intersection of B with the layer center occurs at about 0.010704 turns. The second clock is supplied the width and takes period $s/\nu$. Both read the center exactly at the crossing. The table reports the fraction of the initial peak remaining at that crossing.

| Width parameter √s | Initial L³ at least | Fixed period | Width supplied |
|---:|---:|---:|---:|
| 1/16 | 1.309 | 88.179% | 99.450% |
| 1/256 | 2.119 | 11.661% | 99.468% |
| 1/1,024 | 2.672 | 2.930% | 99.469% |
| 1/16,384 | 4.243 | 0.183% | 99.469% |
| 1/67,108,864 | 16.971 | 0.000045% | 99.469% |

The first-turn peak gradient rises from 36.78 to 71.86 in the first narrowing, then falls through 43.77 to 0.087 in the thinnest case. These are sampled maxima with local refinement. The separate analytic upper bounds cover all times. See [all nine cases](tilt_heat.csv).

For crossing fraction $\tau_{\star}$ and period T, the ratio is exactly $(K_{s+\nu T\tau_{\star}}(0)-1)/(K_s(0)-1)$. As $s\downarrow 0$ it tends to zero at fixed T. With $T=s/\nu$ it tends to $1/\sqrt{1+\tau_{\star}}$. The price at width 1/16,384 is a factor of **26,843,545.6** in angular speed. This control uses the true s and ideal crossing timing. It cannot establish that an observer can infer an unseen width soon enough.

## 5. What angular coverage could buy

Consider a stronger, simultaneous experiment on a frozen field. At **each** radius, suppose a finite set of tips covers the unit sphere within angular distance $\delta\leq\pi/2$. Assign each direction to its nearest tip, breaking ties on null boundaries. In the notation of Paper III let $P_\delta^3$ integrate the cubed tip values of $U=\rho u$ times the corresponding spherical cell areas in log radius. Keep $J^3$ equal to the integrated cubed angular gradient. Then

$$
\|u\|_3\leq P_\delta+
\left[(1-\cos\delta)
\left(\int_0^\delta(\sin s)^{-1/2}\,ds\right)^2\right]^{1/3} J
\leq P_\delta+\pi^{1/3}\delta J .
$$

Each spherical nearest-tip cell is an intersection of hemispheres and is star-shaped from its tip along minimizing meridians. Apply the weighted Hölder estimate from Paper III along each such segment, stopping at its boundary. Integration of the polar weight within a cell costs at most $1-\cos\delta$. Sum disjoint cells and integrate over log radius. For the second inequality use $\sin s\geq 2s/\pi$ and $1-\cos\delta\leq\delta^2/2$. This statement assumes measurable cells and sufficient regularity and integrability throughout.

A single rigid pose is coplanar and has covering radius 90° regardless of tilt. Multiple poses at the same radius and time can reduce that radius. An evolving spiral winding through different radii does not supply such a simultaneous net. Even perfect coverage would leave the dynamical task of bounding the measured norm over time.

## 6. Scope, formal coverage and replay

The [Clay problem](https://www.claymath.org/millennium/navier-stokes-equation/) concerns the evolution of admissible initial data. Under appropriate whole-space hypotheses, a time-uniform critical norm bound is a sufficient route to regularity [Tao, 2019](https://arxiv.org/abs/1908.04958). Our examples vary the initial data at fixed energy. A regularity bound may depend on much more than that energy. No singularity or general global existence result is established here.

- [TiltQuadrature](../ThreePins/TiltQuadrature.lean) proves the weighted recovery formula and a frozen limit under Taylor hypotheses. Its simple two-group interpolation law is another realization. The 24-sample schedule here uses four six-bearing groups.
- [TiltBlind](../ThreePins/TiltBlind.lean) proves the band, sharp clearance and fixed-energy obstruction given a suitable compact seed.
- [TiltTrace](../ThreePins/TiltTrace.lean) proves the arbitrary-orientation missed neighborhood and concentration construction under the stated assumptions.
- [TiltHeat](../ThreePins/TiltHeat.lean) verifies the single-image derivatives, heat equation, shear momentum and off-center bounds. The infinite periodization, time-uniform convergence argument, spherical cell estimate and application of the scan schedule are written arguments.

Run from the repository root with the Paper III dependencies installed. The Python replay uses two time grids, local peak refinement, a Fourier check and the image representation. The seven images suffice on the tested range, since the omitted distances are at least $7\pi$ and $a\leq0.16$. The JavaScript check independently compares 80 shear rows and all nine peak ratios with the recorded tables.

~~~sh
python analysis/tilt.py
node examples/tilt-test.mjs
python verify.py
~~~

The [adaptive speed study](clock.md) now tests a clock with no width input, a finite speed ceiling and an explicit measurement error budget. It also gives a periodic peak bound for schedules with limited quadratic effort.
