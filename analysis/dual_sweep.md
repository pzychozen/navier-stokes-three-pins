# Sweeping a sphere with two continuously moving clocks

[Interactive map](../examples/dual-sweep.html) · [Reproduce](dual_sweep.py) · [28 measurements and controls](dual_sweep.csv) · [Original hinge](tilt.md) · [Torus sampling](torus_spin.md)

Hilmir asked if the two Tri-Octagons could measure the directions between successive cones while both spin, tilt and resize. **Two parallel axes keep the same blind caps, however fast they move. Orthogonal axes remove that obstruction.** The best sampled sweep below has a largest tested gap of 2.011°. A separate argument covers *every* direction within 3.50° on that schedule. Neither number is a guarantee about how fast the velocity varies inside the gap.

We use the existing three-pin hinge on each clock. The independent registration of the inner frame, the speeds, and the prescribed change of scale are new observer choices. The two instruments can read different radii at the same time. Their points are ideal velocity probes, with no model of material clearance for a rotating shell. No force acts on the fluid or the native triad.

## One common sphere at two different times

Write $s=t/T$ for the fraction of the experiment completed, $q=0.84$ and $R=\pi/4$. Keep the ratio of inner to outer radius exactly $q$ while both shrink. In units of the target radius their lengths are

$$
h_o/R=q^{2s-3/2},\qquad h_i/R=q^{2s-1/2}.
$$

The inner tips cross radius $R$ at $s=1/4$ and the outer tips at $s=3/4$. We aim to measure **one sphere at time $T/2$**. Measurements from opposite ends of the scan generally disagree even at equal positions.

Each clock makes $2K$ continuous tilt passes with $K$ odd. In pass $j$ write $v=2Ks-j$ in $[0,1]$. The hinge rocks between its extremes and reverses tilt velocity at the ends. Its angle is continuous and piecewise linear. The azimuth advances by $m$ turns per pass, with $M$ equal sampling intervals per turn.

$$
\alpha=2\pi m(j+v),\qquad \beta=(-1)^j\pi(v-1/2).
$$

Locally, use the same rigid triple as in the [previous study](tilt.md),

$$
A=(\cos\alpha,\sin\alpha,0),\quad V=(-\cos\beta\sin\alpha,\cos\beta\cos\alpha,\sin\beta),\quad
B=-A/2+\sqrt{3}V/2,\quad C=-A/2-\sqrt{3}V/2.
$$

Sample the three tips and their antipodes. The outer triple uses these directions as written. For the crossed trial, rotate the inner triple by $(x,y,z)\mapsto(z,x,y)$. This proper rotation sends its reference axis to world $x$. For the aligned control omit that rotation. Each clock has one selected pass centered at its crossing, $j=(K-1)/2$ for the inner clock and $j=(3K-1)/2$ for the outer. Throughout both passes,

$$
|h-R|\le b_r=R(q^{-1/(2K)}-1),\qquad |t-T/2|\le b_t=T(1+1/K)/4.
$$

We compare only the selected passes. The full motion takes $2KmM+1$ time samples if read throughout. The two selected windows contain $12(mM+1)$ endpoint readings including antipodes.

## A covering argument independent of the test grid

In the aligned control all tips have absolute vertical component at most $\sqrt{3}/2$ after normalization. A polar target therefore has at least a 30° gap. Now take *any* unit world direction $d$ in the crossed experiment. At least one of $d_x^2,d_z^2$ is at most $1/2$ since their sum is at most one. Use the frame with the smaller absolute axial component. In local coordinates its target elevation can be reached with pin B alone,

$$
\beta_0=\arcsin(2d_{\mathrm{local},z}/\sqrt{3}),\qquad |\beta_0|\le\arcsin\sqrt{2/3}<\pi/3.
$$

The horizontal part of B is a rotation by $\alpha$ of $(-1/2,\sqrt{3}\cos\beta/2)$. It never vanishes. Choose the ideal azimuth to point at the target when the tilt is $\beta_0$. Round that azimuth to one of the $M$ sampled phases, at cost at most $\pi/M$ on the sphere. At that phase there is a visit each $1/m$ in pass coordinate $v$. The desired tilt lies at least $1/6$ of a pass from either endpoint. For $m\ge3$ the nearest visit is therefore within $1/(2m)$, including near the ends. Varying tilt with the rounded azimuth fixed moves B at speed $\sqrt{3}/2$ per radian. By adding these path lengths the worst angular miss is bounded by

$$
\delta=\frac{\pi}{M}+\frac{\sqrt{3}\pi}{4m}.
$$

The two sampled curves form a finite angular net. Arbitrarily fine coverage requires increasing resources. For example, $K=23$, $m=48$, $M=96$ costs 2,208 revolutions per clock. Taking more turns at one measurement per turn loses the azimuth information.

For a velocity field with bounds $L_x,L_t$ on the spatial and time variations, a nearest angular reading has vector error at most $L_x(R\delta+b_r)+L_t b_t$. Travel radially from the reading to the sphere, follow the spherical arc, then change time. This estimate compares points in a fixed inertial frame. One sufficient refinement sends $K,m,M$ to infinity and $T$ to zero with the constants bounded.

## Can we measure angular variation itself?

Let $f$ be a scalar velocity component on that sphere at the target time. Write $L$ for its largest absolute directional derivative along a unit-speed great circle, in units per radian. Assume a known bound $H$ on the second derivative along every such circle. Let measured values $y_i$ differ from $f(d_i)$ by at most $B_0$, including radius error, time error and noise. Take any $\delta<a<\pi/2$. Compute

$$
D=\max_{\angle(d_i,d_j)\le 2(a+\delta)}\frac{|y_i-y_j|}{2a}.
$$

The denominator is the intended angular span. Short separations do not amplify noise. The data bound the unknown $L$ from both sides,

$$
\max\left(0,\frac{D-B_0/a}{1+\delta/a}\right)
\le L\le
\frac{D+Ha/2+B_0/a}{1-\delta/a}.
$$

For the lower bound, every admitted pair differs by at most $2(a+\delta)L+2B_0$. For the upper bound, choose a great circle and origin attaining the maximal derivative. Its central difference at offsets $\pm a$ misses that derivative by at most $Ha/2$ by integrating $H|s|$ across the interval. Replacing the two endpoints by nearest measurements costs at most $(\delta L+B_0)/a$. The replacements are an admitted pair. Moving $\delta L/a$ to the left gives the result. Thus $L$ itself is not an input. The curvature and off-sphere controls are. If $a$ goes to zero while $\delta/a$ and $B_0/a$ vanish and $H$ stays bounded, the interval shrinks to the true maximum.

### Exact test and controls

Use the smooth periodic shear $u=(e^{-0.1t}\sin z,0,0)$ with constant pressure. Its advection term vanishes. Its time derivative is 0.1 times its Laplacian. On the target sphere its true component range is $2e^{-0.05T}\sin R$ and $L=R e^{-0.05T}$, attained at an equator crossing. Along any great circle the unit height $w$ satisfies $w''=-w$ and $(w')^2\le1-w^2$. Hence $H=R^2+1/4$ suffices by maximizing $R^2(1-w^2)+R|w|$. Take $B_0=b_r+0.1b_t$. Evaluate the pair bound with the positive B tip on each clock and $a=\min(1,\sqrt{3\delta})$ for $\delta<0.5$. Other rows use −1 for unavailable endpoints.

A second test uses the [exact decaying ABC flow](torus_spin.md) with both helicities. For each target direction we take the observed velocity at the nearest angle, without correcting decay or radius. Ties within $10^{-13}$ in dot product follow record order. Relative error divides the root sum of squared vector errors by the corresponding norm of the target velocities over 2,048 Fibonacci directions. The worst test angle includes the six signed coordinate axes. All reported runs use $T=1/K$.

| $K,m,M$ | Aligned gap | Crossed gap | Aligned ABC error | Crossed ABC error | Angular bounds on shear | Exact $L$ |
|---|---:|---:|---:|---:|---:|---:|
| 1, 3, 6 | 30° | 30.000° | 11.20% | 9.19% | — | 0.747 |
| 3, 6, 12 | 30° | 14.811° | 6.03% | 4.82% | 0.442–2.270 | 0.772 |
| 5, 12, 24 | 30° | 8.036° | 4.28% | 2.44% | 0.565–1.602 | 0.778 |
| 11, 24, 48 | 30° | 3.815° | 3.74% | 1.21% | 0.672–1.378 | 0.782 |
| 23, 48, 96 | 30° | 2.011° | 3.60% | 0.589% | 0.730–1.213 | 0.784 |
| 1, 48, 96 | 30° | 2.010° | 5.08% | 3.42% | 0.550–1.613 | 0.747 |
| 23, 48, 1 | 30° | 30.000° | 12.62% | 9.51% | — | 0.784 |

ABC errors in this table use positive helicity. Intervals are rounded outwards from floating-point estimates. Rows five and six have almost the same angular coverage and equal numbers of selected readings. The longer sixth scan has much larger radius and time errors. The last row repeats the fastest mechanical schedule with one sampling interval per turn. It loses almost all of the benefit.

## A finite experiment cannot supply its own smoothness assumption

Here is a different family of exact unforced periodic Navier–Stokes solutions. For *any finite list* of measured space-time points, even with all velocity gradients, let $P$ be its length. Fix any positive integer $N$. Use $2P+1$ real coefficients in

$$
u=(g,0,0),\qquad
g(z,t)=\sum_{k=N}^{N+2P} c_k e^{-0.1(8k)^2t}\sin(8kz).
$$

Divergence and advection vanish. The heat equation supplies the time evolution. Enforcing $g=g_z=0$ at all $P$ points gives at most $2P$ homogeneous linear constraints. A nonzero solution exists. Scale it to $\sum c_k^2=2$, so mean squared speed at time zero on the periodic cube is one. All these fields produce the same zero readings. A deterministic adaptive observer with a finite zero-record schedule can be treated by taking the points on that schedule first. Induction on the observations then gives the same sequence of queries.

At time zero, on the height band $[-\pi/8,\pi/8]$, orthogonality of the cosines gives

$$
\mathrm{mean}|g_z|^2=\tfrac12\sum (8k)^2 c_k^2\ge (8N)^2.
$$

Some height therefore has $|g_z|\ge8N$. On the sphere $R=\pi/4$ throughout that band, height changes along a meridian at a rate at least $R\sqrt{3}/2$ per radian. **The initial maximum angular derivative is at least $\pi\sqrt{3}N$**, even though all measured velocities and gradients vanish. The high modes dissipate quickly. The conclusion concerns initial angular variation over a family of smooth solutions. It does not claim unbounded variation at a fixed positive time, a singularity, or failure of Navier–Stokes regularity.

## Replay

Run `python -B analysis/dual_sweep.py` from the repository root. Add `--write` to replace [the CSV](dual_sweep.csv). The replay checks unit length, the rigid triad geometry, radius and time windows, the angle estimate, velocity error bounds, and the angular derivative interval against the exact shear. It also computes illustrative null vectors for a short two-pass recording at $K=1,m=3,M=2,T=10^{-6}$. Six positive tips over 13 epochs give 78 locations and 156 scalar equations. The antipodes give the same equations by parity. With 157 modes, the three numerical checks at $N=1,128,1024$ require maximum absolute residual below $10^{-8}$. The dimension argument is exact and independent of numerical rank thresholds.

The [viewer](../examples/dual-sweep.html) draws the two moving frames and a longitude–latitude map of the complete pair of selected passes. Its marker can be moved to check any bearing, including either pole. The map uses a square-root color scale for distance, saturated at 30°. It recomputes the positive-helicity table from the directions, times and exact field. Run `node examples/dual-sweep-test.mjs` for the comparison to Python. Finite test grids can miss the largest gap. For example, a separate check with 4,096 Fibonacci directions at the finest crossed setting gave 2.113° and 0.605% velocity error. Both grids satisfy the analytic covering estimate.

The analytic derivations, sampled results and source code are distinct. No uniform bound for arbitrary three-dimensional flows follows from the sweep.
