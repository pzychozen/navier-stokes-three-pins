# Moving pins in a changing flow

Paper III   /   Local spin, measurement time and hidden concentration

Hilmir (pzychozen) with ChatGPT and Codex

Tri-Octagon fluid mechanics   ·   Three-pin series

<!-- figure:spiral -->

**Abstract.** Can a spinning probe distinguish the diffusion of vorticity from changes in the fluid during a scan? We derive a tilt that recovers the local Laplacian of spin. An exact shear shows why two successive turns can give the wrong sign even as both the period and length tend to zero. A third turn or two synchronized frames remove the leading timing error.

We then construct periodic flows whose velocity readings on a plane agree for their entire evolution. Their initial cubic norms can be arbitrarily far apart. A bound for moving tips in three dimensions isolates the angular variation that measurements still miss.

> The reconstruction concerns smooth observation intervals. A uniform bound for general three-dimensional Navier–Stokes evolution remains open.

## 01 | What does a moving probe add?

Hilmir proposed scanning between scales with the inner Tri-Octagon and revisiting Recursive Water. Codex developed the following observational tests. All angles refer to a new measuring frame in ordinary space. We keep the velocity components in the inertial frame. No phase kick, fluid force or new evolution law has been added to the native kernel.

For the two whole-space vortices in [Paper II, Sections 12–14](spin.md), the velocity difference vanishes on both sampled spheres. Spinning at a fixed radius of 1 or 0.84 cannot expose the difference. Shrinking can. Across 200,001 equatorial radii from 0.3 through 1 the largest sampled norm of the velocity difference was about 0.02801 near 0.385. Even restricting the sweep to the original gap exposed a difference of 0.00003090 near 0.913.

### The quantity at the center

Use positive viscosity, zero external forcing and smooth divergence-free velocity $u$. Give the fixed local vertical axis the name $n$. Write $\Omega=(\nabla\times u)\cdot n/2$. At a point where vorticity is parallel to $n$, the projected vorticity equation reads

$$
D_t\Omega = A\Omega+\nu\Delta\Omega,\qquad
A=n^\top(\nabla u)n,\quad D_t=\partial_t+u\cdot\nabla.
$$

This is a material derivative. At a stationary center it is also the fixed-point time derivative. Axis alignment is needed for the stretching formula. It is unnecessary for measuring the Laplacian of this projected component. In the tests we supply the known initial stretching contribution to isolate diffusion. [Paper I](paper.md) explains the independent strain estimate.

### How to read this paper

Sections 02–08 derive and test the measurement. Sections 09–10 use Recursive Water to test angular sampling. Sections 11–13 construct a pair that defeats continuous planar observation. Sections 14–16 identify the remaining estimate. Sections 17–19 map the proofs, extend Paper II and give the reproduction steps.

> We take the limit by repeating each scan with a smaller starting length. A single probe collecting observations forever is a different experiment.

## 02 | Opposite rates behind identical readings

Use the localized circulation of Paper II with cylindrical radius $r$, height $z$, $s=r^2+z^2$ and $E=e^{-s}$. We take $\nu=0.1$.

$$
u_r=-\frac{1}{2}r(1-2z^2)E,\qquad u_z=z(1-r^2)E,\qquad u_\theta=rW_\pm,
$$

$$
W_\pm=E\pm5z^2(1-16s/7+64s^2/63)e^{-3s}.
$$

The circulation is divergence free by the stream function in Paper II. The axisymmetric swirl adds zero divergence. Both fields are polynomials times Gaussians in Cartesian components. The perturbation and all its first derivatives vanish everywhere at $z=0$. Even an observer reading the whole plane at that instant sees matching velocities and gradients.

### Matching energy and enstrophy

The two fields also have equal whole-space kinetic energy and enstrophy. In half-sum and half-difference coordinates only cross terms matter. The common meridional field is orthogonal to the perturbation, and its curl is azimuthal while the perturbation curl is meridional. For the common swirl $v=(-y,x,0)E$, one has $-\Delta v=(10-4s)v$. Integration by parts therefore reduces both equalities to two moments. The radial volume element contributes $s^{1/2}$ and the angular average of $r^2z^2$ is proportional to $s^2$. For $j=0,1$ the required integrals are

$$
\int_0^\infty s^{5/2+j}(1-16s/7+64s^2/63)e^{-4s}\,ds=0 .
$$

Set $a=7/2+j$. After division by the positive moment of the constant term, the expression is $1-4a/7+4a(a+1)/63$, zero at both values.

### What changes at the origin

Write $W=W(R,Z)$ in the squared coordinates $R=r^2$ and $Z=z^2$. The axial spin is $W+R W_R$. Its Laplacian at zero is $8W_R+2W_Z$ by differentiation. Both fields start with $A=\Omega=1$ and $W_R=-1$. The invisible vertical slope is $W_Z=-1\pm5$. Consequently

$$
D_t\Omega_\pm=1+0.1\,[8(-1)+2(-1\pm 5)]=\pm1.
$$

These are two different initial fields. The equality on the plane is instantaneous. [A separate periodic construction](../analysis/history.md) treats full histories.

## 03 | How the Laplacian fixes the tilt

For a radial scan with height $z=br$, the coefficient of $r^2$ in W is $W_R+b^2 W_Z$. Matching the two Laplacian weights gives $b^2=1/4$. Both signs of height work for the even profiles. The pin elevation is about 26.565°. The rigid frame tilt is a different angle.

<!-- figure:tilt -->

Keep three unit directions exactly 120° apart. Before the spin about n, choose

$$
e_A=(1,0,0),\qquad e_B=(-1/2,\sqrt{3}\cos\beta/2,\sqrt{3}\sin\beta/2),
\qquad e_C=-e_A-e_B .
$$

Tilt the frame about A by $\beta=\arcsin(2/\sqrt{15})$, approximately 31.091°. B and C now have opposite heights of magnitude $h/\sqrt{5}$ and horizontal radius $r=2h/\sqrt{5}$ for physical pin length h. A remains a horizontal control. Every pin has two opposing tips. Azimuthal rotation preserves lengths, the signed elevations and the three pairwise inner products of −1/2.

With fractional turn $\tau$, use the continuous length $h=Hq^\tau$ and azimuth $2\pi\tau$ plus the pin's initial bearing. We chose $q=0.84$ to revisit the earlier geometry. The formula is valid for fixed $0<q<1$. A second turn revisits the same direction at scale q.

For example, the vertical component of B must satisfy $(\sqrt{3}/2)\sin\beta=1/\sqrt{5}$. At zero tilt this component vanishes, eliminating the vertical curvature term. Rotation about the vertical axis alone cannot restore it.

## 04 | Six bearings recover the angular mean

Fix the center as the spatial origin at one instant. Write $e=(\cos\phi,\sin\phi,0)$, $e_\theta=n\times e$ in an orthonormal frame with $n$ vertical. Put $d=e+bn$ with $b=\pm1/2$. Project the signed difference onto the same tangent at both ends.

$$
Y(r,\phi,b)=e_\theta\cdot\frac{u(rd)-u(-rd)}{2r}
=B(\phi,b)+C(\phi,b)r^2+O(r^4).
$$

The expansion requires bounded fifth spatial derivatives nearby. The denominator is twice the **horizontal** radius. The negative endpoint cancels even orders of the velocity. The first and third derivatives supply B and C.

More explicitly, $B=e_\theta\cdot\partial_d u(0)$ and $C=e_\theta\cdot\partial_d^3u(0)/6$. The differentiation vector contributes at most one angular factor per derivative. Projection onto the tangent contributes one more.

Averaging over six azimuths separated by 60° exactly integrates B and C in angle. They contain harmonics through degrees two and four, respectively. The average of each nonconstant exponential of these orders vanishes by the geometric sum. To compute the coefficients, take a continuous angular average at a common radius. By changing azimuth by π in the second term, the average is the mean of two circular tangential averages at heights $br$ and $-br$, divided by r. Stokes' theorem makes each a disk average of $\Omega$ because the curl is twice the spin. Taylor expansion of these disks uses the planar moments $\langle x^2\rangle=\langle y^2\rangle=r^2/4$ and zero mixed moment. Thus

$$
\langle B\rangle=\Omega(0),\qquad
\langle C\rangle=\frac{1}{8}(\partial_{xx}+\partial_{yy})\Omega+\frac{b^2}{2}\partial_{zz}\Omega
=\frac{1}{8}\Delta\Omega .
$$

The last equality uses $b^2=1/4$. To see why six points suffice, write each sine and cosine in complex form. For $0<|m|\leq 4$ the ratio $e^{im\pi/3}$ has sixth power one but differs from one. Multiplying the sum by one minus this ratio leaves zero. The starting bearing is arbitrary.

> The six bearings integrate the derivative coefficients exactly. A general velocity field at a finite radius can contain higher harmonics.

## 05 | Two radii at a frozen instant

The actual spiral uses unequal radii. **Difference each direction first.** For six positions $k/6$, $k=0,\ldots,5$, use the corresponding horizontal radii $r_k$. Average over the two inclined pins and six phases with equal weights. In this formula j counts completed turns and $Y_{jk}$ uses radius $q^j r_k$.

$$
L_2=8\left\langle\frac{Y_{0k}-Y_{1k}}{(1-q^2)r_k^2}\right\rangle
=\Delta\Omega+O(H^2).
$$

Indeed the leading B cancels for each direction and only C needs exact angular averaging. This step would be unjustified if we averaged the uneven raw readings first. The argument applies to general smooth velocity snapshots. The third-order polynomial coefficients are also checked on all 40 monomials across the two horizontal velocity components in [sweep.py](../analysis/sweep.py).

For the flat control this estimator approaches only the planar Laplacian. For the new pair its two estimated spin rates tend to the same 0.2. The correct tilted values at $H=1/512$ were +0.999973 and −0.999967.

### What tip errors cost

At finite precision the extra difference can hurt. For a frozen two-radius readout with $|Y(r)-B-Cr^2|\leq K r^4$ and tip errors at most ε, the estimated C obeys

$$
|\widehat C-C|\leq K r^2\frac{1+q^4}{1-q^2}+\frac{\varepsilon}{q(1-q)r^3}.
$$

The noise factor for this per-pair comparison at fixed starting r is smallest at $q=1/2$. It is 4 there and about 7.44 at 0.84.

The bound follows by adding the two Taylor errors and dividing by $(1-q^2)r^2$. Each projection of a pair of endpoint errors contributes at most $\varepsilon/r$ before differencing, with $qr$ in place of r for the second observation. The denominator $q(1-q)$ reaches its maximum at one half.

> Keep the two endpoints on the same tangent for the signed difference. Using a different tangent at each end without adjusting the sign would change the observable.

## 06 | Why a third turn matters

Each phase k now takes place at time $T(j+k/6)$ from the start of the scan, with synchronized opposing tips. T is one turn's duration. Keep the frame axis fixed. For smooth data, a change of order T in B is divided by order $H^2$. A shrinking radius alone can therefore magnify temporal drift.

The clock can spend one more revolution to measure **the difference of two successive differences**.

$$
L_3=8\left\langle\frac{Y_{0k}-2Y_{1k}+Y_{2k}}{(1-q^2)^2r_k^2}\right\rangle .
$$

For each k the numerator kills constant and linear variation in B. A stationary term $C r_k^2 q^{2j}$ leaves exactly $C r_k^2(1-q^2)^2$. Suppose the first spatial derivative has two bounded time derivatives, third spatial derivatives have one, and fifth spatial derivatives are bounded throughout the measurement neighborhood. With endpoint errors bounded by $\varepsilon$ in velocity norm, for fixed q we obtain the following errors relative to the initial Laplacian.

$$
L_2-\Delta\Omega(0)=O(H^2+T/H^2+T+\varepsilon/H^3),
$$

$$
L_3-\Delta\Omega(0)=O(H^2+T^2/H^2+T+\varepsilon/H^3).
$$

To see the second estimate, the second time difference of B is bounded by $T^2\sup |B''|$. Replacing each C by its initial value costs $O(Tr_k^2)$ in the numerator. Spatial Taylor remainders cost $O(r_k^4)$ and differenced velocity errors cost $O(\varepsilon/r_k)$. Divide by the denominator and use $r_k$ comparable to H. The constants depend on q and the derivative bounds. Those bounds are **assumptions about a smooth observation interval**, so the calculation cannot guarantee continued smoothness.

For scaled periods $T=H^2$ in these nondimensional units, the third turn restores second-order accuracy with exact readings. A fixed period can fail badly. If T is fixed through an infinite inward spiral, the observation times also drift ever farther from the original time. The convergence study starts each comparison anew at the same time with a new H and T.

For three turns the factor becomes $(1+2/q+1/q^2)/(1-q^2)^2=1/[q^2(1-q)^2]$, about 55.36 at 0.84. These are worst-case coefficients before multiplying by eight and viscosity. Reducing timing bias has a real precision cost. No physical calibration is presumed.

## 07 | A shear that gives the wrong sign

Use an exact unforced flow on the $2\pi$ periodic cube, with constant pressure and viscosity 0.1.

$$
u=(0,2\sin x\cos(2z)e^{-t/2},0).
$$

The velocity has no y dependence, so both divergence and transport vanish. The Laplacian multiplies this field by −5. The origin is stationary and its central spin is $e^{-t/2}$. The exact initial rate is −0.5. The following values use the tilted frame with q = 0.84, first angular direction as in Section 03 and exact stretching of zero.

| H | Period | Two turns | Three turns |
|---:|---|---:|---:|
| 1/8 | H² | +1.473885 | −0.461900 |
| 1/16 | H² | +1.489647 | −0.490360 |
| 1/512 | H² | +1.494930 | −0.499991 |
| 1/512 | fixed 0.001 | +522.204924 | +0.386441 |
| 1/512 | frozen snapshot | −0.500000 | −0.499999 |

<!-- figure:errors -->

The frozen row estimates the instantaneous rate from spatial derivatives even though the measurement time does not advance. Values are rounded. The [CSV](../analysis/sweep.csv) contains 220 measurements including flat controls and both matched pairs.

> The sequential two-turn error levels off near 2 in the scaled experiment. At the smallest radius its estimated positive rate is incompatible with the exact decay.

## 08 | Can two clocks do it in one turn?

Yes, with a change in the experiment. Give both frames the same tilt, azimuth and time, with physical lengths $H q^\tau$ and $H q^{\tau+1}$ during the first turn. The outer frame must shrink too. Use the two-radius formula for each simultaneous pair. The leading term B now cancels at the actual time of measurement, no matter how it varied between phases. Replacing the remaining C by its initial value costs order T. This gives an error of order $H^2+T+\varepsilon/H^3$ under the same smoothness assumptions. A time mismatch δ between the two frames can reintroduce an error of order $\delta/H^2$. Registration matters just as much because the leading coefficients are directional.

For $T=H^2$ and $H=1/512$, the two synchronized clocks give **−0.49999918**. At $H=1/8$ they give −0.49663922. This is a proposed measurement protocol requiring simultaneous access to both radii. One frame following its own previous path has no such access. The synchronized rows in the CSV use two scales within one turn. All other rows use one turn per scale.

### A direct comparison

Write $t$ for the first measurement time and $t+\delta$ for its partner. If the leading coefficient has time Lipschitz constant L, its uncancelled contribution to the error of a single estimate of C is bounded by

$$
\frac{|B(t)-B(t+\delta)|}{(1-q^2)r^2}
\leq \frac{L|\delta|}{(1-q^2)r^2}.
$$

A fixed angular misalignment gives the same problem even with perfect timing. If the angular Lipschitz constant is M and the error in bearing is $\eta$, add $M|\eta|$ to the numerator. A known uniform bound on the two errors is sufficient. Uncontrolled drift defeats the argument.

### What precision would be enough?

For fixed q and scaled periods, a sufficient condition for second-order error is $\varepsilon=O(H^5)$, $|\delta|+|\eta|=O(H^4)$. For convergence alone the weaker little-o budgets at powers three and two suffice. These are worst-case conditions. The test data contain no imposed sensor noise.

> One extra turn uses time to estimate drift. Two simultaneous frames use space to cancel it. The two protocols make different demands on the instrument.

## 09 | Recursive Water as a sampling test

[Recursive Water, pp. 55–56 and 87–89](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/031_Emergent_Z_and_Recursive_Water/recursive_water.pdf) describes three orientation angles per domain. The [Lab replay](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/TriOcta_Lab/water.py) uses noisy phase updates on a periodic ring. It saves the sixfold and eightfold deviations $d_m$ along with polarity. We retain the complex phase information as well.

$$
Z_m=\frac{1}{3}\sum_{j=1}^3 e^{im\theta_j},\qquad d_m=1-\mathrm{Re}\, Z_m,\qquad m=6,8 .
$$

The Lab regression compared all three historical scripts using seed 24. Every stored phase in the historical branch matched. Among the 800,000 domain observations, 5,252 low-noise, 3,811 high-noise and 24 biased samples met the existing neutral condition $|\sum_j e^{i\theta_j}|<0.30$. The cross-check below uses these 9,087 selected observations. They are correlated observations from a simulation.

The phase model supplies angular patterns for a controlled measurement problem. The incompressible fluid equations evolve a velocity field with pressure and viscosity. No equation of state, conversion from phase to stress or tuning of viscosity follows from the ring. The test below introduces its own explicit mapping.

### An angular mean we know exactly

For each recorded triple and each m, use the horizontal stream function

$$
\psi_m=c_m\mathrm{Re}\,[Z_m(x-iy)^m]e^{-(x^2+y^2+z^2)},\qquad u_m=(-\partial_y\psi_m,\partial_x\psi_m,0).
$$

Sum the two fields. Mixed derivatives cancel in the divergence. These are smooth finite-energy snapshots with azimuthal readout along $z=r/2$ given by

$$
\frac{(u_m)_\theta}{r}=c_m(m-2r^2)r^{m-2}e^{-5r^2/4}\mathrm{Re}\,[Z_m e^{-im\phi}].
$$

Choose $c_m$ so the prefactor is 1 at $r=0.6$. For every fixed radius, the true angular mean vanishes. Both modes are even, so the opposing endpoint gives the same tangential readout using its own tangent. We follow one inclined pin and its opposite. The reported error is the absolute value of the measured mean in these normalized units. It is a test of contamination of the angular mean, separate from estimating the viscous term in the moving-pin study.

## 10 | Four offsets cancel two angular modes

At fixed radius the sample mean of a harmonic on n uniform azimuths vanishes unless n divides its order. Six positions make the sixth harmonic appear constant. Eight do that to the eighth. Twelve cancel both. A second six-point set starting 30° later makes a complete twelve-point set.

Now follow the spiral $r_k=0.6 q^{k/n}$, $\phi_k=2\pi k/n$ for $0\leq k<n$. Each azimuth samples a different amplitude when $q=0.84$. Equal angular spacing no longer suffices. A second sweep starting at 30° still reverses the sixth harmonic at every matched radius, while the eighth harmonic can remain. Adding 22.5° to both starting positions also flips the eighth.

For an angular mode m the four copies at identical radii and offsets 0°, 30°, 22.5° and 52.5° multiply the complex response by

$$
\frac{1}{4}(1+e^{-im\pi/6})(1+e^{-im\pi/8}).
$$

This is zero for m = 6 or 8, even if amplitude varies arbitrarily with radius. At m = 48 it equals one. This cancellation needs matched radii and the same underlying field across copies. Performing four consecutive turns with continued shrinkage does not achieve it.

| Scale q | Sampling protocol | Pairs | Mean abs. error | Largest error |
|---:|---|---:|---:|---:|
| 1 | 6 phases | 6 | 0.517889 | 0.998316 |
| 1 | 8 phases | 8 | 0.294327 | 0.863753 |
| 1 | 12 phases | 12 | < 1e−15 | < 1e−15 |
| 0.84 | 6 phases | 6 | 0.422517 | 0.816121 |
| 0.84 | 12 phases | 12 | 0.011751 | 0.035706 |
| 0.84 | 6 phases, two offsets | 12 | 0.008903 | 0.026214 |
| 0.84 | 6 phases, four offsets | 24 | < 1e−15 | < 1e−15 |

For the general integer mode m, the exact cancellation condition is that m is an odd multiple of six or an odd multiple of eight. A surviving mode can still be affected by any subsequent angular averaging. The four-offset filter alone is selective.

> The weights of a moving scan change with radius. Six equal angular steps suffice for the local Taylor coefficients in Section 04, while the finite-radius field here needs matched copies.

## 11 | A plane that stays blind for all time

Even reading every velocity on that plane continuously can miss concentration in the surrounding volume. We give two exact, smooth, unforced periodic solutions for each size N. Any spinning or resizing protocol in the plane sees the same velocities in both solutions, including protocols that choose the next radius from past readings.

Both solutions have the same initial energy for every N. Within each pair, even the energy and enstrophy histories agree. Yet one family has uniformly bounded speed while the other's initial L³ norm can be arbitrarily large. Adding measurements of the full gradient on the plane gives a difference tending uniformly to zero.

### Exact periodic solutions

Work in a cube of side $2\pi$ with periodic boundaries. Use volume averages for norms, so $\|u\|_3^3$ is the mean of $|u|^3$. Set $\tau=\nu t$ with positive viscosity. Let $H_\tau$ multiply each sine mode $\sin(kz)$ by $e^{-k^2\tau}$. Choose

$$
u=(e^{-\tau}\sin y + e^{-4\tau}\sin(2y)\, H_\tau g(z),0,0).
$$

This is a shear. The fluid moves only in x, and its velocity is independent of x. Thus both divergence and nonlinear transport vanish. Each term solves the heat equation and pressure is constant. These are exact Navier–Stokes solutions.

For $N=2^m$ choose signs $\sigma_j=\pm 1$ and put

$$
g(z)=\frac{\sin^2 z}{\sqrt{N}}\sum_{j=1}^N\sigma_j\sin(8jz).
$$

Oddness in z survives heat evolution. At z = 0 the entire velocity is always $(e^{-\tau}\sin y,0,0)$. At the origin the factor $\sin(2y)$ also vanishes, so the whole gradient agrees, including nonzero axial vorticity $-e^{-\tau}$ for every finite time.

Each j contributes three sine frequencies $8j,8j-2,8j+2$ with coefficients proportional to $1/2,-1/4,-1/4$. Their frequency sets are disjoint. Squared Fourier amplitudes are therefore independent of the signs, even after heat evolution. This gives the same energy and enstrophy at every time within a pair. Initially the mean of $g^2$ is $3/16$, so half the mean squared speed is $19/64$ for all N.

> There is no external forcing. Both evolutions are smooth. The question is whether a measurement determines how concentrated the velocity is elsewhere.

## 12 | Equal energy, unequal concentration

**Aligned signs.** Set every sign to +1. On the interval

$$
z=\frac{\pi}{4}+\delta,\qquad \frac{1}{16N}\leq\delta\leq\frac{1}{8N},
$$

each sine is nonnegative, and the last half are at least $\sin(1/4)$. Also $\sin^2 z\geq 1/2$. Thus g exceeds a fixed positive multiple of $\sqrt{N}$ on an interval of length $1/(16N)$. Integrating the cube and taking the cube root gives $\|g\|_3\geq cN^{1/6}$ for a constant $c>0$. The factor $\sin(2y)$ costs only a fixed factor in the norm, and adding $\sin y$ can reduce the norm by at most one.

**Balanced signs.** Use the following polynomial recursion. Start with $P=Q=1$ at length 1. From length n to length 2n set

$$
P_{\mathrm{new}}=P+w^n Q,\qquad Q_{\mathrm{new}}=P-w^n Q .
$$

The coefficient blocks are disjoint, so all coefficients stay ±1. On the unit circle the sum of squared magnitudes doubles at each step because the cross terms cancel. Thus $|P|^2+|Q|^2=2N$. Read the coefficients of P in ascending order as the N signs. The sine sum is the imaginary part of $wP(w)$ with $w=e^{8iz}$, so $|g|\leq\sqrt{2}$. Heat evolution averages nearby values and preserves this upper bound. The speed never exceeds $1+\sqrt{2}$.

### Initial speed and the normal derivative

| N | Aligned | Balanced | Sampled gradient gap |
|---:|---:|---:|---:|
| 4 | 0.85442 | 0.85190 | 0.0377903 |
| 16 | 0.87059 | 0.85191 | 0.0321023 |
| 64 | 0.91666 | 0.85171 | 0.0192313 |
| 256 | 1.01043 | 0.85151 | 0.0104255 |
| 1,024 | 1.16620 | 0.85149 | 0.0054265 |
| 4,096 | 1.39526 | 0.85154 | 0.0027683 |

Run `python analysis/history.py` from the repository root with NumPy installed. Columns two and three give the initial L³ norms. The last column samples the largest absolute normal derivative difference over y and 202 times, including zero. Section 13 bounds the gap even between sampled times.

The script integrates in y by substituting $x=\cos y$ and splitting at a possible sign change. Three Gaussian nodes per piece integrate the resulting degree-five polynomial. Doubling the periodic grid in z from 256N to 512N changes each reported norm by less than $10^{-6}$.

## 13 | What if we read the full gradient?

With perfect accuracy it can. The only possibly different gradient component on the plane is the z derivative of the x velocity. If the signs differ, the lowest frequency with a different coefficient dominates that derivative difference at late times wherever $\sin(2y)\neq 0$. With fixed absolute precision the distinction becomes fragile.

Set $F(s)=s e^{-\tau s^2}$. The contribution from one frequency block, before multiplying by $\sigma_j e^{-4\tau}\sin(2y)/\sqrt{N}$, is

$$
\frac{2F(8j)-F(8j-2)-F(8j+2)}{4}.
$$

Twice integrating the derivative expresses the numerator as minus the integral of $F''(8j+h)$ against $2-|h|$ over $-2\leq h\leq 2$. The weight is at most two, and the integration intervals for distinct blocks do not overlap. For $\tau>0$,

$$
\int_0^\infty |F''(s)|\,ds
\leq\int_0^\infty (4\tau^2s^3+6\tau s)e^{-\tau s^2}\,ds=5.
$$

At zero time F is linear. Since two signs differ by at most two, the complete plane gradient difference at **every** time is at most $5/\sqrt{N}$. For any fixed absolute error tolerance, both histories are therefore compatible with the same noisy record for sufficiently large N.

### A joint statement for the same two flows

Choose any absolute tolerance $\varepsilon>0$ and any size B. The estimates apply simultaneously once a single power of two N is large enough. The velocities agree on the whole plane, every planar reading of a gradient entry differs by less than $\varepsilon$ at every time, and the difference of the initial mean cubed speeds exceeds B. For the unnormalized integral use the threshold $(2\pi)^2 B$ in [unstable_observations](../ThreePins/GradientGap.lean).

### Which bound this rules out

**Scope.** This excludes a uniform L³ bound from initial kinetic energy and planar velocity histories alone on intervals including the initial layer. The initial data vary with N, and their enstrophy grows with N. Equal enstrophy within each pair does not give a uniform enstrophy budget. All flows here smooth out. It leaves open the effect of tilting the sensor or waiting a fixed positive time.

The distinction matters when asking what the inner clock can detect. Exact planar velocities are insufficient here. Adding a normal derivative restores distinguishability for each fixed pair, but the precision required can become arbitrarily demanding.

## 14 | The part of the norm a probe can see

For the concentric, purely swirling profiles of [Paper II, Section 18](spin.md), $u_\theta=rW(|x|^2)$. A flat spiral that covers every radius at a single time can measure the complete critical norm in its radial range. On the full range the identity is

$$
\|u\|_3^3=\frac{3\pi^2}{4}\int_0^\infty |\rho^2 W(\rho^2)|^3\,\frac{d\rho}{\rho}.
$$

Indeed, $|u|=\rho \sin\theta |W(\rho^2)|$. The angular measure contributes another sine, and $2\pi\int_0^\pi\sin^4\theta\,d\theta=3\pi^2/4$. The identity uses the full radial range and the specified angular profile. It measures the quantity without proving it stays bounded over time.

**An estimate for unrestricted angular dependence.** At a fixed time on $\mathbb{R}^3$, let $U(\rho,d)=\rho u(\rho d)$, $d\in S^2$. At each radius take any one opposed pair with unit axis $p(\rho)$. It can spin and tilt with radius. Use the unnormalized area measure $d\sigma$ on the unit sphere. Define

$$
P^3=2\pi\int_0^\infty \left(|U(\rho,p)|^3+|U(\rho,-p)|^3\right)\frac{d\rho}{\rho}
$$

$$
J^3=\int_0^\infty\int_{S^2}|\nabla_{S^2} U|^3\,d\sigma\,\frac{d\rho}{\rho}.
$$

Then, with $I=\int_0^{\pi/2}(\sin s)^{-1/2}\,ds<\infty$,

$$
\boxed{\|u\|_3\leq P+I^{2/3}J.}
$$

Here P uses just two tip values at each radius. The angular gradient in J is the intrinsic derivative of the Cartesian vector components on the sphere. Its magnitude is the square root of the sum of the squared tangential derivatives. J requires information away from the tips. We assume a measurable choice of direction and finite right-hand side.

## 15 | The angular cost and the scale sum

To prove this, use the nearest of the two tips as pole on each hemisphere. At polar distance θ the velocity difference from that tip is bounded by the integral of the angular derivative along the meridian. Hölder with exponents 3 and 3/2 bounds the cube of this integral by

$$
I^2\int_0^{\pi/2}|\partial_s U|^3\sin s\,ds.
$$

Integrating over θ contributes $\int_0^{\pi/2}\sin\theta\,d\theta=1$. Integrate in azimuth on both hemispheres, then in log radius. The norm of the piecewise constant tip field is P, the norm of the difference is at most $I^{2/3}J$, and the triangle inequality finishes the estimate. No radial derivative of the changing frame is required. The same inequality holds for a restricted annulus with all three integrals restricted accordingly. One may use whichever measured opposed pair minimizes the two cubed readings at each radius.

Near a pole, $\sin s\geq 2s/\pi$ on the quarter circle. The weight defining I is integrable by comparison with a constant times $s^{-1/2}$. The endpoint itself has zero surface measure.

### How one estimate can pass between scales

Suppose a nonnegative sequence $x_j$ bounds contributions from individual levels, with leakage to level i bounded by $q^{|i-j|}x_j$ for $0\leq q<1$. This q describes decay in a proposed estimate. The probe length ratio alone supplies no such decay. For all finite truncations,

$$
\sum_{i=0}^{m-1}\left(\sum_{j=0}^{n-1}q^{|i-j|}x_j\right)^3
\leq\left(\frac{1+q}{1-q}\right)^3\sum_{j=0}^{n-1}x_j^3.
$$

Each row and each column has mass at most $M=(1+q)/(1-q)$. Weighted Hölder bounds a cubed row output by $M^2$ times the row applied to cubed inputs. Summing the rows costs one more M. Nonnegativity permits passage to infinite sums by monotone convergence. To include exterior annuli, allow both indices to be integers and extend unused inputs by zero. The same row and column bounds apply on every finite subset, so the constant is unchanged.

The estimate explains the summability requirement in Paper II, Section 17. To use it for an evolving solution we would still need a valid decomposition with a uniformly bounded sum of cubed inputs.

## 16 | Where the global argument stops

**Why the remainder matters.** The proposed frame covers the equator and two cones at best. Choose a ball away from these surfaces and a nonzero compactly supported smooth divergence-free vector field v on a unit ball, for example the curl of a smooth bump times a fixed vector. Center a scaled copy in the unsampled ball at $x_0$.

$$
v_\ell(x)=\ell^{-3/2}v((x-x_0)/\ell).
$$

All velocities and derivatives vanish on the scanned surfaces. The kinetic energy is constant while $\|v_\ell\|_3=\ell^{-1/2}\|v\|_3$ grows without bound as the size shrinks. This example concerns different smooth initial data. The [exact periodic histories](../analysis/history.md) additionally show what a continuously monitored flat plane can miss in time. Neither example exhibits blowup of one solution.

<!-- figure:blind -->

Uniform control of the critical norm for a classical whole-space flow is a sufficient route to regularity under the hypotheses discussed by [Tao](https://arxiv.org/abs/1908.04958). We have no estimate deriving uniform P and J for arbitrary evolving data from the [official problem's assumptions](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf). The tilted instrument improves local measurement. The global estimate remains conditional.

### What would close this route?

A sufficient next step would control the measured term and the full angular remainder uniformly up to a possible breakdown time. A different estimate could replace J if it controls what lies between the sampled directions. Taking more turns on the same cones cannot exclude the localized example above.

## 17 | What Lean checks

At publication the audit checks 235 local theorems in 20 modules across the series. It builds the pinned project and queries the axiom dependencies of each statement. The [index](../PROOFS.md) links to the hypotheses.

### Fields and derivatives

[Matched](../ThreePins/Matched.lean) checks equality of the planar velocities and their first derivatives, the central slopes, opposite rates in the reduced formula, the two real Gaussian moment integrals, smoothness, zero divergence and cancellation of the weighted difference of squared speeds on every unit ray. [Sweep](../ThreePins/Sweep.lean) checks the directional limits, noise factors and second differences. The identification of energy and enstrophy with the moments uses the written integration by parts.

### Angle and time

[Quadrature](../ThreePins/Quadrature.lean) verifies the frame, the angular polynomial averages, the two-pin limit and its error bounds from explicit Cartesian Taylor hypotheses. [Timing](../ThreePins/Timing.lean) verifies the persistent bias, the sharp three-turn noise factor and convergence for quadratic turn times under explicit drift and error budgets. [Synchronized](../ThreePins/Synchronized.lean) checks the simultaneous estimate and the effect of timing skew under explicit Lipschitz bounds. Smoothness over the measurement interval is an assumption.

### Angular tests and complete histories

[Water](../ThreePins/Water.lean) verifies the four-offset cancellation criterion, equality with the angular mean for the prescribed modes and the surviving order 48. [History](../ThreePins/History.lean) checks the shear equations, common planar readings, sign-independent spectral sums and the unbounded separation of initial cubed integrals. Its integral comparison uses unnormalized y and z coordinates. The volume average differs by a fixed factor. [GradientGap](../ThreePins/GradientGap.lean) proves the uniform normal derivative bound by controlling the variation of the derivative across disjoint blocks. Parseval and heat maximum estimates are written arguments.

### Global estimates

[Angular](../ThreePins/Angular.lean) checks the weighted meridian inequality, the conditional cubic bound and finite sums. [Stack](../ThreePins/Stack.lean) extends the sum to all integer scales. [Blind](../ThreePins/Blind.lean) proves the hidden field's scaling, clearance and preservation of zero divergence given a suitable input. The spherical coordinate change and bump construction remain written steps.

> Neither a numerical replay nor a formal implication establishes that its hypotheses hold for every solution. This manuscript has not undergone independent peer review.

## 18 | A shorter radial proof for Paper II

Paper II, Sections 08–10, considers the highest angular coefficient of a finite expansion. The symbol J in this section refers to that paper's radial expression, separate from the angular derivative budget in Section 14. Let n be the degree and $d=2n+5$. With $b=-a''-(d-1)a'/r$ and $(n+2)ab'-na'b=(c^2)'$, differentiation gives

$$
J=(n+2)ab-c^2+(n+1)(a')^2,\qquad
J'=-2(n+1)(d-1)(a')^2/r.
$$

If J and a tend to zero at infinity, J is nonnegative. Once it vanishes, it stays zero and a is constant and hence zero from then on. Before any later active radius J must therefore be positive. At a zero of a this forces a nonzero derivative. The relation $ac'-a'c=0$ fixes the ratio $c/a$ on each nonzero interval. Differentiability of both coefficients forces the two constants to agree across a simple zero. [Radial](../ThreePins/Radial.lean) checks these steps.

### A bounded angle cannot keep decreasing at a fixed rate

The final infinite-radius branch in Paper II would give a positive twice differentiable f with $-f''-Bf'\geq\lambda f$, where $\lambda>0$ and $B=(d-1)/r$. Work in fixed dimensionless units. Eventually $B^2\leq\lambda$. Put $p=f'/f$ and $\alpha=\arctan p$. The square $(B+p)^2$ is nonnegative, so

$$
\alpha'=\frac{f''/f-p^2}{1+p^2}
\leq\frac{-\lambda-Bp-p^2}{1+p^2}
\leq-\frac{\min(\lambda,1)}{2}.
$$

The range of arctangent has width π. Any such interval has length strictly below $2\pi/\min(\lambda,1)$, excluding a positive infinite tail. At a finite outer radius R the superharmonic inequality makes $r^{d-1}f'$ nonincreasing. If f starts positive and ends at zero, this forces $f(r)\geq c_0(R-r)$ near R with $c_0>0$. No positive integer power of f can vanish there to every order.

[Tail](../ThreePins/Tail.lean) checks both radial endpoints. Deriving the radial equations from the full flow, extracting coefficients, and excluding the square-integrable linear branch still require written arguments.

## 19 | Reproduction and sources

Open the [interactive probe](../examples/sweep.html) after downloading the repository. Keep the JavaScript file beside it. The moving-pin study runs independently of the Tri-Octagon Lab. Use the repository root and the pinned dependencies listed in the README.

~~~sh
python analysis/sweep.py
python analysis/water_scan.py
python analysis/history.py
node examples/sweep-test.mjs
python verify.py --fetch
python paper/render.py --sweep
~~~

The default Water check tests the angular identities and a missed mode. For the full table, pass the historical neutral_seed24.csv as the script argument. [Water replay](../analysis/water.md) lists the exact file, source revision and command. [Sweep data](../analysis/sweep.csv) and the [history experiment](../analysis/history.md) contain the numerical controls.

### References and companion material

[1] C. L. Fefferman. Existence and Smoothness of the Navier–Stokes Equation. Clay Mathematics Institute. <https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf>

[2] T. Tao. Quantitative bounds for critically bounded solutions to the Navier–Stokes equations. See the discussion of critical regularity. <https://arxiv.org/abs/1908.04958>

[3] Hilmir. Recursive Water. Research 031, original paper, phase-model data and historical comparison. <https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/031_Emergent_Z_and_Recursive_Water/recursive_water.pdf>

[4] Three pins and the Navier–Stokes velocity gradient. Papers I and II, scripts, interactive examples and formal proofs. <https://github.com/pzychozen/navier-stokes-three-pins>

[Paper I](paper.md) · [Paper II](spin.md) · [Theorem index](../PROOFS.md) · [Download Paper III](sweep.pdf)
