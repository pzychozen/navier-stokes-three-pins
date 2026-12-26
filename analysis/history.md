# Can a moving sensor miss the same signal for an entire history?

[Paper II, Sections 17–21](../paper/spin.md) · [Reproduce the table](history.py)

**Yes, if the pins remain in a plane.** Even reading every velocity on that plane continuously can miss concentration in the surrounding volume. We give two exact, smooth, unforced periodic solutions for each size N. Any spinning or resizing protocol in the plane sees the same velocities in both solutions, including protocols that choose the next radius from past readings.

Both solutions have the same initial energy for every N. Within each pair, even the energy and enstrophy histories agree. Yet one family has uniformly bounded speed while the other's initial L³ norm can be arbitrarily large. Adding measurements of the full gradient on the plane gives a difference tending uniformly to zero.

## 1. An exact flow we can follow forever

Work in a cube of side $2\pi$ with periodic boundaries. Use volume averages for norms, so $\|u\|_3^3$ is the mean of $|u|^3$. Set $\tau=\nu t$ with positive viscosity. Let $H_\tau$ multiply each sine mode $\sin(kz)$ by $e^{-k^2\tau}$. Choose

$$
u=(e^{-\tau}\sin y + e^{-4\tau}\sin(2y)\, H_\tau g(z),0,0).
$$

This is a shear. The fluid moves only in x, and its velocity is independent of x. Thus both divergence and nonlinear transport vanish. Each term solves the heat equation and pressure is constant. These are exact Navier–Stokes solutions.

For $N=2^m$ choose signs $\sigma_j=\pm 1$ and put

$$
g(z)=\frac{\sin^2 z}{\sqrt N}\sum_{j=1}^N\sigma_j\sin(8jz).
$$

Oddness in z survives heat evolution. At z = 0 the entire velocity is always $(e^{-\tau}\sin y,0,0)$. At the origin the factor $\sin(2y)$ also vanishes, so the whole gradient agrees, including nonzero axial vorticity $-e^{-\tau}$ for every finite time.

## 2. Equal energy, different concentration

Each j contributes three sine frequencies $8j,8j-2,8j+2$ with coefficients proportional to $1/2,-1/4,-1/4$. Their frequency sets are disjoint. Squared Fourier amplitudes are therefore independent of the signs, even after heat evolution. This gives the same energy and enstrophy at every time within a pair. Initially the mean of $g^2$ is $3/16$, so half the mean squared speed is $19/64$ for all N.

**Aligned signs.** Set every sign to +1. On the interval

$$
z=\frac{\pi}{4}+\delta,\qquad \frac{1}{16N}\le\delta\le\frac{1}{8N},
$$

each sine is nonnegative, and the last half are at least $\sin(1/4)$. Also $\sin^2 z\ge1/2$. Thus g exceeds a fixed positive multiple of $\sqrt N$ on an interval of length $1/(16N)$. Integrating the cube and taking the cube root gives $\|g\|_3\ge cN^{1/6}$ for a constant $c>0$. The factor $\sin(2y)$ costs only a fixed factor in the norm, and adding $\sin y$ can reduce the norm by at most one.

**Balanced signs.** Use the following polynomial recursion. Start with $P=Q=1$ at length 1. From length n to length 2n set

$$
P_{\mathrm{new}}=P+w^n Q,\qquad Q_{\mathrm{new}}=P-w^n Q .
$$

The coefficient blocks are disjoint, so all coefficients stay ±1. On the unit circle the sum of squared magnitudes doubles at each step because the cross terms cancel. Thus $|P|^2+|Q|^2=2N$. Read the coefficients of P in ascending order as the N signs. The sine sum is the imaginary part of $wP(w)$ with $w=e^{8iz}$, so $|g|\le\sqrt2$. Heat evolution averages nearby values and preserves this upper bound. The speed never exceeds $1+\sqrt2$.

## 3. Could a normal derivative detect the difference?

With perfect accuracy it can. The only possibly different gradient component on the plane is the z derivative of the x velocity. If the signs differ, the lowest frequency with a different coefficient dominates that derivative difference at late times wherever $\sin(2y)\ne0$. With fixed absolute precision the distinction becomes fragile.

Set $F(s)=s e^{-\tau s^2}$. The contribution from one frequency block, before multiplying by $\sigma_j e^{-4\tau}\sin(2y)/\sqrt N$, is

$$
\frac{2F(8j)-F(8j-2)-F(8j+2)}{4}.
$$

Twice integrating the derivative expresses the numerator as minus the integral of $F''(8j+h)$ against $2-|h|$ over $-2\le h\le 2$. The weight is at most two, and the integration intervals for distinct blocks do not overlap. For $\tau>0$,

$$
\int_0^\infty |F''(s)|\,ds
\le\int_0^\infty (4\tau^2s^3+6\tau s)e^{-\tau s^2}\,ds=5.
$$

At zero time F is linear. Since two signs differ by at most two, the complete plane gradient difference at **every** time is at most $5/\sqrt N$. For any fixed absolute error tolerance, both histories are therefore compatible with the same noisy record for sufficiently large N.

## 4. Numerical check

Run `python analysis/history.py` from the repository root with NumPy installed. Columns two and three give the initial L³ norms. The last column samples the largest absolute normal derivative difference over y and 202 times, including zero. The previous section bounds even the times between samples.

| N | Aligned | Balanced | Sampled gradient gap |
|---:|---:|---:|---:|
| 4 | 0.85442 | 0.85190 | 0.0377903 |
| 16 | 0.87059 | 0.85191 | 0.0321023 |
| 64 | 0.91666 | 0.85171 | 0.0192313 |
| 256 | 1.01043 | 0.85151 | 0.0104255 |
| 1,024 | 1.16620 | 0.85149 | 0.0054265 |
| 4,096 | 1.39526 | 0.85154 | 0.0027683 |

The script integrates in y by substituting $x=\cos y$ and splitting at a possible sign change. Three Gaussian nodes per piece integrate the resulting degree-five polynomial. Doubling the periodic grid in z from 256N to 512N changes each reported norm by less than $10^{-6}$.

**Scope.** This excludes a uniform L³ bound from initial kinetic energy and planar velocity histories alone on intervals including the initial layer. The initial data vary with N, and their enstrophy grows with N. Equal enstrophy within each pair does not give a uniform enstrophy budget. All flows here smooth out. The example gives no singularity, no obstruction at a fixed positive waiting time for these shears and no conclusion about sensors that tilt out of the plane.
