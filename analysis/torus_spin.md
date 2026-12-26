# How fast should the torus observer spin?

**At a fixed reading rate, the fastest spin missed almost the entire range of bearings.** With eight turns and 256 sample intervals per unit time, speeding up from 1 to 8 turns per unit reduced relative velocity error from 38.34% to 7.78%. Speeding up again to 256 raised it to 84.70%. The sensor took every reading facing the same way.

The experiment measures an earlier velocity field using later observations. The speed belongs to a moving sensor. The fluid evolves independently. The winding path comes from [Research 047](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/main/notebook/047_Torus_Return). The sensor, speed sweep and reconstruction are new. No change to the toy kernel or its packet rules is required.

## Try the circulation model

Open [Seed circulation](../examples/torus.html) in a downloaded copy. WebGL 2 draws the lights when available. The CPU computes the paths directly at the requested time. A canvas fallback handles browsers without WebGL. There is no GPU compute dependency.

The [original launch study](seeds.md) gives the emission gates, directions, Z measurements and drag law. The circulation viewer uses those birth records as inputs to an added path. The [model](../examples/torus-model.js) maps a launch to one of the six welded seam centroids. The default uses the original channel and the sign of vertical launch velocity, with zero sent upward. The Z options use the nearest gap by azimuth and the sign of the vertical component. They skip and count launches if either the horizontal radius or the absolute vertical component is at most $10^{-9}$.

The user picks a count evenly distributed over the inclusive ID range. Compressed timing preserves equal-tick groups among selected records. Recorded timing counts ticks from the first selected birth. The initial trip from the center takes one tick. A signed step winds by a multiple of 120°. After each external transit the seed goes through the center, then back out through the arrival seam to start the next transit. This takes two ticks. A finite transit count ends at the center. Zero requests continued circulation. These are explicit observer rules. They do not bend the external SeedWorld trajectory in the Lab.

The optional gate tests only departures, using the two independent 0.84 contact fits of Research 047 with a 30° displacement. It checks integer ticks. At 12 ticks per turn and zero offset, each side opens six times. At 15° initial offset all openings are missed. A closed side queues its seeds. The route test runs all 7,026 births for three transits each with the aligned gates, checking all 21,078 completions. Each routed seed is pending, on a center leg, queued, in flight or parked. Repeated transits do not count as new births.

**The lower dial is a separate measurement experiment.** It displays the positive-helicity, eight-turn rows of the numerical study below, independently of the animated seed controls. The dots indicate distinct azimuths. The viewer's snapshot CSV describes the selected routes at the current time.

[Lean statements](../ThreePins/TorusSpin.lean) cover discrete aliasing, the exact bearing count and convergence given the displayed error bound. The derivation of that bound and the reconstruction on the simulated field are separate.

## The flight

Use the middle 80% of a flight from upper A to lower A. The first and last 10% are the radial bridges. The torus has major radius $R=2/\sqrt6$ and minor radius $r=(1/\sqrt2+1/2)/3$. For $0\le q\le1$ use the path

$$
\rho=R+r\sin(\pi q),\qquad z=r\cos(\pi q),\qquad
\theta=\pi/2+2\pi Wq,\qquad x=(\rho\cos\theta,\rho\sin\theta,z).
$$

The positive integer $W$ counts full azimuthal turns, equivalent to $3W$ of the Lab's 120-degree steps. The observer turns at $\Omega$ revolutions per unit time. Its middle segment takes $T=W/\Omega$. The clock starts at the gap before the first bridge, so a measurement at $q$ occurs at $t=(1/8+q)T$. All times use the units of [the ABC flow](seeds.py).

With cadence $f$, choose integer $M=fT$ and sample $q_j=j/M$ including both crowns. That gives $M+1$ velocity readings. The bearing relative to A in turns is

$$
a_j=\frac{jW\bmod M}{M}.
$$

The smallest positive step count returning to A is $M/\gcd(W,M)$. This is also the number of distinct sampled bearings. **At equal duration, $W$ and $W+M$ have identical positions and times at every sample.** For instance, eight and 264 turns give exactly the same 257 readings when $M=256$. No processing of those readings can determine which of the two paths was flown between samples. At 255 turns the samples trace a single turn backwards, despite visiting 256 bearings.

## The exact flow and measurement

In the $2\pi$-periodic box take $\nu=0.1$, $\sigma=\pm1$ and

$$
u=e^{-\nu t}
\begin{pmatrix}
\sigma\sin z+1.2\cos y\\
0.8\sigma\sin x+\cos z\\
1.2\sigma\sin y+0.8\cos x
\end{pmatrix}.
$$

Direct differentiation gives zero divergence, $\nabla\times u=\sigma u$ and $\Delta u=-u$. The transport term is $\nabla(|u|^2/2)$ since $u$ is parallel to its curl. Pressure $p=-|u|^2/2$ cancels it. This is a smooth unforced Navier–Stokes solution with known decay.

The target is $u(x,0)$ on the **outer half of the torus**, with $q$ and bearing allowed to vary independently. Score a 48 by 96 midpoint grid. Weight by $\rho$ because the surface area element in $q,\theta$ is $\pi r\rho\,dq\,d\theta$. Each grid point uses its nearest measured 3D position. Numerical ties within $10^{-12}$ in squared distance favor the earlier reading. The estimate uses the velocity at that visit, with no fitted parameters.

The reported error is the area-weighted root sum of squared vector errors divided by the corresponding norm of the launch field. The registered control first multiplies each reading by $e^{\nu t}$ using the **known** decay. It isolates spatial error. The CSV's lag column measures the norm of the difference between raw and registered estimates with the same denominator. Those two errors can partially cancel.

| Speed in turns per time | 256 intervals per time | 32 intervals per turn | Registered, 32 per turn |
|---:|---:|---:|---:|
| 1 | 38.34% | 38.48% | 4.79% |
| 8 | 7.78% | 7.78% | 4.79% |
| 16 | 8.13% | 5.71% | 4.79% |
| 32 | 14.44% | 5.04% | 4.79% |
| 64 | 27.38% | 4.85% | 4.79% |
| 256 | 84.70% | 4.80% | 4.79% |

These are the eight-turn runs with $\sigma=+1$. At fixed samples per turn, every speed sees the same locations. Only the elapsed time changes. The 4.79% limit belongs to this path and estimator. The [full table](torus_spin.csv) includes both helicities. At the fastest fixed cadence run, $\sigma=-1$ gives 68.18% error.

## When will faster motion actually converge?

Suppose $P=M/W=f/\Omega$ is a positive integer. Any target bearing is within $\pi/P$ radians of a sampled bearing. Visits at that bearing are spaced $1/W$ apart in $q$, including a possible one-sided gap at either end of the flight. Travel first around a latitude circle, then along a meridian. The Euclidean distance to the closest reading is bounded by the sum of those arc lengths,

$$
d\le \frac{\pi(R+r)}{P}+\frac{\pi r}{W}.
$$

For an exact nearest neighbor and a velocity with spatial and temporal Lipschitz constants $L_x,L_t$, the launch error is therefore at most

$$
L_x\left(\frac{\pi(R+r)\Omega}{f}+\frac{\pi r}{W}\right)
+ L_t\frac{9W}{8\Omega}.
$$

A numerical tie may add up to $10^{-6}L_x$. For this flow the three columns of the spatial gradient have lengths $0.8,1.2,1$ multiplied by the decay. Thus $L_x=\sqrt{3.08}$ suffices. Bounding each squared component by twice the sum of the two squared terms gives $|u|\le\sqrt{6.16}$ and $L_t=0.1\sqrt{6.16}$.

One sufficient scaling is $\Omega=W^2$ and $f=4W^3$. All three terms then decrease as $1/W$. This costs $4W^2+1$ readings. With positive helicity, the measured errors for $W=1,2,4,8,16,32$ are **33.91%, 18.31%, 9.10%, 4.85%, 2.20%, 1.09%**. A separate 97 by 194 scoring grid gave 1.13% at 32 turns.

This bound is conditional on control of the velocity variations. In an unknown flow those constants could grow as smaller structures form. The scan also leaves the rest of the periodic volume unsampled. It establishes a surface measurement result for a smooth test flow. Global regularity would require independent control of the solution throughout the volume.

## Replay

From the repository root, run `python -B analysis/torus_spin.py` to check all 78 rows. Add `--write` to regenerate the CSV. The four scans hold duration fixed, hold cadence fixed, match cadence to speed, or increase all three resources together. The optional finer scoring check is

~~~sh
cd analysis
python -B -c "from torus_spin import study; print([row[9] for row in study(97) if row[0]=='joint' and row[7]==1])"
~~~
