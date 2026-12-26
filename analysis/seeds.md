# Every emission from the center

[Launch viewer](../examples/seeds.html) · [Individual directions and errors](seed_flights.csv) · [Counts](seed_counts.csv) · [Fresh cases](fresh_counts.csv) · [Lean](../ThreePins/SeedLane.lean)

Hilmir pointed out a population missing from the [moving-clock experiment](clock.md). The Lab has three emission channels, but the three tips of a measuring frame are not the objects leaving those channels. In the saved seed-24 run, **825 occupied ticks give 1,227 separate launches**. Counting one per tick loses all 402 second launches.

## 1. From the Lab to the observer

We used the [public 5,000-row record](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/TriOcta_Lab/runs/20261224-221506-46baac) once. The other Observatory trace is byte-identical. Here 24 initializes the run. An emitted seed is a separate entity identified by the run, birth tick and channel. These objects also differ from the [Research 047 packets](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/047_Torus_Return).

[The extractor](seed_extract.py) checks the saved emission mask against both the Lab gates and the individual phases. After row zero, channel $j$ is eligible when the wrapped angle $2\pi k/24+\arg\Omega_j$ lies within five degrees of its own center, respectively 0°, 7°, −7°. The seed-24 experiment uses partial gates with the coherence test off. Mask counts are A alone 5, B alone 2, C alone 416, A and B together 402. Thus A contributes 407 entities, B 404 and C 416.

The Lab saved the gate records. We replay the optional external [Patch 3.9 launch law](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/TriOcta_Lab/v40/run_patch39_unified.py#L246-L303) on these records. Write $\Phi=\arg\sum_j\exp(3i\arg\Omega_j)$, $a=\cos\Phi$, $b=\sin\Phi$. The three possible launch directions are

$$
d_A=(10,a,b)/\sqrt{101},\qquad
d_B=(a,10,b)/\sqrt{101},\qquad
d_C=(a,b,10)/\sqrt{101}.
$$

Each starts at the origin with unit speed. At every [SeedWorld update](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/TriOcta_Lab/v40/seed_entities.py), multiply velocity by 0.98 and then add it to position. After $m$ updates the position is $49(1-0.98^m)d$. The first update occurs on the birth tick. World time advances by one per update. The recorded kernel time advances by 0.02. These straight flights do not turn back by themselves.

### Z and chirality at the same birth

The [recorded kernel](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/TriOcta_Lab/kernel_torment/core.py#L66-L91) uses a 12-position macro angle $\theta=2\pi k/12$. In this preparation

$$
Z_m=z(\cos\theta,\sin\theta,1),\qquad
Z_c=\Re\Omega\times\Im\Omega,\qquad Z=Z_m+0.5Z_c.
$$

The scalar $J_{\mathrm{eff}}=\Im(\Omega_0\overline{\Omega_1}\Omega_2)$ is another observable. All 1,227 seed-24 births have negative J. The twelve additional runs include 838 positive and 4,961 negative births. The direction of a launch is determined by channel and collective phase. Z and J do not provide a force in SeedWorld. At step 196, launches 26 and 27 share the same Z vectors and J, yet leave along different lanes.

At norm above $10^{-12}$, the combined, chiral and macro arrows resolve 885, 912 and 557 births respectively. Applying the separate 047 test requiring both horizontal radius and absolute vertical coordinate above $10^{-9}$ leaves 606, 630 and 401. We keep every birth, including unresolved arrows.

## 2. A geometric limit on following the seeds

Every tip of a [rocking frame](tilt.md) with axis $n$ satisfies $|d\cdot n|\le\sqrt{3}/2$. With vertical axis this excludes all 416 C directions. With balanced axis $(1,1,1)/\sqrt3$, every lane satisfies

$$
|d\cdot n|^2\le (10+\sqrt2)^2/303 < 3/4.
$$

Changing the registration removes this latitude obstruction. A second obstruction survives. Directions in two different lanes have absolute dot product at most $21/101$. Two unit tips of a rigid frame, allowing opposite endpoints, have absolute dot product at least $1/2$. If each tip is within chord distance 0.1 of its assigned seed, the dot products differ by at most 0.2 by Cauchy–Schwarz. But $21/101+0.2<1/2$. **At most one of two simultaneous launches can be intercepted by a single such frame at a common radius**, however fast it can spin. This assumes equal launch speeds, equal radial drag and no angular drift.

[SeedLane.lean](../ThreePins/SeedLane.lean) proves the lane bounds, damped radius and simultaneous impossibility. It does not assume the fluid transports these objects.

## 3. Two independently aimed clocks

This is a proposed tracking test. The instruments receive perfect positions at fractions 0.42 and 0.84 of the intended interception radius. Their difference gives the ray and the elapsed time gives the mean radial speed. We interpolate the discrete motion along each step and forecast remaining time using that speed. Exact crossing age is $r/0.98$ up to 0.98, then $1+(r-0.98)/0.98^2$ up to radius one.

In local coordinates, aim tip B by setting

$$
\beta=\arcsin(\mathrm{clip}(d_z/\sqrt{0.75},-1,1)),\qquad
\alpha=\arg(d_x+i d_y)-\arg(-1/2+i\sqrt{0.75}\cos\beta).
$$

Each joint moves along its shorter angular change, clipped to the speed limit times the forecast time. It holds the pose until the next command. The single frame aims at the first channel in A, B, C order at radius 1. The two-frame test assigns the first to radius 0.84 and the second to radius 1. No tested tick has a third launch. Assignment uses the channels, with no sensing noise, motor inertia or communication delay. A hit means a chord error at most 0.05 relative to the shell radius. The [flight ledger](seed_flights.csv) stores actual errors, including misses.

| Test | Seed 24 | Seeds 25–36 |
|---|---:|---:|
| All launches | 1,227 | 5,799 |
| Occupied ticks | 825 | 4,165 |
| Balanced frame, fixed 12-tick rocking cycle | 0 | 0 |
| Vertical frame, 4 turns per World step per joint | 409 | 2,915 |
| Balanced frame, 2 turns per step | 823 | 3,321 |
| Balanced frame, 4 turns per step | 825 | 4,165 |
| Two balanced frames, 1 turn per step | 813 | 3,704 |
| Two balanced frames, 2 turns per step | 817 | 4,113 |
| Two balanced frames, 4 turns per step | 1,227 | 5,799 |

The last row has ample speed to reach either joint angle and ideal prior sensing. The result is a feasibility check. Aiming the balanced frame at the recorded combined, chiral or macro vector instead gives zero tight hits in all three controls. At chord 0.1 three fixed orthogonal ports already cover every lane because $\sqrt{2-20/\sqrt{101}}<0.1$. At 0.05 those same ports catch none. The two preparations with no births, 34 and 35, remain in the table with zero counts.

## 4. Use all outgoing paths to observe an exact fluid

We let every emitted seed sample a known three-dimensional periodic flow. Its position still follows SeedWorld. In each helicity experiment $\sigma=\pm1$ is chosen independently of the recorded J. With $(a,b,c)=(0.8,1.2,1)$, use

$$
u=e^{-0.1t}(\sigma c\sin z+b\cos y,\ \sigma a\sin x+c\cos z,\ \sigma b\sin y+a\cos x).
$$

It is divergence free, $\nabla\times u=\sigma u$ and $\Delta u=-u$. Thus the nonlinear term equals $\nabla(|u|^2/2)$ and is balanced by pressure $-|u|^2/2$. The time derivative equals $0.1\Delta u$. This solves the unforced equations exactly on the periodic box.

At radius $r$ sample the velocity and simultaneous center value. Use $t=0.02(\mathrm{birth\ tick}+\mathrm{age})$ with fractional age in World ticks. Register the known decay to time zero. For each unit ray form

$$
D(r)=e^{0.1t}\frac{u(rd,t)-u(0,t)}{r},\qquad
D_{\mathrm{pair}}(h)=\frac{D(0.84h)-0.84D(h)}{1-0.84}.
$$

The second formula cancels the term linear in $h$. Fit the gradient by least squares to all these directional derivatives. In seed 24 the direction matrix has condition number 1.26. Restricting it to the vertical frame's latitude band raises that to 140.08. The extra directions improve conditioning even though they do not guarantee smaller truncation error for every field.

| Radius | One radius, positive helicity | Two radii, positive | Two radii, negative |
|---|---:|---:|---:|
| 1 | 0.5082 | 0.1311 | 0.1434 |
| 0.1 | 0.05064 | 0.001396 | 0.001410 |
| 0.01 | 0.005048 | 0.00001403 | 0.00001404 |

Entries are relative Frobenius errors. Without registering the decay, the positive-helicity error at 0.01 is about 0.915. Reconstructing the initial gradient this way requires known time dependence and accurate late readings. The raw, registered and paired errors appear in [seed 24](seed_gradients.csv) and [fresh cases](fresh_gradients.csv). A value of −1 marks a rank-deficient fit that was withheld. These are measurements on a test solution. They leave general Navier–Stokes regularity open.

## Replay

Open [Every seed starts at the center](../examples/seeds.html) in the downloaded repository. Choose **All born** and change **Blind caps**. Choose **Birth** with launch 26 selected to compare it against 27 at the same tick.

~~~sh
python analysis/seeds.py
node examples/seeds-test.mjs
~~~

For the original checks and regeneration against a trusted local checkout of the linked public toy repository, activate its Lab environment and use the following commands. They read the Lab without writing new runs.

~~~sh
python -B analysis/seed_extract.py ../tri-octagon-toy-kernel --more
python -B analysis/seeds.py --lab ../tri-octagon-toy-kernel
~~~
