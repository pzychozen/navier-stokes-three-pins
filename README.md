# Three pins and the Navier-Stokes velocity gradient

[Paper I · Local reconstruction](paper/three-pins.pdf) · [Paper II · Spin, compression and return flow](paper/spin.pdf) · [Paper III · Moving pins in a changing flow](paper/sweep.pdf) · [Lean index](PROOFS.md) · [TriOcta Lab](https://github.com/pzychozen/tri-octagon-toy-kernel)

[![Proofs and examples](https://github.com/pzychozen/navier-stokes-three-pins/actions/workflows/verify.yml/badge.svg)](https://github.com/pzychozen/navier-stokes-three-pins/actions/workflows/verify.yml)

**Can measurements taken in a single plane reveal motion perpendicular to it?** We solve this local reconstruction problem using the three 120° directions of the Tri-Octagon. Hilmir ([@pzychozen](https://github.com/pzychozen)) proposed the geometry and guided the investigation. ChatGPT contributed the matrix completion and polynomial example. Codex developed the derivation, bounds, Lean proofs, experiments and manuscript.

## Can two vortices agree at every pin and evolve differently?

**Yes.** We construct two smooth, finite-energy initial fields with equal center spin, kinetic energy and enstrophy. Their full velocities and first derivatives agree on every sphere in any chosen finite sampling set. At the center of one, spin initially increases at +1. In the other it changes at −1. The difference comes from viscous diffusion, which depends on finer spatial variation. The initial fields differ between the samples.

[Read Paper II online](paper/spin.md) · [Two-field test](simulation/twins.md) · [Nested vortices](simulation/README.md) · [Energy transfer](simulation/transfer.md) · [Recursive scales](analysis/README.md)

- The affine solution conserves angular momentum on each material ring. A nonzero member has infinite whole-space energy.
- A Gaussian return flow balances the axial flux exactly. Paper II shows why a smooth, decaying axisymmetric velocity of finite energy cannot keep the specified finite angular expansion for a time interval unless it vanishes. See Sections 07–11 for the hypotheses and proof.
- In a separate periodic experiment, two energy-matched configurations transferred energy in opposite directions across one frequency cutoff. The opposed layers also transferred energy from one band toward both coarser and finer modes at all four checkpoints.
- The bound for infinitely many shrinking structures requires a uniform summability estimate. Deriving it for general flows remains open. No global solution or breakdown of the Millennium problem is claimed.

## Paper III · Can a moving probe close the gap?

[Read Paper III online](paper/sweep.md) · [Illustrated PDF](paper/sweep.pdf) · [Interactive sweep](examples/sweep.html) · [Recursive Water controls](analysis/water.md) · [Identical full-time plane readings](analysis/history.md)

A continuously shrinking spiral can separate the matched shells. A second pair agrees across the entire equatorial plane at the initial time. Tilt the rigid frame by 31.091° to give two pins a height of half their horizontal radius. With three successive turns the second difference also cancels linear temporal drift. On an exact decaying shear at initial length 1/512 and period equal to length squared, the true spin rate is −0.5. Two successive turns give +1.494930. Three turns recover −0.499991 and two synchronized frames give −0.49999918.

**What can still go unseen?** For any positive error tolerance, [the verified periodic example](ThreePins/GradientGap.lean) has identical planar velocities and gradients closer than that tolerance for all time, yet allows an arbitrarily large difference in the initial cubed L³ integrals. A separate localized example avoids both tilted cones. The angular bound in Sections 14–16 identifies the missing information.

## What if the frame rocks while it shrinks?

[Continuous tilt study](analysis/tilt.md) · [Rocking probe](examples/tilt.html) · [Local controls](analysis/tilt.csv) · [Live layers](analysis/tilt_heat.csv)

A moving tilt separates horizontal from vertical spin curvature. At full swing, assigning 11/12 of the weight to the level group and 1/12 to the steep group recovers the local Laplacian in the frozen limit. Tilting about one pin leaves polar caps. Even freely turning tips miss an open region during a finite number of strictly monotone passes. A separate exact shear shows how a narrow layer can spread before a tip arrives.

## Can the inner clock choose its own speed?

[Adaptive speed study](analysis/clock.md) · [Two-clock replay](examples/clock.html) · [Results](analysis/clock_summary.csv) · [Trial data](analysis/clock_cases.csv)

The outer tip measures the approaching shear. The inner clock uses an estimated diffusion time to decide when to slow down. In 512 single-layer cases, budgeting time for the whole search arc preserved 472 sampled hits at 44.66% lower mean quadratic effort than always moving at the speed ceiling. A fixed speed at the same mean effort gave 441 hits. A wider leading layer can fool the estimate.

The [effort limit](ThreePins/ClockEffort.lean) also applies to adaptive schedules. If the target is a fixed distance away and the squared layer scale times the total quadratic effort tends to zero, the fraction of the periodic peak remaining at arrival tends to zero. This result limits what the probe can observe.

## Follow the emitted seeds

[All launches](analysis/seeds.md) · [Torus simulation](examples/torus.html) · [Spin and sampling](analysis/torus_spin.md) · [Velocity errors](analysis/torus_spin.csv)

Seed 24 has 825 emission ticks and 1,227 individual launches. A single rigid frame cannot capture both members of a simultaneous pair at the tested tolerance. Two independently steered frames tracked all 7,026 births across 13 preparations under ideal advance sensing. The [SeedWorld replay](examples/seeds.html) shows the straight rays. The separate torus experiment adds return paths through the six triangular gaps.

On a known three-dimensional Navier–Stokes flow, the fastest spin at a fixed cadence repeatedly sampled one bearing. Increasing the sampling rate with the spin improved reconstruction on the outer half of the torus. These observations do not settle the full-volume regularity question.

## Which reading should change?

[Return-guided survey](examples/return-scan.html) · [Two tilting clocks](examples/dual-sweep.html) · [One shifted reading](analysis/offbeat.md)

On [7,026 launch-based missions](analysis/return_scan.md), an added three-bit return report helps the observer choose the next speed and direction. With a persistent gap of six readings per flight, the positive-helicity velocity error fell from 17.88% to 17.56%. There was no gain on complete records. Moving just one of the 257 reading times separates 8 turns from 264 in the ABC example, while 8 and 520 turns still coincide after that half-step shift.

The [crossed-axis study](analysis/dual_sweep.md) removes the aligned frames’ blind caps. At the finest tested cadence it guarantees an angular miss below 3.50° and estimates the maximal angular derivative with a supplied curvature bound. An exact periodic shear construction explains why even an adaptive finite record of velocities and gradients cannot bound initial angular variation for all such flows.

## Paper I · The result in one equation

[Read the local derivation online](paper/paper.md)

Freeze a differentiable velocity field at a point. Assume zero divergence there and supply a unit normal $n$ parallel to the local curl, or any unit normal if the curl vanishes. Place three coplanar unit directions $e_j$ at 120° in the plane perpendicular to $n$. At each radius $h$ measure **all three velocity components** at both ends of each pin.

$$
H_h = \frac{2}{3}\sum_{j=1}^3 \frac{u(x+h e_j)-u(x-h e_j)}{2h} e_j^\top,
\qquad H=\lim_{h\downarrow0} H_h .
$$

The two in-plane columns come from the samples. Alignment supplies two entries of the missing column, and incompressibility supplies its last entry. The full gradient is

$$
\boxed{\nabla u = H + \left(H^\top n - \mathrm{tr}(H)n\right)n^\top .}
$$

For a forward displacement the signed step is $h$. For the opposite displacement it is $-h$. Dividing the second increment by a positive length instead reverses its sign. Section 02 works through both conventions.

**Scope.** The theorem recovers a local derivative in a limit. At fixed nonzero radii even perfect data can conceal opposite stretching signs. The result is kinematic and applies to smooth incompressible Navier-Stokes flows at a given time. This project makes no claim to settle [global existence or breakdown](https://www.claymath.org/library/monographs/MPPc.pdf#page=64) or to reproduce [OpenAI's forced-flow construction](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).

## Explore the ten offline experiments

Download the [repository ZIP](https://github.com/pzychozen/navier-stokes-three-pins/archive/refs/heads/main.zip), extract it and open the HTML files in a browser. Keep the adjacent JavaScript files in place. All ten work offline. The Tri-Octagon application is linked above and is optional.

Open [Return reports](examples/return-scan.html) to change the missing samples after flight one. Open [Two tilting clocks](examples/dual-sweep.html) to compare aligned and crossed axes on the sphere.

Open **[Seed circulation](examples/torus.html)**. Choose a preparation from 24 through 36, set the first and last emission IDs, then enter a count or choose **Use all**. For a single pair set the range to 26–27 in preparation 24. Switch **Gate rule** to **Contact · 047** and try **15°** to see the queues build. The lower sampling dial compares two ways to read an exact velocity field. **[Every seed starts at the center](examples/seeds.html)** shows the original external launches and recorded Z vectors.

In **[Two clocks](examples/clock.html)** choose case 485 with the distractor. Compare Outer history and Guard at the decision. Case 367 shows what falls between samples. **[Continuous tilt](examples/tilt.html)** lets you explore the rocking law and the effect of changing the layer thickness.

In **[Moving pins](examples/sweep.html)** compare a frozen field with the live shear. Repeat with synchronized radii to see how timing changes the sign of the estimate.

**[Matched vortices](examples/twins.html)** lets you compare radii 0.84 and 1.00 with 0.35, then reveal the difference and inspect the saved numerical snapshots. **[Spin and return](examples/spin.html)** follows an exact material ring and lets you probe the flux through a localized return flow. The second animation follows tracers in a frozen field.

In **[Three-pin sampling](examples/index.html)** try these checks.

1. Halve the outer radius on the polynomial example. Watch the two-radius error fall sixteenfold.
2. Tilt the plane. At a fixed nonzero tilt the error can persist even as the radius shrinks.
3. Select **Invisible shear** at zero tilt. Every endpoint is silent while the true gradient is nonzero.
4. Compare radius ratios 0.50 and 0.84. With equal bounded endpoint errors and fixed outer radius, 0.50 minimizes worst-case derivative noise amplification. This conclusion is specific to that noise model.

## Verification

| Source | What is checked |
|---|---|
| [Gradient](ThreePins/Gradient.lean) | Recovery in coordinates with the normal along z, uniqueness and two ambiguities |
| [Limits](ThreePins/Limits.lean) | One-sided signs, six-sample limit, Taylor remainder implications and two radii |
| [Accuracy](ThreePins/Accuracy.lean) | Exact model defect, conditioning, optimal radius and calibration |
| [Balanced](ThreePins/Balanced.lean) | Cube-diagonal trace identity and sign algebra |
| [Spin](ThreePins/Spin.lean) | Affine momentum balance, angular momentum, singular rates, periodicity and finite-energy obstruction |
| [Return](ThreePins/Return.lean) | Angular coefficients, radial derivative identity and the degree-one obstruction under explicit hypotheses |
| [Twins](ThreePins/Twins.lean) | Sampling, slope and rate identities, moment fit and energy polarization |
| [Radial](ThreePins/Radial.lean) | Sign identity, simple zeros and matching across a zero given the reduced equations |
| [Tail](ThreePins/Tail.lean) | Positive radial profiles, the interval length bound and finite cutoff obstruction |
| [Sweep](ThreePins/Sweep.lean) | Hidden curvature, inclined recovery, noise and successive differences |
| [Matched](ThreePins/Matched.lean) | Gaussian fields, planar agreement, divergence, center values and weighted integrals |
| [Quadrature](ThreePins/Quadrature.lean) | Six-angle averages and tilted reconstruction under explicit Cartesian Taylor bounds |
| [Timing](ThreePins/Timing.lean) | Persistent bias, sharp three-turn noise and a convergence theorem |
| [Synchronized](ThreePins/Synchronized.lean) | Simultaneous pairs, timing mismatch and the two-frame limit |
| [Water](ThreePins/Water.lean) | Sixfold and eightfold angular means, cancellation, noise and the order-48 exception |
| [History](ThreePins/History.lean) | Exact periodic shears with identical planar velocities and arbitrarily different initial cubic integrals |
| [GradientGap](ThreePins/GradientGap.lean) | The same pair can have arbitrarily close planar gradients for all future times |
| [Angular](ThreePins/Angular.lean) | Weighted meridian and integrated cubic estimates, finite scale convolution |
| [Stack](ThreePins/Stack.lean) | Infinite convolution on all integer scales for cube-summable input |
| [Blind](ThreePins/Blind.lean) | Hidden localized fields, divergence preservation and concentration at fixed energy |
| [TiltQuadrature](ThreePins/TiltQuadrature.lean) | Weighted six-bearing groups, full swing and the local limit |
| [TiltBlind](ThreePins/TiltBlind.lean) | Polar clearance and a compact concentration missed by every hinged pose |
| [TiltTrace](ThreePins/TiltTrace.lean) | Open sets missed even under free rotation on a strictly monotone pass |
| [TiltHeat](ThreePins/TiltHeat.lean) | Heat identity, off-center bounds and unforced shear for a single Gaussian image |
| [ScaleClock](ThreePins/ScaleClock.lean) | Inversion from two log slopes, ambiguity and conditional error bounds |
| [ClockContrast](ThreePins/ClockContrast.lean) | Background subtraction, sign stability and an adaptive quantization obstruction |
| [ClockBudget](ThreePins/ClockBudget.lean) | Speed limits, Gaussian deadlines and late decisions |
| [PeriodicCap](ThreePins/PeriodicCap.lean) | Fourier series convergence and the critical speed scale for peak retention |
| [ClockEffort](ThreePins/ClockEffort.lean) | Travel cost, reserve cost and periodic peak loss under insufficient effort |
| [SeedLane](ThreePins/SeedLane.lean) | Center launches, drag, latitude bounds and simultaneous interception limit |
| [TorusSpin](ThreePins/TorusSpin.lean) | Angular sampling aliases, bearing count and a conditional surface convergence limit |
| [DualSurvey](ThreePins/DualSurvey.lean) | Choice of axis, reachable tilt, conditional derivative enclosure, kernel dimension and adaptive transcripts |
| [ReturnSurvey](ThreePins/ReturnSurvey.lean) | Retracing, feedback costs and the denominators of timing aliases |

**[387 Lean theorems in 33 modules](PROOFS.md)**. The three papers reached 235 statements. The tilt study adds 52, speed adds 58, seed flights add 20 and torus sampling adds six. The two survey modules add 16. Identification of the periodic heat-kernel representations and the spherical coverage bound remain written derivations. Each index entry links to the exact hypotheses. The audit checks the index against the sources. Regenerate it with `python verify.py --write-index` when you edit the proofs.

**What remains open?** The radial results start from reduced equations. The full reduction from the PDE, parts of the whole-space integral arguments and the conversion from smoothness to the scan's Taylor bounds remain written proofs. Neither the manuscripts nor Lean establish a uniform bound for general three-dimensional evolution. The numerical experiments supply additional checks.

Use Lean via elan, Git, Node.js and Python 3.11 or 3.12. The pinned Lean toolchain and lake manifest select the mathlib version. From the repository root, the following commands fetch the imported mathlib modules, build the proofs, list the axioms they use and test the numerical examples.

```sh
python verify.py --fetch
node examples/test.mjs
node examples/spin-test.mjs
node examples/sweep-test.mjs
node examples/tilt-test.mjs
node examples/clock-test.mjs
node examples/seeds-test.mjs
node examples/torus-test.mjs
node examples/dual-sweep-test.mjs
node examples/return-scan-test.mjs
```

The Lean audit accepts the standard principles propext, Classical.choice and Quot.sound. The numerical suite checks 1,200 gradient cases, six polynomial steps and 99 radius ratios.

### Reproduce Papers II and III and the clock studies

In an isolated Python environment run the following commands from the repository root. The full simulations check the recorded CSV values with floating-point tolerances. Reduce the worker count on smaller machines. The pinned PDF rendering dependencies are included.

~~~sh
python -m pip install -r requirements.txt
python analysis/check.py
python analysis/layers.py
python analysis/history.py
python analysis/sweep.py
python analysis/tilt.py
python analysis/clock.py
python analysis/seeds.py
python analysis/torus_spin.py
python analysis/dual_sweep.py
python analysis/return_scan.py
python analysis/offbeat.py
python analysis/water_scan.py
python simulation/test_vortices.py
python simulation/twins.py --workers 2
python simulation/vortices.py --workers 2
python simulation/transfer.py --workers 2
python paper/render.py
python paper/render.py --spin
python paper/render.py --sweep
~~~

The three manuscripts in [paper](paper/) contain the equation text and figure positions. The PDFs add the vector diagrams and tables. Papers II and III use the saved CSV files for their figures. The default Water test is self-contained. [Run the full historical replay](analysis/water.md#reproduce) with the separate set of 9,087 phase triples. These are standalone fluid experiments. No native Tri-Octagon update is modified.
