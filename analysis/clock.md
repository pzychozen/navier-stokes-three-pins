# How fast should the inner clock spin?

[Recorded replay](../examples/clock.html) · [Controller](clock.py) · [All comparisons](clock_summary.csv) · [Individual trials](clock_cases.csv) · [Continuous tilt](tilt.md) · [Proofs](../PROOFS.md)

Hilmir proposed that the outer Tri-Octagon watch the surrounding flow while the inner one adjusts its speed from the change across scales. We tested that question on the exact evolving layer from the tilt experiment. The clocks are measuring instruments. They exert no force and add no update to the native Tri-Octagon.

**The useful distinction was between estimating how fast a layer spreads and knowing which layer it is.** A scout could infer the first quantity accurately and still aim for the wrong place. Letting it budget time for the whole search arc rescued most of those failures. It still had trouble when the first layer was wider than the target.

## 1. Geometry and hidden flow

The coordinate $\tau$ counts turns. Use the [rocking frame](tilt.md) with $q=0.84$, $H=1$, azimuth $2\pi\tau$ and tilt $\beta=(\pi/2)\sin(12\pi\tau)$. The outer and inner B tips have heights

$$
o=q^\tau\frac{\sqrt{3}}2\sin\beta,\qquad i=q\,o.
$$

The opposite tips have heights $-o,-i$. Both positive heights increase on the search arc $0\le\tau\le T=0.019$. The inner one reaches 0.62210. The outer one passes an approaching target first. Both frames share a pose while scouting. After the decision, only the motion of the inner probe counts. This test assumes simultaneous readings, instantaneous communication and changes of speed, and no cost for the outer probe.

On the $2\pi$ torus use the mean-one heat kernel $K_a$ and the unforced shear

$$
u(z,t)=\left(B+A c_s[K_{s+\nu t}(z-z_{\star})-1],0,0\right),\qquad
c_s=(K_{2s}(0)-1)^{-1/2},\qquad \nu=0.1 .
$$

The field is divergence free. Advection vanishes because there is no dependence on the first coordinate. Each component solves the heat equation with constant pressure. Superposing a second such layer preserves these properties. The flow changes with physical time $t$, so changing the observation speed changes the readings. There is no vortex stretching in this family.

The parameter $s$ is a squared length, with Gaussian standard deviation $\sqrt{2s}$ initially. A smaller $s$ means a shorter diffusion time. The controller knows the geometry, viscosity, sensor error bound and speed limits. It has no input for $s,z_{\star},A,B$, future observations or the score.

## 2. What the difference between scales tells us

Start with the ideal single Gaussian after removal of its background. Allow the positive prefactor $a_j$ to change arbitrarily between visits. At time $t_j$ the two tips see

$$
f_j(x)=a_j\exp\left(-\frac{(x-z_{\star})^2}{4(s+\nu t_j)}\right).
$$

Let $m_j=(o_j+i_j)/2$. Subtract the logs and divide by the tip separation. The unknown log amplitude cancels. Factoring the difference of squares gives

$$
D_j=\frac{\log f_j(o_j)-\log f_j(i_j)}{o_j-i_j}
=\frac{z_{\star}-m_j}{2(s+\nu t_j)} .
$$

Each visit gives a line in the plane of possible values of $s,z_{\star}$. Two different slopes determine their intersection.

$$
\widehat s=\frac{(m_1-m_0)/2+\nu(t_1D_1-t_0D_0)}{D_0-D_1},
\qquad \widehat z=m_1+2(\widehat s+\nu t_1)D_1.
$$

If consistent slopes coincide at $D$, increasing $s$ by any $h>0$ and shifting $z_{\star}$ by $2hD$ preserves both lines. Adjusting the per-visit amplitudes reproduces all four values. This ambiguity uses the freedom in those amplitudes. [ScaleClock](../ThreePins/ScaleClock.lean) proves both statements.

### Error and refusal

With measured slopes $d_j$ and valid absolute error bounds $e_j$, let $g=|d_0-d_1|-e_0-e_1$. Refuse if $g\le0$. For positive fitted ages, subtracting the two line equations and bounding the true slope separation from below by $g$ gives

$$
\Delta s=\frac{(\widehat s+\nu t_0)e_0+(\widehat s+\nu t_1)e_1}{g},
\qquad
\Delta z=2\left[(|d_1|+e_1)\Delta s+(\widehat s+\nu t_1)e_1\right].
$$

The true errors are at most these values under the stated hypotheses. The paired controller uses the negative outer tip as a local background. Write $a,b$ for the two readings minus that reference. Each subtraction has at most $2\epsilon$ sensor error. Require a common sign and both magnitudes above $4\epsilon$. For an observed magnitude $x$ the worst log error from that sensor budget is $-\log(1-2\epsilon/x)$. Add the two log allowances and $10^{-4}$ for model error, then divide by $o-i$.

Why is that extra allowance reasonable for one layer? For the central Gaussian image the ratios of the negative reference signal to the outer and inner signals are respectively

$$
\exp\left(-\frac{4z_{\star}o}{4w}\right),\qquad
\exp\left(-\frac{(o+i)(2z_{\star}+o-i)}{4w}\right),\qquad w=s+\nu t .
$$

For the single-layer test range $s\le2^{-8},z_{\star}\ge0.35$, probes start fitting at $i\ge0.13$. Below $i=0.17$ we have $\tau<0.005$ and $w\le2^{-8}+0.0005$. Above it use $w\le2^{-8}+0.0019$. Substituting the lower tip heights in each interval bounds both ratios by $10^{-5}$. The resulting log bias fits inside the allowance. Periodic image tails at these ages and positions are negligible. The replay also checks the actual paired $s$ errors on the single-layer cases. These arguments do not cover arbitrary mixtures or temporal interpolation.

Require $\Delta s\le0.1\widehat s$, $\Delta z\le0.01$, the inferred interval entirely ahead of the inner tip and inside the scan, and a compatible middle observation. The paired method tries spans of 2, 4, …, 128 valid readings and commits at the first passing check. If none passes it keeps scouting.

## 3. Three ways to choose the speed

For the isolated Gaussian, the fraction of initial peak remaining at its center at time $t$ is $\sqrt{s/(s+\nu t)}$. To retain a fraction $r$ requires

$$
t\le t_r=\frac{s(r^{-2}-1)}{\nu}.
$$

Plan for $r=0.92$ and score at 0.90 using the actual periodic field. At decision time $t$ the inner clock uses the lower age estimate to set its deadline

$$
t_{\mathrm{plan}}=\frac{(\widehat s-\Delta s)(0.92^{-2}-1)}{\nu}.
$$

Divide the remaining turn distance by $t_{\mathrm{plan}}-t$, clipping to 1 through 4,096 turns per unit time. If the deadline has already passed, use maximum speed. The clock commits once. It has no access to a true crossing signal.

- **Two radii** ($\mathrm{scales}$) fit simultaneous inner and outer measurements at successive poses. Aim at the turn where the inner tip reaches $\widehat z+\Delta z$.
- **Outer history** takes four successive outer observations at a common stride. It uses the log secants of the first and last pairs at their mean times and checks the middle pair. It tries strides 1, 2, …, 64 in powers of two. The outer tip can read a narrow layer before the inner one sees anything. Time variation within each pair makes this an approximation. It aims at the same inferred height.
- **Whole arc** ($\mathrm{guard}$) uses that same outer fit but budgets for $T-\tau$ turns. It still uses the location for fit acceptance. It declines to assume that the first fitted center is the final destination. We added this rule after observing the two-layer failure below, then drew a fresh set of cases.

Controls include inner history alone, the first valid fit from either the paired or outer method, an alarm from either clock at contrast above $8\epsilon$, and a relay that boosts to maximum speed on the outer alarm until the paired fit commits. The two informed controls receive the true $s$ or both $s,z_{\star}$. They use $\nu/s$ or the isolated-image deadline speed, with the same limits.

## 4. What counts as a hit?

For each case the scorer knows the exact first inner crossing turn $L$ and computes its time $t_L$ by integrating the chosen schedule. Define $P(a)=K_a(0)-1$. A **crossing hit** means $P(s+\nu t_L)/P(s)\ge0.90$. A **sample hit** requires the original component at one of the 305 visited turns to reach that threshold at the actual inner tip. The latter checks angular resolution. Both use the noiseless target component for scoring, even in mixtures. Neither score establishes that the receiver identified or separated that component from the sum.

Measure the inner motion by mean quadratic effort over the fixed arc,

$$
E=\frac1T\int v^2\,dt=\frac1T\int_0^T v\,d\tau.
$$

At constant speed $v$ this equals $v$. It is a mathematical cost, with no calibration to motor energy. We charge the full arc even if the hidden center was crossed early. A fast prefix followed by a slow finish can save substantial effort without reducing elapsed time. Every method has the same angular grid. Faster motion also requires faster sampling in time.

### First 512 cases with a single layer

| Method | Center hits | Sample hits | Mean effort | Fit before crossing |
|---|---:|---:|---:|---:|
| Constant 4,096 | 498 | 472 | 4,096 | — |
| Two radii | 498 | 472 | 2,891 | 265 |
| Inner history | 498 | 454 | 2,330 | 508 |
| Outer history | 498 | 456 | 2,040 | 512 |
| Whole arc | 498 | 472 | 2,267 | 512 |
| Constant at whole-arc mean effort | 462 | 441 | 2,267 | — |
| Whole-arc schedules shifted one case | 342 | 336 | 2,267 | — |
| Constant at each case's own whole-arc effort | 498 | 470 | 2,267 | — |

The scout starts at 4,096. The whole-arc controller slows down in 451 cases. Mean effort falls **44.66%** against maximum speed. Its median relative $s$ error is 0.72%. The paired fit correctly estimates $s$ to within 10% in all 265 early commitments. In the other 247 the scout stays at full speed through the crossing. The last row is a retrospective control that knows each case's final effort allocation. Its result shows the value of assigning different budgets to different cases. The precise within-case speed changes add little here.

**When scouting is too slow, knowing the width can come too late.** Starting at 256, outer history estimates $s$ to within 10% in all 512 cases. It records only 336 center hits. Constant speed at its mean effort gives 403. At the same starting speed, two radii achieve 322 at effort 182, compared with 298 at that constant effort. At a starting speed of 32, the outer estimate is within tolerance in only 328 cases.

### A second layer can change the answer

Add a leading component at $z_{\star}-d$ with initial heat parameter $b s$ and amplitude multiplier $a$ using the original normalizer. The target is always the original layer. The first challenge uses $(d,b,a)=(0.12,1,0.4)$. Outer history places the center within 0.01 of the leading layer in 482 cases. It estimates the target $s$ within 10% in 492 cases yet records **14 center hits**. Budgeting for the full arc recovers 498 at mean effort 1,892, with 470 sample hits.

A fresh batch uses $d=0.09,a=0.6$ and varies $b$. Each row has the same 512 target draws. Maximum speed gets 493 center and 471 sample hits throughout.

| Fresh challenge | Outer aim, center | Whole arc, center | Whole arc, samples | Constant at matched effort, samples | Whole arc, mean effort |
|---|---:|---:|---:|---:|---:|
| Single target | 493 | 493 | 471 | 440 | 2,257 |
| Equal age | 11 | 493 | 469 | 439 | 1,954 |
| Half age | 478 | 493 | 471 | 440 | 2,216 |
| Double age | 9 | 449 | 417 | 433 | 1,701 |

The half-age layer induces an early deadline. The double-age layer gives false reassurance. In the latter case the whole-arc rule loses to its constant-speed control on sample hits. In 256 thinner single layers with $s$ between $2^{-44}$ and $2^{-22}$ even maximum speed gets zero hits. These are deterministic simulated trials with specified input distributions. They do not compare all possible controllers.

## 5. The uniform bound and its limit

Let $L>0$ be the turn distance to a fixed target, $V$ the speed ceiling and $F=TE$ a total effort budget. Cauchy–Schwarz on the prefix gives $L^2\le t_L F$. If speed is at least one, the remaining distance $T-L$ costs at least that much effort. Hence

$$
t_L\ge\max\left(\frac L V,\frac{L^2}{F-(T-L)}\right).
$$

Split a step at the crossing if necessary. This estimate applies even when a controller already knows the width. For example, if every case gets a fixed budget corresponding to $E=2266.63$, the upper count from this bound is 492 center hits on the first 512 cases. The adaptive rule can reach 498 because it varies the budget per case.

The periodic peak has the Fourier representation $P(a)=2\sum_{n\ge1}\exp(-an^2)$. For $0<s\le1$ the first $\lfloor1/\sqrt{s}\rfloor$ terms give $P(s)\ge e^{-1}/\sqrt{s}$. Completing the square gives $an^2\ge\sqrt a\,n-1/4$, so summing a geometric series gives $P(a)\le2e^{1/4}/\sqrt a$. Consequently

$$
\frac{P(s+\nu t_L)}{P(s)}
\le 2e^{5/4}\sqrt{\frac{s}{s+\nu t_L}}.
$$

**Even unlimited instantaneous speed cannot rescue a family with $sF(s)\to0$.** The effort inequality forces $t_L/s\to\infty$. The same loss follows from $sV(s)\to0$ without any effort assumption. Conversely, constant speed $K/s$ for fixed $K>0$ gives a positive lower bound for small enough $s$ by reversing the two series estimates. Thus the inverse squared length is the critical order for this fixed-distance center measurement.

These results concern the measured fraction in a family of smooth exact shears with different initial data. A probe can miss a large peak even while the fluid stays smooth. The missing general estimate for three-dimensional Navier–Stokes evolution remains open.

## 6. Audit and reproduction

- [ScaleClock](../ThreePins/ScaleClock.lean) proves the ideal log inversion, equal-slope ambiguity and conditional error bounds.
- [ClockContrast](../ThreePins/ClockContrast.lean) proves background and sign estimates. It also constructs two scalar profiles with opposite log slopes hidden in a single quantization cell, indistinguishable to adaptive point queries in that interval.
- [ClockBudget](../ThreePins/ClockBudget.lean) proves the Gaussian deadline, finite and continuous speed limits and feasibility after a late reading.
- [PeriodicCap](../ThreePins/PeriodicCap.lean) proves convergence of the Fourier peak series and the two speed regimes.
- [ClockEffort](../ThreePins/ClockEffort.lean) proves the budget inequality for finite schedules, including variable step counts, and the vanishing periodic fraction under subcritical effort.

The identification of the Fourier and image formulas, the implemented floating-point tests, the temporal approximation and the empirical hit counts are outside these Lean statements.

Run from the repository root with the numerical dependencies installed.

~~~sh
python analysis/clock.py
node examples/clock-test.mjs
python verify.py
~~~

The [summary](clock_summary.csv) has 13 suites and 30 methods. The [case table](clock_cases.csv) gives selected schedules and all nine pinned controls. Seed 834 was used for development. Seeds 260271, 260272 and 260273 generate the main, thin and fresh cases. The main and fresh distributions use uniform $-\log_2 s$ on $[8,20]$, center on $[0.35,0.57]$, random gain sign, uniform $\log_2|A|$ on $[-1,1]$ and uniform offset on $[-2,2]$. Independent bounded uniform noise is drawn per visited tip and angle and shared across methods for each case. The standard bound is $10^{-4}$, with quiet and noisy runs at $10^{-8}$ and $10^{-2}$. Pinned cases have zero actual error and keep the standard allowance.

Scouts use 32, 256, 1,024 or 4,096 in the slow, base, medium and fast suites. Quiet and noisy use 256. All remaining suites use 4,096. A zero fitted age flags no recorded fit, a negative median error means no eligible estimates, and the arc end is the default unused alarm or switch position. For fixed controls the switch is zero. The three control prefixes are **matched** for the cohort mean, **case** for a retrospective equal cost per trial and **shifted** for a cyclic reassignment of schedules. The budget column counts possible center hits under the travel inequality at the stated per-case effort. Shifted actions are controls without new fits. The implementation checks timestamp consistency and replays truncated input prefixes to test that future readings cannot change a committed decision.
