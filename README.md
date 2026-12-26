# Three pins and the Navier-Stokes velocity gradient

[Paper I · Local reconstruction](paper/three-pins.pdf) · [Paper II · Spin, compression and return flow](paper/spin.pdf) · [Lean proofs](ThreePins) · [TriOcta Lab](https://github.com/pzychozen/tri-octagon-toy-kernel)

[![Proofs and examples](https://github.com/pzychozen/navier-stokes-three-pins/actions/workflows/verify.yml/badge.svg)](https://github.com/pzychozen/navier-stokes-three-pins/actions/workflows/verify.yml)

**Can measurements taken in a single plane reveal motion perpendicular to it?** We solve this local reconstruction problem using the three 120° directions of the Tri-Octagon. Hilmir ([@pzychozen](https://github.com/pzychozen)) proposed the geometry and guided the investigation. ChatGPT contributed the matrix completion and polynomial example. Codex developed the derivation, bounds, Lean proofs, experiments and manuscript.

## Can two vortices agree at every pin and evolve differently?

**Yes.** We construct two smooth, finite-energy initial fields with equal center spin, kinetic energy and enstrophy. Their full velocities and first derivatives agree on every sphere in any chosen finite sampling set. At the center of one, spin initially increases at +1. In the other it changes at −1. The difference comes from viscous diffusion, which depends on finer spatial variation. The initial fields differ between the samples.

[Read Paper II online](paper/spin.md) · [Two-field test](simulation/twins.md) · [Nested vortices](simulation/README.md) · [Energy transfer](simulation/transfer.md) · [Recursive scales](analysis/README.md)

- The affine solution conserves angular momentum on each material ring. A nonzero member has infinite whole-space energy.
- A Gaussian return flow balances the axial flux exactly. Paper II shows why a smooth, decaying axisymmetric velocity of finite energy cannot keep the specified finite angular expansion for a time interval unless it vanishes. See Sections 07–11 for the hypotheses and proof.
- In a separate periodic experiment, two energy-matched configurations transferred energy in opposite directions across one frequency cutoff. The opposed layers also transferred energy from one band toward both coarser and finer modes at all four checkpoints.
- The bound for infinitely many shrinking structures requires a uniform summability estimate. Deriving it for general flows remains open. No global solution or breakdown of the Millennium problem is claimed.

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

## Explore the three offline experiments

Download the [repository ZIP](https://github.com/pzychozen/navier-stokes-three-pins/archive/refs/heads/main.zip), extract it and open the HTML files in a browser. Keep the adjacent JavaScript files in place. All three work offline. The Tri-Octagon application is linked above and is optional.

Start with **[Matched vortices](examples/twins.html)**. Compare radii 0.84 and 1.00 with 0.35, then reveal the difference and inspect the saved numerical snapshots. **[Spin and return](examples/spin.html)** follows an exact material ring and lets you probe the flux through a localized return flow. The second animation follows tracers in a frozen field.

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

The audit checks **64 Lean theorems** across seven modules, 31 from Paper I and 33 from Paper II. The full angular argument, whole-space integral construction, recursive norm estimates and simulation results are separate from the machine-checked lemmas.

Use Lean via elan, Git, Node.js and Python 3.11 or 3.12. The pinned Lean toolchain and lake manifest select the mathlib version. From the repository root, the following commands fetch the imported mathlib modules, build the proofs, list the axioms they use and test the numerical examples.

```sh
lake exe cache get Mathlib.Analysis.Calculus.Deriv.Add Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Calculus.Deriv.Mul Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.Calculus.Deriv.Prod Mathlib.Analysis.Calculus.LineDeriv.Basic Mathlib.Analysis.Calculus.MeanValue Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Analysis.Real.Sqrt Mathlib.Basic.Real.Basic Mathlib.LinearAlgebra.Matrix.Notation Mathlib.MeasureTheory.Group.Integral Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Tactic.FunProp Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.Algebra.Group.Order Mathlib.Topology.Algebra.Order.Field
python verify.py
node examples/test.mjs
node examples/spin-test.mjs
```

The Lean audit accepts the standard principles propext, Classical.choice and Quot.sound. The numerical suite checks 1,200 gradient cases, six polynomial steps and 99 radius ratios.

### Reproduce Paper II

In an isolated Python environment run the following commands from the repository root. The full simulations check the recorded CSV values with floating-point tolerances. Reduce the worker count on smaller machines. The pinned PDF rendering dependencies are included.

~~~sh
python -m pip install -r requirements.txt
python analysis/check.py
python analysis/layers.py
python simulation/test_vortices.py
python simulation/twins.py --workers 2
python simulation/vortices.py --workers 2
python simulation/transfer.py --workers 2
python paper/render.py
python paper/render.py --spin
~~~

The two manuscripts in [paper](paper/) contain the equation text and figure positions. The PDFs add the vector diagrams and tables. The second paper uses the saved CSV files for its figures. These are standalone fluid experiments. No native Tri-Octagon update is modified.
