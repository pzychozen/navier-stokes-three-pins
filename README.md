# Three pins and the Navier-Stokes velocity gradient

[Read the illustrated paper (PDF)](paper/three-pins.pdf) · [Equation-by-equation text](paper/paper.md) · [Lean proofs](ThreePins) · [TriOcta Lab](https://github.com/pzychozen/tri-octagon-toy-kernel)

[![Proofs and examples](https://github.com/pzychozen/navier-stokes-three-pins/actions/workflows/verify.yml/badge.svg)](https://github.com/pzychozen/navier-stokes-three-pins/actions/workflows/verify.yml)

**Can measurements taken in a single plane reveal motion perpendicular to it?** We solve this local reconstruction problem using the three 120° directions of the Tri-Octagon. Hilmir ([@pzychozen](https://github.com/pzychozen)) proposed the geometry and guided the investigation. ChatGPT contributed the matrix completion and polynomial example. Codex developed the derivation, bounds, Lean proofs, experiments and manuscript.

## The result in one equation

Freeze a differentiable velocity field at a point. Assume zero divergence there and supply a unit normal $n$ parallel to the local curl, or any unit normal if the curl vanishes. Place three coplanar unit directions $e_j$ at 120° in the plane perpendicular to $n$. At each radius $h$ measure **all three velocity components** at both ends of each pin.

$$
H_h = \frac23\sum_{j=1}^3 \frac{u(x+h e_j)-u(x-h e_j)}{2h} e_j^\top,
\qquad H=\lim_{h\downarrow0} H_h .
$$

The two in-plane columns come from the samples. Alignment supplies two entries of the missing column, and incompressibility supplies its last entry. The full gradient is

$$
\boxed{\nabla u = H + \left(H^\top n - \operatorname{tr}(H)n\right)n^\top .}
$$

For a forward displacement the signed step is $h$. For the opposite displacement it is $-h$. Dividing the second increment by a positive length instead reverses its sign. Section 02 works through both conventions.

**Scope.** The theorem recovers a local derivative in a limit. At fixed nonzero radii even perfect data can conceal opposite stretching signs. The result is kinematic and applies to smooth incompressible Navier-Stokes flows at a given time. This project makes no claim to settle [global existence or breakdown](https://www.claymath.org/library/monographs/MPPc.pdf#page=64) or to reproduce [OpenAI's forced-flow construction](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).

## Try the experiment

Download the [repository ZIP](https://github.com/pzychozen/navier-stokes-three-pins/archive/refs/heads/main.zip), extract it and open [examples/index.html](examples/index.html) in a browser. Keep the adjacent model.js file. It runs offline. The Tri-Octagon application is linked above and is optional.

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

The main theorem is `ThreePins.gradient_limit`. The 31 Lean declarations cover the specific statements in these modules. The smooth cutoff construction, the general coordinate interpretation and the fluid evolution discussion remain paper arguments. The numerical demo is a separate test.

Use Lean via elan, Git, Node.js and Python 3.12. The pinned Lean toolchain and lake manifest select the mathlib version. From the repository root, the following commands fetch the imported mathlib modules, build the proofs, list the axioms they use and test the numerical examples.

```sh
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.LinearAlgebra.Matrix.Notation Mathlib.Tactic.FinCases Mathlib.Tactic.LinearCombination Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Analysis.Calculus.LineDeriv.Basic Mathlib.Analysis.Calculus.Deriv.Prod Mathlib.Tactic.FunProp Mathlib.Topology.Algebra.Group.Order Mathlib.Basic.Real.Basic
python verify.py
node examples/test.mjs
```

The Lean audit accepts the standard principles propext, Classical.choice and Quot.sound. The numerical suite checks 1,200 gradient cases, six polynomial steps and 99 radius ratios.

To rebuild the paper, install the rendering dependencies in a Python environment and run

```sh
python -m pip install -r requirements.txt
python paper/render.py
```

The [editable source](paper/paper.md) contains the equation text and figure positions. The PDF adds the vector diagrams and numerical table. Questions about assumptions, precision or the limits of the construction are welcome.
