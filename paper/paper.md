# Local velocity gradients from three pins

A reconstruction theorem for incompressible Navier-Stokes fields

Hilmir (pzychozen) · Human research direction and geometry

ChatGPT and Codex · Derivation, experiments and formalization

<!-- figure:cover -->

## Abstract

Six velocity samples lie at the ends of three equal diameters. Can a planar arrangement reveal how the fluid moves perpendicular to the plane? The answer depends on the measurements, on the supplied axis and on what is meant by a sample.

We solve the local inverse problem in the derivative limit. For a differentiable incompressible velocity field, full vector readings in a plane perpendicular to the local vorticity determine all nine entries of the velocity gradient. In an arbitrary plane we identify the exact information lost. We derive error bounds, an optimal radius ratio for one noise model and a compactly supported counterexample at fixed radii.

> Scope. This is a local kinematic result. It gives no existence, global regularity or finite-time breakdown theorem for Navier-Stokes evolution.

## 01 | What the clock measures

### Freeze the flow at one time

Write u for velocity, p for pressure divided by constant density, f for body force per unit mass and ν for positive kinematic viscosity. In three spatial dimensions the incompressible Navier-Stokes equations are [1]

$$
\partial_t u+(u\cdot\nabla)u=-\nabla p+\nu\Delta u+f,\qquad \nabla\cdot u=0.
$$

Fix a spatial point x and a time t where u is differentiable in space. Suppress t below. We seek the matrix G whose j-th column is the derivative of the full velocity in coordinate direction j. Set

$$
G_{ij}=\partial_j u_i,\qquad S=\frac{G+G^\top}{2},\qquad \omega=\nabla\times u .
$$

The symmetric part S gives the extension rate along a unit line. The antisymmetric part records local rotation. For a small separation vector v carried with the flow, its leading relative velocity is Gv. Its instantaneous squared-length change to leading order is twice the quadratic form of S.

### What information is supplied?

We are given a unit normal n and three unit directions in its perpendicular plane. We measure velocity vectors on both ends of each line. We know the separation and the direction of each line in one common frame. For full recovery we assume zero divergence and that the curl is parallel or antiparallel to n, or zero. The alignment is extra information. The six velocity vectors do not in general certify it.

### Why start with three directions?

The balanced line and three 120-degree directions in TriOcta Lab [3] motivate the sampling layout. We use their Euclidean geometry. We do not identify the three complex oscillator channels with fluid velocities. Two independent planar directions already span that plane. The third gives a symmetric formula and a consistency check.

> A local reconstruction answers a measurement question at a smooth point. An evolution theorem has to control what happens as time changes, including where the assumed smoothness could fail.

## 02 | The two sides of zero

### A displacement has a sign

Let F(s) be one component of u(x + s e), where e is a fixed unit vector. For h positive set the forward and backward slopes to

$$
D_+(h)=\frac{F(h)-F(0)}{h},\qquad D_-(h)=\frac{F(-h)-F(0)}{-h}.
$$

The second sample is at displacement −h. Its denominator is also −h. If F is differentiable, both slopes tend to the same number. By contrast, dividing the second increment by a positive distance measures change along the opposite direction.

$$
\lim_{h\downarrow 0} D_+(h)=\lim_{h\downarrow 0} D_-(h)=F'(0),\qquad \lim_{h\downarrow 0}\frac{F(-h)-F(0)}{h}=-F'(0).
$$

For example, let the velocity component be affine with slope m. The outward increments have opposite signs even though both signed slopes equal m.

<!-- figure:sign -->

### Take the difference of the differences

Subtract the two outward increments and divide by the full distance. The central sample cancels, leaving a measurement that uses two endpoints only.

$$
\frac{[F(h)-F(0)]-[F(-h)-F(0)]}{2h}=\frac{D_+(h)+D_-(h)}{2}.
$$

Adding the outward increments instead gives F(h) − 2F(0) + F(−h). This expression vanishes on every straight line. Dividing it by the square of h estimates the second derivative at zero for a twice differentiable function.

> A centered limit by itself does not prove differentiability. For F(s) = |s| it is zero at every scale, yet the left slope is −1 and the right slope is +1. Our proof starts from differentiability.

## 03 | A balanced planar frame

### From the cube to the plane

The balanced cube diagonal and the three normalized differences of coordinate axes give one possible placement. Reversing any line preserves its two endpoints as a set.

$$
n=\frac{(1,1,1)}{\sqrt{3}},\qquad (e_1,e_2,e_3)=\frac{1}{\sqrt{2}}\left((1,-1,0),(0,1,-1),(-1,0,1)\right).
$$

Their pairwise dot products are −1/2. Each is perpendicular to n. To compute in a convenient orthonormal frame, rotate n to the third coordinate direction and the first pin to the first coordinate direction. Choose the orientation of the second coordinate consistently. Then

$$
e_1=(1,0,0),\quad e_2=(-1/2,\sqrt{3}/2,0),\quad e_3=(-1/2,-\sqrt{3}/2,0).
$$

### Multiply each direction by its transpose

The first direction contributes 1 to the xx entry. The next two each contribute 1/4 to xx and 3/4 to yy. Their xy entries are opposite. All entries involving z vanish. With P the orthogonal projection into the measurement plane this gives

$$
\sum_{j=1}^3 e_j=0,\qquad \sum_{j=1}^3 e_j e_j^\top=\frac{3}{2} P,\qquad P=I-nn^\top .
$$

Conjugating by an orthogonal matrix gives the same identity for every orientation. This is the source of the 2/3 coefficient. It depends on the three unit directions and their spacing.

### A check available before reconstruction

With consistent 120-degree labels, summing the three readings of any linear map G gives zero. If all three readings have the same additive vector error, that error drops out of the reconstruction because the pins sum to zero. Other errors can also yield a zero reading sum, so passing this check cannot establish full accuracy.

> Reversing the label of a pin changes the signs of its vector derivative and its direction together. Their outer product is unchanged. Reversing only one sign corrupts the estimate.

## 04 | From six velocities to two columns

### Step 1. Take the centered vector differences

Apply the two-sided calculation of Section 02 to all three components. Differentiability at x means the error in the linear approximation is smaller than the displacement in the limit. For each fixed pin,

$$
d_j(h)=\frac{u(x+h e_j)-u(x-h e_j)}{2h}\ \longrightarrow\ G e_j .
$$

### Step 2. Recover the transverse map

Multiply each derivative vector on the right by the corresponding direction transposed. This produces a matrix. Sum and apply the reciprocal frame factor.

$$
H_h=\frac{2}{3}\sum_{j=1}^3 d_j(h)e_j^\top \ \longrightarrow\ H=\frac{2}{3} G\sum_{j=1}^3 e_j e_j^\top=GP .
$$

For any in-plane vector v, Pv = v, so Hv = Gv. Also Hn = 0. With n along z, H contains exactly the first two columns of G and a zero final column. The unmeasured column is the vector Gn.

### Step 3. Read axial stretching from the trace

Take the trace of H = G − (Gn)nᵀ. The trace of a vector outer product is the dot product of its factors. Thus

$$
n^\top S n=n^\top G n=\operatorname{tr}G-\operatorname{tr}H.
$$

When divergence is zero this becomes the negative trace of H. Only the scalar projection along each pin is required for this particular quantity.

$$
n^\top S n=-\frac{2}{3}\sum_{j=1}^3 e_j\cdot(G e_j).
$$

> The axial strain formula needs incompressibility. It works for an arbitrary axis. To interpret this strain as vortex stretching per unit squared vorticity, one also needs the axis to be the vorticity line.

## 05 | The missing column

### Theorem 1. Local recovery

Suppose u is differentiable at x, its divergence is zero there and its curl is parallel to the supplied unit normal n or vanishes. In the derivative limit, the six vector samples determine a unique velocity gradient.

$$
\boxed{G=H+\left(H^\top n-\operatorname{tr}(H)n\right)n^\top}
$$

### Proof

First, P + nnᵀ = I. Decompose G into its measured part and its missing column. Then decompose that column into its part tangent to the plane and its part parallel to the axis.

$$
G=H+(Gn)n^\top,\qquad Gn=PGn+(n^\top Gn)n.
$$

Second, expansion of the curl in coordinates gives the following identity for any vector v. For v = n the right side vanishes under the alignment assumption.

$$
(G-G^\top)v=\omega\times v,\qquad PGn=PG^\top n=(GP)^\top n=H^\top n.
$$

Third, the trace computation gives the axial component of Gn as the negative trace of H. Substitution proves the formula. Every term on its right is determined by the measurements and the supplied normal. This also proves uniqueness.

### Reading the nine entries

With n along z, retain the two measured columns. Copy G₃₁ to G₁₃ and G₃₂ to G₂₃. Set G₃₃ to −G₁₁ − G₂₂. For example, suppose the two measured columns are (2, 4, 5) and (−3, −1, 6). The missing column is (5, 6, −1). The reconstructed curl is (0, 0, 7).

<!-- figure:matrix -->

> The axis can be supplied as a line. Replacing n by −n leaves P unchanged and reverses both factors of the added outer product. It leaves the recovered G unchanged.

## 06 | How wrong can the axis be?

### The exact defect

Denote the reconstruction in Theorem 1 by R(H), even when the true field does not satisfy its assumptions. Write δ for divergence. Without assuming either alignment or incompressibility, the same decomposition yields

$$
Gn=H^\top n+\omega\times n+(\delta-\operatorname{tr}H)n.
$$

The omitted terms form the entire error. Their directions are orthogonal. For the Frobenius norm, the square root of the sum of the squared matrix entries,

$$
G-R(H)=(\omega\times n+\delta n)n^\top,\qquad \|G-R(H)\|_F^2=\|\omega\times n\|^2+\delta^2.
$$

In an incompressible fluid, a tilt of angle θ therefore gives error |ω| |sin θ|. Halving the radius cannot remove this term. If independent measurements supply the transverse curl and the divergence, the first equation restores the missing column even when assumptions fail.

<!-- figure:tilt -->

### Which information is invisible?

Add v nᵀ to G with v perpendicular to n. This changes neither planar derivatives nor divergence. The two components of v are precisely the remaining freedom when alignment is unknown. A single additional full derivative along a known direction b off the plane would reveal Gn directly.

$$
Gn=\frac{Gb-Hb}{n\cdot b}\qquad (n\cdot b\neq 0).
$$

> An extra pin nearly in the plane divides measurement noise by a small number. An independent axial measurement is the most direct way to check the alignment hypothesis.

## 07 | From local spin to stretching

### Why the longitudinal projection has a blind spot

Consider rigid rotation u = (−ky, kx, 0). Its gradient is skew symmetric. For every unit direction e, the longitudinal derivative is zero even though the curl is (0, 0, 2k). The vector measurements can recover that rotation when the normal is the z axis. The longitudinal data alone cannot distinguish this flow from rest.

### How the reconstructed matrix enters the dynamics

For a smooth solution, taking curl removes the pressure gradient. In the incompressible case the curl of the convective term is the transport of vorticity minus the stretching of vorticity. With material derivative D along the flow,

$$
D=\partial_t+u\cdot\nabla,\qquad D\omega=G\omega+\nu\Delta\omega+\nabla\times f .
$$

For example, the first component of the curl of the transport term expands as follows, using the repeated index j for a sum over coordinates.

$$
\partial_2(u_j\partial_j u_3)-\partial_3(u_j\partial_j u_2) =u_j\partial_j\omega_1-\omega_j\partial_j u_1+\omega_1\partial_j u_j.
$$

The last summand vanishes by incompressibility. Cycling the indices supplies the other components. Dot with ω. The skew part of G contributes zero. The product rule gives the diffusion term in the second line below.

$$
D\frac{|\omega|^2}{2}=\omega^\top S\omega+\nu\,\omega\cdot\Delta\omega+\omega\cdot(\nabla\times f),
$$

$$
\omega\cdot\Delta\omega=\frac{1}{2}\Delta|\omega|^2-\sum_{i,j}(\partial_j\omega_i)^2 .
$$

At nonzero vorticity take n along ω. The stretching term is then

$$
\omega^\top S\omega=|\omega|^2 n^\top S n=-|\omega|^2\operatorname{tr}H .
$$

At zero vorticity the term vanishes regardless of the axis. A zero strain projection along a direction never suffices to establish that the velocity or vorticity is zero.

> Reversing vorticity at fixed strain leaves the stretching term unchanged. Reversing strain at fixed vorticity reverses the term. Reversing the whole velocity field at one instant reverses both. None of these operations asserts time-reversal symmetry of a viscous evolution.

## 08 | An error budget for the three pins

### Start with the vector errors

Suppose measured derivatives differ from their exact vectors by η₁, η₂ and η₃. Write E for the resulting perturbation of H. For one velocity component let a, b, c be the three errors. Direct substitution gives the squared length of the error row.

$$
\left(\frac{2a-b-c}{3}\right)^2+\left(\frac{\sqrt{3}(b-c)}{3}\right)^2 =\frac{2}{3}(a^2+b^2+c^2)-\frac{2}{9}(a+b+c)^2 .
$$

Sum over the three velocity components. The last term is nonpositive. The following bound also applies to finite-difference error.

$$
\|E\|_F^2\leq\frac{2}{3}\sum_j\|\eta_j\|^2.
$$

### Now account for the reconstructed column

In adapted coordinates the error E has only two nonzero columns. The added third column has entries E₃₁, E₃₂ and −(E₁₁ + E₂₂). Its squared length is bounded by twice the squared Frobenius norm of E, since the square of a sum is at most twice the sum of the two squares.

$$
\|R(E)\|_F^2\leq 3\|E\|_F^2\leq 2\sum_j\|\eta_j\|^2.
$$

The first constant is attained when E is the diagonal matrix with entries (1, 1, 0). If each pin has vector error at most ε, the final error is at most √6 ε under the assumptions of Theorem 1. This bound accounts for the frame geometry and reconstruction, rather than three separately measured coordinate derivatives.

### Add a possible model defect

For an inaccurate axis or a nonzero divergence, first bound the difference between R of the noisy data and R of the exact transverse data. Then add the exact defect in Section 06 by the triangle inequality.

> Measurement precision and model validity require separate checks. Good agreement between two radii may simply mean both estimates share the same missing shear.

## 09 | Why a second radius helps

### Cancel an error with the difference between scales

For a scalar component F along one pin, assume a fourth-degree Taylor expansion around zero whose remainder is bounded by M times the fifth power of the distance divided by 120. Five continuous derivatives with fifth derivative bounded by M suffice. Opposite endpoints cancel the even powers. The two remainders are divided by twice the radius.

$$
d(h)=F'(0)+\frac{F'''(0)}{6} h^2+R_h,\qquad |R_h|\leq\frac{M}{120} h^4.
$$

Choose an inner radius rh, with 0 < r < 1. The quadratic term there is multiplied by the square of r. The unique linear combination that preserves constants and cancels the quadratic term is

$$
d_*(h)=\frac{d(rh)-r^2 d(h)}{1-r^2} =d(rh)+\frac{r^2}{1-r^2}\left[d(rh)-d(h)\right].
$$

Substitution leaves the two remainder terms. Bounding each separately gives

$$
|d_*(h)-F'(0)|\leq \frac{M h^4}{120}\frac{r^4+r^2}{1-r^2}.
$$

The same linear combination can be applied after assembling and completing the matrices because both operations are linear for a fixed normal. Keep the center, axis, time and pin labels consistent across scales.

### What the limit does and does not require

The derivative limit in Theorem 1 needs differentiability at the point. The fourth-order estimate needs the additional Taylor control above. Without that control we can still take the limit for each fixed ratio between zero and one. Extrapolation alone supplies no fourth-order guarantee for rough data.

> At r = 1/2 the correction is one third of the difference between the inner and outer estimates, added to the inner estimate. It uses twelve distinct vector samples. No velocity at the center is needed.

## 10 | An optimal radius for one noise model

### Theorem 2. Equal endpoint bounds

Fix the outer radius h. Suppose the error in each endpoint value of one velocity component can be chosen independently within the same interval from −ε to +ε. The centered slope then has error at most ε/h at the outer radius and ε/(rh) at the inner radius. In the extrapolated slope the errors have opposite coefficients. Their worst possible sum in magnitude is

$$
\frac{\varepsilon}{h} B(r),\qquad B(r)=\frac{1/r+r^2}{1-r^2}=\frac{1}{r(1-r)}-1 .
$$

Choosing opposite signs at each pair of endpoints and reversing that choice between the two radii attains the bound. Subtract three and factor the numerator.

$$
B(r)-3=\frac{(2r-1)^2}{r(1-r)}\geq 0 .
$$

Thus the unique minimizing ratio is 1/2, and the minimum factor is three. This is the worst-case noise factor for one extrapolated derivative relative to one outer derivative.

<!-- figure:gain -->

### What changes at a different ratio?

At r = 0.84 the factor is approximately 6.4405. At r = 0.78 it is approximately 4.8275. These are possible scale choices inspired by the nested model. The result concerns measured endpoint errors, with fixed h. Correlated errors, unequal precision or a joint objective including truncation can select another ratio.

> Moving the inner radius close to zero amplifies division by a small length. Moving it close to the outer one amplifies subtraction between nearly equal estimates.

## 11 | A worked polynomial example

### A field with known derivative and known error

Use Cartesian coordinates, choose n along z, take the first pin along x and measure at the origin. With k constant let

$$
q(x)=x+x^3+x^5,\qquad u=(q(x)-ky,\ kx,\ -q'(x)z).
$$

The diagonal derivatives sum to zero. At the origin the gradient has diagonal (1, 0, −1), off-diagonal entries −k and k in the xy block and zeros elsewhere. The curl there is (0, 0, 2k). These facts ensure that Theorem 1 applies.

### Follow one coefficient

For a pin with x component c, the nonlinear part of its x reading contributes the cubic and quintic terms below. The frame sum multiplies by c again. The rotation cancels in the trace.

$$
\frac{q(hc)-q(-hc)}{2h}=c+h^2 c^3+h^4 c^5,\qquad (c_1,c_2,c_3)=(1,-1/2,-1/2).
$$

The sums of the second, fourth and sixth powers of these three components are 3/2, 9/8 and 33/32. Multiplying by −2/3 gives the scalar axial estimate. Insert the half-radius value and simplify.

$$
A(h)=-1-\frac{3}{4} h^2-\frac{11}{16}h^4,\qquad \frac{4A(h/2)-A(h)}{3}=-1+\frac{11}{64}h^4 .
$$

<!-- figure:convergence -->

> The final error changes sign after extrapolation. Each halving of h divides its magnitude by sixteen in exact arithmetic. The interactive example reports the full matrix error, which here is √2 times the absolute axial error because the xx and zz errors have opposite signs.

## 12 | Why a finite stencil can miss everything

### A counterexample with the right axis

Let a finite set of nonzero sampling locations be given around the origin. Choose a smooth radial cutoff χ identically one near the origin and zero before the closest sampling radius. Let a be nonzero and let Ω be a fixed nonzero angular rate. Define a velocity by taking a curl.

$$
V_a=\chi\left(-ayz,\ axz,\ -\frac{\Omega}{2}(x^2+y^2)\right),\qquad u_a=\nabla\times V_a.
$$

The field is smooth, divergence free and compactly supported, so it has finite kinetic energy. In the core the cutoff is constant. Differentiate the three components to obtain

$$
u_a=(-ax-\Omega y,\ -ay+\Omega x,\ 2az).
$$

For example, the first component is the y derivative of the third potential component minus the z derivative of the second, giving −Ωy − ax. The z component is the x derivative of axz, minus the y derivative of −ayz, giving 2az.

At the origin the vorticity is 2Ω along z and the axial strain is 2a. The contraction of strain with two vorticity vectors therefore equals

$$
\omega^\top S\omega=(2\Omega)^2\,2a=8a\Omega^2.
$$

### Two fields, identical recorded data

Use a and −a with the same Ω. Both velocity fields vanish at every selected endpoint, and at the center. Both have the same vorticity there. Their local stretching terms have opposite signs. Even measuring all three velocity components at all selected locations leaves this ambiguity.

This does not contradict the limit theorem. The constructed support depends on the finite stencil. For either fixed field a sequence of radii tending to zero eventually enters the region where the velocity is exactly linear.

> This is a counterexample to exact universal recovery at finite spacing. It is a construction of smooth spatial fields. It makes no assertion that a singularity develops as a flow evolves.

## 13 | Proof map and reproducibility

### What Lean verifies

The Lean 4 project contains 31 named theorem declarations in four modules. The principal statement, ThreePins.gradient_limit, starts with a Fréchet derivative at the sample point. It proves convergence of the reconstructed matrix as the positive radius tends to zero, under trace and alignment conditions expressed in adapted coordinates.

Gradient.lean establishes the planar frame identity, trace recovery, completion, uniqueness, invisible shear and loss of rigid spin under scalar projection. Limits.lean treats positive and negative displacements, the six-sample limit, and the two-radius bound under explicit Taylor remainder hypotheses.

Accuracy.lean proves the exact squared defect, a sharp completion bound, the error-row identity, the optimal radius inequality and the polynomial correction. Balanced.lean checks the equivalent balanced-axis trace decomposition and sign algebra.

### What remains an analytic argument

The physical interpretation, rotation to adapted coordinates, use of smoothness to obtain the Taylor hypotheses, cutoff construction and discussion of vorticity dynamics are given on paper. No Lean statement here formalizes a Navier-Stokes evolution or its global behavior. The numerical example evaluates explicit fields and checks the formulas independently of the Lean build.

### References and links

[1] Charles L. Fefferman. Existence and Smoothness of the Navier-Stokes Equation. The Millennium Prize Problems. Clay Mathematics Institute. <https://www.claymath.org/library/monographs/MPPc.pdf#page=64>

[2] OpenAI. Finite Time Blowup for Navier-Stokes, Theorem 1.1. The separate result concerns zero initial velocity and smooth, compactly supported forcing. Its proof concerns evolution, while ours concerns local reconstruction. <https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf>

[3] Hilmir and collaborators. TriOcta Lab and the Tri-Octagon toy kernel. <https://github.com/pzychozen/tri-octagon-toy-kernel>

[4] Code, Lean sources, interactive examples and instructions for reproducing this paper. <https://github.com/pzychozen/navier-stokes-three-pins>

> Hilmir proposed the opposing directions, nested scales and measurement question. ChatGPT contributed the matrix completion and polynomial example. Codex developed the estimates, formal proofs, tests and manuscript under human direction. No priority claim is made.
