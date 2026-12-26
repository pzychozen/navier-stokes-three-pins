# Spin, compression and return flow

Three-pin fluid mechanics · Paper II · Analysis and numerical experiments

Hilmir (pzychozen) · Geometry, questions and research direction

Codex · Analysis, formalization and simulation, building on work with ChatGPT

<!-- figure:spin -->

## Abstract

Can a spinning core contract while an outer toroid carries the fluid back? We derive an exact affine solution and show why it costs infinite energy. A localized return balances the flux, but the equations immediately require additional angular structure. We prove a restricted obstruction for smooth, decaying axisymmetric flows of finite angular degree.

For any finite choice of sampling radii we construct two smooth initial fields with equal velocity and gradient on the sampled spheres, equal total energy and enstrophy, and opposite initial changes in central spin. A separate periodic calculation follows the split. We also give a sufficient bound for a recursive family of shrinking structures.

> The obstruction concerns a specific class of representations. Neither a global regularity proof nor an admissible singular solution follows. The formal and numerical checks are listed in Section 21.

## 01 | What the geometry measures

### Start with opposite ends

Work in three dimensions with density one, constant viscosity ν > 0 and zero external force. Write u for velocity, p for pressure and G for the velocity gradient, with each column differentiating u along a coordinate axis. We study

$$
\partial_t u+(u\cdot\nabla)u=-\nabla p+\nu\Delta u,\qquad \nabla\cdot u=0.
$$

Choose the local z direction as the unit vector n. Three unit directions in the transverse plane are 120° apart. The signs in the following difference both matter. The negative displacement contributes with a negative denominator to its one-sided derivative. Averaging the two signed derivatives gives

$$
d_j(h)=\frac{u(x+h e_j)-u(x-h e_j)}{2h}.
$$

The three directions satisfy the planar frame identity shown below. It follows by summing cosines and sines of twice their angles. With P the planar projector, the same measurements recover axial strain and signed spin at a differentiable point.

$$
\sum_j e_j e_j^\top=\frac{3}{2}P,\qquad P=I-nn^\top .
$$

$$
A_z=n^\top G n=-\frac{2}{3}\sum_j e_j\cdot G e_j,\quad \Omega=\frac{\omega\cdot n}{2}=\frac{1}{3}\sum_j(n\times e_j)\cdot G e_j .
$$

The first equality for strain uses zero trace. The second formula reads the skew part, where ω is curl u. Neither requires knowing the vorticity axis. Paper I needs alignment to recover the entire missing column.

### What changes under a reversal?

Turning the measuring frame around n leaves both sums fixed. Reversing n reverses signed spin and preserves axial strain. Reversing a vortex at fixed strain preserves the quadratic stretching contribution. A moving observer must use velocities in an inertial frame or add the frame’s angular velocity back to a spin measured relative to that frame.

> The pins provide directions. No clock counter, feedback rule or toy-kernel update is a term in this fluid equation.

## 02 | An exact spinning core

Write r for cylindrical radius and θ for the azimuthal angle. Give every horizontal ring an inward speed proportional to its radius and a common angular velocity Ω. The two transverse gradients each contribute −a, so the axial derivative must be 2a.

$$
u=(-ax-\Omega y,\ \Omega x-ay,\ 2az),\qquad a=a(t),\quad\Omega=\Omega(t).
$$

### Step 1. Balance momentum

The Laplacian is zero. For u = Gx the material acceleration is the matrix G′ + G² applied to position. Its transverse diagonal entries are −a′ + a² − Ω² and the axial one is 2a′ + 4a². Cancel them with

$$
p=\frac{a'-a^2+\Omega^2}{2}r^2-(a'+2a^2)z^2 .
$$

The remaining acceleration is (Ω′ − 2aΩ)(−y,x,0). Its curl can vanish only if the coefficient vanishes. Thus the pointwise unforced equation holds exactly when

$$
\boxed{\Omega'=2a\Omega.}
$$

### Step 2. Follow the ring

For a particle with radius R and height Z, the equations give R′ = −aR, Z′ = 2aZ and θ′ = Ω. Apply the product rule before taking a limit.

$$
\frac{d}{dt}(\Omega R^2)=0,\qquad \frac{d}{dt}(ZR^2)=0.
$$

The first product is angular momentum per unit mass about the axis. The second expresses the constant volume of a material cylinder. The angular speed is multiplied by 1/q² when the radius is multiplied by q. At q = 0.84 the factor is 1.4172. At q = 0.78 it is 1.6437.

> The axial speed and spin can have either sign. Positive a amplifies the magnitude of either sense of rotation. A negative a reverses the compression and attenuates that magnitude.

## 03 | Where the apparent singularity fails

Take τ = T − t > 0. For any positive viscosity and constant κ, the following functions satisfy the evolution just derived.

$$
a=\frac{1}{2\tau},\quad \Omega=\frac{\kappa}{\tau},\quad \frac{R}{R_0}=\sqrt{\frac{\tau}{T}},\quad Z=Z_0\frac{T}{\tau},\quad \theta-\theta_0=\kappa\log\frac{T}{\tau}.
$$

The magnitude of angular velocity diverges for nonzero κ. Each material cylinder grows indefinitely in height while shrinking in radius. The kinetic energy density already grows quadratically in space before any limiting time.

$$
|u(x,y,z)|^2=(a^2+\Omega^2)(x^2+y^2)+4a^2z^2 .
$$

### A test using two translations

Write q for this squared speed. Along the first unit direction the second centered difference is independent of position.

$$
q(x+e_1)+q(x-e_1)-2q(x)=2(a^2+\Omega^2).
$$

If q were integrable over the whole space, its translates and their linear combination would be integrable. A nonzero constant cannot have finite integral there. Only a = Ω = 0 survives. Likewise the velocity difference under a unit translation along x is (−a, Ω, 0), so wrapping the field around a periodic box fails.

### Does viscosity rescue this solution?

The affine field has zero velocity Laplacian at every point. There is no curvature for viscosity to act on in its momentum equation. Imposing spatial decay introduces curvature, changes the pressure problem and brings viscous effects back.

> This exact family violates the data and energy requirements of the whole-space problem and the periodicity requirement of the box problem [1]. The blowup of its coefficients does not settle either problem.

## 04 | Giving the fluid a way back

Use spherical distance ρ, squared distance s = ρ² = r² + z² and length L > 0. Define a smooth axisymmetric stream function ψ and angular velocity Q. In this section a and Ω describe one instant.

$$
E=e^{-s/L^2},\quad \psi=a r^2 z E,\qquad u_\theta=r Q=r\Omega E.
$$

Set radial speed to −ψ_z/r and axial speed to ψ_r/r. Mixed derivatives cancel in the divergence. Differentiation gives

$$
u_r=-ar(1-2z^2/L^2)E,\quad u_z=2az(1-r^2/L^2)E.
$$

The apparent division by r disappears in Cartesian components. A polynomial times a Gaussian decays rapidly and has finite energy. Its gradient at the origin is the affine gradient. Above and below the waist the nonzero stream contours close around two centers. Rotation of each contour about the axis gives a toroidal surface.

<!-- figure:cells -->

### The axial flux is exactly balanced

Integrate over a disk of radius b at fixed height. The boundary values of ψ give

$$
\Phi(b,z)=2\pi\int_0^b u_z r\,dr=2\pi a b^2 z\,e^{-(b^2+z^2)/L^2}.
$$

The flux tends to zero at infinite radius. For positive a and z the maximum is at b = L. Everything crossing the disk there is balanced by the exterior return through the same plane. This is an instantaneous flux statement. It says nothing yet about how the circulation changes.

## 05 | What viscosity does to the clock

Let D denote the material derivative in the meridional plane. Define Γ = r uθ = r² Q and η = ωθ/r. For smooth axisymmetric unforced flow the azimuthal momentum equation, its vorticity counterpart and the stream function relation give [2, 3]

$$
D\Gamma=\nu(\partial_{rr}-r^{-1}\partial_r+\partial_{zz})\Gamma .
$$

$$
DQ+2(u_r/r)Q=\nu\mathcal{L}Q,\quad D\eta=\nu\mathcal{L}\eta+\partial_z(Q^2).
$$

$$
\mathcal{L}=\partial_{rr}+3r^{-1}\partial_r+\partial_{zz},\qquad \eta=-\mathcal{L}(\psi/r^2).
$$

The z derivatives above hold r fixed. The first equation follows by multiplying the swirl momentum equation by r. Substituting r² Q gives the second. The radial centripetal term contributes the derivative of Q² after taking the azimuthal curl and dividing by r. The axis values are smooth limits. Diffusion can change a material ring's angular momentum.

### Test the return ring itself

At r = L and z = ±L/√2 both meridional velocities vanish. To hold the Gaussian field steady, the azimuthal force per unit mass there would have to be

$$
f_\theta=-\nu r\mathcal{L}Q=\frac{4\nu\Omega}{L}e^{-3/2}.
$$

Its circulation around that circle is nonzero when Ω is nonzero. A single-valued pressure has zero circulation and cannot supply this term. Letting the profile evolve is a different possibility.

### At the center

For instantaneous Q = W(s) and the meridional field of Section 04, the center is stationary. The operator on W is 4sW″ + 10W′. Hence the exact initial center rate is

$$
\boxed{\dot\Omega=2a W(0)+10\nu W'(0).}
$$

The derivative on W uses squared radius. A Gaussian spin initially grows in magnitude precisely when 2a > 10ν/L², provided the initial spin is nonzero.

## 06 | A limit on nested return profiles

### Proposition 1. No closed family with one angular shape

Allow arbitrary smooth radial profiles in the following representation. During a time interval require the stream function and swirl to keep this angular dependence.

$$
\psi=r^2 z a(\rho,t),\quad Q=W(\rho,t),\quad \eta=z b(\rho,t),\quad b=-a''-6a'/\rho .
$$

Here primes denote derivatives in ρ. Smoothness at zero and rapid decay suffice for the limits below. A superposition of concentric Gaussian layers of either sign still has this form. Their sizes and strengths can vary freely with time.

### Look for a missing angular term

At fixed s, the time derivative, diffusion and swirl source in the η equation are linear in z. Advection also produces a cubic term. Its coefficient is (3ab′ − a′b)/ρ, as derived in Section 07. No other term can remove it within this family. Write g = 3ab′ − a′b.

Define a boundary expression F. Differentiating it and substituting the equation for b yields the following exact identity.

$$
F=\rho^7(3ab+2(a')^2)+21\rho^6aa'.
$$

$$
\boxed{F'=11\rho^6(a')^2+\rho^7g.}
$$

If F tends to zero at both ends, g = 0 makes F nondecreasing with identical limits. Therefore F vanishes everywhere and a′ = 0. Decay then forces a = 0. A purely swirling solution over the interval also vanishes by Section 08.

### A quantitative test

For rapidly decreasing profiles, integrating gives a signed measure of the omitted angular term, even when g is nonzero.

$$
\int_0^\infty \rho^7 g\,d\rho=-11\int_0^\infty \rho^6(a')^2\,d\rho .
$$

> Merely adding more concentric radii with the same angular shape cannot remove this term. The fluid can evolve by changing its angular structure. That is exactly what this representation forbids.

## 07 | Following the highest angular power

### Theorem 2. A finite angular expansion cannot persist

Consider a smooth unforced axisymmetric solution on all of three-dimensional space throughout an open time interval. Assume finite kinetic energy and spatial decay of velocity and its first two derivatives at each time. Write ψ = r²P(s,z,t), Q = uθ/r. Suppose P and Q are polynomials in z at fixed s, with a common finite degree bound over all radii and times. Their coefficients are smooth in s and t down to s = 0. Then the flow is zero. The proof occupies Sections 07–10.

This theorem concerns a representation maintained for an interval. A single smooth finite-energy starting field can have exactly this form.

### Step 1. Keep the two z derivatives distinct

In the new variables the axial derivative at fixed r is ∂z + 2z∂s. Subscripts on P below hold the other new variable fixed. Differentiation of ψ gives

$$
u_r/r=-P_z-2zP_s,\quad u_z=2P+2(s-z^2)P_s.
$$

Set V equal to the spatial part of the meridional material derivative. Apply the chain rule to s and z. The terms involving P_s cancel in V s.

$$
V=[4zP-2(s-z^2)P_z]\partial_s+[2P+2(s-z^2)P_s]\partial_z .
$$

$$
\mathcal{L}=4s\partial_{ss}+10\partial_s+4z\partial_{sz}+\partial_{zz}.
$$

### Step 2. Count powers at fixed s

Let n and m be the highest degrees of P and Q realized anywhere in the interval, treating a missing polynomial separately. The time derivatives remain within these bounds. Diffusion cannot raise degree. The degree of η = −ℒP is at most n. Thus Vη reaches at most 2n + 1. The swirl source reaches 2m + 1 through the term 2z times the s derivative of Q².

At each positive radius the polynomial equality holds for all z strictly between −ρ and ρ. Hence corresponding coefficients agree. This uses the entire angular interval, far more information than three pins supply.

## 08 | A radial quantity with one sign

If P vanishes identically, the η equation requires Q² constant along each vertical line. Decay makes that constant zero for r > 0. Otherwise if m > n, the highest source coefficient forces the square of the top Q coefficient to be constant in s and hence zero by decay. This contradicts the choice of m.

Choose a time with P of degree n. Let a, c be the coefficients of z to power n in P, Q, evaluated at s = ρ². Take c = 0 if the swirl degree is lower. Let b be that coefficient in η. Ordinary primes below differentiate ρ. Put d = 2n + 5, an auxiliary dimension for the radial differential operator.

$$
b=-4s\,\partial_{ss}a-(10+4n)\partial_s a =-a''-\frac{d-1}{\rho}a' .
$$

The leading terms of V acting on b times z to power n have coefficient 2(n+2)a times the s derivative of b, minus 2nb times the s derivative of a. The swirl equation also has twice the radial speed divided by r multiplying Q. Equating coefficients at power 2n + 1 and converting s derivatives to radial derivatives gives

$$
(n+2)ab'-na'b=(c^2)',\qquad ac'-a'c=0 .
$$

### Why the coefficients decay

Set μ = z/ρ. The spherical radial velocity equals (2zP − (s−z²)P_z)/ρ. Its coefficient at power n + 1 in μ is (n+2)ρⁿa. Extract that coefficient at finitely many fixed angles by polynomial interpolation. Applying this to up to two radial derivatives gives decay of a, a′ and b. Likewise uθ divided by the sine of the polar angle gives top coefficient ρ to power n+1 times c. On the fixed angular band |μ| ≤ 1/2, equivalence of norms on polynomials gives

$$
\int_0^\infty \rho^{d-1}c^2\,d\rho<\infty,\qquad c\to0.
$$

### Differentiate and cancel the mixed terms

Substitute the equations for b and (c²)′. This identity is the key sign restriction.

$$
J=(n+2)ab-c^2+(n+1)(a')^2,\quad J'=-2(n+1)(d-1)(a')^2/\rho .
$$

## 09 | What if two layers cancel?

Let R be the supremum of radii where a is nonzero, possibly infinity. Beyond a finite R the equation for (c²)′ and decay give c = 0. Hence J tends to zero at R in either case. Its derivative in Section 08 forces J > 0 at every radius below R. Otherwise a′ would vanish throughout the remaining interval, contradicting decay or continuity at R and the definition of R.

### Step 3. Match across zeros

Every interior zero of a is simple, since J would otherwise be nonpositive there. At the origin smooth dependence on s gives a′(0) = 0, so a(0) cannot vanish. On each component with a nonzero the quotient c/a is a constant k. At a simple zero, continuity of c′ and nonvanishing of a′ make the constants on the two sides identical. Interior zeros cannot accumulate inside the interval. Thus c = k a everywhere.

Define h = b − k²a. The radial equations reduce to

$$
(n+2)ah'-na'h=0,\qquad h=D |a|^{n/(n+2)}
$$

on each nonzero component, with a constant D for that component. For n = 0 the derivative of h is zero off the simple zeros and therefore everywhere by continuity. Its limit at R forces h = 0.

For n > 0 and at least one interior zero, each component touches a simple zero. A nonzero D would give an unbounded derivative there, so each D vanishes. This explains why joining many oppositely oriented layers does not escape the argument.

### Step 4. Exclude the linear branch

On the branch h = 0 we have b = k²a. Regard a as a smooth radial function in dimension d. It solves −Δa = k²a globally, extending by zero beyond any finite R. For k = 0 radial smoothness at zero and decay imply a = 0 by integrating the radial equation. Otherwise c = k a puts a in the square-integrable class from Section 08.

The Fourier transform of a is then supported on the sphere of radius |k| by the differential equation, with Fourier variable measured in radians. A sphere has zero volume, so this square-integrable transform is zero. This contradicts the choice of an active top coefficient.

> Finite energy is essential here. A decaying radial wave with infinite energy can live on that Fourier sphere in the distributional sense.

## 10 | What if the profile never crosses zero?

It remains to treat a of one sign up to R. Write A = |a| and H = A to the power 1/(n+2). For radial derivatives in dimension d, the chain rule gives

$$
-\Delta_d H=\frac{H(J+c^2)}{(n+2)^2 A^2} \quad\Longrightarrow\quad -\Delta_d H>\frac{k^2}{(n+2)^2}H .
$$

### A finite outer radius

For finite R, fix a positive radius r₀ below R. Compare H to the radial harmonic function matching H at r₀ and zero at R. Since H is superharmonic, their difference has nonnegative minimum on the boundary and cannot be negative inside. Equivalently, integrate the radial inequality for the derivative weighted by radius to power d − 1.

$$
H(\rho)\geq H(r_0)\frac{\rho^{2-d}-R^{2-d}}{r_0^{2-d}-R^{2-d}} .
$$

Near R the right side is bounded below by a positive multiple of R − ρ. Then A is bounded below by a multiple of (R − ρ) to power n+2. A smooth profile identically zero outside R vanishes to every order there. Contradiction.

### An infinite outer radius

For k nonzero use the displayed inequality with H. For k = 0, Section 09 gives −ΔA = D A to the power n/(n+2), absorbing the fixed sign into D. At zero J is strictly positive and a′ vanishes, so D > 0. Since A is bounded and positive, this gives −ΔA ≥ λA for some positive λ.

Either way a positive radial function f must satisfy −Δf ≥ λ f. Write y = ρ to the power (d−1)/2 times f. Direct differentiation gives, for sufficiently large ρ,

$$
y''\leq\left(\frac{(d-1)(d-3)}{4\rho^2}-\lambda\right)y \leq-\frac{\lambda}{2}y .
$$

If y′ stayed nonnegative, y would stay above a positive constant and this inequality would force y′ negative. Once negative it keeps decreasing, forcing y through zero in finite distance. This final contradiction proves Theorem 2.

## 11 | Tests of the obstruction

### An exact exception when energy is infinite

Let k > 0, x = kρ and take P independent of the second coordinate z at fixed s. Set

$$
P=e^{-\nu k^2t}\frac{\sin x-x\cos x}{x^3},\qquad Q=kP .
$$

The radial quotient tends to 1/3 at zero. Substitution gives −Δ₅P = k²P. The meridional curl of the swirl equals k times the meridional velocity, and η = k²P. Thus curl u = k u, a Beltrami field. Incompressibility gives Δu = −k²u. The nonlinear acceleration is the gradient of half the squared speed and cancels the pressure gradient for p = −|u|²/2.

The flow decays spatially, yet its squared swirl integrated over shells behaves like a positive constant times cos²(kρ) along the tail, up to lower-order terms. Its energy diverges. This is a check on the use of finite energy in Section 09.

### Can the angular degree keep rising?

One can weaken the common time bound if each time has a finite degree valid at every radius. Suppose a velocity component stays nonzero at a fixed point for an open interval, as continuity ensures near a nonzero sample. Within a closed subinterval let Fₙ consist of times where both degrees everywhere are at most n. Each set is closed by continuity of the angular derivatives, and their countable union covers the subinterval.

The Baire category theorem gives one Fₙ with an open subinterval. Interpolation there supplies the smooth coefficients for positive s. Under the same smooth extension to s = 0, Theorem 2 applies and contradicts the nonzero velocity. This argument assumes that regularity of the coefficients on the subinterval. No claim here covers unrestricted radius-dependent truncations.

### Physical interpretation

The argument excludes exact persistence of the stated finite expansion in unbounded space. It does not prevent approximate models, motion of a vortex axis outside our fixed frame, periodic solutions or an infinite angular expansion.

> These constraints came from the highest angular equations. A flow that leaves the assumed family can remain completely smooth.

## 12 | Two flows the pins cannot distinguish

### Theorem 3. Equal shells, opposite rates

Choose any finite set of positive sampling radii Rⱼ. There are two smooth rapidly decreasing divergence-free initial fields in the whole space with identical velocity and gradient on every sampled sphere and at the origin, and equal kinetic energy and enstrophy. Under the unforced equation their initial center spin rates are +1 and −1 in the units below.

### Step 1. Place a perturbation between the samples

Set a = 1/2, L = 1 and ν = 1/10. Use the common return field of Section 04. Only the swirl changes. Put

$$
B(s)=s\prod_j (1-s/R_j^2)^2,\quad D(s)=B(s)(1+fs+gs^2)e^{-3s}.
$$

$$
W_{\pm}(s)=e^{-s}\pm D(s),\qquad u_{\theta,\pm}=r W_{\pm}(s).
$$

Each double root kills both D and D′. The perturbation in Cartesian velocity is D times (−y,x,0) with either sign, so its first derivatives vanish on all the spheres. It is cubic to leading order at the center. There is no change of divergence. The two fields have the same center gradient, so every aligned derivative measurement in Paper I agrees as well.

### Step 2. Read the change in spin

At zero, D vanishes but D′ = 1. Consequently W′ is 0 for plus and −2 for minus. Section 05 gives the initial rates, independently of f and g.

$$
\boxed{\dot{\Omega}_{+}(0)=1+0=1,\qquad \dot{\Omega}_{-}(0)=1-2=-1.}
$$

For a direct check, the axial curl divided by two equals W + r²W′. Its center Laplacian is 10W′(0). Both flows stretch the center vortex at the same rate. They differ in diffusion. Standard local smooth evolution for these data suffices [4].

> The two initial velocity fields are distinct away from the samples. This construction establishes ambiguity of finite observations. It is fully compatible with uniqueness for a specified smooth initial field.

## 13 | Matching two global measurements

### Step 3. Remove the energy cross term

Let U be the common base flow and V the difference from the base for the plus initial condition. The difference of the two squared norms is four times the inner product of U and V. The meridional velocity is perpendicular to the swirl. Integrating the remaining factor r² over angles gives

$$
\int U\cdot V\,dx=\frac{4\pi}{3}\int_0^\infty s^{3/2}e^{-s} D(s)\,ds .
$$

For enstrophy, integrate by parts using zero divergence and rapid decay. The cross term is the inner product of −ΔU and V. The vector Laplacian of the base swirl contributes a multiplier 4s − 10, and the meridional Laplacian has no swirl component. It therefore suffices to cancel the same moment and the moment with one extra power of s.

### Step 4. Solve for the two coefficients

Use the positive weight below. Its isolated zeros have no effect on the strict moment inequality.

$$
m_j=\int_0^\infty s^{3/2+j} B(s)e^{-4s}\,ds,\qquad m_0+fm_1+gm_2=m_1+fm_2+gm_3=0 .
$$

The determinant m₁m₃ − m₂² is strictly positive by Cauchy–Schwarz applied to the square roots of s and s³ in this weight. Equality would require their ratio to be constant almost everywhere. Thus a unique pair f,g exists. This completes the proof of Theorem 3.

For radii 1 and 21/25, gamma integral recurrence gives exact rational coefficients.

$$
f=-\frac{222867752118994416}{206833077323150545},\qquad g=\frac{50557812962716608}{206833077323150545}.
$$

The algebra check also covers radii 1 and 0.78 and a three-radius example. The proof works for any finite choice. Placing another finite shell changes which perturbation is invisible. Measurements accumulating at zero, together with enough accuracy to recover curvature, pose a different inverse problem.

## 14 | Watch the predictions separate

We tested a periodic version of Theorem 3. First sum translated copies of each vector field on the box of side 2π. Generate its truncated Fourier series analytically by differentiating the Gaussian transform. Use no external force. Sample at both ends of all three pins at radii 1 and 0.84. These twelve endpoints are fixed in space.

<!-- figure:split -->

### Distinguish three sources of error

On a 90³ grid the initial maximum velocity difference at the twelve endpoints was below 2 × 10⁻¹⁶. Both center spins were 1 within rounding. Their computed rates differed from +1 and −1 by less than 4 × 10⁻¹⁴. By time 0.04 the center spins differed by 0.05169, with a maximum endpoint difference of 0.000306.

The image sum changes the whole-space moments. The residual differences in box-mean energy and enstrophy were about 4.4 × 10⁻¹¹ and 2.2 × 10⁻⁹ in magnitude. In an additional initial control we fitted the two moments directly on the discrete grid. Both differences fell below 4 × 10⁻¹⁸ while the spin rates retained opposite signs.

Going from 72³ to 90³ changed the final spins by less than 8 × 10⁻⁸ at equal time step. Halving the time step at 72³ changed them by less than 2 × 10⁻⁸. These are measured differences between approximations. They provide no certified error bound.

> The analytic equality holds in the whole space. The box isolates a short evolution, with separate checks for periodization, Fourier truncation and time stepping. No conclusion depends on treating tiny numerical differences as exact zeros.

## 15 | Nested toroids under free evolution

### Two initial layers

In the second simulation sum two return profiles from Section 04 with a = 0.5 each, L = √2 times width, and widths 0.90 and 0.90q. Take q = 0.78 or 0.84. Use outer and inner spin coefficients 0.75 and ±1. Periodize as before. Central inversion and quarter-turn symmetry in the box preserve a stationary center and an axial center curl.

Changing only the inner sign changes the energy. In a separate control match the original swirl energy by multiplying both opposed coefficients by one gain, calculated from their Fourier inner products. At q = 0.78 it is about 3.91226. Another control matches enstrophy instead. Neither fixes the initial spin.

### Evolution method

Form ω by spectral curl. With P the Fourier projection perpendicular to each nonzero wave number, use

$$
\partial_t u=P_K P(u\times\omega)+\nu\Delta u,\qquad K=\left\lfloor (N-1)/3\right\rfloor .
$$

The mean is zero. Each component of the retained wave vector is at most K in magnitude, so 3K < N rules out aliases from quadratic products reaching retained modes. Each time step uses classical fourth-order Runge–Kutta. For the main trial N = 72, K = 23 and 36 steps reach time 0.6.

### Internal checks

Compute kinetic energy and enstrophy as half the respective box means of squared speed and squared curl. Independently contract the strain against vorticity in physical space. Check incompressibility, the instantaneous energy identity and the enstrophy equation against the solver derivative. Compare Fourier coefficients to direct spatial image sums.

The two series contain 28 nested-flow integrations and 11 matched-profile integrations, plus two instantaneous controls. The data contain 112 and 35 observations respectively. All runs use dimensionless variables.

> No shape, return circuit or axis evolution is imposed after initialization. The solver retains Fourier modes in all three dimensions. The periodically repeated velocity field is outside the whole-space setting of Theorem 2.

## 16 | A faster center in a quieter box

At viscosity 0.04 with the two layers rotating together and q = 0.78, central spin rose from 1.75 to 2.5650 by time 0.6. Mean enstrophy fell from 0.08271 to 0.06275 over that interval. The initial whole-box stretching term was negative even while the central spin was increasing.

<!-- figure:run -->

### Why did the center start slowing down?

At the final observation the center still had positive axial strain, about 0.51744. Its contribution to the spin rate was +1.327, while diffusion contributed −1.471. The projected rate was −0.144. The two contributions can be separated because the center is fixed and its vorticity remains axial. The projected nonlinear term also has a truncation defect, recorded for each run.

At viscosity 0.01 the final spin was 3.2603 and still increasing. At 0.08 it was 1.9440 and decreasing. Changing the inner scale to 0.84 at viscosity 0.04 gave 2.6323.

### Reverse the motion

Reversing both swirls gave −2.5650. Reversing only the inner swirl gave −0.2662. Matching energy in the latter configuration gave −1.0226. Matching enstrophy instead gave −1.1068. Reversing the meridional circulation while retaining the original swirls gave +0.4726.

The center spin changed by less than 0.00085 from grid 48³ to 72³ across the twelve main settings. These tests distinguish several mechanisms over a short interval. They cannot select an optimal geometric ratio, predict a singularity or establish indefinite stability.

## 17 | Can shrinking scales accumulate?

### Proposition 4. A conditional bound for a recursive stack

Let 0 < q < 1 and Lⱼ = L₀ qʲ for nonnegative integer j. Consider a sum of velocity profiles, possibly with different centers, rotations and signs. Suppose each obeys the pointwise envelope below for one uniform C.

$$
|u_j(x)|\leq\frac{C|\gamma_j|}{L_j}\min\left(1,\frac{L_j^2}{|x-x_j|^2}\right).
$$

The constant γⱼ has circulation units. The velocity scale 1/L corresponds to angular velocity of order 1/L² at radius L. For bounded-shape rescaled profiles, squared velocity norm scales like γ²L, while the cubed L³ norm scales like |γ|³. Energy alone therefore misses a critical distinction.

### Proof for arbitrarily placed centers

For a finite sum, bound its speed by the sum of the positive envelopes. Expand the cube. The integral of each triple product is largest when the centers coincide. To see this, write each factor as an integral of indicators of its superlevel balls. A triple intersection is bounded by the smallest ball's volume, attained for common centers.

Now use concentric radii Lₖ for all integer k, extending the coefficients by zero for negative indices. On the annulus Lₖ₊₁ < ρ ≤ Lₖ, radius times the j-th envelope is bounded by C |γⱼ| times q to power |k−j| divided by q. Integrating the cube uses 4π times the logarithmic width of the annulus. The triangle inequality on sequences bounds convolution by the sum of its geometric weights. Thus

$$
\boxed{\|u\|_3\leq (4\pi\log(1/q))^{1/3}\frac{C(1+q)}{q(1-q)} \left(\sum_j|\gamma_j|^3\right)^{1/3}.}
$$

The bound on tails extends it to an infinite cube-summable stack. For an actual classical unforced whole-space solution with a uniformly bounded L³ remainder, uniform control of this sum up to a proposed breakdown time would invoke the critical regularity criterion [5]. There is no derivation here of such a decomposition or budget from arbitrary initial data.

## 18 | What alternating signs can hide

### Proposition 5. A two-sided bound for concentric Gaussian swirls

Take N smooth initial layers about one axis, each with only azimuthal velocity. Put Lⱼ = qʲ, j = 0 through N−1. Write h = −log q and x = −log ρ. Use real signed strengths γⱼ.

$$
u_\theta=r W(\rho^2),\qquad W(s)=\sum_j \gamma_j L_j^{-2}\exp(-s/L_j^2).
$$

Spherical integration gives a particularly simple representation. At log radius x let F = ρ²W. Write K for the contribution from unit scale.

$$
F(x)=\sum_j\gamma_j K(x-jh),\qquad K(x)=e^{-2x}\exp(-e^{-2x}).
$$

$$
\|u\|_3^3=\frac{3\pi^2}{4}\int_{\mathbb{R}}|F(x)|^3\,dx .
$$

The angular factor comes from integrating the fourth power of sine over polar angle and then integrating azimuth. Section 17 bounds this integral above by a constant times the sum of cubed absolute strengths. Here a reverse bound also holds, with a constant depending on q.

### Recover a coefficient by a smooth frequency window

Use Fourier convention exp(−iξx). Substituting t = exp(−2x) gives the following transform. Euler's gamma function has no zeros on this line [8, 9].

$$
\widehat K(\xi)=\frac{1}{2}\Gamma(1+i\xi/2).
$$

Choose a real even smooth compactly supported window χ whose translates by multiples of 2π/h sum to one. For example, divide an even nonnegative bump positive on the closed central period by its periodic sum. Define a rapidly decreasing test function G by

$$
\overline{\widehat G(\xi)}=h\chi(\xi)/\widehat K(\xi).
$$

By Plancherel the inner product of K shifted by jh and G shifted by kh equals the integral of the corresponding exponential against hχ divided by 2π. Folding the translates onto one period makes it one for j = k and zero otherwise.

## 19 | A false plateau in the nested layers

Thus each coefficient γⱼ is the inner product of F with G shifted by jh. Weighted Hölder bounds the cube of this inner product by the squared L¹ norm of G times the integral of |F|³ against the shifted |G|. Sum over j. The shifted absolute values have bounded sum by rapid decay.

$$
\sum_j|\gamma_j|^3\leq\|G\|_1^2 \left(\sup_x\sum_{j\in\mathbb{Z}}|G(x-jh)|\right)\|F\|_3^3.
$$

This proves the reverse bound for every finite stack with constants independent of its length. In particular, any choice of unit signs forces the cubed critical norm to grow at least linearly in the number of layers eventually. The kinetic energies can still be bounded uniformly because the L² norms are bounded by a multiple of the square roots of the scales, a summable series.

<!-- figure:layers -->

### Why can alternating spin look almost constant?

At q = 0.84 the alternating series gave 0.0707232 at 32 layers and 0.0707281 at 128 layers for the cubed L³ norm. All-positive layers gave 793.17 and 3715.17 respectively. The two-sided theorem rules out an indefinitely flat alternating sequence. The constant in the lower bound can be very small.

For alternating signs a frequency at π/h undoes the sign of each translation. The magnitude of the single-layer Fourier factor there is about 0.00000269 at q = 0.84, compared with 0.0537 at q = 0.50. The gamma identity used here is given in [9]. Cancellation across nearby layers can obscure the surviving variation.

> Each point describes initial data at a different depth. Increasing the layer count is not advancing a solution in time. The estimate makes no prediction about whether an evolving fluid will produce those layers.

## 20 | Which way does energy move?

A spatial layer is different from a band of Fourier modes. The former describes where we put the initial velocity. The latter allows us to measure nonlinear transfer during evolution without requiring that the original layers remain identifiable.

### Separate transfer from viscous loss

At each checkpoint compute the projected nonlinearity N from the retained velocity. For a wave number cutoff K, sum the real parts of the inner products of each mode with its nonlinear rate. Use a minus sign so that positive flux is toward finer scales.

$$
\Pi(K)=-\sum_{|k|\leq K}\mathrm{Re}\left(\overline{\widehat u_k}\cdot \widehat N_k\right).
$$

$$
\frac{dE_{\leq K}}{dt}=-\Pi(K)-\nu\sum_{|k|\leq K}|k|^2|\widehat u_k|^2 .
$$

Initially, at cutoff 4, the co-rotating pair has flux −0.00017535. The energy-matched opposed pair has +0.00007707. At cutoff 2 both are negative. In the opposed case the band above 2 through 4 exports energy simultaneously to coarser and finer modes. Its net nonlinear gain is the difference Π(2) − Π(4), about −0.0008264.

<!-- figure:flux -->

By time 0.6 both fluxes in the co-rotating case have changed sign. The opposed case still transfers in both directions from that band. Reversing meridional circulation alone reverses every initial flux in this test. These comparisons concern rates, not fluid parcels crossing a particular ring.

The additional audit records six bands, four times, three configurations and two grids. Differences between 48³ and 72³ fluxes at cutoffs 1, 2 and 4 were below 1.25 × 10⁻¹⁰. Summing all bands returns zero nonlinear energy transfer to within 5 × 10⁻¹⁹.

## 21 | What remains to be proved

### Two routes and their limits

The unforced whole-space enstrophy identity for sufficiently smooth decaying flow uses the symmetric part S of the velocity gradient.

$$
\frac12\frac{d}{dt}\|\omega\|_2^2 =\int\omega^\top S\omega\,dx-\nu\|\nabla\omega\|_2^2 .
$$

If the positive part of the axial strain along vorticity has a spatial supremum integrable in time, this identity and Grönwall bound enstrophy. Take that strain as zero where vorticity vanishes. Establishing a uniform estimate on the needed integral remains a problem. The pins of Paper I measure a local quantity after alignment. They do not give the required supremum across space and time.

Alternatively, Section 17 gives a sufficient bound for a prescribed class of decompositions. Coefficients γⱼ = (1+j) to power −p have finite cubic sum for p > 1/3. Equal nonzero coefficients fail the test, even though the individual energy scales form a convergent geometric series. Failure of a sufficient test supplies no singular solution.

### What the computer checked

• Spin.lean checks pointwise momentum, the pressure gradient, the material invariant, singular rates, periodicity and the whole-space energy obstruction.

• Return.lean checks the transport coefficients, radial algebra, the degree-one boundary derivative and its monotonicity implication with explicit endpoint hypotheses.

• Twins.lean checks sample and slope algebra, the rate split, moment-system solvability and polarization. The initial-value interpretation and integrals are paper arguments.

The three new modules contribute 33 statements alongside the 31 from Paper I. The angular theorem in its full generality, the recursive estimate and the simulations have distinct evidence. No Lean result asserts a global Navier–Stokes theorem.

> A useful next experiment would separate angular modes at fixed spatial scale and measure transfer between those modes. The return-flow obstruction identifies an error a reduced model must allow. It cannot tell us whether that error grows without bound.

## 22 | Sources and reproducibility

[1] Charles L. Fefferman. Existence and Smoothness of the Navier-Stokes Equation. Official alternatives A through D, including data, decay, energy and forcing requirements. <https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf>

[2] Thomas Y. Hou and Congming Li. Dynamic stability of the three-dimensional axisymmetric Navier-Stokes equations with swirl. Axisymmetric stream function and rescaled variables. <https://arxiv.org/abs/math/0608295>

[3] Zhen Lei and Qi S. Zhang. Criticality of the Axially Symmetric Navier-Stokes Equations. The swirl maximum principle and scale-sensitive regularity conditions. <https://arxiv.org/abs/1505.02628>

[4] Terence Tao. Localisation and compactness properties of the Navier-Stokes global regularity problem. Local theory and distinctions between classes of data and solutions. <https://arxiv.org/abs/1108.1165>

[5] Terence Tao. Quantitative bounds for critically bounded solutions to the Navier-Stokes equations. Critical L³ regularity of Escauriaza, Seregin and Šverák and quantitative refinements. <https://arxiv.org/abs/1908.04958>

[6] OpenAI. Finite Time Blowup for Navier-Stokes. Theorem 1.1 and Section 2 describe a separate construction with smooth forcing. That mechanism and its residual corrections are outside the unforced study here. <https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf>

[7] Project repository. Paper I, interactive views, formal statements, exact algebra checks, numerical methods, parameters, CSV records and replay commands. <https://github.com/pzychozen/navier-stokes-three-pins>

[8] NIST Digital Library of Mathematical Functions. Section 5.2. Integral definition and absence of zeros for the gamma function. <https://dlmf.nist.gov/5.2>

[9] NIST Digital Library of Mathematical Functions. Equation 5.4.3. Magnitude of the gamma function on the imaginary axis, used with the recurrence Γ(1+z) = z Γ(z). <https://dlmf.nist.gov/5.4.E3>

### Attribution

Hilmir proposed spinning, resizing and the outer return path within the Tri-Octagon geometry. Codex developed this analysis, verification and software under that direction, building on a local reconstruction investigated with ChatGPT. The analytic propositions are offered for independent scrutiny. No claim of priority or external peer review is made.
