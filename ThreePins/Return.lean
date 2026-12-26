module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
The radial obstruction in Paper II. For ψ = r² z a(ρ) and swirl r W(ρ),
the top angular equation forces 3 a b' − a' b = 0, where
b = −a'' − 6 a'/ρ. Here ρ is spherical radius. The PDE reduction is
on paper. This file proves the subsequent calculus implication with
explicit boundary limits, plus the coefficient identities for general degree.
-/
@[expose] public section
namespace ThreePins.ReturnFlow
open Filter Set Topology
noncomputable section

/-- u_r/r and u_z after changing independent variables to s = r² + z², z. -/
theorem advect_radius (s z p ps pz : ℝ) :
    2*(s-z^2)*(-(pz + 2*z*ps)) + 2*z*(2*p+2*(s-z^2)*ps)
    = 4*z*p-2*(s-z^2)*pz := by ring

/-- Coefficient of z^(2n+1) in v · ∇η, using s derivatives. -/
theorem transport_top (n a da b db : ℝ) :
    (4*a+2*n*a)*db-2*da*n*b = 2*((n+2)*a*db-n*da*b) := by ring

/-- Coefficient in the angular-speed equation, including twice u_r/r. -/
theorem swirl_top (n m a da c dc : ℝ) :
    (4*a+2*n*a)*dc-2*da*m*c-4*da*c = 2*((n+2)*a*dc-(m+2)*da*c) := by ring

/-- Radial derivative of J for general degree, multiplied by ρ. -/
theorem radial_identity (n x a v w b db c dc : ℝ)
    (lap : x*w + (2*n+4)*v = -x*b)
    (balance : (n+2)*a*db-n*v*b = 2*c*dc) :
    x*((n+2)*(v*b+a*db)-2*c*dc+2*(n+1)*v*w)
      = -2*(n+1)*(2*n+4)*v^2 := by
  linear_combination 2*(n+1)*v*lap + x*balance

/-- Boundary expression for the degree-one radial return. v = a'. -/
def boundary (a v b : ℝ → ℝ) (x : ℝ) : ℝ :=
  x^7 * (3*a x*b x + 2*v x^2) + 21*x^6*a x*v x

/-- The signed residual survives even without assuming angular closure. -/
theorem boundary_derivative {a v b : ℝ → ℝ} {x w db : ℝ}
    (ha : HasDerivAt a (v x) x) (hv : HasDerivAt v w x) (hb : HasDerivAt b db x)
    (lap : x*w + 6*v x = -x*b x) :
    HasDerivAt (boundary a v b)
      (11*x^6*v x^2 + x^7*(3*a x*db-v x*b x)) x := by
  have hx := hasDerivAt_id' x
  have h := (((hx.pow 7).mul (((ha.const_mul 3).mul hb).add
    ((hv.pow 2).const_mul 2))).add (((((hx.pow 6).const_mul 21).mul ha).mul hv)))
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
    norm_num
    linear_combination -(4*x^6*v x+21*x^5*a x)*lap

/-- Monotonicity and equal limiting values leave no positive derivative. -/
theorem flat_from_limits {f g : ℝ → ℝ}
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hInf : Tendsto f atTop (𝓝 0))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ g x) :
    ∀ x : ℝ, 0 < x → g x = 0 := by
  have mono : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact hp x (interior_subset hx)
  have zero : ∀ x : ℝ, 0 < x → f x = 0 := by
    intro x hx
    apply le_antisymm
    · apply ge_of_tendsto hInf
      filter_upwards [eventually_gt_atTop x] with y hy
      exact mono hx (lt_trans hx hy) hy.le
    · apply le_of_tendsto h0
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hx).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))] with y hy hlt
      exact mono hy hx hlt.le
  intro x hx
  apply (hd x hx).unique
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact zero y hy

/-- A nonconstant profile cannot close the degree-one angular equation. -/
theorem obstruction {a v b w db : ℝ → ℝ}
    (ha : ∀ x : ℝ, 0 < x → HasDerivAt a (v x) x)
    (hv : ∀ x : ℝ, 0 < x → HasDerivAt v (w x) x)
    (hb : ∀ x : ℝ, 0 < x → HasDerivAt b (db x) x)
    (lap : ∀ x : ℝ, 0 < x → x*w x + 6*v x = -x*b x)
    (h0 : Tendsto (boundary a v b) (𝓝[>] 0) (𝓝 0))
    (hInf : Tendsto (boundary a v b) atTop (𝓝 0))
    (balance : ∀ x : ℝ, 0 < x → 3*a x*db x-v x*b x = 0) :
    ∀ x : ℝ, 0 < x → v x = 0 := by
  have h : ∀ x : ℝ, 0 < x → HasDerivAt (boundary a v b) (11*x^6*v x^2) x := by
    intro x hx
    have H := boundary_derivative (ha x hx) (hv x hx) (hb x hx) (lap x hx)
    simpa only [balance x hx, mul_zero, add_zero] using H
  intro x hx
  have he := flat_from_limits (g := fun y => 11*y^6*v y^2)
    h0 hInf h (fun y hy => by positivity) x hx
  by_contra hne
  exact (ne_of_gt (show 0 < 11*x^6*v x^2 by positivity)) he

end
end ThreePins.ReturnFlow
