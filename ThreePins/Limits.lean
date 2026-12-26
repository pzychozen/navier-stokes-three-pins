module

public import ThreePins.Gradient
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Group.Order

/-!
# From finite line samples to the local gradient

All limits are at a single spatial point. The sample radius is positive.
The direction is encoded in the sign of the displacement.
-/

@[expose] public section

namespace ThreePins

noncomputable section

open Filter Topology

/-- Positive displacement divided by its positive length. -/
theorem positive_side {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun h => (f h - f 0) / h) (𝓝[>] 0) (𝓝 d) := by
  simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using hf.tendsto_slope_zero_right

/-- Negative displacement divided by the signed step. -/
theorem negative_side {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun h => (f (-h) - f 0) / (-h)) (𝓝[>] 0) (𝓝 d) := by
  have ht : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa only [neg_zero] using tendsto_neg_nhdsGT (a := (0 : ℝ))
  simpa only [Function.comp_def, zero_add, smul_eq_mul, inv_mul_eq_div] using
    hf.tendsto_slope_zero_left.comp ht

/-- Dividing the negative-side increment by a positive length changes its sign. -/
theorem negative_displacement {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun h => (f (-h) - f 0) / h) (𝓝[>] 0) (𝓝 (-d)) := by
  simpa only [div_neg, neg_neg] using (negative_side hf).neg

def centered (f : ℝ → ℝ) (h : ℝ) : ℝ := (f h - f (-h)) / (2 * h)

theorem centered_limit {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (centered f) (𝓝[>] 0) (𝓝 d) := by
  have h := ((positive_side hf).sub (negative_displacement hf)).div_const 2
  rw [show (d - -d) / 2 = d by ring] at h
  apply h.congr'
  filter_upwards with r
  unfold centered
  ring

def basis : Fin 3 → Vec :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

def gradient (L : Vec →L[ℝ] Vec) : Grad := fun i j => L (basis j) i

theorem pin_action (L : Vec →L[ℝ] Vec) (k : Fin 3) (i : Fin 3) :
    L (pin k) i = readings (gradient L) k i := by
  have e : pin k = pin k 0 • basis 0 + pin k 1 • basis 1 := by
    funext j
    fin_cases k <;> fin_cases j <;> simp [basis, pin]
  conv => lhs; rw [e, map_add, map_smul, map_smul]
  simp only [readings, gradient, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Each of the six spatial samples is a vector. -/
def measurements (u : Vec → Vec) (x : Vec) (h : ℝ) : Fin 3 → Vec :=
  fun k i => centered (fun t => u (x + t • pin k) i) h

theorem measurements_limit {u : Vec → Vec} {x : Vec} {L : Vec →L[ℝ] Vec}
    (hu : HasFDerivAt u L x) :
    Tendsto (measurements u x) (𝓝[>] 0) (𝓝 (readings (gradient L))) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro i
  have h : HasDerivAt (fun t : ℝ => u (x + t • pin k)) (L (pin k)) 0 :=
    hu.hasLineDerivAt (pin k)
  rw [← pin_action]
  exact centered_limit (hasDerivAt_pi.mp h i)

theorem transverse_limit {u : Vec → Vec} {x : Vec} {L : Vec →L[ℝ] Vec}
    (hu : HasFDerivAt u L x) :
    Tendsto (fun h => transverse (measurements u x h)) (𝓝[>] 0)
      (𝓝 (project (gradient L))) := by
  have hc : Continuous transverse := by unfold transverse; fun_prop
  rw [← frame_recovery]
  exact (hc.tendsto _).comp (measurements_limit hu)

/-- The local, incompressible, aligned gradient is the limit of the estimator. -/
theorem gradient_limit {u : Vec → Vec} {x : Vec} {L : Vec →L[ℝ] Vec}
    (hu : HasFDerivAt u L x) (h : trace (gradient L) = 0) (hc : Aligned (gradient L)) :
    Tendsto (fun r => complete (transverse (measurements u x r))) (𝓝[>] 0)
      (𝓝 (gradient L)) := by
  have ct : Continuous complete := by unfold complete trace; fun_prop
  have hl := transverse_limit hu
  rw [← frame_recovery] at hl
  have hlim := (ct.tendsto _).comp hl
  rw [reconstruct _ h hc] at hlim
  exact hlim

/-! ## Two radii

The next estimates are conditional on bounds for the remainder at the
sample points. They do not require the limit theorems above.
-/

/-- A symmetric sample rejects the even part of a local model. -/
theorem centered_remainder (f : ℝ → ℝ) (h b d E : ℝ) (hp : 0 < h)
    (right : |f h - (b + h*d)| ≤ E)
    (left : |f (-h) - (b - h*d)| ≤ E) :
    |centered f h - d| ≤ E / h := by
  have e : centered f h - d =
      ((f h - (b + h*d)) - (f (-h) - (b - h*d))) / (2*h) := by
    unfold centered
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) hp)]
  calc
    _ ≤ (E + E) / (2*h) :=
      div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add right left)) (by positivity)
    _ = E / h := by field_simp; ring

/-- The same linear combination is applied to each measured component. -/
def extrapolate (r large small : ℝ) : ℝ :=
  (small - r^2 * large) / (1-r^2)

theorem two_scale_cancellation (r h d k largeError smallError : ℝ)
    (hr : 0 < r) (hl : r < 1) :
    extrapolate r (d + k*h^2 + largeError) (d + k*(r*h)^2 + smallError) =
      d + (smallError - r^2 * largeError) / (1-r^2) := by
  have hd : 0 < 1 - r^2 := by nlinarith
  unfold extrapolate
  field_simp
  ring

/-- Any centered estimates with a common quadratic coefficient and
fourth-order remainder constant C obey this extrapolation bound. -/
theorem two_scale_bound (r h d k C large small : ℝ) (hr : 0 < r) (hl : r < 1)
    (outer : |large - (d + k*h^2)| ≤ C*h^4)
    (inner : |small - (d + k*(r*h)^2)| ≤ C*(r*h)^4) :
    |extrapolate r large small - d| ≤ C*h^4 * (r^4 + r^2) / (1-r^2) := by
  have hd : 0 < 1 - r^2 := by nlinarith
  have e := two_scale_cancellation r h d k (large - (d + k*h^2))
    (small - (d + k*(r*h)^2)) hr hl
  rw [add_sub_cancel, add_sub_cancel] at e
  rw [e, add_sub_cancel_left, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ |small - (d + k*(r*h)^2)| + |r^2 * (large - (d + k*h^2))| := abs_sub _ _
    _ ≤ C*(r*h)^4 + r^2 * (C*h^4) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact add_le_add inner (mul_le_mul_of_nonneg_left outer (sq_nonneg r))
    _ = _ := by ring

/-- Pointwise Taylor bound of degree four, at an individual signed displacement.
The coefficients absorb the factorials of orders one through four. -/
def TaylorSample (f : ℝ → ℝ) (a d b k c M t : ℝ) : Prop :=
  |f t - (a + d*t + b*t^2 + k*t^3 + c*t^4)| ≤ M / 120 * |t|^5

theorem centered_taylor_bound {f : ℝ → ℝ} {a d b k c M h : ℝ}
    (hp : 0 < h)
    (hpPos : TaylorSample f a d b k c M h)
    (hpNeg : TaylorSample f a d b k c M (-h)) :
    |centered f h - (d + k*h^2)| ≤ M / 120 * h^4 := by
  unfold TaylorSample at hpPos hpNeg
  rw [abs_of_pos hp] at hpPos
  rw [abs_neg, abs_of_pos hp] at hpNeg
  have ht := centered_remainder f h (a + b*h^2 + c*h^4) (d + k*h^2)
    (M / 120 * h^5) hp
  rw [show M / 120 * h^5 / h = M / 120 * h^4 by field_simp] at ht
  apply ht
  · rw [show a + b*h^2 + c*h^4 + h*(d + k*h^2) =
        a + d*h + b*h^2 + k*h^3 + c*h^4 by ring]
    exact hpPos
  · rw [show a + b*h^2 + c*h^4 - h*(d + k*h^2) =
        a + d*(-h) + b*(-h)^2 + k*(-h)^3 + c*(-h)^4 by ring]
    exact hpNeg

/-- The pointwise Taylor hypotheses imply the desired fourth-order bound
for one component along one pin. -/
theorem extrapolated_taylor_bound {f : ℝ → ℝ} {a d b k c M h r : ℝ}
    (hp : 0 < h) (hr : 0 < r) (hl : r < 1)
    (hoPos : TaylorSample f a d b k c M h)
    (hoNeg : TaylorSample f a d b k c M (-h))
    (hiPos : TaylorSample f a d b k c M (r*h))
    (hiNeg : TaylorSample f a d b k c M (-(r*h))) :
    |extrapolate r (centered f h) (centered f (r*h)) - d| ≤
      M / 120 * h^4 * (r^4 + r^2) / (1-r^2) :=
  two_scale_bound r h d k (M/120) _ _ hr hl
    (centered_taylor_bound hp hoPos hoNeg)
    (centered_taylor_bound (mul_pos hr hp) hiPos hiNeg)

end
end ThreePins
