module

public import ThreePins.Spin
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One Gaussian image of a periodic heat shear

The constants are for a kernel normalized to mean one after summation over
periods of length 2π. This file treats individual images only. No derivative
is commuted with an infinite sum.
-/

@[expose] public section

namespace ThreePins.TiltHeat

noncomputable section

open Real ThreePins.Spin

def kernel (a x : ℝ) := Real.sqrt π / Real.sqrt a * Real.exp (-(x^2)/(4*a))

def slopeZ (a x : ℝ) := -x / (2*a) * kernel a x

def curvature (a x : ℝ) := (x^2/(4*a^2) - 1/(2*a)) * kernel a x

theorem kernel_dz (a x : ℝ) :
    HasDerivAt (kernel a) (slopeZ a x) x := by
  have h := (((hasDerivAt_id' x).pow 2).neg.div_const (4*a)).exp
  unfold slopeZ kernel
  convert h.const_mul (Real.sqrt π / Real.sqrt a) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

theorem kernel_dzz {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (slopeZ a) (curvature a x) x := by
  have h := ((hasDerivAt_id' x).neg.div_const (2*a)).mul (kernel_dz a x)
  unfold curvature slopeZ
  convert h using 1
  simp only [Pi.neg_apply, slopeZ]
  field_simp
  ring

theorem kernel_da {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun b => kernel b x) (curvature a x) a := by
  have h := hasDerivAt_id' a
  have hp := Real.sqrt_pos_of_pos ha
  have u := (Real.hasDerivAt_sqrt ha.ne').inv hp.ne'
  have v := (h.const_mul 4).inv (by positivity)
  have hh := (u.const_mul (Real.sqrt π)).mul (v.const_mul (-(x^2))).exp
  simp only [Pi.mul_def, Pi.inv_def, ← div_eq_mul_inv] at hh
  unfold curvature kernel
  convert hh using 1
  field_simp
  ring_nf
  rw [Real.sq_sqrt ha.le]; ring

theorem heat_identity {a : ℝ} (ha : 0 < a) (x : ℝ) :
    deriv (fun b => kernel b x) a = deriv (deriv (kernel a)) x := by
  have h : deriv (kernel a) = slopeZ a := funext fun z => (kernel_dz a z).deriv
  rw [h, (kernel_da ha x).deriv, (kernel_dzz ha x).deriv]

theorem exp_first (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have hu := Real.add_one_le_exp u
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem exp_second {u : ℝ} (hu : 0 ≤ u) : u^2 * Real.exp (-u) ≤ 4 := by
  have h := exp_first (u/2)
  have h0 : 0 ≤ u/2 * Real.exp (-(u/2)) := by positivity
  rw [show -u = -(u/2) + -(u/2) by ring, Real.exp_add]
  nlinarith [pow_le_pow_left₀ h0 h 2]

theorem kernel_bound {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    |kernel a x| ≤ 4 * Real.sqrt π * Real.sqrt a / |x|^2 := by
  have h := exp_first (x^2/(4*a))
  rw [← neg_div] at h
  have hs := Real.sqrt_pos_of_pos ha
  unfold kernel
  rw [abs_of_pos (by positivity), sq_abs, le_div_iff₀ (sq_pos_of_ne_zero hx)]
  field_simp at h ⊢
  nlinarith only [h, Real.sq_sqrt ha.le]

theorem slope_bound {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    |deriv (kernel a) x| ≤ 32 * Real.sqrt π * Real.sqrt a / |x|^3 := by
  have h := exp_second (show 0 ≤ x^2/(4*a) by positivity)
  rw [← neg_div] at h
  have hs := Real.sqrt_pos_of_pos ha
  have hx' := abs_pos.mpr hx
  rw [(kernel_dz a x).deriv, slopeZ, abs_mul, abs_div, abs_neg, abs_of_pos (show 0 < 2*a by positivity)]
  rw [abs_of_pos (show 0 < kernel a x by unfold kernel; positivity), le_div_iff₀ (pow_pos hx' _)]
  unfold kernel
  field_simp at h ⊢
  rw [show |x|^4 = x^4 by rw [show 4 = 2*2 by decide, pow_mul, sq_abs, ← pow_mul], Real.sq_sqrt ha.le]
  linarith only [h]


/-- A translated single image and an arbitrary constant offset b. -/
def flow (ν s z₀ c b t : ℝ) (p : Vec) : Vec :=
  ![c * (kernel (s+ν*t) (p 2-z₀) - b), 0, 0]

theorem flow_gradient (ν s z₀ c b t : ℝ) (p : Vec) :
    spatial (flow ν s z₀ c b t) p =
      ![![0, 0, c * slopeZ (s+ν*t) (p 2-z₀)], 0, 0] := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_add (p 2)).sub_const z₀
  have d := ((((kernel_dz (s+ν*t) (p 2 + 0 - z₀)).comp 0 h).sub_const b).const_mul c).deriv
  funext i j
  fin_cases i <;> fin_cases j <;> simp [spatial, partialAt, flow, basis]
  simpa [Function.comp_def] using d

theorem flow_divergence (ν s z₀ c b t : ℝ) (p : Vec) :
    trace (spatial (flow ν s z₀ c b t) p) = 0 := by simp [trace, flow_gradient]

theorem flow_laplacian (ν s z₀ c b t : ℝ) (ha : 0 < s+ν*t) (p : Vec) :
    laplacian (flow ν s z₀ c b t) p =
      ![c * curvature (s+ν*t) (p 2-z₀), 0, 0] := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_add (p 2)).sub_const z₀
  have d := ((kernel_dzz ha (p 2 + 0 - z₀)).comp 0 h).deriv
  funext i
  fin_cases i <;> simp [laplacian, Fin.sum_univ_succ, flow_gradient, partialAt, basis]
  simp [Function.comp_def] at d
  rw [d]
  exact Or.inl rfl

theorem flow_momentum (ν s z₀ c b t : ℝ) (ha : 0 < s+ν*t) (p : Vec) :
    momentum ν (flow ν s z₀ c b) (fun _ => 0) t p = 0 := by
  have h := ((hasDerivAt_id' t).const_mul ν).const_add s
  have d := ((kernel_da ha (p 2-z₀)).comp t h).deriv
  funext i
  fin_cases i <;> simp [momentum, flow_gradient, flow_laplacian ν s z₀ c b t ha,
    Fin.sum_univ_succ, partialAt, flow]
  simp [Function.comp_def] at d
  rw [d]
  ring


end
end ThreePins.TiltHeat
