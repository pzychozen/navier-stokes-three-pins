module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Indistinguishable samples with different instantaneous spin rates

The radial variable is squared distance. The center-rate law and the moment
integrals come from the fluid calculation in Paper II. The proofs below
establish the consequences of these formulas and the two-profile construction.
-/

@[expose] public section

namespace ThreePins.Twins

noncomputable section

def profile (W D : ℝ → ℝ) (b s : ℝ) : ℝ := W s + b * D s

/-- A zero of the perturbation hides its amplitude at that observation. -/
theorem equal_sample (W D : ℝ → ℝ) (b c s : ℝ) (hz : D s = 0) :
    profile W D b s = profile W D c s := by
  simp [profile, hz]

theorem profile_slope {W D : ℝ → ℝ} {v : ℝ} (b : ℝ)
    (hw : HasDerivAt W v 0) (hd : HasDerivAt D 1 0) :
    HasDerivAt (profile W D b) (v+b) 0 := by
  have h := hw.add (hd.const_mul b)
  rw [mul_one] at h
  exact h

def rate (a ν : ℝ) (W : ℝ → ℝ) : ℝ :=
  2*a*W 0 + 10*ν*deriv W 0

theorem rate_gap (a ν b : ℝ) {W D : ℝ → ℝ} {v : ℝ}
    (hw : HasDerivAt W v 0) (hd : HasDerivAt D 1 0) (hz : D 0 = 0) :
    rate a ν (profile W D b) - rate a ν (profile W D (-b)) = 20*ν*b := by
  unfold rate
  rw [(profile_slope b hw hd).deriv, (profile_slope (-b) hw hd).deriv]
  simp [profile, hz]
  ring

/-- A positive amplitude gives strictly opposite rates despite equal center values. -/
theorem opposite_rates {W D : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hw : HasDerivAt W (-1) 0) (hd : HasDerivAt D 1 0) (hz : D 0 = 0) (hu : W 0 = 1) :
    profile W D b 0 = profile W D (-b) 0 ∧
    0 < rate (1/2) (1/10) (profile W D b) ∧
    rate (1/2) (1/10) (profile W D (-b)) < 0 := by
  refine ⟨equal_sample W D b (-b) 0 hz, ?_⟩
  unfold rate
  rw [(profile_slope b hw hd).deriv, (profile_slope (-b) hw hd).deriv]
  simp [profile, hz, hu]
  exact hb

/-- The determinant assumption is supplied by the positive moment measure. -/
theorem fit_two_moments (m₀ m₁ m₂ m₃ : ℝ) (h : 0 < m₁*m₃ - m₂^2) :
    ∃ f g : ℝ, m₀ + f*m₁ + g*m₂ = 0 ∧ m₁ + f*m₂ + g*m₃ = 0 := by
  refine ⟨(m₁*m₂ - m₀*m₃)/(m₁*m₃ - m₂^2), (m₀*m₂ - m₁^2)/(m₁*m₃ - m₂^2), ?_⟩
  constructor <;> field_simp <;> ring

open scoped InnerProductSpace

/-- This identity applies separately in each chosen real inner product space. -/
theorem energy_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u d : E) (b : ℝ) :
    ‖u + b • d‖^2 - ‖u - b • d‖^2 = 4*b*⟪u, d⟫_ℝ := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]
  ring

theorem same_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u d : E} (b : ℝ) (h : ⟪u, d⟫_ℝ = 0) :
    ‖u + b • d‖^2 = ‖u - b • d‖^2 := by
  apply sub_eq_zero.mp
  rw [energy_difference, h, mul_zero]

end
end ThreePins.Twins
