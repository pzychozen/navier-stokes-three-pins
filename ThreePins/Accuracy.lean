module

public import ThreePins.Gradient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Quantitative statements in coordinates with the third axis normal to the pins. -/

public section
namespace ThreePins

noncomputable section

def frobSq (G : Grad) : ℝ :=
  G 0 0 ^ 2 + G 0 1 ^ 2 + G 0 2 ^ 2 +
  G 1 0 ^ 2 + G 1 1 ^ 2 + G 1 2 ^ 2 +
  G 2 0 ^ 2 + G 2 1 ^ 2 + G 2 2 ^ 2

/-- The squared error is exactly transverse curl squared plus divergence squared. -/
theorem model_defect (G : Grad) :
    frobSq (fun i j => G i j - complete (transverse (readings G)) i j) =
      (G 2 1 - G 1 2)^2 + (G 0 2 - G 2 0)^2 + (trace G)^2 := by
  rw [frame_recovery]
  simp [frobSq, complete, trace, project, normal]
  ring

/-- With only the first two columns supplied, completion costs at most sqrt 3. -/
theorem completion_cost (E : Grad) :
    frobSq (complete (project E)) ≤ 3 * frobSq (project E) := by
  simp [frobSq, complete, project, trace, normal]
  nlinarith only [sq_nonneg (E 0 0 - E 1 1), sq_nonneg (E 0 1),
    sq_nonneg (E 1 0), sq_nonneg (E 2 0), sq_nonneg (E 2 1)]

theorem completion_equality :
    ∃ E, frobSq (project E) = 2 ∧ frobSq (complete (project E)) = 6 := by
  refine ⟨![![(1:ℝ),0,0], ![0,1,0], ![0,0,0]], ?_⟩
  norm_num [frobSq, complete, project, trace, normal]

/-- The synthesis bound and its exact residual, one scalar row at a time. -/
theorem row_residual (a b c : ℝ) :
    ((2*a-b-c)/3)^2 + (Real.sqrt 3 * (b-c)/3)^2 =
      2/3*(a^2+b^2+c^2) - 2/9*(a+b+c)^2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linear_combination ((b-c)^2 / 9) * hs

/-- Amplification relative to epsilon / h for equal deterministic endpoint bounds. -/
def amplification (r : ℝ) : ℝ := (1/r + r^2) / (1-r^2)

theorem amplification_gap (r : ℝ) (hr : 0 < r) (hl : r < 1) :
    amplification r - 3 = (2*r-1)^2 / (r*(1-r)) := by
  have hn : 0 < 1-r^2 := by nlinarith
  have hp := sub_pos.mpr hl
  unfold amplification
  field_simp
  ring

theorem optimal_radius (r : ℝ) (hr : 0 < r) (hl : r < 1) :
    3 ≤ amplification r ∧ (amplification r = 3 ↔ r = 1/2) := by
  have hp := mul_pos hr (sub_pos.mpr hl)
  have gap := amplification_gap r hr hl
  constructor
  · exact sub_nonneg.mp (gap.symm ▸ div_nonneg (sq_nonneg (2*r-1)) hp.le :
      0 ≤ amplification r - 3)
  · constructor
    · intro h
      have hg : (2*r-1)^2 = 0 := by
        have eq := (div_eq_iff hp.ne').mp gap.symm
        rw [h] at eq
        simpa using eq
      nlinarith
    · rintro rfl
      norm_num [amplification]

/-- An exact calibration curve for the polynomial example. -/
def diagnostic (h : ℝ) : ℝ := -1 - 3/4*h^2 - 11/16*h^4

theorem polynomial_correction (h : ℝ) :
    (4*diagnostic (h/2) - diagnostic h)/3 = -1 + 11/64*h^4 := by
  unfold diagnostic
  ring

end
end ThreePins
