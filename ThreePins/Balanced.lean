module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

public section

/- Three transverse unit axes are (1,-1,0), (0,1,-1), (-1,0,1) divided by
sqrt 2. The balanced axis is (1,1,1) divided by sqrt 3. The denominators
below include both factors from the two sides of each quadratic form. -/
namespace ThreePins.Balanced

noncomputable def pinSum (a b c d e f g h i : ℝ) : ℝ :=
  (a - b - d + e) / 2 + (e - f - h + i) / 2 + (i - g - c + a) / 2

noncomputable def axis (a b c d e f g h i : ℝ) : ℝ :=
  (a + b + c + d + e + f + g + h + i) / 3

theorem divergence_decomposition (a b c d e f g h i : ℝ) :
    axis a b c d e f g h i + 2 / 3 * pinSum a b c d e f g h i = a + e + i := by
  unfold axis pinSum
  ring

theorem balanced_stretch (a b c d e f g h i : ℝ) (incompressible : a + e + i = 0) :
    axis a b c d e f g h i = -(2 / 3) * pinSum a b c d e f g h i := by
  rw [neg_mul, ← add_eq_zero_iff_eq_neg, divergence_decomposition, incompressible]

theorem scale_cancellation (s k r t h : ℝ) :
    (4 * (s + k * (h / 2)^2 + r) - (s + k * h^2 + t)) / 3 =
      s + (4 * r - t) / 3 := by ring

theorem strain_is_even (a w : ℝ) :
    (-2 * w) * (2 * a * (-2 * w)) = (2 * w) * (2 * a * (2 * w)) := by ring

theorem independent_sign (a w : ℝ) :
    (2 * w) * (2 * (-a) * (2 * w)) = -(8 * a * w^2) := by ring

end ThreePins.Balanced
