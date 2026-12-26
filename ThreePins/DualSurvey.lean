module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
Scalar geometry, a conditional derivative estimate, and the linear-algebra
step for a hidden shear. The PDE and orthogonality arguments are on paper.
-/
@[expose] public section
namespace ThreePins.DualSurvey

theorem choose_frame (x y z : ℝ) (u : x^2 + y^2 + z^2 = 1) :
    x^2 ≤ 1/2 ∨ z^2 ≤ 1/2 := by
  by_cases h : x^2 ≤ 1/2
  · exact Or.inl h
  · exact Or.inr (by nlinarith [sq_nonneg y])

theorem attainable (d : ℝ) (h : d^2 ≤ 1/2) :
    ∃ b : ℝ, Real.sin b * Real.sqrt 3 / 2 = d := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₁ : -1 ≤ 2*d / Real.sqrt 3 := by
    rw [le_div_iff₀ h3]
    nlinarith
  have h₂ : 2*d / Real.sqrt 3 ≤ 1 := by
    rw [div_le_iff₀ h3]
    nlinarith
  exact ⟨Real.arcsin (2*d / Real.sqrt 3), by
    rw [Real.sin_arcsin h₁ h₂, div_mul_cancel₀ _ h3.ne']
    ring⟩

theorem angular_enclosure (a δ B D H L : ℝ)
    (hδ : 0 ≤ δ) (ha : δ < a) (hL : 0 ≤ L)
    (samples : 2*a*D ≤ 2*(a+δ)*L + 2*B)
    (cover : L ≤ D + H*a/2 + (δ*L+B)/a) :
    max 0 ((D-B/a)/(1+δ/a)) ≤ L ∧ L ≤ (D+H*a/2+B/a)/(1-δ/a) := by
  have pos : 0 < a := by linarith
  have h : δ/a < 1 := (div_lt_one pos).mpr ha
  constructor
  · apply max_le hL
    rw [div_le_iff₀ (by positivity : 0 < 1+δ/a)]
    field_simp
    linarith
  · rw [le_div_iff₀ (by linarith : 0 < 1-δ/a)]
    field_simp at cover ⊢
    linarith

theorem invisible_coefficients (p : ℕ)
    (obs : (Fin (2*p+1) → ℝ) →ₗ[ℝ] (Fin (2*p) → ℝ)) :
    ∃ c, c ≠ 0 ∧ obs c = 0 := by
  have hk : LinearMap.ker obs ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c,hc,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨c,nz,LinearMap.mem_ker.mp hc⟩

-- A deterministic observer on a zero transcript cannot leave that schedule
-- when the second field also vanishes at the scheduled queries.
theorem adaptive_transcript {S X : Type} (ask : S → X) (update : S → ℝ → S)
    (f : X → ℝ) (a b : ℕ → S) (N : ℕ) (start : a 0 = b 0)
    (zero : ∀ i < N, a (i+1) = update (a i) 0)
    (run : ∀ i < N, b (i+1) = update (b i) (f (ask (b i))))
    (hidden : ∀ i < N, f (ask (a i)) = 0) : ∀ i ≤ N, a i = b i := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ j ih =>
    intro h
    have hj : j < N := h
    rw [zero j hj, run j hj, ← ih hj.le, hidden j hj]

end ThreePins.DualSurvey
