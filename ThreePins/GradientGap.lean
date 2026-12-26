module

public import ThreePins.History
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform normal-gradient gap for the two periodic histories

Write F'(s) as the difference of two decreasing nonnegative functions.
Their sum starts at 5. Two mean-value points in each disjoint frequency
block spend at most the drop of this sum across that block.
-/

@[expose] public section

namespace ThreePins.GradientGap

noncomputable section

open ThreePins.History Real

def F (τ s : ℝ) := s * Real.exp (-(τ*s^2))
def D (τ s : ℝ) := (1 - 2*τ*s^2) * Real.exp (-(τ*s^2))
def V (τ s : ℝ) := (5 + 2*τ*s^2) * Real.exp (-(τ*s^2))

theorem derivative_F (τ s : ℝ) : HasDerivAt (F τ) (D τ s) s := by
  have h := hasDerivAt_id' s
  unfold F D
  convert h.mul (((h.pow 2).const_mul τ).neg.exp) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

theorem derivative_drop {τ x y : ℝ} (ht : 0 ≤ τ) (hx : 0 ≤ x) (hy : x ≤ y) :
    |D τ x - D τ y| ≤ V τ x - V τ y := by
  let a := τ*x^2
  let b := τ*y^2
  have ha : 0 ≤ a := by unfold a; positivity
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (by nlinarith) ht
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (1+b)*Real.exp (-b) ≤ (1+a)*Real.exp (-a) := by
    have h : 1 + b ≤ (1+a) * Real.exp (b-a) := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a))
        (show 0 ≤ 1+a by linarith)]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos (-b)).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, show b-a + -b = -a by ring]
  unfold D V
  dsimp [a, b] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

theorem decreasing {τ x y : ℝ} (ht : 0 ≤ τ) (hx : 0 ≤ x) (hy : x ≤ y) :
    V τ y ≤ V τ x := by
  exact sub_nonneg.mp ((abs_nonneg _).trans (derivative_drop ht hx hy))

def gap (τ s : ℝ) : ℝ := (2*F τ s - F τ (s-2) - F τ (s+2))/4

theorem block_bound {τ s : ℝ} (ht : 0 ≤ τ) (hs : 2 ≤ s) :
    |gap τ s| ≤ (V τ (s-2) - V τ (s+2))/2 := by
  have h : Continuous (F τ) := continuous_iff_continuousAt.mpr fun x => (derivative_F τ x).continuousAt
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope (F τ) (D τ)
    (show s-2 < s by linarith) h.continuousOn (fun z _ => derivative_F τ z)
  obtain ⟨y,hy,dy⟩ := exists_hasDerivAt_eq_slope (F τ) (D τ)
    (show s < s+2 by linarith) h.continuousOn (fun z _ => derivative_F τ z)
  rw [show s - (s-2) = 2 by ring] at dx
  rw [show s+2-s = 2 by ring] at dy
  have hxy := derivative_drop ht (show 0 ≤ x by linarith [hx.1])
    (show x ≤ y by linarith [hx.2,hy.1])
  have l := decreasing ht (show 0 ≤ s-2 by linarith) hx.1.le
  have r := decreasing ht (show 0 ≤ y by linarith [hy.1]) hy.2.le
  rw [abs_le] at hxy ⊢
  unfold gap
  constructor <;> linarith

def mid (j : ℕ) : ℝ := 8 * ((j:ℝ)+1)

theorem sum_bound {τ : ℝ} (ht : 0 ≤ τ) (n : ℕ) :
    2 * (∑ j ∈ Finset.range n, |gap τ (mid j)|) + V τ (8*n+2) ≤ 5 := by
  induction n with
  | zero =>
    have h := decreasing ht (show (0:ℝ) ≤ 0 by norm_num) (show (0:ℝ) ≤ 2 by norm_num)
    have v : V τ 0 = 5 := by simp [V]
    simpa using h.trans_eq v
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := block_bound ht (show 2 ≤ mid n by unfold mid; linarith [Nat.cast_nonneg (α:=ℝ) n])
    have a := decreasing ht (show 0 ≤ 8 * (n:ℝ)+2 by positivity)
      (show 8*(n:ℝ)+2 ≤ mid n-2 by unfold mid; linarith)
    have b := decreasing ht (show 0 ≤ mid n+2 by unfold mid; positivity)
      (show mid n+2 ≤ 8*((n:ℝ)+1)+2 by unfold mid; linarith)
    linarith

theorem block_slope (ν t : ℝ) (n : ℕ) (σ : ℕ → ℝ) :
    History.slope ν (@blockK n) (blockA σ) t 0 =
      Real.exp (-4*(ν*t)) / Real.sqrt n *
        ∑ i ∈ Finset.range n, σ i * gap (ν*t) (mid i) := by
  unfold History.slope
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : 2 ≤ 8 * (i.val+1) := by omega
  have split (s : ℝ) : Real.exp (-ν * (4+s^2) * t) =
      Real.exp (-4*(ν*t)) * Real.exp (-(ν*t*s^2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Fin.sum_univ_succ, blockK, blockA, amp, Nat.cast_sub h,
    Matrix.cons_val_zero, Matrix.cons_val_succ, split,
    gap, F, mid, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    mul_zero, Real.cos_zero]
  ring

theorem slope_gap {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (n : ℕ)
    (σ ρ : ℕ → ℝ) (h : ∀ i, |σ i - ρ i| ≤ 2) :
    |History.slope ν (@blockK n) (blockA σ) t 0 -
     History.slope ν (@blockK n) (blockA ρ) t 0| ≤ 5 / Real.sqrt n := by
  have ht' := mul_nonneg hν ht
  have hsum :
      |∑ i ∈ Finset.range n, (σ i - ρ i)*gap (ν*t) (mid i)| ≤ 5 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans (b := ∑ i ∈ Finset.range n, 2*|gap (ν*t) (mid i)|) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
    · rw [← Finset.mul_sum]
      have hv : 0 ≤ V (ν*t) (8*n+2) := by unfold V; positivity
      linarith only [hv, sum_bound ht' n]
  have e : Real.exp (-4*(ν*t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith only [ht']
  rw [block_slope, block_slope, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← sub_mul, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ Real.exp (-4*(ν*t)) / Real.sqrt n)]
  calc
    _ ≤ 1 / Real.sqrt n * 5 := mul_le_mul (div_le_div_of_nonneg_right e
      (Real.sqrt_nonneg _)) hsum (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem normal_gap {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (m : ℕ)
    (x : Vec) (hx : x 2 = 0) :
    |Spin.spatial (shear ν (@blockK (2^m)) (blockA (signAt m false)) t) x 0 2 -
      Spin.spatial (shear ν (@blockK (2^m)) (blockA (fun _ => 1)) t) x 0 2| ≤
        5 / Real.sqrt ((2:ℝ)^m) := by
  have h (i : ℕ) : |signAt m false i - 1| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sign_sq m false i]
  have hs := slope_gap hν ht (2^m) (signAt m false) (fun _ => 1) h
  rw [Nat.cast_pow, Nat.cast_ofNat] at hs
  simp [shear_gradient, dz, hx]
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hs

theorem gradient_gap {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (m : ℕ)
    (x : Vec) (hx : x 2 = 0) (i j : Fin 3) :
    |Spin.spatial (shear ν (@blockK (2^m)) (blockA (signAt m false)) t) x i j -
      Spin.spatial (shear ν (@blockK (2^m)) (blockA (fun _ => 1)) t) x i j| ≤
        5 / Real.sqrt ((2:ℝ)^m) := by
  have h := normal_gap hν ht m x hx
  have h0 : 0 ≤ 5 / Real.sqrt ((2:ℝ)^m) := by positivity
  fin_cases i <;> fin_cases j <;> first | exact h | simpa [shear_gradient, dy, profile, hx] using h0


/-- The same pair has exact velocity agreement, uniformly small gradient
discrepancy at every time on the plane, and arbitrarily far apart initial
cubic integrals. This does not claim blowup for either smooth solution. -/
theorem unstable_observations {ν ε : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε) (B : ℝ) :
    ∃ m : ℕ, (∀ t : ℝ, 0 ≤ t → ∀ x : Vec, x 2 = 0 →
      shear ν (@blockK (2^m)) (blockA (signAt m false)) t x =
        shear ν (@blockK (2^m)) (blockA (fun _ => 1)) t x ∧
      ∀ i j : Fin 3,
        |Spin.spatial (shear ν (@blockK (2^m)) (blockA (signAt m false)) t) x i j -
         Spin.spatial (shear ν (@blockK (2^m)) (blockA (fun _ => 1)) t) x i j| < ε) ∧
      B + cubic ν (2^m) (signAt m false) < cubic ν (2^m) (fun _ => 1) := by
  let C := (B + (2*π)^2 * 27) * (16*8*128^3)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max (C^2) ((5/ε)^2))
    (show (1:ℝ) < 2 by norm_num)
  obtain ⟨hc, he⟩ := max_lt_iff.mp hm
  refine ⟨m, ?_, ?_⟩
  · intro t ht x hx
    refine ⟨?_, ?_⟩
    · rw [planar_reading _ _ _ _ _ hx, planar_reading _ _ _ _ _ hx]
    · intro i j
      apply lt_of_le_of_lt (gradient_gap hν ht m x hx i j)
      rw [div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ hε).mp (Real.lt_sqrt_of_sq_lt he)
  · refine lt_of_lt_of_le ?_ (aligned_cubic ν (2^m) (by positivity))
    rw [lt_div_iff₀ (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add_right (bounded_cubic ν m) B) (by norm_num))
      (Real.lt_sqrt_of_sq_lt hc)

end
end ThreePins.GradientGap
