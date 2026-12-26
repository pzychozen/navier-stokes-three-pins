module

public import ThreePins.Blind
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A whole band still leaves polar caps

The original frame tilts about pin A and spins about the vertical axis.
Signed lengths cover both ends of every pin. All inequalities hold at every
pose, without an assumption on how spin, tilt and radius vary together.
The concentration statements concern spatial measurements of initial data.
-/

@[expose] public section

namespace ThreePins.TiltBlind

noncomputable section

open ThreePins.Blind Real Filter Topology

/-- First tilt the original horizontal frame about its A axis, then spin
about the fixed vertical. The length r is signed. -/
def tip (α β r : ℝ) (i : Fin 3) : Vec :=
  ![r * (cos α * pin i 0 - sin α * cos β * pin i 1),
    r * (sin α * pin i 0 + cos α * cos β * pin i 1),
    r * sin β * pin i 1]

theorem horizontal_pin (α β r : ℝ) :
    tip α β r 0 = ![r*cos α, r*sin α, 0] := by
  simp [tip, pin]

theorem pin_square (i : Fin 3) :
    pin i 0 ^ 2 + pin i 1 ^ 2 = 1 ∧ pin i 1 ^ 2 ≤ 3/4 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases i <;> simp [pin, div_pow, h] <;> norm_num

theorem rotated_product (α β r : ℝ) (i j : Fin 3) :
    (∑ k, tip α β r i k * tip α β r j k) =
      r^2 * (pin i 0 * pin j 0 + pin i 1 * pin j 1) := by
  simp [tip, Fin.sum_univ_three]
  linear_combination
    r^2 * (pin i 0 * pin j 0 + cos β ^ 2 * pin i 1 * pin j 1) *
      Real.sin_sq_add_cos_sq α +
    r^2 * pin i 1 * pin j 1 * Real.sin_sq_add_cos_sq β

/-- The angles between the three positive directions remain 120 degrees. -/
theorem frame_product (α β r : ℝ) (i j : Fin 3) (hij : i ≠ j) :
    (∑ k, tip α β r i k * tip α β r j k) = -(r^2)/2 := by
  rw [rotated_product]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases i <;> fin_cases j <;> first | contradiction | simp [pin]
  all_goals ring_nf
  all_goals rw [h]; ring

theorem radius (α β r : ℝ) (i : Fin 3) :
    (tip α β r i 0)^2 + (tip α β r i 1)^2 + (tip α β r i 2)^2 = r^2 := by
  have h := rotated_product α β r i i
  simpa only [Fin.sum_univ_three, ← sq, (pin_square i).1, mul_one] using h

theorem height_bound (α β r : ℝ) (i : Fin 3) :
    (tip α β r i 2)^2 ≤ r^2 * (3/4) := by
  have hs : sin β ^ 2 ≤ 1 := by linarith [Real.sin_sq_add_cos_sq β, sq_nonneg (cos β)]
  change (r * sin β * pin i 1)^2 ≤ _
  rw [mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (sq_nonneg _) hs).trans (pin_square i).2) (sq_nonneg _)

/-- The complementary open caps have half-angle 30 degrees. -/
def band (x : Vec) : Prop := x 2 ^ 2 ≤ 3 * (x 0 ^ 2 + x 1 ^ 2)

theorem all_tips_in_band (α β r : ℝ) (i : Fin 3) : band (tip α β r i) := by
  unfold band
  linarith only [height_bound α β r i, radius α β r i]

theorem polar_distance {x : Vec} (hx : band x) :
    1 ≤ speed (x - center) := by
  apply Real.le_sqrt_of_sq_le
  simp [Fin.sum_univ_three, center]
  unfold band at hx
  nlinarith only [hx, sq_nonneg (2*x 2 - 3)]

theorem sharp_clearance :
    speed (tip 0 (π/2) (Real.sqrt 3) 1 - center) = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have he : (∑ j, (tip 0 (π/2) (Real.sqrt 3) 1 - center) j ^ 2) = 1 := by
    simp [Fin.sum_univ_three, center, tip, pin]
    ring_nf
    rw [h, show Real.sqrt 3 ^ 4 = 9 by rw [show 4 = 2*2 by decide, pow_mul, h]; norm_num]
    norm_num
  rw [speed, he, Real.sqrt_one]


theorem sup_le_speed (x : Vec) : ‖x‖ ≤ speed x := by
  rw [pi_norm_le_iff_of_nonempty]
  intro j
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem zero_near_band {v : Vec → Vec} (hv : ∀ y, 1 ≤ speed y → v y = 0)
    {L : ℝ} (hL : 0 < L) (hu : L < 1) {x : Vec} (hx : band x) :
    scaled v L =ᶠ[𝓝 x] 0 := by
  have hc : Continuous (fun y => speed (y - center)) := by unfold speed; fun_prop
  have h : ∀ᶠ y in 𝓝 x, L < speed (y - center) :=
    (isOpen_lt continuous_const hc).eventually_mem (hu.trans_le (polar_distance hx))
  filter_upwards [h] with y hy
  have hy' : 1 ≤ speed (L⁻¹ • (y - center)) := by
    rw [speed_smul (inv_pos.mpr hL).le, le_inv_mul_iff₀ hL]
    simpa using hy.le
  simp [scaled, hv _ hy']

theorem zero_gradient {v : Vec → Vec} (hv : ∀ y, 1 ≤ speed y → v y = 0)
    {L : ℝ} (hL : 0 < L) (hu : L < 1) {x : Vec} (hx : band x) :
    Spin.spatial (scaled v L) x = 0 := by
  funext i j
  have ht : Tendsto (fun h : ℝ => x + h • basis j) (𝓝 0) (𝓝 x) := by
    have H : Continuous (fun h : ℝ => x + h • basis j) := by fun_prop
    simpa using ((H.continuousAt (x := 0)).tendsto)
  have hh : (fun h : ℝ => scaled v L (x + h • basis j) i) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually (zero_near_band hv hL hu hx)] with y hy
    exact congrFun hy i
  simp only [Spin.spatial, Spin.partialAt, hh.deriv_eq, deriv_const, Pi.zero_apply]

/-- A prescribed compact divergence-free seed suffices. One scaled copy misses
every spin, tilt and signed radius at once, while preserving its kinetic energy.
All statements are spatial. Subsequent evolution can change the readings. -/
theorem invisible_all_tips {v : Vec → Vec} (hc : Continuous v)
    (hs : HasCompactSupport v) (hv : ∀ y, 1 ≤ speed y → v y = 0)
    (hr : regular v) (hd : ∀ x, trace (Spin.spatial v x) = 0)
    {y : Vec} {j : Fin 3} (hy : v y j ≠ 0) (B : ℝ) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ moment 2 (scaled v L) = moment 2 v ∧
      B < moment 3 (scaled v L) ∧ (∀ x, trace (Spin.spatial (scaled v L) x) = 0) ∧
      ∀ (α β r : ℝ) (i : Fin 3), (scaled v L =ᶠ[𝓝 (tip α β r i)] 0) ∧
        scaled v L (tip α β r i) = 0 ∧ Spin.spatial (scaled v L) (tip α β r i) = 0 := by
  have hb (x : Vec) (hx : 1 ≤ ‖x‖) := hv x (hx.trans (sup_le_speed x))
  obtain ⟨L, hL, hu, he, hB, _⟩ := invisible_concentration hc hs hb hy B
  refine ⟨L, hL, hu, he, hB, preserves_divergence hr hd L, ?_⟩
  intro α β r i
  have h := all_tips_in_band α β r i
  have hz := zero_near_band hv hL hu h
  exact ⟨hz, hz.eq_of_nhds, zero_gradient hv hL hu h⟩

end
end ThreePins.TiltBlind
