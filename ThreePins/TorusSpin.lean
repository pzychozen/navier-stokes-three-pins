module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Uniform readings on a winding torus path

M is the number of equal sample intervals and W the number of full turns.
The analytic estimate uses a supplied spatial and temporal Lipschitz bound.
-/

@[expose] public section

namespace ThreePins.TorusSpin

open Filter Topology Real

theorem alias_turns (j W M : ℕ) :
    (j*(W+M)) % M = (j*W) % M := by
  rw [Nat.mul_add, Nat.add_mul_mod_self_right]

theorem same_bearing {M : ℕ} (hM : 0 < M) (W i j : ℕ) :
    (i*W) % M = (j*W) % M ↔ i % (M / M.gcd W) = j % (M / M.gcd W) := by
  change Nat.ModEq M (i*W) (j*W) ↔ Nat.ModEq (M / M.gcd W) i j
  refine ⟨fun h => h.cancel_right_div_gcd hM, fun h => ?_⟩
  apply (h.mul_right' W).of_dvd
  have hd := Nat.mul_dvd_mul_left (M / M.gcd W) (Nat.gcd_dvd_right M W)
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left M W)] at hd

theorem return_iff {M : ℕ} (hM : 0 < M) (W j : ℕ) :
    (j*W) % M = 0 ↔ M / M.gcd W ∣ j := by
  simpa [Nat.dvd_iff_mod_eq_zero] using same_bearing hM W j 0

theorem distinct_bearings {M : ℕ} (hM : 0 < M) (W : ℕ) :
    ((Finset.range (M+1)).image (fun j => j*W % M)).card = M / M.gcd W := by
  let d := M / M.gcd W
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_left M W))
    (Nat.gcd_pos_of_pos_left W hM)
  have hm : d ≤ M := Nat.div_le_self _ _
  let b := fun j => j*W % M
  have he : (Finset.range (M+1)).image b = (Finset.range d).image b := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨j%d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
      exact (same_bearing hM W _ _).mpr (Nat.mod_mod _ _)
    · exact Finset.image_subset_image (Finset.range_mono (by omega))
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have e : i % d = j % d := (same_bearing hM W i j).mp hij
  rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at e

noncomputable def budget (R r Lx Lt w Ω f : ℝ) :=
  Lx * (π*(R+r)*Ω/f + π*r/w) + Lt * (9*w/(8*Ω))

theorem joint_budget (R r Lx Lt w : ℝ) (hw : 0 < w) :
    budget R r Lx Lt w (w^2) (4*w^3) =
      (Lx * (π*(R+r)/4 + π*r) + Lt*9/8) / w := by
  unfold budget
  field_simp

/-- The grid-free error must already obey the estimate for every positive winding count. -/
theorem joint_limit (R r Lx Lt : ℝ) (error : ℕ → ℝ)
    (h : ∀ w : ℕ, 0 < w → 0 ≤ error w ∧
      error w ≤ budget R r Lx Lt w ((w : ℝ)^2) (4*(w : ℝ)^3)) :
    Tendsto error atTop (𝓝 0) := by
  have ht : Tendsto (fun w : ℕ => (Lx * (π*(R+r)/4 + π*r) + Lt*9/8) / (w : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with w hw using (h w hw).1
  · filter_upwards [eventually_gt_atTop 0] with w hw
    exact (h w hw).2.trans_eq (joint_budget R r Lx Lt w (by exact_mod_cast hw))

end ThreePins.TorusSpin
