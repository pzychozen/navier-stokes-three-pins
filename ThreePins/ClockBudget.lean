module

public import ThreePins.TiltHeat
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Travel time and a diffusing center

Turn counts are lifted to the real line. Each bound applies to a realized
schedule, including one chosen with full advance knowledge. The amplitude
is the center value of a single heat image relative to its initial value.
-/

@[expose] public section

namespace ThreePins.ClockBudget

noncomputable section

open Filter Topology

variable {V L t s ν r τ : ℝ}

/-- Finite schedules can have jumps in speed, waits and reversals. An increment
is the actual signed travel in turns, not an angle reduced modulo one. -/
theorem step_schedule {n : ℕ} (dt dθ : Fin n → ℝ) (hV : 0 < V)
    (hdt : ∀ j, 0 ≤ dt j) (hcap : ∀ j, |dθ j| ≤ V * dt j)
    (hreach : L ≤ ∑ j, |dθ j|) :
    0 ≤ ∑ j, dt j ∧ L/V ≤ ∑ j, dt j := by
  refine ⟨Finset.sum_nonneg (fun j _ => hdt j), ?_⟩
  rw [div_le_iff₀ hV, mul_comm, Finset.mul_sum]
  exact hreach.trans (Finset.sum_le_sum fun j _ => hcap j)

/-- Continuous schedules may use any time-varying angular velocity within
the cap. The mean value theorem bounds even an oracle's net displacement. -/
theorem continuous_schedule (θ v : ℝ → ℝ) (hV : 0 < V) (ht : τ < t)
    (hc : ContinuousOn θ (Set.Icc τ t)) (hd : ∀ u ∈ Set.Ioo τ t, HasDerivAt θ (v u) u)
    (hcap : ∀ u ∈ Set.Ioo τ t, |v u| ≤ V) (hreach : L ≤ |θ t - θ τ|) :
    L/V ≤ t-τ := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope θ v ht hc hd
  have h := hcap u hu
  rw [he, abs_div, abs_of_pos (sub_pos.mpr ht), div_le_iff₀ (sub_pos.mpr ht)] at h
  rw [div_le_iff₀ hV, mul_comm]
  exact hreach.trans h

theorem cap_attained (hV : 0 < V) (hL : 0 ≤ L) :
    |V * (L/V) - V*0| = L ∧ ∀ u : ℝ, HasDerivAt (fun x => V*x) V u := by
  constructor
  · rw [mul_div_cancel₀ L hV.ne', mul_zero, sub_zero, abs_of_nonneg hL]
  · intro u
    simpa using (hasDerivAt_id' u).const_mul V

def fraction (s ν t : ℝ) : ℝ := Real.sqrt (s / (s + ν*t))

def deadline (s ν r : ℝ) : ℝ := s * (1-r^2) / (ν * r^2)

/-- The relative peak of a single image. No constant offset is subtracted. -/
theorem center_ratio (hs : 0 < s) (hν : 0 < ν) (ht : 0 ≤ t) :
    TiltHeat.kernel (s+ν*t) 0 / TiltHeat.kernel s 0 = fraction s ν t := by
  unfold fraction
  rw [Real.sqrt_div hs.le]
  simp only [TiltHeat.kernel, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
    mul_one]
  have hp := Real.sqrt_pos_of_pos Real.pi_pos
  field_simp

theorem fraction_antitone (hs : 0 < s) (hν : 0 < ν) (hτ : 0 ≤ τ) (ht : τ ≤ t) :
    fraction s ν t ≤ fraction s ν τ := by
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left hs.le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left ht hν.le) s)

theorem deadline_positive (hs : 0 < s) (hν : 0 < ν) (hr : 0 < r) (hr' : r < 1) :
    0 < deadline s ν r := by
  have h : 0 < 1-r^2 := by nlinarith
  unfold deadline
  positivity

theorem threshold_iff (hs : 0 < s) (hν : 0 < ν) (ht : 0 ≤ t) (hr : 0 < r) :
    r ≤ fraction s ν t ↔ t ≤ deadline s ν r := by
  unfold fraction deadline
  rw [Real.le_sqrt hr.le (by positivity), le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem arrival_bound (hs : 0 < s) (hν : 0 < ν) (hL : 0 < L) (hV : 0 < V)
    (htravel : L/V ≤ t) :
    fraction s ν t ≤ fraction s ν (L/V) :=
  fraction_antitone hs hν (by positivity) htravel

theorem earliest_tends_zero (hν : 0 < ν) (hL : 0 < L) (hV : 0 < V) :
    Tendsto (fun a => fraction a ν (L/V)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : ContinuousAt (fun a => fraction a ν (L/V)) 0 := by
    unfold fraction
    exact (continuousAt_id.div (continuousAt_id.add continuousAt_const) (by
      change (0:ℝ) + ν*(L/V) ≠ 0
      positivity)).sqrt
  simpa [fraction] using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

/-- Arrival choices may depend arbitrarily on the initial width. -/
theorem any_schedule_tends_zero (hν : 0 < ν) (hL : 0 < L) (hV : 0 < V)
    (arrival : ℝ → ℝ) (htravel : ∀ a : ℝ, 0 < a → L/V ≤ arrival a) :
    Tendsto (fun a => fraction a ν (arrival a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (earliest_tends_zero hν hL hV) (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact arrival_bound ha hν hL hV (htravel a ha)

/-- Suppose the width is learned at τ. L is the remaining distance at that
instant. Feasibility requires positive remaining time and enough speed.
Equality is allowed because the threshold includes arrival at the deadline. -/
theorem late_feasible_iff (hs : 0 < s) (hν : 0 < ν) (hτ : 0 ≤ τ)
    (hL : 0 < L) (hV : 0 < V) (hr : 0 < r) :
    (∃ t, τ + L/V ≤ t ∧ r ≤ fraction s ν t) ↔
      τ < deadline s ν r ∧ L / (deadline s ν r - τ) ≤ V := by
  have hp : 0 < L/V := by positivity
  constructor
  · rintro ⟨t,htravel,hpeak⟩
    have htime := (threshold_iff hs hν (by linarith : 0 ≤ t) hr).mp hpeak
    have h : τ < deadline s ν r := by linarith
    refine ⟨h, ?_⟩
    rw [div_le_iff₀ (sub_pos.mpr h), mul_comm]
    exact (div_le_iff₀ hV).mp (by linarith)
  · rintro ⟨h,hspeed⟩
    refine ⟨τ + L/V, le_rfl, (threshold_iff hs hν (by positivity) hr).mpr ?_⟩
    rw [div_le_iff₀ (sub_pos.mpr h), mul_comm, ← div_le_iff₀ hV] at hspeed
    linarith

theorem critical_speed (hs : 0 < s) (hν : 0 < ν) (hL : 0 < L) (hV : 0 < V)
    (hr : 0 < r) (hr' : r < 1) :
    r ≤ fraction s ν (L/V) ↔ L * ν * r^2 / (s * (1-r^2)) ≤ V := by
  have h : 0 < 1-r^2 := by nlinarith
  rw [threshold_iff hs hν (by positivity) hr, deadline, div_le_div_iff₀ hV (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> intro hp <;> linarith only [hp]

/-- For a family of caps inversely proportional to s, the earliest fraction
is constant. This comparison allows unbounded speed as the width shrinks. -/
theorem inverse_width (hs : 0 < s) (hν : 0 < ν) (hL : 0 < L) (hV : 0 < V) :
    fraction s ν (L/(V/s)) = Real.sqrt (V/(V + ν*L)) := by
  unfold fraction
  congr 1
  field_simp


/-- A cap may even diverge. If its product with s vanishes, no admissible
arrival choice can maintain a positive fraction as s approaches zero. -/
theorem subcritical_speed (hν : 0 < ν) (hL : 0 < L) (cap arrival : ℝ → ℝ)
    (hp : ∀ a, 0 < a → 0 < cap a) (htravel : ∀ a, 0 < a → L / cap a ≤ arrival a)
    (hslow : Tendsto (fun a => cap a * a) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun a => fraction a ν (arrival a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (hslow.div (hslow.add (tendsto_const_nhds (x := ν*L)))
    (show 0 + ν*L ≠ 0 by positivity)).sqrt
  simp only [zero_div, Real.sqrt_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  have hv := hp a ha'
  have e := inverse_width ha' hν hL (mul_pos hv ha')
  rw [mul_div_cancel_right₀ _ ha'.ne'] at e
  exact (arrival_bound ha' hν hL hv (htravel a ha')).trans_eq e

end
end ThreePins.ClockBudget
