module

public import ThreePins.PeriodicCap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# How soon can a finite clock schedule arrive?

Speed v is in turns per unit time and dt is the duration of each step.
Distance is total travel for nonnegative speeds. The inequalities also
allow signed speeds when distance is interpreted as net forward travel.
F bounds the effort over the entire run. If arrival occurs within a step,
split that step into two intervals of the same speed. The resulting prefix
ends exactly at arrival. The argument permits pauses and arbitrary changes
of speed. It uses no information about how a schedule was chosen.
-/

@[expose] public section

namespace ThreePins.ClockEffort

noncomputable section

variable (v dt : ℕ → ℝ) {k n : ℕ} {L V F R : ℝ}

def elapsed (dt : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, dt j

def distance (k : ℕ) := ∑ j ∈ Finset.range k, v j * dt j

def effort (k : ℕ) := ∑ j ∈ Finset.range k, (v j)^2 * dt j

theorem prefix_cost (hk : k ≤ n) (hd : ∀ j < n, 0 ≤ dt j) :
    effort v dt k ≤ effort v dt n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
  intro j hj _
  exact mul_nonneg (sq_nonneg _) (hd j (Finset.mem_range.mp hj))

theorem weighted_cauchy (hd : ∀ j < k, 0 ≤ dt j) :
    distance v dt k ^ 2 ≤ elapsed dt k * effort v dt k := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun j hj => hd j (Finset.mem_range.mp hj)
  · exact fun j hj => mul_nonneg (sq_nonneg _) (hd j (Finset.mem_range.mp hj))
  · intro j _
    apply le_of_eq
    ring

theorem arrival_floor (hd : ∀ j < k, 0 ≤ dt j)
    (hL : 0 ≤ L) (hF : 0 < F) (hreach : L ≤ distance v dt k)
    (hcost : effort v dt k ≤ F) :
    L^2 / F ≤ elapsed dt k := by
  have ht : 0 ≤ elapsed dt k := Finset.sum_nonneg (fun j hj => hd j (Finset.mem_range.mp hj))
  rw [div_le_iff₀ hF]
  exact (pow_le_pow_left₀ hL hreach 2).trans
    ((weighted_cauchy v dt hd).trans (mul_le_mul_of_nonneg_left hcost ht))

theorem cap_floor (hd : ∀ j < k, 0 ≤ dt j) (hV : 0 < V)
    (hcap : ∀ j < k, v j ≤ V) (hreach : L ≤ distance v dt k) :
    L / V ≤ elapsed dt k := by
  rw [div_le_iff₀ hV, mul_comm, elapsed, Finset.mul_sum]
  exact hreach.trans (Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (hcap j (Finset.mem_range.mp hj)) (hd j (Finset.mem_range.mp hj)))

/-- The run-wide budget also bounds the prefix at arrival. -/
theorem capped_effort (hk : k ≤ n) (hd : ∀ j < n, 0 ≤ dt j)
    (hL : 0 ≤ L) (hF : 0 < F) (hV : 0 < V)
    (hcap : ∀ j < n, v j ≤ V) (hreach : L ≤ distance v dt k)
    (hcost : effort v dt n ≤ F) :
    max (L / V) (L^2 / F) ≤ elapsed dt k := by
  have h (j : ℕ) (hj : j < k) := hd j (hj.trans_le hk)
  exact max_le (cap_floor v dt h hV (fun j hj => hcap j (hj.trans_le hk)) hreach)
    (arrival_floor v dt h hL hF hreach ((prefix_cost v dt hk hd).trans hcost))

/-- If the remaining steps have speed at least one, every remaining turn
costs at least one unit of effort. R is a lower bound on remaining turns. -/
theorem reserve_cost (hk : k ≤ n) (hd : ∀ j < n, 0 ≤ dt j)
    (hmin : ∀ j ∈ Finset.Ico k n, 1 ≤ v j)
    (hR : R ≤ ∑ j ∈ Finset.Ico k n, v j * dt j) (hcost : effort v dt n ≤ F) :
    effort v dt k ≤ F - R := by
  have he : R ≤ ∑ j ∈ Finset.Ico k n, (v j)^2 * dt j := by
    apply hR.trans
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (by nlinarith [hmin j hj]) (hd j (Finset.mem_Ico.mp hj).2)
  rw [le_sub_iff_add_le]
  refine (add_le_add_right he _).trans ?_
  unfold effort at *
  rw [Finset.sum_range_add_sum_Ico _ hk]
  exact hcost

theorem capped_with_reserve (hk : k ≤ n) (hd : ∀ j < n, 0 ≤ dt j)
    (hL : 0 ≤ L) (hF : R < F) (hV : 0 < V) (hcap : ∀ j < n, v j ≤ V)
    (hmin : ∀ j ∈ Finset.Ico k n, 1 ≤ v j)
    (hR : R ≤ ∑ j ∈ Finset.Ico k n, v j * dt j)
    (hreach : L ≤ distance v dt k) (hcost : effort v dt n ≤ F) :
    max (L / V) (L^2 / (F - R)) ≤ elapsed dt k := by
  have h (j : ℕ) (hj : j < k) := hd j (hj.trans_le hk)
  exact max_le (cap_floor v dt h hV (fun j hj => hcap j (hj.trans_le hk)) hreach)
    (arrival_floor v dt h hL (sub_pos.mpr hF) hreach (reserve_cost v dt hk hd hmin hR hcost))

open Filter Topology PeriodicCap

/-- The effective speed budget B(s)/L comes from the travel-time inequality.
There is no separate assumption that instantaneous speed is bounded. -/
theorem subcritical_effort {ν : ℝ} (hν : 0 < ν) (hL : 0 < L)
    (B arrival : ℝ → ℝ) (hB : ∀ s, 0 < s → 0 < B s)
    (htravel : ∀ s, 0 < s → L^2 / B s ≤ arrival s)
    (hsmall : Tendsto (fun s => s * B s) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun s => peak (s + ν * arrival s) / peak s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply subcritical_peak hν hL (fun s => B s / L) arrival (fun s hs => div_pos (hB s hs) hL)
  · intro s hs
    rw [div_div_eq_mul_div, ← sq]
    exact htravel s hs
  · have he : (fun s => B s / L * s) = (fun s => s * B s / L) := by
      funext s
      ring
    rw [he]
    simpa using hsmall.div_const L

/-- Apply the obstruction to realized plans. The number of steps, prefix
length, speeds and durations can all change with the heat parameter s. -/
theorem periodic_schedule {ν : ℝ} (hν : 0 < ν) (hL : 0 < L)
    (B : ℝ → ℝ) (N K : ℝ → ℕ) (speed duration : ℝ → ℕ → ℝ)
    (hB : ∀ s, 0 < s → 0 < B s) (hk : ∀ s, 0 < s → K s ≤ N s)
    (hd : ∀ s, 0 < s → ∀ j < N s, 0 ≤ duration s j)
    (hreach : ∀ s, 0 < s → L ≤ distance (speed s) (duration s) (K s))
    (hcost : ∀ s, 0 < s → effort (speed s) (duration s) (N s) ≤ B s)
    (hsmall : Tendsto (fun s => s * B s) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun s => peak (s + ν * elapsed (duration s) (K s)) / peak s)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply subcritical_effort hν hL B (fun s => elapsed (duration s) (K s)) hB _ hsmall
  intro s hs
  have he := prefix_cost (speed s) (duration s) (hk s hs) (hd s hs)
  exact arrival_floor _ _ (fun j hj => hd s hs j (hj.trans_le (hk s hs)))
    hL.le (hB s hs) (hreach s hs) (he.trans (hcost s hs))

end
end ThreePins.ClockEffort
