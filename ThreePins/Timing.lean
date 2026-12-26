module

public import ThreePins.Sweep
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Revisiting a bearing at different times

h is the initial horizontal radius at that bearing. The hypotheses concern
the sampled quantities, not existence of a smooth flow up to an arbitrary time.
-/
@[expose] public section
namespace ThreePins.Timing
open ThreePins.Sweep Filter Topology
noncomputable section

def twoTurns (h q : ℝ) (y : ℕ → ℝ) :=
  (y 0 - y 1) / (h^2 * (1-q^2))

/-- With parabolic timing, linear drift biases the two-turn estimate
by an amount that does not tend to zero with h. -/
theorem persistent_bias (b c v : ℝ) {h q : ℝ} (hh : 0 < h)
    (hq : 0 < q) (hl : q < 1) :
    twoTurns h q (turnSignal b (v*h^2) c h q) = c-v/(1-q^2) := by
  have hd : 0 < 1-q^2 := by nlinarith
  unfold twoTurns turnSignal
  push_cast
  field_simp
  ring

/-- Subtraction at one instant removes an arbitrary common contribution. -/
theorem simultaneous (b c : ℝ) {h q : ℝ} (hh : 0 < h)
    (hq : 0 < q) (hl : q < 1) :
    twoTurns h q (fun j => b + c*(h*q^j)^2) = c := by
  simpa [twoTurns,turnSignal] using persistent_bias b c 0 hh hq hl

/-- Actual normalized reads consist of a time-dependent leading term,
angular Taylor coefficient, fourth-order remainder and tip error. -/
def reading (B C R E : ℕ → ℝ) (h q : ℝ) (j : ℕ) :=
  B j + C j * (h*q^j)^2 + R j + E j

/-- Error per reading relative to a linearly drifting leading term. -/
theorem reading_error {B C R E : ℕ → ℝ} {h q b d c K V L T ε : ℝ}
    (hh : 0 < h) (hq : 0 < q) (hl : q < 1) (he : 0 ≤ ε)
    (j : ℕ) (hj : j ≤ 2)
    (hB : |B j - (b+j*d)| ≤ V*T^2) (hC : |C j - c| ≤ L*T)
    (hR : |R j| ≤ K*h^4) (hE : |E j| ≤ ε/(h*q^j)) :
    |reading B C R E h q j - turnSignal b d c h q j| ≤
      V*T^2 + L*T*h^2 + K*h^4 + ε/(h*q^2) := by
  have hqj := pow_le_one₀ hq.le hl.le (n := j)
  have hhj : h*q^j ≤ h := by nlinarith
  have ht : 0 ≤ L*T := (abs_nonneg _).trans hC
  have hp := pow_le_pow_of_le_one hq.le hl.le hj
  have hn : |E j| ≤ ε/(h*q^2) :=
    hE.trans (div_le_div_of_nonneg_left he (by positivity)
      (mul_le_mul_of_nonneg_left hp hh.le))
  have hc : |(C j-c)*(h*q^j)^2| ≤ L*T*h^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (h*q^j))]
    exact mul_le_mul hC (pow_le_pow_left₀ (by positivity) hhj 2) (sq_nonneg _) ht
  rw [show reading B C R E h q j - turnSignal b d c h q j =
    B j - (b+j*d) + (C j-c)*(h*q^j)^2 + R j + E j by
      unfold reading turnSignal; ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hB hc)) hR)) hn)

/-- A finite time, finite precision bound for the three-turn experiment. -/
theorem timed_bound {B C R E : ℕ → ℝ} {h q b d c K V L T ε : ℝ}
    (hh : 0 < h) (hq : 0 < q) (hl : q < 1) (he : 0 ≤ ε)
    (hB : ∀ j : ℕ, j ≤ 2 → |B j - (b+j*d)| ≤ V*T^2)
    (hC : ∀ j : ℕ, j ≤ 2 → |C j - c| ≤ L*T)
    (hR : ∀ j : ℕ, j ≤ 2 → |R j| ≤ K*h^4)
    (hE : ∀ j : ℕ, j ≤ 2 → |E j| ≤ ε/(h*q^j)) :
    |threeTurns h q (reading B C R E h q) - c| ≤
      4*(V*T^2 + L*T*h^2 + K*h^4 + ε/(h*q^2))/(h^2*(1-q^2)^2) := by
  let e := fun j => reading B C R E h q j - turnSignal b d c h q j
  have aux (j : ℕ) (hj : j ≤ 2) :
      |e j| ≤ V*T^2 + L*T*h^2 + K*h^4 + ε/(h*q^2) :=
    reading_error hh hq hl he j hj (hB j hj) (hC j hj) (hR j hj) (hE j hj)
  have h := three_turn_noise b d c (e:=e) hh hq hl
    (aux 0 (by decide)) (aux 1 (by decide)) (aux 2 (by decide))
  simpa [e] using h

/-- Exact worst-case constant when the raw error at turn j has size at
most ε/(h q^j) after projecting and dividing by the horizontal radius. -/
theorem sharp_noise {h q ε : ℝ} (hh : 0 < h) (hq : 0 < q)
    (hl : q < 1) {e : ℕ → ℝ}
    (hE : ∀ j : ℕ, j ≤ 2 → |e j| ≤ ε/(h*q^j)) :
    |threeTurns h q e| ≤ ε/(q^2*(1-q)^2*h^3) := by
  have hd : 0 < 1-q^2 := by nlinarith
  have hg : 0 < 1-q := by linarith
  unfold threeTurns
  rw [abs_div, abs_of_pos (show 0 < h^2*(1-q^2)^2 by positivity)]
  have hn : |e 0 - 2*e 1 + e 2| ≤ ε/(h*q^0) + 2*(ε/(h*q^1)) + ε/(h*q^2) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hE 0 (by decide)) ?_)) (hE 2 (by decide)))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hE 1 (by decide)) (by norm_num)
  refine (div_le_div_of_nonneg_right hn (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem noise_attained {h q ε : ℝ} (hh : 0 < h) (hq : 0 < q) (hl : q < 1) :
    threeTurns h q (fun j => (-1:ℝ)^j * ε/(h*q^j)) =
      ε/(q^2*(1-q)^2*h^3) := by
  have hd : 0 < 1-q^2 := by nlinarith
  have hg : 0 < 1-q := by linarith
  unfold threeTurns
  field_simp
  ring

/-- Uniformly shrinking turn period T = κ h² with error budget ε = δ h⁵.
The leading offset and drift may depend on h. -/
theorem parabolic_limit (B C R E : ℝ → ℕ → ℝ) (b d : ℝ → ℝ)
    {q δ : ℝ} (c K V L κ : ℝ)
    (hq : 0 < q) (hl : q < 1) (hδ : 0 ≤ δ)
    (hB : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, j ≤ 2 →
      |B h j - (b h + j*d h)| ≤ V*(κ*h^2)^2)
    (hC : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, j ≤ 2 → |C h j - c| ≤ L*(κ*h^2))
    (hR : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, j ≤ 2 → |R h j| ≤ K*h^4)
    (hE : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : ℕ, j ≤ 2 → |E h j| ≤ (δ*h^5)/(h*q^j)) :
    Tendsto (fun h => threeTurns h q (reading (B h) (C h) (R h) (E h) h q))
      (𝓝[>] (0:ℝ)) (𝓝 c) := by
  let F := 4*(V*κ^2+L*κ+K+δ/q^2)/(1-q^2)^2
  have t : Tendsto (fun h : ℝ => F*h^2) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hz.pow 2).const_mul F
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ t
  filter_upwards [self_mem_nhdsWithin, hB,hC,hR,hE] with h hh hb hc hr he
  have hp : 0 < h := hh
  have hd : 0 < 1-q^2 := by nlinarith
  rw [Real.dist_eq]
  refine (timed_bound hp hq hl (show 0 ≤ δ*h^5 by positivity) hb hc hr he).trans ?_
  apply le_of_eq
  unfold F
  field_simp

end
end ThreePins.Timing
