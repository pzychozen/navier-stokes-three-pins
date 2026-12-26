module

public import ThreePins.ClockBudget
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite-speed obstruction for the mean-subtracted periodic heat peak

At the center each pair of signed frequencies ±(n+1) contributes
2 exp(−a(n+1)²). Work directly with this series. The Fourier representation
of the periodic heat kernel is the input, without use of an image sum.
-/

@[expose] public section

namespace ThreePins.PeriodicCap

noncomputable section

open Filter Topology Real

def mode (a : ℝ) (n : ℕ) := Real.exp (-(a*((n:ℝ)+1)^2))

def peak (a : ℝ) := 2 * ∑' n : ℕ, mode a n

variable {a s ν t L : ℝ}

theorem majorant (ha : 0 < a) (n : ℕ) :
    mode a n ≤ exp (1/4) * exp (-√a) * exp (-√a)^n := by
  unfold mode
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h := sq_nonneg (√a * ((n:ℝ)+1) - 1/2)
  have he : (√a * ((n:ℝ)+1))^2 = a*((n:ℝ)+1)^2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
  nlinarith only [h, he]

theorem geometric (ha : 0 < a) :
    Summable (fun n : ℕ => exp (1/4) * exp (-√a) * exp (-√a)^n) := by
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.sqrt_pos_of_pos ha)))).mul_left _

theorem convergence (ha : 0 < a) : Summable (mode a) :=
  (geometric ha).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (majorant ha)

theorem positive (ha : 0 < a) : 0 < peak a := by
  exact mul_pos (by norm_num)
    ((convergence ha).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _))

theorem upper (ha : 0 < a) : peak a ≤ 2 * exp (1/4) / √a := by
  have hp := Real.sqrt_pos_of_pos ha
  have he := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
  have h := (convergence ha).tsum_le_tsum (majorant ha) (geometric ha)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le he] at h
  refine (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  have hb : exp (-√a) * √a ≤ 1 - exp (-√a) := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp (√a)
    field_simp
    linarith
  have h0 : 0 < 1-exp (-√a) := by linarith
  field_simp
  linarith only [hb]

theorem lower (ha : 0 < a) (hu : a ≤ 1) : exp (-1) / √a ≤ peak a := by
  have hp := Real.sqrt_pos_of_pos ha
  let N := ⌊1 / √a⌋₊
  have h1 : 1 ≤ 1 / √a := by
    rw [le_div_iff₀ hp, one_mul]
    simpa using Real.sqrt_le_sqrt hu
  have hn : 1 ≤ (N:ℝ) := by
    have h : 0 < N := Nat.floor_pos.mpr h1
    exact_mod_cast h
  have hcount : 1 / √a ≤ 2 * (N:ℝ) := by
    have h : 1 / √a < (N:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hc : ∀ n ∈ Finset.range N, exp (-1) ≤ mode a n := by
    intro n h
    have h' : (n:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp h
    have hb := h'.trans (Nat.floor_le (by positivity : (0:ℝ) ≤ 1 / √a))
    rw [le_div_iff₀ hp] at hb
    have he := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow, Real.sq_sqrt ha.le, one_pow] at he
    unfold mode
    rw [Real.exp_le_exp]
    linarith
  have hs := (Finset.sum_le_sum hc).trans ((convergence ha).sum_le_tsum (Finset.range N)
    (fun _ _ => (Real.exp_pos _).le))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  unfold peak
  rw [div_eq_mul_inv] at hcount ⊢
  linarith only [hs, mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-1)).le]

/-- A width-independent comparison with the isolated-image fraction. -/
def C : ℝ := 2 * exp (5/4)

theorem compare (hs : 0 < s) (hu : s ≤ 1) (ha : 0 < a) :
    peak a / peak s ≤ C * √(s / a) := by
  have h := div_le_div_of_nonneg_left (positive ha).le
    (by positivity) (lower hs hu)
  refine h.trans ((div_le_div_of_nonneg_right (upper ha) (by positivity)).trans ?_)
  unfold C
  rw [Real.sqrt_div hs.le, show (5/4:ℝ) = 1/4 + 1 by norm_num, Real.exp_add, Real.exp_neg]
  apply le_of_eq
  field_simp

theorem subcritical_peak (hν : 0 < ν) (hL : 0 < L) (cap arrival : ℝ → ℝ)
    (hp : ∀ a, 0 < a → 0 < cap a) (htravel : ∀ a, 0 < a → L / cap a ≤ arrival a)
    (hslow : Tendsto (fun a => cap a * a) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun a => peak (a + ν * arrival a) / peak a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (ClockBudget.subcritical_speed hν hL cap arrival hp htravel hslow).const_mul C
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 0 < a := ha
    have ht : 0 < arrival a := (div_pos hL (hp a ha')).trans_le (htravel a ha')
    exact div_nonneg (positive (by positivity : 0 < a + ν * arrival a)).le (positive ha').le
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with a ha h1
    have ha' : 0 < a := ha
    have ht : 0 < arrival a := (div_pos hL (hp a ha')).trans_le (htravel a ha')
    exact compare ha' h1.le (by positivity : 0 < a + ν * arrival a)

theorem fixed_cap (hν : 0 < ν) (hL : 0 < L) {V : ℝ} (hV : 0 < V)
    (arrival : ℝ → ℝ) (htravel : ∀ a, 0 < a → L / V ≤ arrival a) :
    Tendsto (fun a => peak (a + ν * arrival a) / peak a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply subcritical_peak hν hL (fun _ => V) arrival (fun _ _ => hV) htravel
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi (0:ℝ)) (tendsto_id.const_mul V : Tendsto _ (𝓝 (0:ℝ)) _))


/-- A matching bound in the opposite direction while the later heat
parameter is still at most one. -/
theorem reverse_compare (ha : 0 < a) (hu : a ≤ 1) (hs : 0 < s) :
    √(s / a) / C ≤ peak a / peak s := by
  have h := compare ha hu hs
  have hp := positive ha
  have hq := positive hs
  have hc : 0 < C := by unfold C; positivity
  rw [Real.sqrt_div ha.le] at h
  rw [Real.sqrt_div hs.le]
  field_simp at h ⊢
  linarith only [h]

theorem inverse_width_floor (hs : 0 < s) (hν : 0 < ν) (hL : 0 < L) {K : ℝ}
    (hK : 0 < K) (hu : s + ν * (L / (K/s)) ≤ 1) :
    √(K / (K + ν * L)) / C ≤ peak (s + ν * (L / (K/s))) / peak s := by
  rw [← ClockBudget.inverse_width hs hν hL hK]
  exact reverse_compare (by positivity) hu hs

end
end ThreePins.PeriodicCap
