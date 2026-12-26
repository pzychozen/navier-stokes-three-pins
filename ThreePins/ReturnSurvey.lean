module

public import ThreePins.TorusSpin

/-! Angular retracing and the value of a returned measurement mask. -/
@[expose] public section
namespace ThreePins.ReturnSurvey

theorem retrace (j s q : ℝ) : j+s-s*(1-q) = j+s*q := by ring

theorem reverse_phase (j s k m : ℤ) : (j+s)*m - s*(m-k) = j*m + s*k := by ring

theorem reversed_height (q : ℝ) :
    -Real.cos (Real.pi*(1-q)) = Real.cos (Real.pi*q) := by
  rw [mul_sub, mul_one, Real.cos_pi_sub, neg_neg]

theorem reversed_radius (q : ℝ) :
    Real.sin (Real.pi*(1-q)) = Real.sin (Real.pi*q) := by
  rw [mul_sub, mul_one, Real.sin_pi_sub]

theorem coverage (d x : ℝ) (hx : 0 ≤ x) : (min d x)^2 ≤ d^2 := by
  rcases le_total d x with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    nlinarith

-- Cost is the conditional expected loss including future independent faults.
-- Any fixed action is an admissible response after each history.
theorem feedback_bound {Z A : Type} (states : Finset Z) (w : Z → ℝ)
    (loss : Z → A → ℝ) (act : Z → A) (fixed : A)
    (hw : ∀ z ∈ states, 0 ≤ w z)
    (best : ∀ z ∈ states, ∀ a, loss z (act z) ≤ loss z a) :
    ∑ z ∈ states, w z * loss z (act z) ≤ ∑ z ∈ states, w z * loss z fixed := by
  exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (best z hz fixed) (hw z hz)

theorem strict_feedback {Z A : Type} (states : Finset Z) (w : Z → ℝ)
    (loss : Z → A → ℝ) (act : Z → A) (fixed : A)
    (hw : ∀ z ∈ states, 0 ≤ w z)
    (best : ∀ z ∈ states, ∀ a, loss z (act z) ≤ loss z a)
    (wins : ∃ z ∈ states, 0 < w z ∧ loss z (act z) < loss z fixed) :
    ∑ z ∈ states, w z * loss z (act z) < ∑ z ∈ states, w z * loss z fixed := by
  obtain ⟨i,hi,pos,h⟩ := wins
  exact Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left (best z hz fixed) (hw z hz))
    ⟨i,hi,mul_lt_mul_of_pos_left h pos⟩

-- At j + a/b the extra phase in turns is k*j + k*a/b.
theorem displaced_alias (k j a b : ℕ) (h : Nat.Coprime b a) :
    b ∣ b*(k*j) + a*k ↔ b ∣ k := by
  rw [Nat.dvd_add_right (dvd_mul_right b (k*j))]
  exact ⟨h.dvd_of_dvd_mul_left, fun hk => dvd_mul_of_dvd_right hk a⟩

theorem combined_alias (k b d : ℕ) :
    (b ∣ k ∧ d ∣ k) ↔ Nat.lcm b d ∣ k :=
  ⟨fun h => Nat.lcm_dvd h.1 h.2, fun h =>
    ⟨dvd_trans (Nat.dvd_lcm_left b d) h, dvd_trans (Nat.dvd_lcm_right b d) h⟩⟩

theorem timing_menu (k : ℕ) : (2 ∣ k ∧ 3 ∣ k ∧ 4 ∣ k) ↔ 12 ∣ k := by omega

theorem extra_fifth (k : ℕ) : (12 ∣ k ∧ 5 ∣ k) ↔ 60 ∣ k := by omega

end ThreePins.ReturnSurvey
