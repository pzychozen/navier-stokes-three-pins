module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic.Ring

/-!
# Angular aliases and matched spiral sampling

The readout is the real part of an arbitrary complex amplitude times
exp(-i m θ). Its amplitude may include any radial weight and phase.
All four copies at a given sampling point must see the same field.
These are measurement identities, independent of the flow equations.
-/

@[expose] public section
namespace ThreePins.Water

noncomputable section

open Real

def wave (m : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-(m * (θ : ℂ) * Complex.I))

theorem wave_add (m : ℕ) (θ δ : ℝ) :
    wave m (θ + δ) = wave m θ * wave m δ := by
  unfold wave
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem wave_mul_nat (m : ℕ) (θ : ℝ) (k : ℕ) :
    wave m (θ * k) = wave m θ ^ k := by
  unfold wave
  rw [← Complex.exp_natCast_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

theorem wave_step {n : ℕ} (h : n ≠ 0) (m : ℕ) :
    wave m (2 * π / n) = 1 ↔ n ∣ m := by
  unfold wave
  rw [Complex.exp_neg, inv_eq_one]
  rw [← Complex.exp_two_pi_mul_I_mul_div_eq_one_iff h]
  push_cast
  ring_nf

theorem wave_turn (m : ℕ) : wave m (2 * π) = 1 := by
  simpa using (wave_step (n:=1) one_ne_zero m).mpr (one_dvd m)

/-- One equally spaced turn, at a fixed amplitude. -/
def uniform (n m : ℕ) (z : ℂ) (θ : ℝ) : ℂ :=
  (∑ k ∈ Finset.range n, z * wave m (θ + (2 * π / n) * k)) / n

theorem uniform_response {n : ℕ} (h : n ≠ 0) (m : ℕ) (z : ℂ) (θ : ℝ) :
    uniform n m z θ = if n ∣ m then z * wave m θ else 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h
  have full : wave m (2 * π / n) ^ n = 1 := by
    rw [← wave_mul_nat, div_mul_cancel₀ _ hn, wave_turn]
  unfold uniform
  simp only [wave_add, wave_mul_nat, ← mul_assoc, ← Finset.mul_sum]
  split
  next ha =>
    rw [(wave_step h m).mpr ha]
    simp
    field_simp
  next ha =>
    rw [geom_sum_eq (mt (wave_step h m).mp ha), full]
    simp

theorem uniform_six_eight_twelve (z : ℂ) (θ : ℝ) :
    uniform 6 6 z θ = z * wave 6 θ ∧ uniform 6 8 z θ = 0 ∧
    uniform 8 8 z θ = z * wave 8 θ ∧ uniform 8 6 z θ = 0 ∧
    uniform 12 6 z θ = 0 ∧ uniform 12 8 z θ = 0 := by
  simp [uniform_response (n:=6) (by decide), uniform_response (n:=8) (by decide),
    uniform_response (n:=12) (by decide)]

theorem opposing_endpoints (m : ℕ) (h : 2 ∣ m) (θ : ℝ) :
    wave m (θ + π) = wave m θ := by
  have w := (wave_step (n:=2) (by decide) m).mpr h
  rw [show 2 * π / (2 : ℕ) = π by push_cast; ring] at w
  rw [wave_add, w, mul_one]

theorem wave_half {m : ℕ} (h : m ≠ 0) : wave m (π / m) = -1 := by
  have h' : (m : ℂ) ≠ 0 := by exact_mod_cast h
  unfold wave
  rw [Complex.exp_neg]
  push_cast
  rw [mul_div_cancel₀ _ h', Complex.exp_pi_mul_I]
  simp

/-- Two replicated pin readings, and then all four. -/
def pairRead (δ : ℝ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (f θ + f (θ + δ)) / 2

def four (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  pairRead (π/8) (pairRead (π/6) f) θ

def response (m : ℕ) : ℂ :=
  (1 + wave m (π/6)) * (1 + wave m (π/8)) / 4

theorem four_wave (m : ℕ) (z : ℂ) (θ : ℝ) :
    four (fun φ => z * wave m φ) θ = z * wave m θ * response m := by
  simp only [four, pairRead, wave_add, response]
  ring

theorem response_six : response 6 = 0 := by
  have w := wave_half (m:=6) (by decide)
  norm_num at w
  simp [response, w]

theorem response_eight : response 8 = 0 := by
  have w := wave_half (m:=8) (by decide)
  norm_num at w
  simp [response, w]

theorem response_forty_eight : response 48 = 1 := by
  have w : wave 48 (π/6) = 1 := by
    rw [show π/6 = 2 * π / (12 : ℕ) by push_cast; ring]
    exact (wave_step (by decide) 48).mpr (by decide)
  have u : wave 48 (π/8) = 1 := by
    rw [show π/8 = 2 * π / (16 : ℕ) by push_cast; ring]
    exact (wave_step (by decide) 48).mpr (by decide)
  rw [response, w, u]
  norm_num

/-- The second start at 30 degrees cancels mode six. -/
theorem pair_six (z : ℂ) (θ : ℝ) :
    pairRead (π/6) (fun φ => z * wave 6 φ) θ = 0 := by
  have w := wave_half (m:=6) (by decide)
  norm_num at w
  simp [pairRead, wave_add, w]

/-- That same pair cannot cancel a nonzero eighth harmonic. -/
theorem pair_eight {z : ℂ} (hz : z ≠ 0) (θ : ℝ) :
    pairRead (π/6) (fun φ => z * wave 8 φ) θ ≠ 0 := by
  have w : wave 8 (π/6) ≠ -1 := by
    intro h
    have u : wave 8 (2*π / (6 : ℕ)) = 1 := by
      rw [show 2*π / (6 : ℕ) = π/6 + π/6 by push_cast; ring, wave_add, h]
      norm_num
    exact (by decide : ¬ (6:ℕ) ∣ 8) ((wave_step (by decide) 8).mp u)
  have hp : 1 + wave 8 (π/6) ≠ 0 := by
    intro h
    rw [add_comm] at h
    exact w (eq_neg_of_add_eq_zero_left h)
  have hn : wave 8 θ ≠ 0 := Complex.exp_ne_zero _
  simp only [pairRead, wave_add, ← mul_assoc]
  rw [← mul_one_add]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hz hn) hp) (by norm_num)

/-- A constant angular mean together with the two recorded angular modes. -/
def signal (c a b : ℂ) (θ : ℝ) : ℂ :=
  c + a * wave 6 θ + b * wave 8 θ

theorem four_add (f g : ℝ → ℂ) (θ : ℝ) :
    four (fun φ => f φ + g φ) θ = four f θ + four g θ := by
  unfold four pairRead
  ring

theorem four_constant (c : ℂ) (θ : ℝ) :
    four (fun _ => c) θ = c := by
  unfold four pairRead
  ring

theorem matched_mean (c a b : ℂ) (θ : ℝ) :
    four (signal c a b) θ = c := by
  unfold signal
  rw [four_add (fun φ => c + a * wave 6 φ) (fun φ => b * wave 8 φ),
      four_add (fun _ => c) (fun φ => a * wave 6 φ), four_constant, four_wave, four_wave,
      response_six, response_eight]
  ring

/-- Arbitrary angles, radii, and sample weights. Each mode's amplitude can
change with radius, provided that it is held fixed within the four copies. -/
theorem matched_spiral (n : ℕ) (θ radius : ℕ → ℝ) (w : ℕ → ℂ)
    (c a b : ℝ → ℂ) :
    (∑ k ∈ Finset.range n, w k * four
      (signal (c (radius k)) (a (radius k)) (b (radius k))) (θ k)) =
    ∑ k ∈ Finset.range n, w k * c (radius k) := by
  simp only [matched_mean]

theorem survives_forty_eight (z : ℂ) (θ : ℝ) :
    four (fun φ => z * wave 48 φ) θ = z * wave 48 θ := by
  rw [four_wave, response_forty_eight, mul_one]

/-- Example with geometric amplitude ratio r at consecutive samples.
This uses a simple radial weight, separate from the Gaussian in the table. -/
def twelveSpiral (r : ℝ) : ℂ :=
  (∑ k ∈ Finset.range 12, (r : ℂ)^k * wave 6 (π/6 * k)) / 12

theorem spiral_leakage {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    twelveSpiral r ≠ 0 := by
  have w := wave_half (m:=6) (by decide)
  norm_num at w
  have h : -(r : ℂ) ≠ 1 := by
    exact_mod_cast (show -r ≠ 1 from ne_of_lt ((neg_neg_of_pos hr).trans zero_lt_one))
  have u : (r : ℂ)^12 ≠ 1 := by
    exact_mod_cast (ne_of_lt (pow_lt_one₀ hr.le hs (by decide : (12:ℕ) ≠ 0)))
  simp only [twelveSpiral, wave_mul_nat, w, ← mul_pow, mul_neg, mul_one]
  rw [geom_sum_eq h, Even.neg_pow (by decide : Even (12:ℕ))]
  exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr u) (sub_ne_zero.mpr h)) (by norm_num)

/-- The exact continuous integral vanishes for every positive angular mode. -/
theorem angular_integral {m : ℕ} (h : m ≠ 0) (a : ℂ) :
    (∫ θ in (0 : ℝ)..2*π, a * wave m θ) = 0 := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h
  have c : -(m * Complex.I) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hm Complex.I_ne_zero)
  have form : wave m = fun θ : ℝ => Complex.exp (-(m * Complex.I) * θ) := by
    funext θ
    unfold wave
    congr 1
    ring
  have hu := wave_turn m
  rw [form] at hu
  rw [form, intervalIntegral.integral_const_mul, integral_exp_mul_complex c]
  dsimp only at hu
  rw [hu]
  simp

theorem norm_wave (m : ℕ) (θ : ℝ) : ‖wave m θ‖ = 1 := by
  simp [wave, Complex.norm_exp]

/-- Each pair is a convex average. Neither the half-turn cancellations
nor the two successive averages require a small denominator. -/
theorem pair_noise (f : ℝ → ℂ) (θ δ ε : ℝ)
    (h₀ : ‖f θ‖ ≤ ε) (h₁ : ‖f (θ + δ)‖ ≤ ε) :
    ‖pairRead δ f θ‖ ≤ ε := by
  rw [pairRead, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans (by rw [mul_two]; exact add_le_add h₀ h₁)

theorem matched_noise (c a b : ℂ) (θ ε : ℝ) (e : ℝ → ℂ)
    (h : ∀ φ, ‖e φ‖ ≤ ε) :
    ‖four (fun φ => signal c a b φ + e φ) θ - c‖ ≤ ε := by
  rw [four_add, matched_mean, add_sub_cancel_left]
  unfold four
  exact pair_noise _ _ _ _ (pair_noise _ _ _ _ (h _) (h _))
    (pair_noise _ _ _ _ (h _) (h _))

/-- A changed radius or time may change each coefficient separately.
The bound compares with a common reference, with no restriction on the
relative directions of the three complex perturbations. -/
theorem drifting_amplitudes (c a b : ℂ) (C A B : ℝ → ℂ) (θ εc εa εb : ℝ)
    (hc : ∀ φ, ‖C φ - c‖ ≤ εc)
    (ha : ∀ φ, ‖A φ - a‖ ≤ εa)
    (hb : ∀ φ, ‖B φ - b‖ ≤ εb) :
    ‖four (fun φ => signal (C φ) (A φ) (B φ) φ) θ - c‖ ≤ εc + εa + εb := by
  let e := fun φ => signal (C φ - c) (A φ - a) (B φ - b) φ
  have eq : (fun φ => signal (C φ) (A φ) (B φ) φ) =
      fun φ => signal c a b φ + e φ := by
    funext φ
    unfold e signal
    ring
  rw [eq]
  apply matched_noise
  intro φ
  unfold e signal
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hc _) ?_)) ?_)
  · rw [norm_mul, norm_wave, mul_one]
    exact ha _
  · rw [norm_mul, norm_wave, mul_one]
    exact hb _

/-- The negative aliases for an arbitrary offset π/n are precisely the
odd multiples of n. -/
theorem negative_alias {n : ℕ} (h : n ≠ 0) (m : ℕ) :
    wave m (π / n) = -1 ↔ n ∣ m ∧ ¬(2*n) ∣ m := by
  have two : wave m (π / n) ^ 2 = 1 ↔ n ∣ m := by
    rw [sq, ← wave_add, show π / n + π / n = 2*π / n by ring, wave_step h]
  have one : wave m (π / n) = 1 ↔ (2*n) ∣ m := by
    rw [show π / n = 2 * π / ((2*n : ℕ) : ℝ) by push_cast; ring,
      wave_step (mul_ne_zero (by decide) h)]
  rw [← two, ← one]
  constructor
  · intro ha
    rw [ha]
    norm_num
  · rintro ⟨hsq, hn⟩
    exact (sq_eq_one_iff.mp hsq).resolve_left hn

theorem cancelled_modes (m : ℕ) :
    response m = 0 ↔ (6 ∣ m ∧ ¬12 ∣ m) ∨ (8 ∣ m ∧ ¬16 ∣ m) := by
  have s := negative_alias (n:=6) (by decide) m
  have e := negative_alias (n:=8) (by decide) m
  norm_num at s e
  rw [response, div_eq_zero_iff, mul_eq_zero, add_comm (1:ℂ), add_comm (1:ℂ),
    eq_neg_iff_add_eq_zero.symm, eq_neg_iff_add_eq_zero.symm, s, e]
  norm_num

/-- The four real measured tangential readings at a common radius. -/
def realFour (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (f θ + f (θ + π/6) + f (θ + π/8) + f (θ + π/8 + π/6)) / 4

theorem real_match (c a b : ℂ) (θ : ℝ) :
    realFour (fun φ => (signal c a b φ).re) θ = c.re := by
  have h := congrArg Complex.re (matched_mean c a b θ)
  rw [← h]
  simp only [realFour, four, pairRead, Complex.add_re, Complex.div_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
  ring

theorem true_angular_mean (c a b : ℂ) :
    (∫ φ in (0 : ℝ)..2*π, (signal c a b φ).re) / (2*π) = c.re := by
  have hc : IntervalIntegrable (fun _ => c) MeasureTheory.volume 0 (2*π) :=
    intervalIntegrable_const
  have hw (z : ℂ) (m : ℕ) :
      IntervalIntegrable (fun φ => z * wave m φ) MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    unfold wave
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)
  have hi := intervalIntegral.intervalIntegral_re ((hc.add (hw a 6)).add (hw b 8))
  change (∫ φ in (0 : ℝ)..2*π, (signal c a b φ).re) =
    (∫ φ in (0 : ℝ)..2*π, signal c a b φ).re at hi
  rw [hi]
  unfold signal
  rw [intervalIntegral.integral_add (hc.add (hw a 6)) (hw b 8),
    intervalIntegral.integral_add hc (hw a 6), angular_integral (by decide),
    angular_integral (by decide), intervalIntegral.integral_const]
  simp [Real.pi_ne_zero, mul_div_cancel_left₀]

theorem matched_true_mean (c a b : ℂ) (θ : ℝ) :
    realFour (fun φ => (signal c a b φ).re) θ =
      (∫ φ in (0 : ℝ)..2*π, (signal c a b φ).re) / (2*π) := by
  rw [real_match, true_angular_mean]

end
end ThreePins.Water
