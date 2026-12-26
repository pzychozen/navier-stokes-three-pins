module

public import ThreePins.Spin
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Whole histories of planar samples

For every finite sine series we check the unforced equations in the same
Cartesian differential operators as the affine core. All frequencies have
the same planar trace and center gradient. Then we construct windowed
spectra and prove an arbitrarily large gap in the cubic volume integrals
for identical planar observations. Spectral sums are proved directly.
The Parseval interpretation, heat maximum principle and quantitative
gradient error bound remain the paper arguments in analysis/history.md.
-/

@[expose] public section

namespace ThreePins.History

noncomputable section

open ThreePins.Spin Real

variable {ι : Type} [Fintype ι] (ν : ℝ) (k : ι → ℕ) (a : ι → ℝ)

def amp (t : ℝ) (i : ι) : ℝ :=
  a i * Real.exp ((-ν * (4 + (k i : ℝ)^2)) * t)

def profile (t z : ℝ) : ℝ :=
  ∑ i, amp ν k a t i * sin (k i * z)

def slope (t z : ℝ) : ℝ :=
  ∑ i, amp ν k a t i * (cos (k i * z) * k i)

def curvature (t z : ℝ) : ℝ :=
  ∑ i, -((k i : ℝ)^2) * (amp ν k a t i * sin (k i * z))

theorem profile_dz (t z : ℝ) : HasDerivAt (profile ν k a t) (slope ν k a t z) z := by
  unfold profile slope
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [mul_one] using
    (((hasDerivAt_id' z).const_mul (k i : ℝ)).sin.const_mul (amp ν k a t i))

theorem profile_dzz (t z : ℝ) :
    HasDerivAt (slope ν k a t) (curvature ν k a t z) z := by
  unfold slope curvature
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' z).const_mul (k i : ℝ)).cos.mul_const
    (k i : ℝ)).const_mul (amp ν k a t i) using 1
  ring

theorem profile_dt (t z : ℝ) :
    HasDerivAt (fun s => profile ν k a s z)
      (ν * (curvature ν k a t z - 4 * profile ν k a t z)) t := by
  unfold curvature profile
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  unfold amp
  convert ((((hasDerivAt_id' t).const_mul (-ν * (4 + (k i : ℝ)^2))).exp).const_mul
    (a i)).mul_const (sin (k i * z)) using 1
  ring

def shear (t : ℝ) (x : Vec) : Vec :=
  ![Real.exp (-ν*t) * sin (x 1) + sin (2*x 1) * profile ν k a t (x 2), 0, 0]

def dy (t : ℝ) (x : Vec) : ℝ :=
  Real.exp (-ν*t) * cos (x 1) + cos (2*x 1) * 2 * profile ν k a t (x 2)

def dz (t : ℝ) (x : Vec) : ℝ := sin (2*x 1) * slope ν k a t (x 2)

theorem shear_gradient (t : ℝ) (x : Vec) :
    spatial (shear ν k a t) x =
    ![![0, dy ν k a t x, dz ν k a t x], 0, 0] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [spatial, partialAt, shear, basis]
  · have h := (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
    simpa [dy] using ((h.sin.const_mul (Real.exp (-ν*t))).fun_add
      ((h.const_mul 2).sin.mul_const (profile ν k a t (x 2)))).deriv
  · have h := (hasDerivAt_id' (0 : ℝ)).const_add (x 2)
    simpa [dz, Function.comp_def] using
      ((((profile_dz ν k a t (x 2+0)).comp 0 h).const_mul (sin (2*x 1))).const_add
        (Real.exp (-ν*t) * sin (x 1))).deriv

theorem shear_divergence (t : ℝ) (x : Vec) :
    trace (spatial (shear ν k a t) x) = 0 := by simp [trace, shear_gradient]

theorem planar_reading (t : ℝ) (x : Vec) (hz : x 2 = 0) :
    shear ν k a t x = ![Real.exp (-ν*t) * sin (x 1), 0, 0] := by
  simp [shear, hz, profile]

theorem center_gradient (t : ℝ) :
    spatial (shear ν k a t) 0 = ![![0, Real.exp (-ν*t), 0], 0, 0] := by
  simp [shear_gradient, dy, dz, profile]

theorem shear_laplacian (t : ℝ) (x : Vec) :
    laplacian (shear ν k a t) x =
      ![-Real.exp (-ν*t)*sin (x 1) + sin (2*x 1) *
        (curvature ν k a t (x 2) - 4 * profile ν k a t (x 2)), 0, 0] := by
  funext i
  fin_cases i <;> simp [laplacian, Fin.sum_univ_succ, shear_gradient, partialAt, basis, dy, dz]
  have hy := (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
  have hz := (hasDerivAt_id' (0 : ℝ)).const_add (x 2)
  have dyy := ((hy.cos.const_mul (Real.exp (-ν*t))).fun_add
      (((hy.const_mul 2).cos.mul_const 2).mul_const (profile ν k a t (x 2)))).deriv
  have dzz := ((profile_dzz ν k a t (x 2+0)).comp 0 hz).deriv
  simp at dyy
  simp [Function.comp_def] at dzz
  rw [dyy, dzz]
  ring

theorem shear_momentum (t : ℝ) (x : Vec) :
    momentum ν (shear ν k a) (fun _ => 0) t x = 0 := by
  have dt := (((((hasDerivAt_id' t).const_mul (-ν)).exp).mul_const (sin (x 1))).fun_add
     ((profile_dt ν k a t (x 2)).const_mul (sin (2*x 1)))).deriv
  funext i
  fin_cases i <;> simp [momentum, shear_gradient, shear_laplacian,
    Fin.sum_univ_succ, partialAt, shear]
  simp at dt
  rw [dt]
  ring

theorem profile_period (t z : ℝ) :
    profile ν k a t (z + 2*π) = profile ν k a t z := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, Real.sin_add_nat_mul_two_pi]

theorem shear_period (t : ℝ) (x : Vec) (j : Fin 3) :
    shear ν k a t (x + (2*π) • basis j) = shear ν k a t x := by
  fin_cases j <;> simp [shear, basis, profile_period]
  have h := Real.sin_add_nat_mul_two_pi (2*x 1) 2
  norm_num at h
  rw [mul_add, h]
  exact Or.inl rfl

/-- The three sine coefficients of one windowed term. -/
theorem frequency_block (x z : ℝ) :
    sin z ^ 2 * sin x = sin x / 2 - sin (x - 2*z) / 4 - sin (x + 2*z) / 4 := by
  rw [Real.sin_sub, Real.sin_add, Real.cos_two_mul']
  linear_combination sin x / 2 * Real.sin_sq_add_cos_sq z

theorem separated_blocks {i j : ℕ} (h : i < j) :
    8*(i+1)+2 < 8*(j+1)-2 := by omega

theorem spectral_weight (w : ι → ℝ) (σ : ι → ℝ)
    (hσ : ∀ i, σ i ^ 2 = 1) (t : ℝ) :
    ∑ i, w i * amp ν k (fun j => σ j * a j) t i ^ 2 =
    ∑ i, w i * amp ν k a t i ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [amp, mul_pow, hσ, one_mul]

/-- Two lists of signs. The first half is P in either list. The second
half is Q for the first list and minus Q for the second. -/
def signAt : ℕ → Bool → ℕ → ℝ
  | 0, _, _ => 1
  | m+1, b, i => if i < 2^m then signAt m false i
                  else (if b then -1 else 1) * signAt m true (i - 2^m)

theorem sign_sq (m : ℕ) (b : Bool) (i : ℕ) : signAt m b i ^ 2 = 1 := by
  induction m generalizing b i with
  | zero => simp [signAt]
  | succ m ih =>
    rw [signAt]
    split
    · exact ih _ _
    · cases b <;> simp [ih]

/-- Starting at exponent one makes the imaginary part the desired sine sum. -/
def poly (m : ℕ) (b : Bool) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (2^m), (signAt m b i : ℂ) * w^(i+1)

theorem poly_step (m : ℕ) (b : Bool) (w : ℂ) :
    poly (m+1) b w =
      poly m false w + (if b then -1 else 1) * w^(2^m) * poly m true w := by
  unfold poly
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [signAt, ite_eq_left (Finset.mem_range.mp hi)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [signAt, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, add_assoc, pow_add]
    cases b <;> simp <;> ring

theorem poly_balance (m : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖poly m false w‖^2 + ‖poly m true w‖^2 = 2 * (2:ℝ)^m := by
  induction m with
  | zero => simp [poly, signAt, hw]; norm_num
  | succ m ih =>
    have h : Complex.normSq (w^(2^m)) = 1 := by
      rw [← Complex.sq_norm, norm_pow, hw, one_pow, one_pow]
    rw [poly_step, poly_step]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, ← sub_eq_add_neg,
      Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul, h]
    rw [Complex.sq_norm, Complex.sq_norm] at ih
    rw [pow_succ]
    linarith

def sineSum (n : ℕ) (σ : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, σ i * sin ((i+1 : ℕ) * (8*z))

theorem poly_sine (m : ℕ) (z : ℝ) :
    (poly m false (Complex.exp ((8*z : ℝ) * Complex.I))).im =
      sineSum (2^m) (signAt m false) z := by
  unfold poly sineSum
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

theorem balanced_initial (m : ℕ) (z : ℝ) :
    |sin z ^ 2 * sineSum (2^m) (signAt m false) z / Real.sqrt (2^m)| ≤ Real.sqrt 2 := by
  let w := Complex.exp ((8*z : ℝ) * Complex.I)
  have h := poly_balance m w (Complex.norm_exp_ofReal_mul_I _)
  have hp : 0 < (2:ℝ)^m := by positivity
  have bound : |sineSum (2^m) (signAt m false) z| ≤ Real.sqrt (2 * 2^m) := by
    rw [← poly_sine]
    apply (Complex.abs_im_le_norm _).trans
    exact Real.le_sqrt_of_sq_le (by dsimp [w] at *; nlinarith [sq_nonneg ‖poly m true w‖])
  rw [Real.sqrt_mul (by norm_num)] at bound
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by
    nlinarith [Real.sin_sq_add_cos_sq z, sq_nonneg (cos z)])).trans bound

/-- Block number i starts at the paper's j=i+1. -/
def blockK {n : ℕ} (p : Fin n × Fin 3) : ℕ :=
  ![8 * (p.1.val+1), 8 * (p.1.val+1) - 2, 8 * (p.1.val+1) + 2] p.2

def blockA {n : ℕ} (σ : ℕ → ℝ) (p : Fin n × Fin 3) : ℝ :=
  σ p.1 * (![1/2, -1/4, -1/4] p.2 / Real.sqrt n)

theorem profile_initial (n : ℕ) (σ : ℕ → ℝ) (z : ℝ) :
    profile ν (@blockK n) (blockA σ) 0 z =
      sin z ^ 2 * sineSum n σ z / Real.sqrt n := by
  unfold profile sineSum
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h : 2 ≤ 8 * (i.val+1) := by omega
  simp [Fin.sum_univ_succ, blockK, blockA, amp, Nat.cast_sub h]
  have hb := frequency_block (((i.val:ℝ)+1)*(8*z)) z
  ring_nf at hb ⊢
  linear_combination -σ i / Real.sqrt n * hb

theorem balanced_profile (m : ℕ) (z : ℝ) :
    |profile ν (@blockK (2^m)) (blockA (signAt m false)) 0 z| ≤ Real.sqrt 2 := by
  rw [profile_initial, Nat.cast_pow, Nat.cast_ofNat]
  exact balanced_initial m z

theorem equal_weighted_histories (m : ℕ) (t : ℝ) (w : Fin (2^m) × Fin 3 → ℝ) :
    ∑ i, w i * amp ν blockK (blockA (signAt m false)) t i ^ 2 =
    ∑ i, w i * amp ν blockK (blockA (fun _ => 1)) t i ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [blockA, amp, mul_pow, sign_sq, one_mul]

theorem small_sine (x : ℝ) (h : 0 ≤ x) (hu : x ≤ 1) :
    x/2 ≤ sin x := by
  have hx : x^2 ≤ 1 := by nlinarith
  nlinarith [Real.sin_ge_sub_cube h, mul_le_mul_of_nonneg_left hx h]

/-- A crest of width 1/(16n) lies at a fixed offset from the plane.
The normalized height grows at least as sqrt(n)/16. -/
theorem aligned_crest (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (hl : 1 ≤ 16 * (n : ℝ) * δ) (hu : 8 * (n : ℝ) * δ ≤ 1) :
    Real.sqrt n / 16 ≤
      profile ν (@blockK n) (blockA (fun _ => 1)) 0 (π/4 + δ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ δ := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg (show 0 < (n:ℝ) by linarith) h]
  have h2 : 2 * δ ≤ 1 := by nlinarith
  have window : 1/2 ≤ sin (π/4 + δ)^2 := by
    have hc := Real.cos_two_mul' (π/4 + δ)
    rw [show 2 * (π/4 + δ) = 2 * δ + π/2 by ring, Real.cos_add_pi_div_two] at hc
    nlinarith [Real.sin_sq_add_cos_sq (π/4 + δ), small_sine (2*δ) (by linarith) h2]
  have terms : ∀ i ∈ Finset.range n, 4 * δ * ((i:ℝ) + 1) ≤
      (1:ℝ) * sin (↑(i + 1 : ℕ) * (8 * (π/4 + δ))) := by
    intro i hi
    have hup : (i:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    rw [show (↑(i + 1 : ℕ) : ℝ) * (8 * (π/4 + δ)) =
      ↑(i+1 : ℕ) * (8 * δ) + ↑(i+1 : ℕ) * (2*π) by ring,
      Real.sin_add_nat_mul_two_pi, one_mul, Nat.cast_add, Nat.cast_one]
    have hv := small_sine (((i:ℝ)+1) * (8*δ)) (by positivity) (by nlinarith)
    linarith
  have total : ∀ j : ℕ, (∑ i ∈ Finset.range j, (4*δ*((i:ℝ)+1))) =
      2*δ*(j:ℝ)*((j:ℝ)+1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have hs : (n:ℝ)/8 ≤ sineSum n (fun _ => 1) (π/4 + δ) := by
    have hsum := Finset.sum_le_sum terms
    rw [total] at hsum
    unfold sineSum
    nlinarith [mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ n by positivity)]
  rw [profile_initial, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith : (0:ℝ) < n))]
  have hprod := mul_le_mul window hs (by positivity) (sq_nonneg _)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]

open MeasureTheory

/-- Lower bound by a shorter interval on which f exceeds m. -/
theorem interval_floor {f : ℝ → ℝ} {l r m : ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 2*π) (hm : ∀ x ∈ Set.Icc l r, m ≤ f x) :
    (r-l) * m ≤ ∫ x in (0:ℝ)..2*π, f x := by
  have ha : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc 0 (2*π))] f :=
    Filter.Eventually.of_forall hp
  refine le_trans ?_ (intervalIntegral.integral_mono_interval hl hlr hr ha
    (hf.intervalIntegrable _ _))
  have hb := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => m)
    hlr (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hm
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hb

/-- Cubic integral of the initial speed over y,z. Divide by (2π)² for the
volume average used in the numerical table, since the flow is constant in x. -/
def cubic (n : ℕ) (σ : ℕ → ℝ) : ℝ :=
  ∫ z in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
    |shear ν (@blockK n) (blockA σ) 0 ![0,y,z] 0|^3

set_option maxHeartbeats 450000 in
theorem crest_integral (n : ℕ) (hn : 0 < n) (G : ℝ → ℝ)
    (hG : Continuous G) (hGO : ∀ δ : ℝ, 1 ≤ 16 * (n:ℝ) * δ → 8 * (n:ℝ) * δ ≤ 1 →
      Real.sqrt n / 16 ≤ G (π/4 + δ)) :
    Real.sqrt n / (16 * 8 * 128^3) ≤
      ∫ z in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, |sin y + sin (2*y) * G z|^3 := by
  let f := fun z y : ℝ => |sin y + sin (2*y) * G z|^3
  have hc : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ => |sin p.2 + sin (2*p.2) * G p.1|^3)
    fun_prop
  have hz := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := f) hc 0 (2*π)
  have hp (z : ℝ) : 0 ≤ ∫ y in (0:ℝ)..2*π, f z y :=
    intervalIntegral.integral_nonneg (by positivity) (fun y _ => by unfold f; positivity)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0:ℝ) < n := by linarith
  let d := 1 / (16 * (n:ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/16 := by unfold d; rw [div_le_iff₀ (by positivity)]; linarith
  let m := (1/8:ℝ)*(Real.sqrt n / 128)^3
  have hm : Real.sqrt n / (16 * 8 * 128^3) =
      ((π/4+2*d)-(π/4+d)) * m := by
    unfold m d
    field_simp
    ring_nf
    rw [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]
  rw [hm]
  refine interval_floor (l := π/4+d) (r := π/4+2*d) (m := m) hz hp (by positivity)
    (by linarith only [hd]) (by linarith only [hd', Real.two_le_pi]) ?_
  intro z zh
  have he : 16 * (n:ℝ) * d = 1 := by unfold d; field_simp
  have hcrest := hGO (z-π/4)
    (by nlinarith only [he, hN, zh.1]) (by nlinarith only [he, hN, zh.2])
  rw [show π/4+(z-π/4) = z by ring] at hcrest
  have hy : Continuous (f z) := by unfold f; fun_prop
  change (1/8:ℝ)*(Real.sqrt n / 128)^3 ≤ _
  rw [show (1/8:ℝ) = 1/4 - 1/8 by norm_num]
  refine interval_floor (l := 1/8) (r := 1/4) (m := (Real.sqrt n / 128)^3) hy
    (fun y => by positivity) (by norm_num) (by norm_num)
    (by linarith only [Real.two_le_pi]) ?_
  intro y h
  have hs : 1/8 ≤ sin (2*y) := by
    linarith [h.1, small_sine (2*y) (by linarith [h.1]) (by linarith [h.2])]
  have hs' : 0 ≤ sin y := by
    linarith [h.1, small_sine y (by linarith [h.1]) (by linarith [h.2])]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (le_abs_self _)
  linarith only [hs', mul_le_mul hs hcrest (by positivity) (by linarith only [hs])]

theorem aligned_cubic (n : ℕ) (hn : 0 < n) :
    Real.sqrt n / (16 * 8 * 128^3) ≤ cubic ν n (fun _ => 1) := by
  simp [cubic, shear]
  apply crest_integral n hn _ _ (aligned_crest ν n hn)
  unfold profile
  fun_prop

theorem bounded_cubic (m : ℕ) :
    cubic ν (2^m) (signAt m false) ≤ (2*π)^2 * 27 := by
  let G := profile ν (@blockK (2^m)) (blockA (signAt m false)) 0
  let f := fun z y : ℝ => |sin y + sin (2*y) * G z|^3
  have hG : Continuous G := by unfold G profile; fun_prop
  have hc : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ => |sin p.2 + sin (2*p.2) * G p.1|^3)
    fun_prop
  have hz := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := f) hc 0 (2*π)
  have inner (z : ℝ) : (∫ y in (0:ℝ)..2*π, f z y) ≤ (2*π) * 27 := by
    have h : ∀ y ∈ Set.Icc 0 (2*π), f z y ≤ 27 := by
      intro y _
      have hb : |G z| ≤ 2 := (balanced_profile ν m z).trans
        (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])
      have hm : |sin (2*y) * G z| ≤ 2 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hb
      have ha : |sin y + sin (2*y) * G z| ≤ 3 := by
        linarith only [abs_add_le (sin y) (sin (2*y) * G z), Real.abs_sin_le_one y, hm]
      exact (pow_le_pow_left₀ (abs_nonneg _) ha 3).trans (by norm_num)
    have hy : Continuous (f z) := by unfold f; fun_prop
    have h' := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => 27)
      (by positivity) (hy.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) h
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using h'
  have H := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (2*π) * 27)
    (a := 0) (b := 2*π) (by positivity)
    (hz.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun z _ => inner z)
  simpa [f, G, cubic, shear, sq, mul_assoc] using H

/-- Every aligned spectrum has the same sum of squares at time zero.
The balanced case follows from equal_weighted_histories. -/
theorem initial_spectrum (n : ℕ) (hn : 0 < n) :
    (∑ p : Fin n × Fin 3, (blockA (fun _ => 1) p)^2) = 3/8 := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, blockA, div_pow, Real.sq_sqrt]
  have hp : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- For any proposed gap, an explicit pair has identical planar observations
at all times and a larger difference in its initial cubic integrals. -/
theorem history_gap (B : ℝ) :
    ∃ m : ℕ, (∀ t x, x 2 = 0 →
      shear ν (@blockK (2^m)) (blockA (signAt m false)) t x =
      shear ν (@blockK (2^m)) (blockA (fun _ => 1)) t x) ∧
      B + cubic ν (2^m) (signAt m false) < cubic ν (2^m) (fun _ => 1) := by
  let D : ℝ := 16 * 8 * 128^3
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (((B + (2*π)^2 * 27) * D)^2)
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨m, ?_, ?_⟩
  · intro t x hx
    rw [planar_reading _ _ _ _ _ hx, planar_reading _ _ _ _ _ hx]
  · refine lt_of_lt_of_le ?_ (aligned_cubic ν (2^m) (by positivity))
    rw [lt_div_iff₀ (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add_right (bounded_cubic ν m) B) (by norm_num))
      (Real.lt_sqrt_of_sq_lt hm)

end
end ThreePins.History
