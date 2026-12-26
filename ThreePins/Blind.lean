module

public import ThreePins.Spin
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fields missed by both tilted cones and the central plane

A spatial rescaling of initial data, with no time evolution asserted.
The velocity magnitude is Euclidean. The coordinate sup norm used for
the support test also covers fields supported in the Euclidean unit ball.
-/

@[expose] public section

namespace ThreePins.Blind

noncomputable section

open MeasureTheory Filter Topology

def speed (w : Vec) : ℝ := Real.sqrt (∑ i, w i ^ 2)

def moment (p : ℕ) (v : Vec → Vec) : ℝ := ∫ x, speed (v x)^p

def center : Vec := ![0,0,2]

def scaled (v : Vec → Vec) (L : ℝ) (x : Vec) : Vec :=
  ((Real.sqrt L)⁻¹ ^ 3) • v (L⁻¹ • (x - center))

theorem speed_smul {r : ℝ} (hr : 0 ≤ r) (w : Vec) :
    speed (r • w) = r * speed w := by
  simp only [speed, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]

theorem scaling (p : ℕ) (v : Vec → Vec) {L : ℝ} (hL : 0 < L) :
    moment p (scaled v L) = ((Real.sqrt L)⁻¹ ^ 3)^p * (L^3 * moment p v) := by
  let f := fun x : Vec => speed (v x)^p
  unfold moment scaled
  simp only [speed_smul (show 0 ≤ (Real.sqrt L)⁻¹ ^ 3 by positivity),
    mul_pow, integral_const_mul]
  rw [integral_sub_right_eq_self (fun y : Vec => f (L⁻¹ • y)) center]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hL.le]
  simp [f]

theorem fixed_energy (v : Vec → Vec) {L : ℝ} (hL : 0 < L) :
    moment 2 (scaled v L) = moment 2 v := by
  rw [scaling 2 v hL, ← pow_mul, mul_comm (3:ℕ) 2, pow_mul, inv_pow,
    Real.sq_sqrt hL.le, inv_pow]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem cubic_scaling (v : Vec → Vec) {L : ℝ} (hL : 0 < L) :
    moment 3 (scaled v L) = ((Real.sqrt L)⁻¹)^3 * moment 3 v := by
  rw [scaling 3 v hL, pow_succ _ 2, mul_assoc, mul_left_comm]
  have hh : ((Real.sqrt L)⁻¹ ^ 3)^2 * (L^3 * moment 3 v) = moment 3 v := by
    rw [← pow_mul, mul_comm (3:ℕ) 2, pow_mul, inv_pow, Real.sq_sqrt hL.le, inv_pow]
    exact inv_mul_cancel_left₀ (by positivity) _
  rw [hh]

theorem positive_moment {v : Vec → Vec} (hc : Continuous v) (hs : HasCompactSupport v)
    {y : Vec} {i : Fin 3} (hy : v y i ≠ 0) {p : ℕ} (hp : 0 < p) :
    0 < moment p v := by
  have H : Continuous (fun x => speed (v x)^p) := by unfold speed; fun_prop
  have K : HasCompactSupport (fun x => speed (v x)^p) := by
    exact hs.comp_left (g := fun u => speed u ^ p) (by simp [speed, zero_pow hp.ne'])
  apply H.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := y) K
  · intro x
    change (0:ℝ) ≤ speed (v x)^p
    unfold speed
    positivity
  · have h : 0 < ∑ j, v y j ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hy)
        (Finset.single_le_sum (f := fun j => v y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    exact (pow_pos (Real.sqrt_pos_of_pos h) _).ne'

def scanned (x : Vec) : Prop := x 2 = 0 ∨ 4*(x 2)^2 = (x 0)^2 + (x 1)^2

theorem clearance (x : Vec) (hx : scanned x) : 1 ≤ ‖x - center‖ := by
  by_contra! H
  have h (i : Fin 3) := lt_of_le_of_lt (norm_le_pi_norm (x - center) i) H
  have h0 : |x 0| < 1 := by simpa [center] using h 0
  have h1 : |x 1| < 1 := by simpa [center] using h 1
  have h2 : |x 2 - 2| < 1 := by simpa [center] using h 2
  rw [abs_lt] at h0 h1 h2
  rcases hx with a | a
  · linarith
  · nlinarith

theorem blind_near {v : Vec → Vec} (hv : ∀ y, 1 ≤ ‖y‖ → v y = 0)
    {L : ℝ} (hL : 0 < L) (hu : L < 1) {x : Vec} (hx : scanned x) :
    scaled v L =ᶠ[𝓝 x] 0 := by
  have h : ∀ᶠ y in 𝓝 x, L < ‖y - center‖ :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).eventually_mem
      (hu.trans_le (clearance x hx))
  filter_upwards [h] with y hy
  have hy' : 1 ≤ ‖L⁻¹ • (y - center)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), le_inv_mul_iff₀ hL]
    simpa using hy.le
  simp [scaled, hv _ hy']

theorem blind_gradient {v : Vec → Vec} (hv : ∀ y, 1 ≤ ‖y‖ → v y = 0)
    {L : ℝ} (hL : 0 < L) (hu : L < 1) {x : Vec} (hx : scanned x) :
    Spin.spatial (scaled v L) x = 0 := by
  funext i j
  have ht : Tendsto (fun h : ℝ => x + h • basis j) (𝓝 0) (𝓝 x) := by
    have H : Continuous (fun h : ℝ => x + h • basis j) := by fun_prop
    simpa using ((H.continuousAt (x := 0)).tendsto)
  have hh : (fun h : ℝ => scaled v L (x + h • basis j) i) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually (blind_near hv hL hu hx)] with y hy
    exact congrFun hy i
  simp only [Spin.spatial, Spin.partialAt, hh.deriv_eq, deriv_const, Pi.zero_apply]

/-- The unchanged quadratic integral is twice the kinetic energy.
The cubic integral exceeds any prescribed bound on a sufficiently small copy. -/
theorem invisible_concentration {v : Vec → Vec} (hc : Continuous v)
    (hs : HasCompactSupport v) (hv : ∀ y, 1 ≤ ‖y‖ → v y = 0)
    {y : Vec} {i : Fin 3} (hy : v y i ≠ 0) (B : ℝ) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ moment 2 (scaled v L) = moment 2 v ∧
      B < moment 3 (scaled v L) ∧ ∀ x : Vec, scanned x →
      (scaled v L =ᶠ[𝓝 x] 0) ∧ Spin.spatial (scaled v L) x = 0 := by
  have h := positive_moment hc hs hy (show 0 < (3:ℕ) by decide)
  obtain ⟨r,hr⟩ := exists_gt (max (1:ℝ) (B / moment 3 v))
  obtain ⟨hr1, hB⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := by linarith
  have hl : 0 < r⁻¹^2 := by positivity
  have hu : r⁻¹^2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  refine ⟨_,hl,hu,fixed_energy v hl, ?_,fun x hx =>
    ⟨blind_near hv hl hu hx, blind_gradient hv hl hu hx⟩⟩
  rw [cubic_scaling v hl, Real.sqrt_sq (by positivity), inv_inv]
  have h3 : r ≤ r^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ r^2 by nlinarith) hr0.le]
  exact ((div_lt_iff₀ h).mp hB).trans_le (mul_le_mul_of_nonneg_right h3 h.le)


/-- Ordinary coordinate derivatives suffice for this scaling statement. -/
def regular (v : Vec → Vec) : Prop :=
  ∀ (x : Vec) (i j : Fin 3),
    DifferentiableAt ℝ (fun h : ℝ => v (x + h • basis j) i) 0

theorem scaled_gradient {v : Vec → Vec} (hv : regular v) (L : ℝ) (x : Vec) (i j : Fin 3) :
    Spin.spatial (scaled v L) x i j = ((Real.sqrt L)⁻¹^3 * L⁻¹) *
      Spin.spatial v (L⁻¹ • (x - center)) i j := by
  let y := L⁻¹ • (x - center)
  let f := fun h : ℝ => v (y + h • basis j) i
  have hf : HasDerivAt f (Spin.spatial v y i j) 0 := (hv y i j).hasDerivAt
  have hg : HasDerivAt (fun h : ℝ => L⁻¹ * h) L⁻¹ 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul L⁻¹
  have hf' : HasDerivAt f (Spin.spatial v y i j) (L⁻¹ * 0) := by simpa using hf
  have hd := ((hf'.comp 0 hg).const_mul ((Real.sqrt L)⁻¹^3)).deriv
  have line : (fun h : ℝ => scaled v L (x + h • basis j) i) =
      fun h : ℝ => (Real.sqrt L)⁻¹^3 * f (L⁻¹ * h) := by
    funext h
    simp only [scaled, f, y, Pi.smul_apply, smul_eq_mul,
      add_sub_right_comm, smul_add, mul_smul]
  change deriv (fun h : ℝ => scaled v L (x + h • basis j) i) 0 = _
  rw [line]
  simp only [Function.comp_def] at hd
  rw [hd]
  dsimp [y]
  ring

theorem preserves_divergence {v : Vec → Vec} (hv : regular v)
    (hdiv : ∀ x, trace (Spin.spatial v x) = 0) (L : ℝ) (x : Vec) :
    trace (Spin.spatial (scaled v L) x) = 0 := by
  have h := hdiv (L⁻¹ • (x - center))
  unfold trace at h ⊢
  simp only [scaled_gradient hv, ← mul_add, h, mul_zero]

end
end ThreePins.Blind
