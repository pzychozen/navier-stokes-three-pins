module

public import ThreePins.Limits
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Positivity

/-!
# A moving equatorial probe

Write the swirl speed as r W(s,t), with s = r² and t = z² at one instant.
These proofs start from the center vorticity equation and its reduction to
squared-coordinate slopes. They concern spatial sampling of a frozen field.
The parameter a is the axial strain, twice the inward contraction in Paper II.
-/

@[expose] public section
namespace ThreePins.Sweep

noncomputable section

abbrev Profile := ℝ → ℝ → ℝ

def plane (W : Profile) (s : ℝ) : ℝ := W s 0

/-- Half the axial vorticity on the equator, expressed in squared radius. -/
def vortex (W : Profile) (s : ℝ) : ℝ := plane W s + s * deriv (plane W) s

/-- Two equal transverse second derivatives and one axial second derivative.
Each contributes twice the derivative in its squared coordinate. -/
def rate (a ν : ℝ) (W : Profile) : ℝ :=
  a * W 0 0 + ν * (4 * deriv (vortex W) 0 + 2 * deriv (W 0) 0)

theorem center_rate {W : Profile} {wr wz wrr : ℝ} (a ν : ℝ)
    (hr : HasDerivAt (plane W) wr 0)
    (hrr : HasDerivAt (deriv (plane W)) wrr 0)
    (hz : HasDerivAt (W 0) wz 0) :
    rate a ν W = a * W 0 0 + ν * (8 * wr + 2 * wz) := by
  have hv : HasDerivAt (vortex W) (wr + wr) 0 := by
    have h := hr.add ((hasDerivAt_id' (0 : ℝ)).mul hrr)
    rw [one_mul, zero_mul, add_zero, hr.deriv] at h
    exact h
  unfold rate
  rw [hv.deriv, hz.deriv]
  ring

/-- D can be t times a smooth decaying profile equal to one at the origin. -/
def change (W D : Profile) (b : ℝ) : Profile := fun s t => W s t + b * D s t

theorem plane_unchanged (W : Profile) {D : Profile} (b : ℝ)
    (hide : ∀ s, D s 0 = 0) :
    plane (change W D b) = plane W := by
  funext s
  simp [plane, change, hide]

theorem rate_shift (a ν b : ℝ) {W D : Profile} {wz : ℝ}
    (hz : HasDerivAt (W 0) wz 0)
    (hide : ∀ s, D s 0 = 0) (hd : HasDerivAt (D 0) 1 0) :
    rate a ν (change W D b) = rate a ν W + 2 * ν * b := by
  have h : HasDerivAt (change W D b 0) (wz + b) 0 := by
    have hh := hz.add (hd.const_mul b)
    rw [mul_one] at hh
    exact hh
  have hv : vortex (change W D b) = vortex W := by
    unfold vortex
    rw [plane_unchanged W b hide]
  unfold rate
  rw [hv, h.deriv, hz.deriv]
  simp [change, hide]
  ring

/-- Every target rate is compatible with precisely the same equatorial profile
in this family. No inference about equality of later time histories is made. -/
theorem any_rate (a ν target : ℝ) (hν : 0 < ν) {W D : Profile} {wz : ℝ}
    (hz : HasDerivAt (W 0) wz 0)
    (hide : ∀ s, D s 0 = 0) (hd : HasDerivAt (D 0) 1 0) :
    ∃ b, plane (change W D b) = plane W ∧ rate a ν (change W D b) = target := by
  refine ⟨(target - rate a ν W) / (2 * ν), plane_unchanged W _ hide, ?_⟩
  rw [rate_shift _ _ _ hz hide hd, mul_div_cancel₀ _ (by positivity : 2 * ν ≠ 0)]
  ring

/-- Noiseless radial recovery in the limit, using a known central value. -/
theorem radial_limit {W : Profile} {wr : ℝ} (hr : HasDerivAt (plane W) wr 0) :
    Filter.Tendsto (fun h : ℝ => (W (h^2) 0 - W 0 0) / h^2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds wr) := by
  have hs : Filter.Tendsto (fun h : ℝ => h^2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hi : Filter.Tendsto (fun h : ℝ => h)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
      have h := hi.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact sq_pos_of_pos hh
  exact (ThreePins.positive_side hr).comp hs

/-- A scan at height z = ± r/2 is a straight line in (s,t). Its slope
is the combination required for the viscous term, divided by eight. -/
theorem inclined_rate {W : Profile} {L : (ℝ × ℝ) →L[ℝ] ℝ} {wrr : ℝ} (a ν : ℝ)
    (hW : HasFDerivAt (fun p : ℝ × ℝ => W p.1 p.2) L 0)
    (hrr : HasDerivAt (deriv (plane W)) wrr 0) :
    rate a ν W = a * W 0 0 + 8 * ν * deriv (fun s => W s (s/4)) 0 := by
  have hr : HasDerivAt (plane W) (L (1,0)) 0 := by
    unfold plane
    simpa [HasLineDerivAt] using hW.hasLineDerivAt (1,0)
  have hz : HasDerivAt (fun t => W 0 t) (L (0,1)) 0 := by
    simpa [HasLineDerivAt] using hW.hasLineDerivAt (0,1)
  have hv : HasDerivAt (fun s => W s (s/4)) (L (1,1/4)) 0 := by
    simpa [HasLineDerivAt, div_eq_mul_inv] using hW.hasLineDerivAt (1,1/4)
  rw [center_rate a ν hr hrr hz, hv.deriv,
    show ((1,1/4) : ℝ × ℝ) = (1,0) + (1/4 : ℝ) • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, smul_eq_mul]
  ring

/-- One inclined family of shrinking radii recovers the rate in this model
if the center spin and axial strain are known. -/
theorem inclined_limit {W : Profile} {L : (ℝ × ℝ) →L[ℝ] ℝ} {wrr : ℝ} (a ν : ℝ)
    (hW : HasFDerivAt (fun p : ℝ × ℝ => W p.1 p.2) L 0)
    (hrr : HasDerivAt (deriv (plane W)) wrr 0) :
    Filter.Tendsto (fun h : ℝ =>
      a * W 0 0 + 8 * ν * ((W (h^2) (h^2/4) - W 0 0) / h^2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rate a ν W)) := by
  have hv : HasDerivAt (fun s => W s (s/4)) (L (1,1/4)) 0 := by
    simpa [HasLineDerivAt, div_eq_mul_inv] using hW.hasLineDerivAt (1,1/4)
  rw [inclined_rate a ν hW hrr, hv.deriv]
  have ht := radial_limit (W := fun s _ => W s (s/4)) hv
  rw [zero_div] at ht
  exact ht.const_mul (8 * ν) |>.const_add (a * W 0 0)

/-- A velocity error of ε gives a swirl-coefficient error of at most ε/h.
The intercept Ω is supplied exactly in this estimate. -/
theorem noisy_slope {h Ω w measured wr K ε : ℝ} (hp : 0 < h)
    (bias : |(w - Ω) / h^2 - wr| ≤ K * h^2)
    (noise : |measured - w| ≤ ε / h) :
    |(measured - Ω) / h^2 - wr| ≤ K * h^2 + ε / h^3 := by
  rw [show (measured - Ω) / h^2 - wr =
      ((w - Ω) / h^2 - wr) + (measured - w) / h^2 by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add bias
  rw [abs_div, abs_of_pos (sq_pos_of_pos hp)]
  calc
    _ ≤ (ε / h) / h^2 := div_le_div_of_nonneg_right noise (sq_nonneg h)
    _ = _ := by ring

/-- A two-radius estimate uses no separate reading of the center. Both readings
are compared with the same frozen field. A time mismatch would require a
separate bound on the change of that field between samples. -/
theorem two_radius_noise {h q Ω wr K ε outer inner : ℝ}
    (hp : 0 < h) (hq : 0 < q) (hl : q < 1)
    (ho : |outer - (Ω + wr*h^2)| ≤ K*h^4 + ε/h)
    (hi : |inner - (Ω + wr*(q*h)^2)| ≤ K*(q*h)^4 + ε/(q*h)) :
    |(outer - inner) / ((1-q^2)*h^2) - wr| ≤
      K*h^2*(1+q^4)/(1-q^2) + ε/(q*(1-q)*h^3) := by
  have hd : 0 < 1 - q^2 := by nlinarith
  have he : 0 < 1 - q := sub_pos.mpr hl
  have hd' := mul_pos hd (sq_pos_of_pos hp)
  rw [show (outer - inner) / ((1-q^2)*h^2) - wr =
      ((outer - (Ω + wr*h^2)) - (inner - (Ω + wr*(q*h)^2))) / ((1-q^2)*h^2) by
        field_simp
        ring, abs_div, abs_of_pos hd']
  calc
    _ ≤ (K*h^4 + ε/h + (K*(q*h)^4 + ε/(q*h))) / ((1-q^2)*h^2) :=
        div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ho hi)) hd'.le
    _ = _ := by field_simp; ring

/-- Holding h fixed, the coefficient of ε/h³ is least at q = 1/2.
The truncation term has its own dependence on q. -/
theorem best_noise_ratio (q : ℝ) (hq : 0 < q) (hl : q < 1) :
    4 ≤ 1/(q*(1-q)) ∧ (1/(q*(1-q)) = 4 ↔ q = 1/2) := by
  have hd := mul_pos hq (sub_pos.mpr hl)
  rw [le_div_iff₀ hd, div_eq_iff hd.ne']
  constructor
  · nlinarith [sq_nonneg (2*q-1)]
  · constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num

/-- Successive visits to a fixed azimuth, with constant drift per turn. -/
def turnSignal (b d c h q : ℝ) (j : ℕ) : ℝ :=
  b + (j : ℝ)*d + c*(h*q^j)^2

def threeTurns (h q : ℝ) (y : ℕ → ℝ) : ℝ :=
  (y 0 - 2*y 1 + y 2) / (h^2*(1-q^2)^2)

/-- The second difference cancels both the intercept and linear drift. -/
theorem three_turn_recovery (b d c : ℝ) {h q : ℝ}
    (hp : 0 < h) (hq : 0 < q) (hl : q < 1) :
    threeTurns h q (turnSignal b d c h q) = c := by
  have hd : 0 < 1 - q^2 := by nlinarith
  unfold threeTurns turnSignal
  apply (div_eq_iff (by positivity)).mpr
  push_cast
  ring

/-- The error bound ε refers to each scalar reading after normalization. -/
theorem three_turn_noise (b d c : ℝ) {h q ε : ℝ} {e : ℕ → ℝ}
    (hp : 0 < h) (hq : 0 < q) (hl : q < 1)
    (h₀ : |e 0| ≤ ε) (h₁ : |e 1| ≤ ε) (h₂ : |e 2| ≤ ε) :
    |threeTurns h q (fun j => turnSignal b d c h q j + e j) - c| ≤
      4*ε / (h^2*(1-q^2)^2) := by
  have hd : 0 < 1 - q^2 := by nlinarith
  have hd' := mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hd)
  have add (y : ℕ → ℝ) :
      threeTurns h q (fun j => y j + e j) = threeTurns h q y + threeTurns h q e := by
    unfold threeTurns
    ring
  rw [add, three_turn_recovery b d c hp hq hl, add_sub_cancel_left]
  unfold threeTurns
  rw [abs_div, abs_of_pos hd']
  apply div_le_div_of_nonneg_right _ hd'.le
  rw [show e 0 - 2*e 1 + e 2 = (e 0 - e 1) + (e 2 - e 1) by ring]
  calc
    _ ≤ |e 0 - e 1| + |e 2 - e 1| := abs_add_le _ _
    _ ≤ (ε + ε) + (ε + ε) := add_le_add
      ((abs_sub _ _).trans (add_le_add h₀ h₁)) ((abs_sub _ _).trans (add_le_add h₂ h₁))
    _ = _ := by ring

end
end ThreePins.Sweep
