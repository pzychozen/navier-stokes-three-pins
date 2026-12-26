module

public import ThreePins.Limits
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A compressing affine vortex

The unforced incompressible equations are checked pointwise using actual
coordinate derivatives. Viscosity is arbitrary because the velocity is affine.
The nonzero fields in this family do not decay in space. These statements
do not assert existence or breakdown for finite-energy initial data.
-/

@[expose] public section

namespace ThreePins.Spin

noncomputable section

/-- Spatial coordinate derivative along a Cartesian basis vector. -/
def partialAt (f : Vec → ℝ) (j : Fin 3) (x : Vec) : ℝ :=
  deriv (fun h : ℝ => f (x + h • basis j)) 0

def spatial (u : Vec → Vec) (x : Vec) : Grad :=
  fun i j => partialAt (fun v => u v i) j x

def laplacian (u : Vec → Vec) (x : Vec) : Vec :=
  fun i => ∑ j : Fin 3, partialAt (fun v => spatial u v i j) j x

def momentum (ν : ℝ) (u : ℝ → Vec → Vec) (p : Vec → ℝ) (t : ℝ) (x : Vec) : Vec :=
  fun i => deriv (fun s => u s x i) t +
    (∑ j : Fin 3, u t x j * spatial (u t) x i j) +
    partialAt p i x - ν * laplacian (u t) x i

def velocity (a w : ℝ) (x : Vec) : Vec :=
  ![-a*x 0 - w*x 1, w*x 0 - a*x 1, 2*a*x 2]

def matrix (a w : ℝ) : Grad :=
  ![![-a, -w, 0], ![w, -a, 0], ![0, 0, 2*a]]

/-- da is the time derivative of the radial compression rate a. -/
def pressure (a da w : ℝ) (x : Vec) : ℝ :=
  (da - a^2 + w^2) / 2 * (x 0 ^ 2 + x 1 ^ 2) - (da + 2*a^2) * x 2 ^ 2

theorem velocity_spatial (a w : ℝ) (x : Vec) :
    spatial (velocity a w) x = matrix a w := by
  funext i j
  have line : (fun h : ℝ => velocity a w (x + h • basis j) i) =
      fun h : ℝ => velocity a w x i + h * matrix a w i j := by
    funext h
    fin_cases i <;> fin_cases j <;> simp [velocity, basis, matrix] <;> ring
  unfold spatial partialAt
  rw [line]
  simp

theorem velocity_laplacian (a w : ℝ) (x : Vec) :
    laplacian (velocity a w) x = 0 := by
  funext i
  simp [laplacian, velocity_spatial, partialAt]

theorem pressure_partial (a da w : ℝ) (x : Vec) (j : Fin 3) :
    partialAt (pressure a da w) j x =
      ![da - a^2 + w^2, da - a^2 + w^2, -2*da - 4*a^2] j * x j := by
  let d := ![da - a^2 + w^2, da - a^2 + w^2, -2*da - 4*a^2] j
  have line : (fun h : ℝ => pressure a da w (x + h • basis j)) =
      fun h : ℝ => pressure a da w x + h * (d * x j) + h^2 * (d/2) := by
    funext h
    fin_cases j <;> simp [pressure, basis, d] <;> ring
  unfold partialAt
  rw [line]
  have h := hasDerivAt_id' (0 : ℝ)
  have proof := (((h.mul_const (d * x j)).const_add (pressure a da w x)).add
      ((h.pow 2).mul_const (d/2))).deriv
  simpa [d, Pi.add_def, Pi.pow_def] using proof

theorem velocity_time {a w : ℝ → ℝ} {t da dw : ℝ}
    (ha : HasDerivAt a da t) (hw : HasDerivAt w dw t) (x : Vec) (i : Fin 3) :
    HasDerivAt (fun s => velocity (a s) (w s) x i) (velocity da dw x i) t := by
  fin_cases i
  · exact (ha.neg.mul_const (x 0)).sub (hw.mul_const (x 1))
  · exact (hw.mul_const (x 0)).sub (ha.mul_const (x 1))
  · exact (ha.const_mul 2).mul_const (x 2)

theorem velocity_trace (a w : ℝ) (x : Vec) :
    trace (spatial (velocity a w) x) = 0 := by
  simp [velocity_spatial, trace, matrix]
  ring

theorem momentum_residual (ν : ℝ) {a w : ℝ → ℝ} {t da dw : ℝ}
    (ha : HasDerivAt a da t) (hw : HasDerivAt w dw t) (x : Vec) :
    momentum ν (fun s => velocity (a s) (w s)) (pressure (a t) da (w t)) t x =
      ![-(dw - 2*a t*w t)*x 1, (dw - 2*a t*w t)*x 0, 0] := by
  funext i
  unfold momentum
  simp only [(velocity_time ha hw x i).deriv, velocity_laplacian, velocity_spatial,
    pressure_partial, Fin.sum_univ_three]
  fin_cases i <;> simp [velocity, matrix] <;> ring

/-- Necessity is tested at one off-axis point. Sufficiency holds everywhere. -/
theorem momentum_iff (ν : ℝ) {a w : ℝ → ℝ} {t da dw : ℝ}
    (ha : HasDerivAt a da t) (hw : HasDerivAt w dw t) :
    (∀ x, momentum ν (fun s => velocity (a s) (w s))
      (pressure (a t) da (w t)) t x = 0) ↔ dw = 2*a t*w t := by
  simp only [momentum_residual ν ha hw]
  constructor
  · intro h
    simpa [basis, sub_eq_zero] using congrFun (h (basis 0)) 1
  · intro h x
    funext i
    fin_cases i <;> simp [h]

def curl (G : Grad) : Vec :=
  ![G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1]

theorem velocity_curl (a w : ℝ) (x : Vec) :
    curl (spatial (velocity a w) x) = ![0, 0, 2*w] := by
  funext i
  fin_cases i <;> simp [velocity_spatial, curl, matrix]
  ring

/-- The local axial stretching coefficient is exactly the three-pin reading. -/
theorem pin_strain (a w : ℝ) (x : Vec) :
    -trace (transverse (readings (spatial (velocity a w) x))) = 2*a := by
  rw [axial_strain _ (velocity_trace a w x), velocity_spatial]
  rfl

/-- For the affine solution the local enstrophy density changes entirely by stretching. -/
theorem enstrophy_rate {w : ℝ → ℝ} {a t : ℝ} (hw : HasDerivAt w (2*a*w t) t) :
    HasDerivAt (fun s => (2*w s)^2 / 2) (8*a*(w t)^2) t := by
  convert ((hw.const_mul 2).pow 2).div_const 2 using 1
  simp
  ring

/-- The horizontal equations of a moving particle give its squared-radius equation. -/
theorem radial_rate {x y : ℝ → ℝ} {a w t : ℝ}
    (hx : HasDerivAt x (-a*x t - w*y t) t)
    (hy : HasDerivAt y (w*x t - a*y t) t) :
    HasDerivAt (fun s => (x s)^2 + (y s)^2) (-2*a*((x t)^2 + (y t)^2)) t := by
  convert (hx.pow 2).add (hy.pow 2) using 1
  simp
  ring

theorem radius_spin_derivative {w R : ℝ → ℝ} {a t : ℝ}
    (hw : HasDerivAt w (2*a*w t) t) (hr : HasDerivAt R (-a*R t) t) :
    HasDerivAt (fun s => w s * (R s)^2) 0 t := by
  convert hw.mul (hr.pow 2) using 1
  simp
  ring

/-- Conservation along planar particle paths, including paths on the axis.
No square root or division by radius is needed. -/
theorem angular_momentum {I : Set ℝ} (hop : IsOpen I) (hc : IsPreconnected I)
    {a w x y : ℝ → ℝ}
    (hw : ∀ t ∈ I, HasDerivAt w (2*a t*w t) t)
    (hx : ∀ t ∈ I, HasDerivAt x (-a t*x t - w t*y t) t)
    (hy : ∀ t ∈ I, HasDerivAt y (w t*x t - a t*y t) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    w s*((x s)^2 + (y s)^2) = w t*((x t)^2 + (y t)^2) := by
  let L : ℝ → ℝ := fun r => w r * ((x r)^2 + (y r)^2)
  have h : ∀ r ∈ I, HasDerivAt L 0 r := by
    intro r hr
    convert (hw r hr).mul (radial_rate (hx r hr) (hy r hr)) using 1
    ring
  exact hop.is_const_of_deriv_eq_zero hc (f := L)
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (h r hr).deriv) hs ht

/-! ## Finite-time singular profile outside the admissible data class -/

def compression (T t : ℝ) : ℝ := (1/2) / (T-t)

def spin (T κ t : ℝ) : ℝ := κ / (T-t)

theorem singular_rates (T κ t : ℝ) (ht : t < T) :
    HasDerivAt (compression T) ((1/2) / (T-t)^2) t ∧
    HasDerivAt (spin T κ) (2*compression T t*spin T κ t) t := by
  have h := (hasDerivAt_id' t).const_sub T
  have hn : T-t ≠ 0 := sub_ne_zero.mpr ht.ne'
  constructor
  · unfold compression
    simpa using (hasDerivAt_const t ((1:ℝ)/2)).fun_div h hn
  · unfold spin compression
    convert (hasDerivAt_const t κ).fun_div h hn using 1
    simp
    field_simp

theorem singular_solution (T κ ν t : ℝ) (ht : t < T) (x : Vec) :
    trace (spatial (velocity (compression T t) (spin T κ t)) x) = 0 ∧
    momentum ν (fun s => velocity (compression T s) (spin T κ s))
      (pressure (compression T t) ((1/2) / (T-t)^2) (spin T κ t)) t x = 0 := by
  obtain ⟨ha,hw⟩ := singular_rates T κ t ht
  exact ⟨velocity_trace _ _ _, (momentum_iff ν ha hw).mpr rfl x⟩

open Filter Topology

theorem singular_limit (T κ : ℝ) (hk : 0 < κ) :
    Tendsto (spin T κ) (𝓝[<] T) atTop := by
  have h : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [sub_self] using
        (tendsto_const_nhds (x := T)).sub (show Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  unfold spin
  simpa [div_eq_mul_inv, Function.comp_def] using
    (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop hk

theorem speed_squared (a w : ℝ) (x : Vec) :
    (∑ i : Fin 3, velocity a w x i ^ 2) =
      (a^2+w^2) * (x 0 ^ 2 + x 1 ^ 2) + 4*a^2 * x 2 ^ 2 := by
  simp [Fin.sum_univ_three, velocity]
  ring

/-- Affine motion violates unit periodicity unless the field is zero. -/
theorem unit_periodic_iff (a w : ℝ) :
    (∀ x : Vec, velocity a w (x + basis 0) = velocity a w x) ↔ a = 0 ∧ w = 0 := by
  constructor
  · intro h
    have he := h 0
    exact ⟨by simpa [velocity, basis] using congrFun he 0,
      by simpa [velocity, basis] using congrFun he 1⟩
  · rintro ⟨rfl,rfl⟩ x
    simp [velocity]

open MeasureTheory

/-- A nonzero affine vortex cannot have finite kinetic energy on all of space.
Its second spatial difference along the first pin is a nonzero constant.
Translation preserves integrability, but volume on ℝ³ is infinite. -/
theorem finite_energy_iff (a w : ℝ) :
    Integrable (fun x : Vec => ∑ i : Fin 3, velocity a w x i ^ 2) ↔ a = 0 ∧ w = 0 := by
  constructor
  · intro h
    let q := fun x : Vec => ∑ i : Fin 3, velocity a w x i ^ 2
    have diff : (fun x : Vec => 2*(a^2 + w^2)) =
        fun x => q (basis 0 + x) + q (-basis 0 + x) - (q x + q x) := by
      funext x
      simp only [q, speed_squared, Pi.add_apply, Pi.neg_apply]
      simp [basis]
      ring
    have hconst : Integrable (fun _ : Vec => 2*(a^2 + w^2)) := by
      rw [diff]
      exact ((h.comp_add_left (basis 0)).add (h.comp_add_left (-basis 0))).sub (h.add h)
    have univ : volume (Set.univ : Set Vec) = ⊤ := by
      simp
    rcases integrable_const_iff.mp hconst with hz | hf
    · constructor <;> nlinarith [sq_nonneg a, sq_nonneg w]
    · have hl := hf.measure_univ_lt_top
      rw [univ] at hl
      exact False.elim (lt_irrefl _ hl)
  · rintro ⟨rfl,rfl⟩
    simp [speed_squared]

end
end ThreePins.Spin
