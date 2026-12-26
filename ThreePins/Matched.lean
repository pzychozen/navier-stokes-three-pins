module

public import ThreePins.Sweep
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The matched Gaussian pair in Paper III

R and Z denote squared cylindrical radius and squared height. The rate is
the center rate from the reduced spin equation in Sweep. The radial
moment integrals below are those obtained after angular integration.
-/

@[expose] public section

namespace ThreePins.Matched

open MeasureTheory Real Set Sweep
open scoped ContDiff
noncomputable section

def poly (s : ℝ) : ℝ := 1 - 16*s/7 + 64*s^2/63

def swirl (d : ℝ) : Profile := fun R Z =>
  exp (-(R + Z)) + d * Z * poly (R + Z) * exp (-3 * (R + Z))

/-- Every angular sweep and every radial derivative within the plane agree. -/
theorem same_plane (d : ℝ) :
    plane (swirl d) = fun R => exp (-R) := by
  funext R
  simp [plane, swirl]

theorem center_derivatives (d : ℝ) :
    swirl d 0 0 = 1 ∧
    HasDerivAt (plane (swirl d)) (-1) 0 ∧
    HasDerivAt (deriv (plane (swirl d))) 1 0 ∧
    HasDerivAt (swirl d 0) (-1 + d) 0 := by
  have rad (x : ℝ) : HasDerivAt (fun R => exp (-R)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have hv : deriv (fun R => exp (-R)) = fun R => -exp (-R) :=
    funext fun x => (rad x).deriv
  have h0 : HasDerivAt (fun R => exp (-R)) (-1) 0 := by simpa using rad 0
  rw [same_plane, hv]
  refine ⟨by simp [swirl], h0, by simpa [Pi.neg_def] using h0.neg, ?_⟩
  let f := fun Z => d * poly Z * exp (-3 * Z)
  have hf : DifferentiableAt ℝ f 0 := by unfold f poly; fun_prop
  have hp := h0.add ((hasDerivAt_id' (0 : ℝ)).mul hf.hasDerivAt)
  have eq : swirl d 0 = fun Z => exp (-Z) + Z * f Z := by
    funext Z
    unfold swirl f
    rw [zero_add]
    ring
  rw [eq]
  simpa [Pi.add_def, Pi.mul_def, f, poly] using hp

theorem exact_rate (d : ℝ) : rate 1 (1/10) (swirl d) = d/5 := by
  obtain ⟨h, hr, hrr, hz⟩ := center_derivatives d
  rw [center_rate _ _ hr hrr hz, h]
  ring

theorem opposite_rates :
    plane (swirl 5) = plane (swirl (-5)) ∧
    rate 1 (1/10) (swirl 5) = 1 ∧ rate 1 (1/10) (swirl (-5)) = -1 := by
  rw [same_plane, same_plane, exact_rate, exact_rate]
  norm_num

def velocity (d : ℝ) (p : Vec) : Vec :=
  let R := p 0 ^ 2 + p 1 ^ 2
  let Z := p 2 ^ 2
  let a := -(1-2*Z)*exp (-(R+Z))/2
  let w := swirl d R Z
  ![p 0*a - p 1*w, p 1*a + p 0*w, p 2*(1-R)*exp (-(R+Z))]

def correction (d : ℝ) (p : Vec) : Vec :=
  let s := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  let k := d * poly s * exp (-3*s)
  ![-p 1*k, p 0*k, 0]

/-- The center is stationary with unit axial strain and unit projected spin.
Both transverse derivatives in the curl are computed on the velocity itself. -/
theorem center_values (d : ℝ) :
    velocity d 0 = 0 ∧
    deriv (fun z => velocity d ![0,0,z] 2) 0 = 1 ∧
    (deriv (fun x => velocity d ![x,0,0] 1) 0 -
      deriv (fun y => velocity d ![0,y,0] 0) 0)/2 = 1 := by
  let g := fun x : ℝ => exp (-(x^2))
  have hg : DifferentiableAt ℝ g 0 := by unfold g; fun_prop
  have dg : HasDerivAt (fun x => x * exp (-(x^2))) 1 0 := by
    simpa [Pi.mul_def, g] using (hasDerivAt_id' (0:ℝ)).mul hg.hasDerivAt
  have dn : HasDerivAt (fun x => -(x * exp (-(x^2)))) (-1) 0 := by
    simpa [Pi.neg_def] using dg.neg
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [velocity]
  · simpa [velocity] using dg.deriv
  · simp [velocity, swirl, dg.deriv, dn.deriv]

/-- Factor out both powers of height before differentiating. -/
theorem factor_velocity (d : ℝ) :
    velocity d = fun p => velocity 0 p + p 2 • (p 2 • correction d p) := by
  funext p i
  fin_cases i <;> simp [velocity, swirl, correction] <;> ring

theorem matching_gradient (d : ℝ) {p : Vec} (hp : p 2 = 0) :
    velocity d p = velocity 0 p ∧
    fderiv ℝ (velocity d) p = fderiv ℝ (velocity 0) p := by
  have hz : DifferentiableAt ℝ (fun p : Vec => p 2) p := by fun_prop
  have hd : DifferentiableAt ℝ (correction d) p := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp [correction, poly] <;> fun_prop
  have hv : DifferentiableAt ℝ (velocity 0) p := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp [velocity, swirl] <;> fun_prop
  have hs : DifferentiableAt ℝ (fun p : Vec => p 2 • correction d p) p := hz.smul hd
  have hs' : DifferentiableAt ℝ (fun p : Vec => p 2 • p 2 • correction d p) p := hz.smul hs
  rw [factor_velocity d, fderiv_fun_add hv hs', fderiv_fun_smul hz hs]
  simp [hp]

/-- The concrete Cartesian fields are smooth on all of space. -/
theorem smooth_velocity (d : ℝ) : ContDiff ℝ ∞ (velocity d) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [velocity, swirl, poly] <;> fun_prop

/-- In Cartesian coordinates the x and y derivatives of the swirl cancel.
The remaining horizontal compression cancels the vertical derivative. -/
theorem divergence_free (d x y z : ℝ) :
    deriv (fun t => velocity d ![t,y,z] 0) x +
    deriv (fun t => velocity d ![x,t,z] 1) y +
    deriv (fun t => velocity d ![x,y,t] 2) z = 0 := by
  let R := x^2 + y^2
  let Z := z^2
  let k := -(1-2*Z)/2
  let g := fun r => exp (-(r+Z))
  let W := fun r => swirl d r Z
  have hw : DifferentiableAt ℝ W R := by
    unfold W swirl poly
    fun_prop
  have hW := hw.hasDerivAt
  have hg : HasDerivAt g (-g R) R := by
    simpa [g] using ((hasDerivAt_id' R).add_const Z).neg.exp
  have hx := hasDerivAt_id' x
  have hy := hasDerivAt_id' y
  have hz := hasDerivAt_id' z
  have rx : HasDerivAt (fun t => t^2+y^2) (2*x) x := by
    simpa using ((hx.pow 2).add_const (y^2))
  have ry : HasDerivAt (fun t => x^2+t^2) (2*y) y := by
    simpa using ((hy.pow 2).const_add (x^2))
  have ux := (hx.mul ((hg.comp x rx).const_mul k)).sub ((hW.comp x rx).const_mul y)
  have uy := (hy.mul ((hg.comp y ry).const_mul k)).add ((hW.comp y ry).const_mul x)
  have uz := (hz.mul_const (1-R)).mul ((hz.pow 2).const_add R).neg.exp
  have vx : (fun t => velocity d ![t,y,z] 0) =
      (fun t => t * (k * g (t^2+y^2)) - y * W (t^2+y^2)) := by
    funext t
    simp [velocity, k, g, W, Z]
    left
    ring
  have vy : (fun t => velocity d ![x,t,z] 1) =
      (fun t => t * (k * g (x^2+t^2)) + x * W (x^2+t^2)) := by
    funext t
    simp [velocity, k, g, W, Z]
    left
    ring
  have vz : (fun t => velocity d ![x,y,t] 2) =
      (fun t => t*(1-R)*exp (-(R+t^2))) := by
    funext t
    simp [velocity, R]
  rw [vx, vy, vz]
  simp only [Pi.sub_def, Pi.add_def, Pi.mul_def, Pi.neg_def, Pi.pow_apply, Function.comp_def] at ux uy uz
  rw [ux.deriv, uy.deriv, uz.deriv]
  simp only [g, k, Z, R]
  norm_num
  ring

def weight (a s : ℝ) : ℝ := s^(a-1) * exp (-(4*s))

def moment (a : ℝ) : ℝ := ∫ s in Ioi 0, weight a s * poly s

theorem integrable_weight {a : ℝ} (ha : 0 < a) :
    IntegrableOn (weight a) (Ioi 0) := by
  unfold weight
  simpa only [rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s:=a-1) (by linarith)
      (p:=1) zero_lt_one (b:=4) (by norm_num)

theorem weight_integral {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi 0, weight (a+1) s) = (a/4) * (∫ s in Ioi 0, weight a s) := by
  unfold weight
  rw [integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by norm_num),
    integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num), Gamma_add_one ha.ne',
    rpow_add (by norm_num : (0:ℝ)<1/4), rpow_one]
  ring

theorem integrable_moment {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s => weight a s * poly s) (Ioi 0) := by
  have hj := (integrable_weight (a:=a+1) (by positivity)).const_mul (16/7 : ℝ)
  have hk := (integrable_weight (a:=a+1+1) (by positivity)).const_mul (64/63 : ℝ)
  refine (((integrable_weight ha).sub hj).add hk).congr_fun ?_ measurableSet_Ioi
  intro s hs
  dsimp only [Pi.sub_apply, Pi.add_apply, weight, poly]
  rw [show a+1+1-1 = (a-1)+2 by ring, show a+1-1 = (a-1)+1 by ring,
    rpow_add hs, rpow_add hs (a-1) 2, rpow_two, rpow_one]
  ring

theorem normalized_moment {a : ℝ} (ha : 0 < a) :
    moment a = (1 - 4*a/7 + 4*a*(a+1)/63) * (∫ s in Ioi 0, weight a s) := by
  have step (b : ℝ) {s : ℝ} (hs : s ∈ Ioi (0:ℝ)) :
      weight (b+1) s = s * weight b s := by
    unfold weight
    rw [show b + 1 - 1 = 1 + (b-1) by ring, rpow_add hs, rpow_one]
    ring
  have hi := integrable_weight ha
  have hj := (integrable_weight (a:=a+1) (by positivity)).const_mul (16/7 : ℝ)
  have hk := (integrable_weight (a:=a+1+1) (by positivity)).const_mul (64/63 : ℝ)
  calc
    moment a = ∫ s in Ioi 0, (weight a s - (16/7)*weight (a+1) s +
        (64/63)*weight (a+1+1) s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [step (a+1) hs, step a hs, poly]
      ring
    _ = _ := by
      have hsub : Integrable (fun s => weight a s - (16/7)*weight (a+1) s)
          (volume.restrict (Ioi 0)) := hi.sub hj
      rw [integral_add hsub hk, integral_sub hi hj,
        integral_const_mul, integral_const_mul, weight_integral (a:=a+1) (by positivity),
        weight_integral ha]
      ring

theorem both_moments : moment (7/2) = 0 ∧ moment (9/2) = 0 := by
  rw [normalized_moment (by norm_num), normalized_moment (by norm_num)]
  norm_num

/-- Cartesian squared speed. The sup norm of the Lean function type
would not give the kinetic energy. -/
def speedSq (v : Vec) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

theorem speed_difference (d : ℝ) (p : Vec) :
    speedSq (velocity d p) - speedSq (velocity (-d) p) =
    let R := p 0 ^ 2 + p 1 ^ 2
    let Z := p 2 ^ 2
    4 * d * R * Z * poly (R+Z) * exp (-(4*(R+Z))) := by
  have factor (s : ℝ) : exp (-(4*s)) = exp (-s) * exp (-3*s) := by
    rw [← exp_add]
    congr 1
    ring
  simp [speedSq, velocity, swirl, factor]
  ring

/-- With s the squared distance, the volume factor along a ray is √s/2.
This computes the signed difference before angular integration. -/
def radialGap (d : ℝ) (p : Vec) (s : ℝ) : ℝ :=
  (√s / 2) * (speedSq (velocity d (√s • p)) - speedSq (velocity (-d) (√s • p)))

theorem radial_factor (d : ℝ) {p : Vec} (h : speedSq p = 1) {s : ℝ} (hs : 0 < s) :
    radialGap d p s =
      (2*d*(p 0 ^ 2 + p 1 ^ 2)*p 2 ^ 2) * (weight (7/2) s * poly s) := by
  unfold radialGap
  rw [speed_difference]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt hs.le]
  have pt : s*p 0 ^ 2 + s*p 1 ^ 2 + s*p 2 ^ 2 = s := by
    rw [← mul_add, ← mul_add, show p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 from h, mul_one]
  rw [pt, weight, show (7/2-1:ℝ) = 1/2 + 2 by norm_num, rpow_add hs, rpow_two,
    ← sqrt_eq_rpow]
  ring

/-- For every unit direction, both the radial energy difference and
its extra squared-radius moment vanish. -/
theorem ray_cancellation (d : ℝ) {p : Vec} (h : speedSq p = 1) :
    (∫ s in Ioi 0, radialGap d p s) = 0 ∧ (∫ s in Ioi 0, s * radialGap d p s) = 0 := by
  let c := 2*d*(p 0 ^ 2 + p 1 ^ 2)*p 2 ^ 2
  have hi (a : ℝ) : (∫ s in Ioi 0, c * (weight a s * poly s)) = c * moment a :=
    integral_const_mul _ _
  constructor
  · calc
      _ = ∫ s in Ioi 0, c * (weight (7/2) s * poly s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        exact radial_factor d h hs
      _ = 0 := by rw [hi, both_moments.1, mul_zero]
  · calc
      _ = ∫ s in Ioi 0, c * (weight (9/2) s * poly s) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        dsimp only
        rw [radial_factor d h hs, weight, weight, show (9/2-1:ℝ) = 1+(7/2-1) by norm_num,
          rpow_add hs, rpow_one]
        unfold c
        ring
      _ = 0 := by rw [hi, both_moments.2, mul_zero]

/-- The two reduced cross terms use weights 1 and 10 − 4s. This
integrability statement rules out a zero integral by default. -/
theorem weighted_ray (d a b : ℝ) {p : Vec} (h : speedSq p = 1) :
    IntegrableOn (fun s => (a+b*s) * radialGap d p s) (Ioi 0) ∧
    (∫ s in Ioi 0, (a+b*s) * radialGap d p s) = 0 := by
  let c := 2*d*(p 0 ^ 2 + p 1 ^ 2)*p 2 ^ 2
  have hi : IntegrableOn (radialGap d p) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrable_moment (a:=7/2) (by norm_num)).const_mul c) ?_ measurableSet_Ioi
    intro s hs
    exact (radial_factor d h hs).symm
  have hj : IntegrableOn (fun s => s * radialGap d p s) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrable_moment (a:=9/2) (by norm_num)).const_mul c) ?_ measurableSet_Ioi
    intro s hs
    dsimp only
    rw [radial_factor d h hs, weight, weight, show (9/2-1:ℝ) = 1+(7/2-1) by norm_num,
      rpow_add hs, rpow_one]
    unfold c
    ring
  have eq : (fun s => (a+b*s) * radialGap d p s) =
      fun s => a * radialGap d p s + b * (s * radialGap d p s) := by
    funext s
    ring
  rw [eq]
  refine ⟨(hi.const_mul a).add (hj.const_mul b), ?_⟩
  rw [integral_add (hi.const_mul a) (hj.const_mul b), integral_const_mul, integral_const_mul,
    (ray_cancellation d h).1, (ray_cancellation d h).2]
  ring

/-- An inclined scan distinguishes the two explicit fields in the limit. -/
theorem inclined_recovery (d : ℝ) :
    Filter.Tendsto (fun h : ℝ =>
      1 + 8 * (1/10) * ((swirl d (h^2) (h^2/4) - 1) / h^2))
      (nhdsWithin 0 (Ioi 0)) (nhds (d/5)) := by
  obtain ⟨h0, _, hrr, _⟩ := center_derivatives d
  have hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => swirl d p.1 p.2) 0 := by
    unfold swirl poly
    fun_prop
  have result := inclined_limit 1 (1/10) hs.hasFDerivAt hrr
  rw [exact_rate, h0, one_mul] at result
  exact result

end
end ThreePins.Matched
