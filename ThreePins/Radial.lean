module

public import ThreePins.Return
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Tactic.Linarith

/-!
# The sign of J and simplicity of the interior zeros

The top radial coefficient equations in Paper II, Sections 08 and 09, are
hypotheses. Radius is x, v is the derivative of a, and d − 1 = 2n + 4.
The argument works on the full positive axis, including fields with an
outer cutoff that already satisfy the equations and decay there.
-/

@[expose] public section
namespace ThreePins.Radial
open Filter Set Topology
noncomputable section

def J (n : ℝ) (a v b c : ℝ → ℝ) (x : ℝ) :=
  (n+2)*a x*b x - (c x)^2 + (n+1)*(v x)^2

def loss (n x w : ℝ) := 2*(n+1)*(2*n+4)*w^2/x

/-- Equations used for the sign argument. The other top equation
a c' − a' c = 0 is only needed to match the swirl coefficient. -/
structure Equations (n : ℝ) (a v b c : ℝ → ℝ) : Prop where
  nonnegative : 0 ≤ n
  slope : ∀ x, 0 < x → HasDerivAt a (v x) x
  dv : ∀ x, 0 < x → DifferentiableAt ℝ v x
  db : ∀ x, 0 < x → DifferentiableAt ℝ b x
  dc : ∀ x, 0 < x → DifferentiableAt ℝ c x
  radial : ∀ x, 0 < x → x*deriv v x + (2*n+4)*v x = -x*b x
  balance : ∀ x, 0 < x → (n+2)*a x*deriv b x - n*v x*b x = 2*c x*deriv c x

variable {n x : ℝ} {a v b c : ℝ → ℝ}

theorem derivative_J (eqs : Equations n a v b c) (hx : 0 < x) :
    HasDerivAt (J n a v b c) (-loss n x (v x)) x := by
  have ha := eqs.slope x hx
  have hv := (eqs.dv x hx).hasDerivAt
  have hb := (eqs.db x hx).hasDerivAt
  have hc := (eqs.dc x hx).hasDerivAt
  have h := ((((ha.const_mul (n+2)).mul hb).sub (hc.pow 2)).add
    ((hv.pow 2).const_mul (n+1)))
  have algebra := ReturnFlow.radial_identity n x (a x) (v x) (deriv v x) (b x)
    (deriv b x) (c x) (deriv c x) (eqs.radial x hx) (eqs.balance x hx)
  convert h using 1
  · rfl
  · unfold loss
    rw [← neg_div]
    apply (div_eq_iff hx.ne').mpr
    norm_num
    linear_combination -algebra

theorem antitone_J (eqs : Equations n a v b c) :
    AntitoneOn (J n a v b c) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ))
  · exact fun _ hx => (derivative_J eqs hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (derivative_J eqs (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hp : 0 < y := interior_subset hy
    have hn := eqs.nonnegative
    rw [(derivative_J eqs hp).deriv]
    apply neg_nonpos.mpr
    unfold loss
    positivity

theorem decay_J (n : ℝ) (ha : Tendsto a atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (J n a v b c) atTop (𝓝 0) := by
  unfold J
  simpa using (((ha.const_mul (n+2)).mul hb).sub (hc.pow 2)).add
    ((hv.pow 2).const_mul (n+1))

theorem nonnegative_J (eqs : Equations n a v b c)
    (limit : Tendsto (J n a v b c) atTop (𝓝 0)) (hx : 0 < x) :
    0 ≤ J n a v b c x := by
  apply le_of_tendsto limit
  filter_upwards [eventually_gt_atTop x] with y hy
  exact antitone_J eqs hx (hx.trans hy) hy.le

/-- A zero value of J kills the complete tail of a. -/
theorem vanishing_tail (eqs : Equations n a v b c)
    (limit : Tendsto (J n a v b c) atTop (𝓝 0))
    (decay : Tendsto a atTop (𝓝 0)) (hx : 0 < x) (zero : J n a v b c x = 0) :
    ∀ y, x < y → a y = 0 := by
  have flat (y : ℝ) (hy : x < y) : J n a v b c y = 0 :=
    le_antisymm ((antitone_J eqs hx (hx.trans hy) hy.le).trans_eq zero)
      (nonnegative_J eqs limit (hx.trans hy))
  have stationary (y : ℝ) (hy : x < y) : v y = 0 := by
    have hp := hx.trans hy
    have ho : HasDerivAt (J n a v b c) 0 y := by
      apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact flat z hz
    have vanish := (derivative_J eqs hp).unique ho
    by_contra hne
    have hn := eqs.nonnegative
    have hpos : 0 < loss n y (v y) := by unfold loss; positivity
    exact (ne_of_lt (neg_neg_of_pos hpos)) vanish
  have hd (y : ℝ) (hy : x < y) : HasDerivAt a 0 y := by
    rw [← stationary y hy]
    exact eqs.slope y (hx.trans hy)
  have cont : ContinuousOn a (Ioi x) :=
    fun _ hy => (hd _ hy).continuousAt.continuousWithinAt
  have diff : DifferentiableOn ℝ a (interior (Ioi x)) :=
    fun _ hy => (hd _ (interior_subset hy)).differentiableAt.differentiableWithinAt
  have inc := monotoneOn_of_deriv_nonneg (convex_Ioi x) cont diff
    (fun y hy => (hd y (interior_subset hy)).deriv.ge)
  have dec := antitoneOn_of_deriv_nonpos (convex_Ioi x) cont diff
    (fun y hy => (hd y (interior_subset hy)).deriv.le)
  intro y hy
  apply le_antisymm
  · apply ge_of_tendsto decay
    filter_upwards [eventually_gt_atTop y] with z hz
    exact inc hy (hy.trans hz) hz.le
  · apply le_of_tendsto decay
    filter_upwards [eventually_gt_atTop y] with z hz
    exact dec hy (hy.trans hz) hz.le

theorem positive_J (eqs : Equations n a v b c)
    (limit : Tendsto (J n a v b c) atTop (𝓝 0))
    (decay : Tendsto a atTop (𝓝 0)) (hx : 0 < x)
    (active : ∃ y, x < y ∧ a y ≠ 0) : 0 < J n a v b c x := by
  obtain ⟨y,hy,ha⟩ := active
  exact lt_of_le_of_ne (nonnegative_J eqs limit hx)
    (fun zero => ha (vanishing_tail eqs limit decay hx zero.symm y hy))

/-- An interior zero lies strictly before a later active radius. -/
theorem simple_zero (eqs : Equations n a v b c)
    (limit : Tendsto (J n a v b c) atTop (𝓝 0))
    (decay : Tendsto a atTop (𝓝 0)) (hx : 0 < x)
    (active : ∃ y, x < y ∧ a y ≠ 0) (zero : a x = 0) : deriv a x ≠ 0 := by
  rw [(eqs.slope x hx).deriv]
  intro hv
  have pos := positive_J eqs limit decay hx active
  simp only [J, zero, hv, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)] at pos
  linarith [sq_nonneg (c x)]

/-- On a nonvanishing interval the second top equation fixes a single ratio. -/
theorem constant_ratio (eqs : Equations n a v b c)
    (swirl : ∀ y, 0 < y → a y * deriv c y - v y * c y = 0)
    {S : Set ℝ} (interval : Convex ℝ S) (pos : S ⊆ Ioi 0)
    (nz : ∀ y ∈ S, a y ≠ 0) {y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    c x / a x = c y / a y := by
  let f := fun z => c z / a z
  have hd (z : ℝ) (hz : z ∈ S) : HasDerivAt f 0 z := by
    have hp := pos hz
    have dz := (eqs.dc z hp).hasDerivAt.fun_div (eqs.slope z hp) (nz z hz)
    rw [show deriv c z * a z - c z * v z = 0 by
      linear_combination swirl z hp, zero_div] at dz
    exact dz
  have cont : ContinuousOn f S := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have diff : DifferentiableOn ℝ f (interior S) :=
    fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have inc := monotoneOn_of_deriv_nonneg interval cont diff
    (fun z hz => (hd z (interior_subset hz)).deriv.ge)
  have dec := antitoneOn_of_deriv_nonpos interval cont diff
    (fun z hz => (hd z (interior_subset hz)).deriv.le)
  rcases le_total x y with le | ge
  · exact le_antisymm (inc hx hy le) (dec hx hy le)
  · exact le_antisymm (dec hy hx ge) (inc hy hx ge)

/-- Any two ratios realized immediately to either side of a simple interior
zero must agree. The second top equation also forces c to vanish there. -/
theorem match_across_zero (eqs : Equations n a v b c)
    (limit : Tendsto (J n a v b c) atTop (𝓝 0))
    (decay : Tendsto a atTop (𝓝 0)) (hx : 0 < x)
    (active : ∃ y, x < y ∧ a y ≠ 0) (zero : a x = 0)
    (swirl : a x * deriv c x - v x * c x = 0) {k l : ℝ}
    (left : ∀ᶠ y in 𝓝[<] x, c y = k * a y) (right : ∀ᶠ y in 𝓝[>] x, c y = l * a y) :
    c x = 0 ∧ k = l := by
  have hv := simple_zero eqs limit decay hx active zero
  rw [(eqs.slope x hx).deriv] at hv
  have hc : c x = 0 := (mul_eq_zero.mp (show v x * c x = 0 by
    rw [zero, zero_mul] at swirl; linarith only [swirl])).resolve_left hv
  have local_ratio (m : ℝ) (S : Set ℝ) (hs : UniqueDiffWithinAt ℝ S x)
      (ratio : ∀ᶠ y in 𝓝[S] x, c y = m * a y) : deriv c x = m * v x := by
    have dh : HasDerivWithinAt c (m * v x) S x :=
      ((eqs.slope x hx).const_mul m).hasDerivWithinAt.congr_of_eventuallyEq
        ratio (by simp [zero,hc])
    exact ((eqs.dc x hx).derivWithin hs).symm.trans (dh.derivWithin hs)
  exact ⟨hc, mul_right_cancel₀ hv ((local_ratio k _ (uniqueDiffWithinAt_Iio x) left).symm.trans
    (local_ratio l _ (uniqueDiffWithinAt_Ioi x) right))⟩

end
end ThreePins.Radial
