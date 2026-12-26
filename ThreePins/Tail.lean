module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Paper II, Section 10. An obstruction on the infinite tail

For a positive function f with −f'' − B f' ≥ λ f, use the bounded angle
arctan (f'/f). Its derivative is uniformly negative once B² ≤ λ.
The radial coefficient B = (d−1)/r satisfies this eventually in any
fixed dimension. This proof also yields an explicit interval bound.
-/

@[expose] public section

namespace ThreePins.Tail

open Filter Set Real Topology
noncomputable section

def angle (f v : ℝ → ℝ) (x : ℝ) := arctan (v x / f x)

def speed (f v w : ℝ → ℝ) (x : ℝ) :=
  (w x / f x - (v x / f x)^2) / (1 + (v x / f x)^2)

theorem angle_derivative {f v w : ℝ → ℝ} {x : ℝ} (hp : 0 < f x)
    (hf : HasDerivAt f (v x) x) (hv : HasDerivAt v (w x) x) :
    HasDerivAt (angle f v) (speed f v w x) x := by
  have q := (hasDerivAt_arctan (v x / f x)).comp x (hv.div hf hp.ne')
  convert q using 1
  · rfl
  · unfold speed
    field_simp

/-- The bound uses (B + v/f)² ≥ 0 to absorb the first derivative. -/
theorem speed_bound {f v w : ℝ → ℝ} {B k x : ℝ}
    (hp : 0 < f x) (hb : B^2 ≤ k)
    (he : k * f x ≤ -(w x + B * v x)) :
    speed f v w x ≤ -(min k 1)/2 := by
  have h : w x / f x + B * (v x / f x) ≤ -k := by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hp]
    linarith
  unfold speed
  rw [div_le_iff₀ (by positivity : 0 < 1 + (v x / f x)^2)]
  have hq := sq_nonneg (B + v x / f x)
  have hc := mul_nonneg (sub_nonneg.mpr (min_le_right k (1:ℝ)))
    (sq_nonneg (v x / f x))
  linarith [min_le_left k (1:ℝ)]

/-- A positive supersolution on one closed interval must obey this length
bound. No behavior at the origin or at infinity is used here. -/
theorem interval_bound {f v w B : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hp : ∀ x ∈ Icc a b, 0 < f x)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (w x) x)
    (hb : ∀ x ∈ Ioo a b, (B x)^2 ≤ k)
    (he : ∀ x ∈ Ioo a b, k * f x ≤ -(w x + B x * v x)) :
    min k 1 * (b-a) < 2*π := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (angle f v) (speed f v w x) x :=
    fun x h => angle_derivative (hp x h) (hf x h) (hv x h)
  have hc : ContinuousOn (angle f v) (Icc a b) :=
    fun x h => (hd x h).continuousAt.continuousWithinAt
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope (angle f v) (speed f v w) hab hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h := speed_bound (hp x (Ioo_subset_Icc_self hx)) (hb x hx) (he x hx)
  rw [heq, div_le_iff₀ (sub_pos.mpr hab)] at h
  unfold angle at h
  linarith [neg_pi_div_two_lt_arctan (v b / f b), arctan_lt_pi_div_two (v a / f a)]

/-- In particular this covers d = 2m + 1 with radial coefficient 2m/r.
The two derivatives are real derivatives of the given functions. -/
theorem no_positive_tail {f v w : ℝ → ℝ} (d R : ℝ) {k : ℝ} (hk : 0 < k)
    (hp : ∀ r, R < r → 0 < f r)
    (hf : ∀ r, R < r → HasDerivAt f (v r) r)
    (hv : ∀ r, R < r → HasDerivAt v (w r) r)
    (he : ∀ r, R < r → k * f r ≤ -(w r + (d-1)/r * v r)) :
    False := by
  have hlim : Tendsto (fun r : ℝ => (d-1)/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsq := hlim.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hsq
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_gt_atTop R).and
    (hsq.eventually (gt_mem_nhds hk)))
  have hc : 0 < min k 1 := lt_min hk zero_lt_one
  let b := a + 2*π / min k 1
  have hab : a < b := lt_add_of_pos_right _ (by positivity)
  have h := interval_bound (B := fun r => (d-1)/r) (k:=k) hab
    (fun x hx => hp x (ha x hx.1).1)
    (fun x hx => hf x (ha x hx.1).1)
    (fun x hx => hv x (ha x hx.1).1)
    (fun x hx => le_of_lt (ha x hx.1.le).2)
    (fun x hx => he x (ha x hx.1.le).1)
  unfold b at h
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne'] at h
  exact lt_irrefl _ h

/-- Finite outer radius. For d = n + 2 the weighted derivative
r^(n+1) f' decreases. The argument only requires continuity at R. -/
theorem boundary_lower_bound {f v w : ℝ → ℝ} (n : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : a < R) (hc : ContinuousOn f (Icc a R))
    (hi : 0 < f a) (hz : f R = 0)
    (hf : ∀ x ∈ Ioo a R, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ Ioo a R, HasDerivAt v (w x) x)
    (he : ∀ x ∈ Ioo a R, w x + ((n:ℝ)+1)/x * v x ≤ 0) :
    ∃ b ∈ Ioo a R, ∃ c > 0, ∀ r ∈ Ioo b R, c*(R-r) ≤ f r := by
  let g := fun x : ℝ => x^(n+1) * v x
  have hg (x : ℝ) (hx : x ∈ Ioo a R) :
      HasDerivAt g (x^(n+1)*(w x + ((n:ℝ)+1)/x * v x)) x := by
    have hxp : 0 < x := ha.trans hx.1
    convert ((hasDerivAt_id' x).pow (n+1)).mul (hv x hx) using 1
    · simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      ring
  have dec : AntitoneOn g (Ioo a R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo a R)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := interior_subset hx
      rw [(hg x h).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (ha.trans h.1).le _) (he x h)
  obtain ⟨b, hb, h⟩ := exists_hasDerivAt_eq_slope f v hR hc hf
  have hbn : v b < 0 := by
    rw [h, hz, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hi) (sub_pos.mpr hR)
  have hgb : g b < 0 :=
    mul_neg_of_pos_of_neg (pow_pos (ha.trans hb.1) _) hbn
  have hRp := pow_pos (ha.trans hR) (n+1)
  refine ⟨b,hb,-g b/R^(n+1),div_pos (neg_pos.mpr hgb) hRp,?_⟩
  intro r hr
  have ar := hb.1.trans hr.1
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope f v hr.2
    (hc.mono (Icc_subset_Icc ar.le le_rfl))
    (fun x hx => hf x ⟨ar.trans hx.1,hx.2⟩)
  have as' := ar.trans hs.1
  have hsp := ha.trans as'
  have hvb := dec hb ⟨as',hs.2⟩ (hr.1.trans hs.1).le
  have hvn : v s ≤ 0 := by
    by_contra! hvs
    exact (not_le_of_gt (mul_pos (pow_pos hsp (n+1)) hvs)) (hvb.trans hgb.le)
  have hvr : R^(n+1)*v s ≤ g b :=
    (mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hsp.le hs.2.le _) hvn).trans hvb
  rw [hslope, hz, zero_sub, ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hr.2)] at hvr
  rw [div_mul_eq_mul_div, div_le_iff₀ hRp]
  linarith

/-- A left derivative zero at R is incompatible with the linear lower bound. -/
theorem no_flat_boundary {f : ℝ → ℝ} {b R c : ℝ}
    (hb : b < R) (hc : 0 < c) (hz : f R = 0)
    (hd : HasDerivWithinAt f 0 (Iio R) R)
    (hl : ∀ x ∈ Ioo b R, c*(R-x) ≤ f x) : False := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show R ∉ Iio R by simp)).mp hd
  have he : 0 ≤ -c := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hb).filter_mono (nhdsWithin_le_nhds (s:=Iio R))]
      with x hx hbx
    rw [slope_def_field, hz, sub_zero, div_le_iff_of_neg (sub_neg.mpr hx)]
    linarith [hl x ⟨hbx,hx⟩]
  linarith

/-- For the application f is H, and A is H raised to the power k.
Only a one-sided order-k vanishing assumption on A is needed. In particular
this does not presuppose differentiability of the root at the endpoint. -/
theorem no_flat_power {f v w A : ℝ → ℝ} (n k : ℕ) {a R : ℝ}
    (ha : 0 < a) (hR : a < R) (hc : ContinuousOn f (Icc a R))
    (hi : 0 < f a) (hz : f R = 0)
    (hf : ∀ x ∈ Ioo a R, HasDerivAt f (v x) x)
    (hv : ∀ x ∈ Ioo a R, HasDerivAt v (w x) x)
    (he : ∀ x ∈ Ioo a R, w x + ((n:ℝ)+1)/x * v x ≤ 0)
    (hid : ∀ x ∈ Ioo a R, A x = (f x)^k)
    (hflat : Tendsto (fun x => A x / (R-x)^k) (𝓝[<] R) (𝓝 0)) : False := by
  obtain ⟨b, hb, c, hcp, hl⟩ := boundary_lower_bound n ha hR hc hi hz hf hv he
  have h : c^k ≤ (0:ℝ) := by
    apply ge_of_tendsto hflat
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hb.2).filter_mono (nhdsWithin_le_nhds (s:=Iio R))]
      with x hx hbx
    have hxp : 0 < R-x := sub_pos.mpr hx
    rw [hid x ⟨hb.1.trans hbx,hx⟩, le_div_iff₀ (pow_pos hxp k), ← mul_pow]
    exact pow_le_pow_left₀ (mul_pos hcp hxp).le (hl x ⟨hbx,hx⟩) k
  exact (not_le_of_gt (pow_pos hcp k)) h

end
end ThreePins.Tail
