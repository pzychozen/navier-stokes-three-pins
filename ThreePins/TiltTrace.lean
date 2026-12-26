module

public import ThreePins.Blind
public import Mathlib.Order.Interval.Set.Infinite

/-!
# What an arbitrarily tilting frame can miss

All tips are measured in fixed Cartesian coordinates. Their directions
may vary continuously without any speed or tilt bound. The radial
coordinate is Euclidean. A gap in the coordinate sup norm also excludes
the Euclidean ball of the same radius.
-/

@[expose] public section
namespace ThreePins.TiltTrace

noncomputable section
open Set Blind MeasureTheory Filter Topology

/-- At any positive radius an equatorial point escapes any prescribed
finite set. Its first coordinate is enough to distinguish it. -/
theorem sphere_escape {S : Set Vec} (hS : S.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ y : Vec, speed y = r ∧ y 2 = 0 ∧ y ∉ S := by
  obtain ⟨t, ht, h⟩ := (Ioo_infinite hr).exists_notMem_finite
    (hS.image (fun p : Vec => p 0))
  have hq : 0 ≤ r^2-t^2 := by nlinarith [ht.1, ht.2]
  let y : Vec := ![t, Real.sqrt (r^2-t^2), 0]
  refine ⟨y, ?_, rfl, ?_⟩
  · simp [y, speed, Fin.sum_univ_succ, Real.sq_sqrt hq, Real.sqrt_sq hr.le]
  · exact fun hy => h ⟨y,hy,rfl⟩

/-- A closed observation set with a finite slice on a single interior sphere
misses an entire open ball within the annulus. -/
theorem gap_at_radius {S : Set Vec} (hS : IsClosed S)
    {a b r : ℝ} (ha : 0 < a) (hr : r ∈ Ioo a b)
    (hs : {x ∈ S | speed x = r}.Finite) :
    ∃ y : Vec, speed y = r ∧ y 2 = 0 ∧ ∃ δ > 0, ∀ x : Vec, ‖x-y‖ < δ →
      speed x ∈ Ioo a b ∧ x ∉ S := by
  obtain ⟨y,hy,hyz,hn⟩ := sphere_escape hs (ha.trans hr.1)
  have hn' : y ∉ S := fun h => hn ⟨h,hy⟩
  have hc : Continuous speed := by unfold speed; fun_prop
  have ho : IsOpen (speed ⁻¹' Ioo a b ∩ Sᶜ) := (isOpen_Ioo.preimage hc).inter hS.isOpen_compl
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho y ⟨by simpa [hy] using hr,hn'⟩
  exact ⟨y,hy,hyz,δ,hδ,fun _ h => hb (by rwa [Metric.mem_ball, dist_eq_norm])⟩

def observations {ι : Type*} (p : ι → ℝ → Vec) (T : Set ℝ) : Set Vec :=
  ⋃ i, p i '' T

/-- Monotone radius is sufficient, even separately for each tip. Each tip
has at most one possible contact on a given sphere. -/
theorem finite_slice {ι : Type*} [Finite ι] {p : ι → ℝ → Vec} {T : Set ℝ}
    (hi : ∀ i, InjOn (fun t => speed (p i t)) T) (r : ℝ) :
    {x ∈ observations p T | speed x = r}.Finite := by
  let f := fun i => {x ∈ p i '' T | speed x = r}
  have h (i : ι) : (f i).Subsingleton := by
    rintro _ ⟨⟨t,ht,rfl⟩,h₁⟩ _ ⟨⟨u,hu,rfl⟩,h₂⟩
    rw [hi i ht hu (h₁.trans h₂.symm)]
  apply (finite_iUnion (fun i => (h i).finite)).subset
  rintro x ⟨hx,hxr⟩
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,hx,hxr⟩

theorem tilting_gap {ι : Type*} [Finite ι] {p : ι → ℝ → Vec} {T : Set ℝ}
    (ht : IsCompact T) (hc : ∀ i, ContinuousOn (p i) T)
    (hi : ∀ i, InjOn (fun t => speed (p i t)) T)
    {a b r : ℝ} (ha : 0 < a) (hr : r ∈ Ioo a b) :
    ∃ y : Vec, speed y = r ∧ y 2 = 0 ∧ ∃ δ > 0, ∀ x : Vec, ‖x-y‖ < δ →
      speed x ∈ Ioo a b ∧ x ∉ observations p T := by
  have hs : IsCompact (observations p T) :=
    isCompact_iUnion (fun i => ht.image_of_continuousOn (hc i))
  exact gap_at_radius hs.isClosed ha hr (finite_slice hi r)

/-- Parameterize by the common radius. Every prescribed interior radius
has a neighborhood of a missed equatorial point. -/
theorem monotone_sweep {k : ℕ} {p : Fin k → ℝ → Vec}
    {a b r : ℝ} (ha : 0 < a) (hr : r ∈ Ioo a b)
    (hc : ∀ i, ContinuousOn (p i) (Icc a b))
    (hs : ∀ i t, t ∈ Icc a b → speed (p i t) = t) :
    ∃ y : Vec, speed y = r ∧ y 2 = 0 ∧ ∃ δ > 0,
      (∀ x : Vec, ‖x-y‖ < δ → speed x ∈ Ioo a b) ∧
      ∀ i t, t ∈ Icc a b → δ ≤ ‖p i t - y‖ := by
  have hi (i : Fin k) : InjOn (fun t => speed (p i t)) (Icc a b) :=
    fun t ht u hu h => (hs i t ht).symm.trans (h.trans (hs i u hu))
  obtain ⟨y,hy,hyz,δ,hδ,hb⟩ := tilting_gap isCompact_Icc hc hi ha hr
  refine ⟨y,hy,hyz,δ,hδ,fun x h => (hb x h).1,?_⟩
  intro i t ht
  exact le_of_not_gt fun h => (hb _ h).2 (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)

theorem sup_le_euclidean (x : Vec) : ‖x‖ ≤ speed x := by
  unfold speed
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- Move the center in the scaling result from Blind to the missed point. -/
def patch (y : Vec) (v : Vec → Vec) (L : ℝ) (x : Vec) : Vec :=
  scaled v L (x - (y-Blind.center))

theorem patch_moment (y : Vec) (v : Vec → Vec) (L : ℝ) (m : ℕ) :
    moment m (patch y v L) = moment m (scaled v L) :=
  integral_sub_right_eq_self (fun x => speed (scaled v L x)^m) (y-Blind.center)

theorem patch_divergence {v : Vec → Vec} (hv : Blind.regular v)
    (hdiv : ∀ x, trace (Spin.spatial v x) = 0) (y : Vec) (L : ℝ) (x : Vec) :
    trace (Spin.spatial (patch y v L) x) = 0 := by
  have hg : Spin.spatial (patch y v L) x = Spin.spatial (scaled v L) (x-(y-Blind.center)) := by
    funext i j
    simp only [Spin.spatial, Spin.partialAt, patch, add_sub_right_comm]
  rw [hg]
  exact preserves_divergence hv hdiv L _

/-- Support is controlled in the coordinate sup norm, as in Blind. -/
theorem patch_near {v : Vec → Vec} (hv : ∀ y, 1 ≤ ‖y‖ → v y = 0)
    {y x : Vec} {L : ℝ} (hL : 0 < L) (hx : L < ‖x-y‖) :
    patch y v L =ᶠ[𝓝 x] 0 := by
  have h : ∀ᶠ z in 𝓝 x, L < ‖z-y‖ :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).eventually_mem hx
  filter_upwards [h] with z hz
  have h1 : 1 ≤ ‖L⁻¹ • (z-y)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), le_inv_mul_iff₀ hL]
    simpa using hz.le
  have eq : z - (y-Blind.center) - Blind.center = z-y := by
    rw [sub_sub, sub_add_cancel]
  simp [patch, scaled, eq, hv _ h1]

/-- The moving probe sees the zero field on a neighborhood of each tip.
The translated copy has unchanged quadratic moment and unbounded cubic
moment as the scale shrinks. This is a spatial result at one instant. -/
theorem missed_concentration {ι : Type*} [Finite ι] {p : ι → ℝ → Vec} {T : Set ℝ}
    (ht : IsCompact T) (hc : ∀ i, ContinuousOn (p i) T)
    (hi : ∀ i, InjOn (fun t => speed (p i t)) T)
    {a b r : ℝ} (ha : 0 < a) (hr : r ∈ Ioo a b)
    {v : Vec → Vec} (cv : Continuous v) (hs : HasCompactSupport v)
    (hv : ∀ z, 1 ≤ ‖z‖ → v z = 0) {z : Vec} {j : Fin 3}
    (hz : v z j ≠ 0) (B : ℝ) :
    ∃ y : Vec, speed y = r ∧ ∃ L > 0,
      moment 2 (patch y v L) = moment 2 v ∧ B < moment 3 (patch y v L) ∧
      (∀ x, speed x ∉ Ioo a b → patch y v L =ᶠ[𝓝 x] 0) ∧
      ∀ i t, t ∈ T → patch y v L =ᶠ[𝓝 (p i t)] 0 := by
  obtain ⟨y,hy,_,δ,hδ,hb⟩ := tilting_gap ht hc hi ha hr
  let cap := (Real.sqrt δ)⁻¹ ^ 3 * moment 3 v
  obtain ⟨L,hL,_,he,h3,_⟩ := invisible_concentration cv hs hv hz (max B cap)
  obtain ⟨hg,hg'⟩ := max_lt_iff.mp h3
  have hl : L < δ := by
    by_contra! h
    rw [cubic_scaling v hL] at hg'
    have hinv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt h)
    simp only [one_div] at hinv
    exact (not_le_of_gt hg') (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hinv _) (positive_moment cv hs hz (by decide)).le)
  refine ⟨y,hy,L,hL,?_,?_,?_,?_⟩
  · rw [patch_moment, he]
  · rw [patch_moment]
    exact hg
  · intro x hx
    apply patch_near hv hL
    exact hl.trans_le (le_of_not_gt fun h => hx (hb _ h).1)
  · intro i t h
    apply patch_near hv hL
    exact hl.trans_le (le_of_not_gt fun hn => (hb _ hn).2 (mem_iUnion.mpr ⟨i,t,h,rfl⟩))

end
end ThreePins.TiltTrace
