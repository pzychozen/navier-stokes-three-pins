module

public import ThreePins.Quadrature

/-!
# Two moving probes at a common bearing

The first frame visits at time t and horizontal radius r. The second visits
at time s and radius q r. The six pairs can have different observation times.
The projected input Y has already been divided by the signed endpoint spacing.
-/

@[expose] public section
namespace ThreePins.Synchronized
open ThreePins.Quadrature Filter Topology
noncomputable section

/-- Pointwise spatial hypothesis for a normalized, centered reading. -/
def Accurate (value B C r K ε : ℝ) : Prop :=
  |value - (B + C*r^2)| ≤ K*r^4 + ε/r

/-- This hypothesis follows from the instantaneous Taylor model and a
projected velocity error bound at the two signed tips. -/
theorem from_tips {f g : Field} {u v : Jet} {b R M x y r ε : ℝ}
    {observed : ℝ → ℝ} (h : x^2+y^2 = 1) (family : TaylorFamily f g u v b R M)
    (hr : 0 < r) (hR : r ≤ R)
    (noise : ∀ w : ℝ, |w| = r → |observed w - line f g b x y w| ≤ ε) :
    Accurate (centered observed r) (first u v b x y) (third u v b x y) r (M/120) ε := by
  obtain ⟨a,d,e,ht⟩ := family x y h
  have pos := (abs_of_pos hr).le.trans hR
  have tr := centered_taylor_bound hr (ht r pos) (ht (-r) (by rwa [abs_neg]))
  unfold Accurate
  rw [add_comm (M/120*r^4)]
  exact (abs_sub_le _ (centered (line f g b x y) r) _).trans
    (add_le_add (centered_error hr noise) tr)

/-- A reading compared with the cubic coefficient at time zero. -/
theorem single {r H K L T ε Y B C c : ℝ}
    (hr : 0 < r) (hh : r ≤ H) (hk : 0 ≤ K)
    (reading : Accurate Y B C r K ε) (delay : |C-c| ≤ L*T) :
    |Y - (B + c*r^2)| ≤ (K*H^2+L*T)*r^2 + ε/r := by
  have remainder : K*r^4 ≤ K*H^2*r^2 := by
    rw [show K*r^4 = K*r^2*r^2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hh 2) hk) (sq_nonneg _)
  rw [show Y - (B + c*r^2) = (Y - (B + C*r^2)) + (C-c)*r^2 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  unfold Accurate at reading
  linarith only [reading, remainder, mul_le_mul_of_nonneg_right delay (sq_nonneg r)]

/-- The bias, registration error and endpoint noise have distinct scalings.
The shortest first-frame horizontal radius is at least aH. -/
def budget (q a K L V H T δ ε : ℝ) : ℝ :=
  (K*H^2+L*T)*(1+q^2)/(1-q^2) + (δ/H^2)*(V/((1-q^2)*a^2)) +
  (ε/H^3)*(1/(q*(1-q)*a^3))

theorem pair_bound {q a K L V H T δ ε r Y Z B B' c : ℝ}
    (hq : 0 < q) (hl : q < 1) (ha : 0 < a) (hh : 0 < H) (hr : a*H ≤ r)
    (he : 0 ≤ ε) (hv : 0 ≤ V*δ)
    (lead : |B-B'| ≤ V*δ)
    (outer : |Y - (B + c*r^2)| ≤ (K*H^2+L*T)*r^2 + ε/r)
    (inner : |Z - (B' + c*(q*r)^2)| ≤ (K*H^2+L*T)*(q*r)^2 + ε/(q*r)) :
    |(Y-Z)/((1-q^2)*r^2) - c| ≤ budget q a K L V H T δ ε := by
  have hp := (mul_pos ha hh).trans_le hr
  have hd : 0 < 1-q^2 := by nlinarith
  have hq' := sub_pos.mpr hl
  have dd := mul_pos hd (sq_pos_of_pos hp)
  rw [show (Y-Z)/((1-q^2)*r^2) - c =
      ((Y - (B + c*r^2)) - (Z - (B' + c*(q*r)^2)) + (B-B')) / ((1-q^2)*r^2)
      by field_simp; ring, abs_div, abs_of_pos dd]
  let E := K*H^2+L*T
  calc
    _ ≤ (E*r^2 + ε/r + (E*(q*r)^2 + ε/(q*r)) + V*δ) / ((1-q^2)*r^2) :=
      div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add outer inner)) lead)) dd.le
    _ = E*(1+q^2)/(1-q^2) + V*δ/((1-q^2)*r^2) + ε/(q*(1-q)*r^3) := by
      field_simp
      ring
    _ ≤ E*(1+q^2)/(1-q^2) + V*δ/((1-q^2)*(a*H)^2) + ε/(q*(1-q)*(a*H)^3) := by
      apply add_le_add
      · exact add_le_add le_rfl (div_le_div_of_nonneg_left hv (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hd.le))
      · exact div_le_div_of_nonneg_left he (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3) (by positivity))
    _ = _ := by unfold budget E; field_simp

/-- One complete pair of frame sweeps. Both registers use the same angular
coordinates but each frame has its own timestamps and normalized readings. -/
structure SweepPair where
  radius : Angular
  outerTime : Angular
  innerTime : Angular
  outer : Angular
  inner : Angular

def estimate (p : SweepPair) (q x y : ℝ) :=
  8 * six (fun i j => (p.outer i j - p.inner i j)/((1-q^2)*(p.radius i j)^2)) x y

/-- B and C are the first and third projected coefficients at the indicated
times. B only needs a local time Lipschitz bound across each actual pair.
Perfect simultaneity makes this bound automatic, even with V = 0. -/
structure Registered (p : SweepPair) (B C : ℝ → Angular)
    (q a K L V H T δ ε x y : ℝ) : Prop where
  positive : 0 < H
  nonneg : 0 ≤ ε
  scale : ∀ i j, Visit x y i j → a*H ≤ p.radius i j ∧ p.radius i j ≤ H
  times : ∀ i j, Visit x y i j →
    |p.outerTime i j| ≤ T ∧ |p.innerTime i j| ≤ T ∧
    |p.outerTime i j - p.innerTime i j| ≤ δ
  lipschitz : ∀ i j, Visit x y i j →
    |B (p.outerTime i j) i j - B (p.innerTime i j) i j| ≤
      V * |p.outerTime i j - p.innerTime i j|
  drift : ∀ i j, Visit x y i j → ∀ t, |t| ≤ T → |C t i j - C 0 i j| ≤ L*|t|
  large : ∀ i j, Visit x y i j → Accurate (p.outer i j)
    (B (p.outerTime i j) i j) (C (p.outerTime i j) i j) (p.radius i j) K ε
  small : ∀ i j, Visit x y i j → Accurate (p.inner i j)
    (B (p.innerTime i j) i j) (C (p.innerTime i j) i j) (q*p.radius i j) K ε

/-- The paired-frame error includes a term proportional to δ/H².
The common visit time contributes only through cubic drift. -/
theorem registered_error {p : SweepPair} {B C : ℝ → Angular}
    {u v : Jet} {b q a K L V H T δ ε x y : ℝ}
    (sample : Registered p B C q a K L V H T δ ε x y)
    (initial : C 0 = third u v b) (hb : b^2=1/4) (unit : x^2+y^2=1)
    (hq : 0 < q) (hl : q < 1) (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 ≤ L) (hv : 0 ≤ V) :
    |estimate p q x y - lapSpin u v| ≤ 8 * budget q a K L V H T δ ε := by
  unfold estimate
  rw [← tilted_recovery u v hb unit, ← initial, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<8)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply six_error unit
  intro i j vis _
  obtain ⟨hlo,hhi⟩ := sample.scale i j vis
  obtain ⟨hout,hin,hδ⟩ := sample.times i j vis
  have hp := (mul_pos ha sample.positive).trans_le hlo
  have drift (t : ℝ) (ht : |t| ≤ T) : |C t i j - C 0 i j| ≤ L*T :=
    (sample.drift i j vis t ht).trans (mul_le_mul_of_nonneg_left ht hc)
  have lead := (sample.lipschitz i j vis).trans (mul_le_mul_of_nonneg_left hδ hv)
  exact pair_bound hq hl ha sample.positive hlo sample.nonneg ((abs_nonneg _).trans lead)
    lead (single hp hhi hk (sample.large i j vis) (drift _ hout))
    (single (mul_pos hq hp) ((mul_le_of_le_one_left hp.le hl.le).trans hhi)
      hk (sample.small i j vis) (drift _ hin))

/-- A family of shorter experiments converges if its duration goes to
zero, the inter-frame skew is o(H²), and raw velocity error is o(H³).
No o(H²) requirement is imposed on the common observation time. -/
theorem registered_limit {p : ℝ → SweepPair} {B C : ℝ → Angular}
    {u v : Jet} {b q a K L V x y : ℝ} {T δ ε : ℝ → ℝ}
    (sample : ∀ᶠ H in 𝓝[>] (0:ℝ),
      Registered (p H) B C q a K L V H (T H) (δ H) (ε H) x y)
    (initial : C 0 = third u v b) (hb : b^2=1/4) (unit : x^2+y^2=1)
    (hq : 0 < q) (hl : q < 1) (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 ≤ L) (hv : 0 ≤ V)
    (duration : Tendsto T (𝓝[>] 0) (𝓝 0))
    (skew : Tendsto (fun H => δ H / H^2) (𝓝[>] 0) (𝓝 0))
    (noise : Tendsto (fun H => ε H / H^3) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun H => estimate (p H) q x y) (𝓝[>] 0) (𝓝 (lapSpin u v)) := by
  have small : Tendsto (fun H : ℝ => H) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have err : Tendsto (fun H => 8 * budget q a K L V H (T H) (δ H) (ε H))
      (𝓝[>] 0) (𝓝 0) := by
    have bias := (((((small.pow 2).const_mul K).add (duration.const_mul L)).mul_const
      (1+q^2)).div_const (1-q^2))
    have total := ((bias.add (skew.mul_const (V/((1-q^2)*a^2)))).add
      (noise.mul_const (1/(q*(1-q)*a^3)))).const_mul 8
    simpa [budget] using total
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ err
  filter_upwards [sample] with H hh
  rw [Real.dist_eq]
  exact registered_error hh initial hb unit hq hl ha hk hc hv

/-- A fixed nonzero multiple of H² need not suffice. With r = H, linear
drift B(t) = B₀ + v t and constant C, a skew κH² leaves a fixed bias. -/
theorem skew_bias (B₀ v C t κ : ℝ) {H q : ℝ} (hp : 0 < H) (hq : 0 < q) (hl : q < 1) :
    ((B₀ + v*t + C*H^2) - (B₀ + v*(t+κ*H^2) + C*(q*H)^2))/((1-q^2)*H^2)
      = C - v*κ/(1-q^2) := by
  have hd : 0 < 1-q^2 := by nlinarith
  field_simp
  ring

/-- When each pair is simultaneous, the leading contribution drops out
even if the six bearings have six distinct visit times. There is no bound
on the magnitude of B or its variation between different bearings. -/
theorem same_time_error {p : SweepPair} {B C : ℝ → Angular}
    {u v : Jet} {b q a K L V H T δ ε x y : ℝ}
    (sample : Registered p B C q a K L V H T δ ε x y)
    (sync : ∀ i j, Visit x y i j → p.outerTime i j = p.innerTime i j)
    (initial : C 0 = third u v b) (hb : b^2=1/4) (unit : x^2+y^2=1)
    (hq : 0 < q) (hl : q < 1) (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 ≤ L) :
    |estimate p q x y - lapSpin u v| ≤ 8 *
      ((K*H^2+L*T)*(1+q^2)/(1-q^2) + (ε/H^3)*(1/(q*(1-q)*a^3))) := by
  have exactTimes : Registered p B C q a K L 0 H T 0 ε x y := by
    refine ⟨sample.positive, sample.nonneg, sample.scale, ?_, ?_,
      sample.drift, sample.large, sample.small⟩
    · intro i j vis
      obtain ⟨h₁,h₂,_⟩ := sample.times i j vis
      exact ⟨h₁, h₂, by simp [sync i j vis]⟩
    · intro i j vis
      simp [sync i j vis]
  simpa [budget] using
    registered_error exactTimes initial hb unit hq hl ha hk hc (le_refl (0 : ℝ))

end
end ThreePins.Synchronized
