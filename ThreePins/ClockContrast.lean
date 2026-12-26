module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A two-clock log contrast and its precision requirements

The angular frame plays no role in this scalar estimate. Both readings
must first be registered to the intended measurement. A common baseline
estimate contributes only once through the difference of the two excesses.
The last experiment considers adaptive probes confined to one radius band.
-/

@[expose] public section
namespace ThreePins.ClockContrast

noncomputable section
open Real Set

/-- Outer and inner coordinates o and i, common baseline b, and readings u and v. -/
def contrast (o i b u v : ℝ) : ℝ :=
  (log (u-b) - log (v-b)) / (o-i)

theorem log_error {x y L : ℝ} (hL : 0 < L) (hx : L ≤ x) (hy : L ≤ y) :
    |log x - log y| ≤ |x-y|/L := by
  have bound {s t : ℝ} (hs : L ≤ s) (ht : L ≤ t) :
      log s - log t ≤ |s-t|/L := by
    have hp := hL.trans_le hs
    have hq := hL.trans_le ht
    calc
      _ = log (s/t) := (log_div hp.ne' hq.ne').symm
      _ ≤ s/t-1 := log_le_sub_one_of_pos (div_pos hp hq)
      _ = (s-t)/t := by field_simp
      _ ≤ |s-t|/t := div_le_div_of_nonneg_right (le_abs_self _) hq.le
      _ ≤ |s-t|/L := div_le_div_of_nonneg_left (abs_nonneg _) hL ht
  rw [abs_le]
  have h := bound hy hx
  rw [abs_sub_comm] at h
  exact ⟨by linarith, bound hx hy⟩

/-- Baseline and measurement uncertainties must be paid before taking logs. -/
theorem excess_floor {u b u' b' L ε β : ℝ}
    (hu : L ≤ u-b) (he : |u'-u| ≤ ε) (hb : |b'-b| ≤ β) :
    L-β-ε ≤ u'-b' := by
  linarith [(abs_le.mp he).1, (abs_le.mp hb).2]

/-- Separate bounds on errors in the already subtracted measurements. -/
theorem subtracted_error {o i b u v b' u' v' L ε₁ ε₂ : ℝ}
    (ho : i < o) (hL : 0 < L) (hu : L ≤ u-b) (hv : L ≤ v-b)
    (hu' : L ≤ u'-b') (hv' : L ≤ v'-b')
    (he : |(u'-b')-(u-b)| ≤ ε₁) (hf : |(v'-b')-(v-b)| ≤ ε₂) :
    |contrast o i b' u' v' - contrast o i b u v| ≤ (ε₁+ε₂)/L/(o-i) := by
  unfold contrast
  rw [← sub_div, sub_sub_sub_comm, abs_div, abs_of_pos (sub_pos.mpr ho), add_div]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr ho).le
  exact (abs_sub _ _).trans (add_le_add
    ((log_error hL hu' hu).trans (div_le_div_of_nonneg_right he hL.le))
    ((log_error hL hv' hv).trans (div_le_div_of_nonneg_right hf hL.le)))

/-- A shared offset cancels exactly when the two readings coincide. -/
theorem common_baseline {o i b u v b' L β : ℝ}
    (ho : i < o) (hu : L ≤ u-b) (hv : L ≤ v-b)
    (hb : |b'-b| ≤ β) (hL : β < L) :
    |contrast o i b' u v - contrast o i b u v| ≤
      β*|u-v| / (L*(L-β)) / (o-i) := by
  have h0 := (abs_nonneg _).trans hb
  have hl := h0.trans_lt hL
  have hk := sub_pos.mpr hL
  have hu' : L-β ≤ u-b' := by linarith [(abs_le.mp hb).2]
  have hv' : L-β ≤ v-b' := by linarith [(abs_le.mp hb).2]
  have h1 := hl.trans_le hu
  have h2 := hl.trans_le hv
  have h3 := hk.trans_le hu'
  have h4 := hk.trans_le hv'
  have h := log_error (mul_pos hl hk)
    (mul_le_mul hv hu' hk.le h2.le) (mul_le_mul hu hv' hk.le h1.le)
  rw [log_mul h2.ne' h3.ne', log_mul h1.ne' h4.ne',
    show (v-b)*(u-b') - (u-b)*(v-b') = (b'-b)*(u-v) by ring, abs_mul] at h
  unfold contrast
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.mpr ho),
    show log (u-b') - log (v-b') - (log (u-b) - log (v-b)) =
      log (v-b) + log (u-b') - (log (u-b) + log (v-b')) by ring]
  exact div_le_div_of_nonneg_right
    (h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
      (mul_pos hl hk).le)) (sub_pos.mpr ho).le

/-- True excesses are at least L, each reading can be off by ε and the
common baseline can be off by β. Both measured log arguments remain positive. -/
theorem robust_contrast {o i b u v b' u' v' L ε β : ℝ}
    (ho : i < o) (hu : L ≤ u-b) (hv : L ≤ v-b)
    (he : |u'-u| ≤ ε) (hf : |v'-v| ≤ ε) (hb : |b'-b| ≤ β) (hL : β+ε < L) :
    0 < u'-b' ∧ 0 < v'-b' ∧
    |contrast o i b' u' v' - contrast o i b u v| ≤
      (2*ε / (L-β-ε) + β*|u-v| / (L*(L-β))) / (o-i) := by
  have h0 := (abs_nonneg _).trans he
  have hk : 0 < L-β-ε := by linarith
  have hu' := excess_floor hu he hb
  have hv' := excess_floor hv hf hb
  have h := subtracted_error (b:=b') (b':=b') (u:=u) (v:=v) ho hk
    (by linarith [(abs_le.mp hb).2]) (by linarith [(abs_le.mp hb).2])
    hu' hv' (by simpa using he : |(u'-b')-(u-b')| ≤ ε)
    (by simpa using hf : |(v'-b')-(v-b')| ≤ ε)
  refine ⟨hk.trans_le hu', hk.trans_le hv', ?_⟩
  rw [add_div, two_mul]
  exact (abs_sub_le _ (contrast o i b' u v) _).trans
    (add_le_add h (common_baseline ho hu hv hb (by linarith)))


/-- A fully observable error certificate. Now L bounds the *measured*
excesses from below. Only measured values and error budgets occur on
the right, so the reader can compute the interval before seeing truth. -/
theorem measured_certificate {o i b u v b' u' v' L ε β : ℝ}
    (ho : i < o) (hu : L ≤ u'-b') (hv : L ≤ v'-b')
    (he : |u'-u| ≤ ε) (hf : |v'-v| ≤ ε) (hb : |b'-b| ≤ β) (hL : β+ε < L) :
    0 < u-b ∧ 0 < v-b ∧
    |contrast o i b u v - contrast o i b' u' v'| ≤
      (2*ε / (L-β-ε) + β*|u'-v'| / (L*(L-β))) / (o-i) := by
  rw [abs_sub_comm] at he hf hb
  exact robust_contrast ho hu hv he hf hb hL

/-- The *sign* alone needs no baseline accuracy once positivity is
guaranteed. A measured reading gap above twice the tip uncertainty
certifies the sign, even if the magnitude estimate is poorly conditioned. -/
theorem sign_certificate {o i b u v b' u' v' ε : ℝ}
    (ho : i < o) (hu : 0 < u-b) (hv : 0 < v-b)
    (hu' : 0 < u'-b') (hv' : 0 < v'-b')
    (he : |u'-u| ≤ ε) (hf : |v'-v| ≤ ε) (hgap : 2*ε < |u'-v'|) :
    0 < contrast o i b' u' v' * contrast o i b u v := by
  unfold contrast
  have hd := sub_pos.mpr ho
  have h₁ := abs_le.mp he
  have h₂ := abs_le.mp hf
  rcases lt_abs.mp hgap with h | h
  · exact mul_pos
      (div_pos (sub_pos.mpr (log_lt_log hv' (by linarith))) hd)
      (div_pos (sub_pos.mpr (log_lt_log hv (by linarith))) hd)
  · exact mul_pos_of_neg_of_neg
      (div_neg_of_neg_of_pos (sub_neg.mpr (log_lt_log hu' (by linarith))) hd)
      (div_neg_of_neg_of_pos (sub_neg.mpr (log_lt_log hu (by linarith))) hd)

/-! ## Why a uniform positive floor matters

The next test is scalar. It makes no assertion that these profiles arise
from a velocity field solving the Navier–Stokes equations. -/

/-- Positive excess with exact logarithmic slope M. -/
def profile (b ε M z x : ℝ) : ℝ := b + ε * exp (M*(x-z))

theorem profile_contrast {b ε M z o i : ℝ} (he : 0 < ε) (ho : i < o) :
    contrast o i b (profile b ε M z o) (profile b ε M z i) = M := by
  unfold profile contrast
  rw [add_sub_cancel_left, add_sub_cancel_left, log_mul he.ne' (exp_pos _).ne',
    log_mul he.ne' (exp_pos _).ne', log_exp, log_exp]
  apply (div_eq_iff (sub_pos.mpr ho).ne').mpr
  ring

/-- Two profiles of opposite slopes can lie entirely within one tolerance
of the same baseline. Measuring b everywhere is consistent with either under
adversarial absolute error at most ε. -/
theorem opposite_profiles {b ε M o i : ℝ} (he : 0 < ε) (hm : 0 < M) (ho : i < o) :
    ∃ f g : ℝ → ℝ,
      contrast o i b (f o) (f i) = M ∧ contrast o i b (g o) (g i) = -M ∧
      ∀ x ∈ Icc i o, f x ∈ Ioc b (b+ε) ∧ g x ∈ Ioc b (b+ε) := by
  refine ⟨profile b ε M o, profile b ε (-M) i,
    profile_contrast he ho, profile_contrast he ho, ?_⟩
  intro x hx
  have band {a : ℝ} (ha : a ≤ 0) : b + ε * exp a ∈ Ioc b (b+ε) :=
    ⟨lt_add_of_pos_right _ (mul_pos he (exp_pos _)),
     add_le_add le_rfl (mul_le_of_le_one_right he.le (exp_le_one_iff.mpr ha))⟩
  exact ⟨band (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hx.2)),
         band (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (sub_nonneg.mpr hx.1))⟩

/-- The controller can retain an arbitrary history in its state. -/
def evolve {σ κ : Type*} (start : σ) (step : σ → κ → σ) (read : σ → κ) : ℕ → σ
  | 0 => start
  | n+1 =>
    let s := evolve start step read n
    step s (read s)

/-- A single estimate of two opposite slopes misses at least one by M or more. -/
theorem one_estimate (d M : ℝ) : M ≤ max |d-M| |d-(-M)| := by
  rcases le_total d 0 with hd | hd
  · apply le_max_of_le_left
    linarith [neg_le_abs (d-M)]
  · apply le_max_of_le_right
    linarith [le_abs_self (d-(-M))]

/-- The policy chooses probes at every step from its current state.
The index type ι can include both clocks and any number of extra probes.
All states and thus all decisions agree under any fixed quantizer with
one cell spanning the stated half-open interval. Even with the exact
baseline available, the worst of the two estimation errors is at least M. -/
theorem adaptive_obstruction {σ ι κ : Type*} {b ε M o i : ℝ}
    (he : 0 < ε) (hm : 0 < M) (ho : i < o)
    (start : σ) (step : σ → (ι → κ) → σ) (query : σ → ι → ℝ)
    (hq : ∀ s j, query s j ∈ Icc i o)
    (Q : ℝ → κ) (hcell : ∀ x ∈ Ioc b (b+ε), Q x = Q (b+ε)) :
    ∃ f g : ℝ → ℝ,
      contrast o i b (f o) (f i) = M ∧ contrast o i b (g o) (g i) = -M ∧
      (∀ x ∈ Icc i o, f x ∈ Ioc b (b+ε) ∧ g x ∈ Ioc b (b+ε)) ∧
      ∀ n : ℕ,
        let sf := evolve start step (fun s j => Q (f (query s j))) n
        let sg := evolve start step (fun s j => Q (g (query s j))) n
        sf = sg ∧ ∀ estimate : σ → ℝ,
          M ≤ max |estimate sf - M| |estimate sg - (-M)| := by
  obtain ⟨f, g, hf, hg, hband⟩ := opposite_profiles (b:=b) he hm ho
  refine ⟨f, g, hf, hg, hband, ?_⟩
  have hread : (fun s j => Q (f (query s j))) = (fun s j => Q (g (query s j))) := by
    funext s j
    obtain ⟨h₁, h₂⟩ := hband _ (hq s j)
    exact (hcell _ h₁).trans (hcell _ h₂).symm
  intro n
  rw [hread]
  exact ⟨rfl, fun _ => one_estimate _ _⟩

end
end ThreePins.ClockContrast
