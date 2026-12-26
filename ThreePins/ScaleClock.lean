module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Width and center from two simultaneous pairs

The two signed positions in each visit share a time and a positive prefactor.
The prefactor may change between visits. The diffusivity ν is known, and s
is the initial parameter in the Gaussian denominator 4(s+νt).
Exact recovery assumes a single unperiodized Gaussian with no background.
The error bounds below take bounds on the log slopes as inputs.
-/

@[expose] public section
namespace ThreePins.ScaleClock
open Real
noncomputable section

structure Visit where
  time : ℝ
  outer : ℝ
  inner : ℝ
  ordered : inner < outer

def midpoint (a : Visit) := (a.outer + a.inner)/2
def width (a : Visit) (ν s : ℝ) := s + ν*a.time

def signal (a : Visit) (ν s z amplitude x : ℝ) :=
  amplitude * exp (-(x-z)^2/(4*width a ν s))

def slope (a : Visit) (f : ℝ → ℝ) :=
  (log (f a.outer) - log (f a.inner))/(a.outer-a.inner)

/-- The amplitude cancels in the logarithmic difference at each visit. -/
theorem log_slope (a : Visit) {ν s A : ℝ} (z : ℝ) (ha : 0 < A)
    (hw : 0 < width a ν s) :
    slope a (signal a ν s z A) = (2*z-a.outer-a.inner)/(4*width a ν s) := by
  have gap := sub_pos.mpr a.ordered
  unfold slope signal
  rw [log_mul ha.ne' (exp_pos _).ne', log_mul ha.ne' (exp_pos _).ne',
      log_exp, log_exp]
  field_simp
  ring

/-- A measured slope D defines one line in (s,z). -/
def centerAt (a : Visit) (ν s D : ℝ) := midpoint a + 2 * width a ν s * D

theorem signal_line (a : Visit) {ν s A : ℝ} (z : ℝ) (ha : 0 < A)
    (hw : 0 < width a ν s) :
    centerAt a ν s (slope a (signal a ν s z A)) = z := by
  rw [log_slope a z ha hw]
  unfold centerAt midpoint
  field_simp
  ring

def estimate (a b : Visit) (ν D E : ℝ) :=
  (midpoint b - midpoint a + 2*ν*(b.time*E - a.time*D)) / (2*(D-E))

def center (a b : Visit) (ν D E : ℝ) := centerAt a ν (estimate a b ν D E) D

variable {a b : Visit} {ν s z D E d e : ℝ}

theorem solve (ha : centerAt a ν s D = z) (hb : centerAt b ν s E = z)
    (distinct : D ≠ E) :
    estimate a b ν D E = s ∧ center a b ν D E = z := by
  have hs : estimate a b ν D E = s := by
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (sub_ne_zero.mpr distinct))).mpr
    unfold centerAt width at ha hb
    linarith only [ha,hb]
  exact ⟨hs, by rw [center, hs, ha]⟩

/-- The raw four values need no calibration of the two unknown amplitudes. -/
theorem recovery {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (wa : 0 < width a ν s) (wb : 0 < width b ν s)
    (distinct : slope a (signal a ν s z A) ≠ slope b (signal b ν s z B)) :
    let r := slope a (signal a ν s z A)
    let t := slope b (signal b ν s z B)
    estimate a b ν r t = s ∧ center a b ν r t = z :=
  solve (signal_line a z ha wa) (signal_line b z hb wb) distinct

/-- With identical slopes, replacing s by s+h and z by z+2hD preserves
the data lines. The two widths remain positive for h ≥ 0. -/
theorem parallel_lines (ha : centerAt a ν s D = z) (hb : centerAt b ν s D = z)
    (h : ℝ) :
    centerAt a ν (s+h) D = z+2*h*D ∧ centerAt b ν (s+h) D = z+2*h*D := by
  unfold centerAt width at *
  constructor <;> linarith only [ha,hb]

/-- For any distinct observed slopes, the estimated line intersection
is exact as an algebraic statement, even if it lies outside the model. -/
theorem intersection (hd : d ≠ e) :
    centerAt a ν (estimate a b ν d e) d = centerAt b ν (estimate a b ν d e) e := by
  have hn := sub_ne_zero.mpr hd
  unfold centerAt width estimate
  field_simp
  ring

/-- The width error times the true slope separation is a weighted sum
of the two slope errors. Its weights use the estimated widths. -/
theorem error_identity (ha : centerAt a ν s D = z) (hb : centerAt b ν s E = z)
    (hd : d ≠ e) :
    let r := estimate a b ν d e
    (r-s)*(D-E) = width b ν r * (e-E) - width a ν r * (d-D) := by
  have hit := intersection (a := a) (b := b) (ν := ν) hd
  dsimp only
  unfold centerAt width at ha hb hit
  unfold width
  linarith only [ha,hb,hit]

/-- A strictly positive lower bound certifies separation of the true slopes. -/
def gap (d e α β : ℝ) := |d-e| - α - β

theorem gap_bound {α β : ℝ} (h₀ : |d-D| ≤ α) (h₁ : |e-E| ≤ β) :
    gap d e α β ≤ |D-E| := by
  have h := abs_sub_le d D e
  have h' := abs_sub_le D E e
  rw [abs_sub_comm E e] at h'
  unfold gap
  linarith only [h,h',h₀,h₁]

def radius (a b : Visit) (ν d e α β : ℝ) :=
  let r := estimate a b ν d e
  (|width a ν r| * α + |width b ν r| * β) / gap d e α β

/-- Only measured slopes, their error budgets and the known inputs occur
on the right. A positive gap is required before applying the bound. -/
theorem width_error {α β : ℝ} (ha : centerAt a ν s D = z)
    (hb : centerAt b ν s E = z) (h₀ : |d-D| ≤ α) (h₁ : |e-E| ≤ β)
    (sep : 0 < gap d e α β) :
    |estimate a b ν d e - s| ≤ radius a b ν d e α β := by
  have hd : d ≠ e := by
    intro he
    unfold gap at sep
    rw [he,sub_self,abs_zero] at sep
    linarith only [sep, (abs_nonneg _).trans h₀, (abs_nonneg _).trans h₁]
  let r := estimate a b ν d e
  apply (le_div_iff₀ sep).mpr
  calc
    _ ≤ |r-s| * |D-E| :=
      mul_le_mul_of_nonneg_left (gap_bound h₀ h₁) (abs_nonneg _)
    _ = |width b ν r * (e-E) - width a ν r * (d-D)| := by
      rw [← abs_mul]
      exact congrArg abs (error_identity ha hb hd)
    _ ≤ |width b ν r * (e-E)| + |width a ν r * (d-D)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))

theorem center_error {α β : ℝ} (ha : centerAt a ν s D = z)
    (hb : centerAt b ν s E = z) (h₀ : |d-D| ≤ α) (h₁ : |e-E| ≤ β)
    (sep : 0 < gap d e α β) :
    |center a b ν d e - z| ≤ 2*((|d|+α)*radius a b ν d e α β +
      |width a ν (estimate a b ν d e)| * α) := by
  let r := estimate a b ν d e
  have dmax : |D| ≤ |d|+α := by
    have hh := abs_sub d (d-D)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add le_rfl h₀)
  have hs := width_error ha hb h₀ h₁ sep
  have identity : center a b ν d e - z = 2*(D*(r-s)+width a ν r*(d-D)) := by
    change centerAt a ν r d - z = _
    rw [← ha]
    unfold centerAt width
    ring
  rw [identity,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul dmax hs (abs_nonneg _) ((abs_nonneg _).trans dmax))
    (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))

/-- The geometric lever arm is the separation of the two signed positions.
These are bounds on *log* readings, with no assumption of small raw errors. -/
theorem slope_error {f g : ℝ → ℝ} {outerError innerError : ℝ}
    (ho : |log (g a.outer) - log (f a.outer)| ≤ outerError)
    (hi : |log (g a.inner) - log (f a.inner)| ≤ innerError) :
    |slope a g - slope a f| ≤ (outerError + innerError)/(a.outer-a.inner) := by
  have hp := sub_pos.mpr a.ordered
  unfold slope
  rw [← sub_div, abs_div, abs_of_pos hp, sub_sub_sub_comm]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ho hi)) hp.le

/-- Both original readings, not only their ratio, are reproduced by
some positive per-visit prefactor. -/
def Fits (a : Visit) (ν s z : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ signal a ν s z A a.inner = f a.inner ∧
    signal a ν s z A a.outer = f a.outer

theorem line_fits {f : ℝ → ℝ} (hi : 0 < f a.inner) (ho : 0 < f a.outer)
    (hw : 0 < width a ν s) (hl : centerAt a ν s (slope a f) = z) :
    Fits a ν s z f := by
  let A := f a.inner / exp (-(a.inner-z)^2/(4 * width a ν s))
  have hp : 0 < A := div_pos hi (exp_pos _)
  have eqi : signal a ν s z A a.inner = f a.inner := div_mul_cancel₀ _ (exp_pos _).ne'
  refine ⟨A, hp, eqi, ?_⟩
  have matchLine := (signal_line a z hp hw).trans hl.symm
  unfold centerAt at matchLine
  have same := mul_left_cancel₀ (by positivity : 2*width a ν s ≠ 0)
    (add_left_cancel matchLine)
  unfold slope at same
  rw [eqi] at same
  have den := (sub_pos.mpr a.ordered).ne'
  have numerators := congrArg (fun x => x * (a.outer-a.inner)) same
  rw [div_mul_cancel₀ _ den, div_mul_cancel₀ _ den] at numerators
  have logs : log (signal a ν s z A a.outer) = log (f a.outer) := by
    linarith only [numerators]
  have result := congrArg exp logs
  have hz : 0 < signal a ν s z A a.outer := mul_pos hp (exp_pos _)
  rwa [exp_log hz, exp_log ho] at result

/-- If the slopes agree, each h > 0 supplies a different width and
possibly a different center, with exactly the same four readings. -/
theorem ambiguity {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (wa : 0 < width a ν s) (wb : 0 < width b ν s)
    (equal : slope a (signal a ν s z A) = slope b (signal b ν s z B))
    {h : ℝ} (hh : 0 < h) :
    let Z := z + 2*h*slope a (signal a ν s z A)
    s < s+h ∧ Fits a ν (s+h) Z (signal a ν s z A) ∧ Fits b ν (s+h) Z (signal b ν s z B) := by
  have la := signal_line a z ha wa
  have lb := signal_line b z hb wb
  rw [← equal] at lb
  obtain ⟨l,r⟩ := parallel_lines la lb h
  have qa : 0 < width a ν (s+h) := by unfold width at *; linarith only [wa, hh]
  have qb : 0 < width b ν (s+h) := by unfold width at *; linarith only [wb, hh]
  refine ⟨lt_add_of_pos_right s hh, ?_, ?_⟩
  · exact line_fits (mul_pos ha (exp_pos _)) (mul_pos ha (exp_pos _)) qa l
  · apply line_fits (f := signal b ν s z B) (mul_pos hb (exp_pos _)) (mul_pos hb (exp_pos _)) qb
    rw [← equal]
    exact r

end
end ThreePins.ScaleClock
