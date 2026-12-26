module

public import ThreePins.TiltBlind

/-!
# Center launches and the latitude of each lane

Patch 3.9 uses the positive coordinate axis for each channel and a transverse
term of length 1/10. The pair a,b is cosine and sine of the collective phase.
Multiplying by ten before normalization gives a denominator of sqrt(101).
The two viewing axes below test different spatial registrations. Membership
in a latitude band does not certify simultaneous contact with a moving pin.
-/

@[expose] public section

namespace ThreePins.SeedLane

noncomputable section

open Real ThreePins.TiltBlind

def raw (i : Fin 3) (a b : ℝ) : Vec :=
  ![![10,a,b], ![a,10,b], ![a,b,10]] i

def lane (i : Fin 3) (a b : ℝ) : Vec :=
  fun j => raw i a b j / √101

def alongBalanced (x : Vec) : ℝ := (x 0 + x 1 + x 2) / √3

variable {a b : ℝ}

theorem raw_length (i : Fin 3) (h : a^2 + b^2 = 1) :
    ∑ j, raw i a b j ^ 2 = 101 := by
  fin_cases i <;> simp [raw, Fin.sum_univ_three] <;> linarith

theorem unit_lane (i : Fin 3) (h : a^2 + b^2 = 1) :
    ∑ j, lane i a b j ^ 2 = 1 := by
  simp only [lane, div_pow, ← Finset.sum_div, raw_length i h,
    Real.sq_sqrt (show (0:ℝ) ≤ 101 by norm_num)]
  norm_num

theorem vertical_square (i : Fin 3) (a b : ℝ) :
    lane i a b 2 ^ 2 = if i = 2 then 100/101 else b^2/101 := by
  fin_cases i <;> norm_num [lane, raw, div_pow, Real.sq_sqrt (show (0:ℝ) ≤ 101 by norm_num)]

theorem z_band_of_unit {x : Vec} (hx : ∑ j, x j ^ 2 = 1) :
    band x ↔ x 2 ^ 2 ≤ 3/4 := by
  rw [Fin.sum_univ_three] at hx
  unfold band
  constructor <;> intro h <;> linarith

theorem vertical_lanes (i : Fin 3) (h : a^2 + b^2 = 1) :
    band (lane i a b) ↔ i ≠ 2 := by
  rw [z_band_of_unit (unit_lane i h), vertical_square]
  by_cases hi : i = 2
  · simp [hi]; norm_num
  · rw [ite_eq_right hi]
    exact iff_of_true (by nlinarith [sq_nonneg a]) hi

/-- No choice of tilt, spin or signed length places a pin at the unit C tip. -/
theorem missed_C (h : a^2 + b^2 = 1) (α β r : ℝ) (i : Fin 3) :
    tip α β r i ≠ lane 2 a b := by
  intro he
  have hb := all_tips_in_band α β r i
  rw [he] at hb
  exact (vertical_lanes 2 h).mp hb rfl

theorem balanced_square (i : Fin 3) (a b : ℝ) :
    alongBalanced (lane i a b) ^ 2 = (10+a+b)^2 / 303 := by
  have hs : lane i a b 0 + lane i a b 1 + lane i a b 2 = (10+a+b)/√101 := by
    fin_cases i <;> simp [lane, raw] <;> ring
  rw [alongBalanced, hs, div_pow, div_pow,
    Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
    Real.sq_sqrt (show (0:ℝ) ≤ 101 by norm_num)]
  ring

theorem balanced_bound (i : Fin 3) (h : a^2+b^2 = 1) :
    alongBalanced (lane i a b) ^ 2 ≤ (10 + √2)^2 / 303 := by
  rw [balanced_square]
  have hs : (a+b)^2 ≤ 2 := by nlinarith [sq_nonneg (a-b)]
  have hu := Real.le_sqrt_of_sq_le hs
  have hl : 0 ≤ 10+a+b := by nlinarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hl (by linarith) 2) (by norm_num)

/-- All channels fall strictly within the balanced latitude band. -/
theorem balanced_lanes (i : Fin 3) (h : a^2+b^2 = 1) :
    alongBalanced (lane i a b) ^ 2 < 3/4 := by
  refine lt_of_le_of_lt (balanced_bound i h) ?_
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hu : √2 ≤ 2 := by nlinarith
  nlinarith

theorem for_every_phase (i : Fin 3) (φ : ℝ) :
    (band (lane i (cos φ) (sin φ)) ↔ i ≠ 2) ∧
    alongBalanced (lane i (cos φ) (sin φ)) ^ 2 < 3/4 := by
  have h : cos φ ^ 2 + sin φ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq φ]
  exact ⟨vertical_lanes i h, balanced_lanes i h⟩

/-- External SeedWorld at unit time step, zero drift, 0.02 drag. Each step
damps the velocity before adding it to position. A new seed starts at zero. -/
def flight (u : Vec) : ℕ → Vec × Vec
  | 0 => (0, u)
  | n+1 => let p := flight u n
           let w := (49/50:ℝ) • p.2
           (p.1 + w, w)

def reach (n : ℕ) : ℝ := 49 * (1 - (49/50)^n)

theorem flight_law (u : Vec) (n : ℕ) :
    flight u n = (reach n • u, ((49/50:ℝ)^n) • u) := by
  induction n with
  | zero => simp [flight, reach]
  | succ n ih =>
    rw [flight, ih]
    simp only [smul_smul, ← add_smul, pow_succ', reach]
    have h : 49 * (1 - (49/50:ℝ)^n) + 49/50 * (49/50)^n =
        49 * (1 - 49/50 * (49/50)^n) := by ring
    rw [h]

theorem positive_reach (n : ℕ) : 0 < reach (n+1) := by
  unfold reach
  exact mul_pos (by norm_num)
    (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)))

theorem radius_at_step (i : Fin 3) (h : a^2+b^2 = 1) (n : ℕ) :
    Blind.speed (flight (lane i a b) n).1 = reach n := by
  rw [flight_law]
  have hr : 0 ≤ reach n := by
    cases n with
    | zero => simp [reach]
    | succ k => exact (positive_reach k).le
  simp [Blind.speed_smul hr, show Blind.speed (lane i a b) = 1 by
    rw [Blind.speed, unit_lane i h, Real.sqrt_one]]

theorem flight_vertical (i : Fin 3) (h : a^2+b^2 = 1) (n : ℕ) :
    band (flight (lane i a b) (n+1)).1 ↔ i ≠ 2 := by
  rw [flight_law, ← vertical_lanes i h]
  simp only [band, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
  rw [mul_left_comm (3:ℝ), mul_le_mul_iff_right₀ (pow_pos (positive_reach n) 2)]

def dot (x y : Vec) : ℝ := ∑ j, x j * y j

theorem three_terms {p q u v : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |10*p + 10*q + u*v| ≤ 21 := by
  have hp' : |10*p| ≤ 10 := by rw [abs_mul]; norm_num; linarith
  have hq' : |10*q| ≤ 10 := by rw [abs_mul]; norm_num; linarith
  have h' : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv
  linarith only [abs_add_le (10*p + 10*q) (u*v), abs_add_le (10*p) (10*q), hp', hq', h']

/-- The two collective phases may differ. -/
theorem lane_separation {i j : Fin 3} (hij : i ≠ j)
    (h : a^2+b^2 = 1) {c d : ℝ} (h' : c^2+d^2 = 1) :
    |dot (lane i a b) (lane j c d)| ≤ 21/101 := by
  have ha : |a| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg b]
  have hb : |b| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
  have hc : |c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg d]
  have hd : |d| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg c]
  have hr : |dot (raw i a b) (raw j c d)| ≤ 21 := by
    have hw := three_terms hc ha hb hd
    have hx := three_terms hc hb ha hd
    have hy := three_terms hd hb ha hc
    have hz := three_terms ha hd hb hc
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [dot, Fin.sum_univ_three, raw]
    all_goals rw [abs_le] at hw hx hy hz ⊢
    all_goals constructor <;> linarith only [hw,hx,hy,hz]
  have hd' : dot (lane i a b) (lane j c d) = dot (raw i a b) (raw j c d) / 101 := by
    simp only [dot, lane, div_mul_div_comm, ← Finset.sum_div,
      ← sq, Real.sq_sqrt (show (0:ℝ) ≤ 101 by norm_num)]
  rw [hd', abs_div, abs_of_pos (show (0:ℝ) < 101 by norm_num)]
  exact div_le_div_of_nonneg_right hr (by norm_num)


theorem tip_unit (α β : ℝ) (i : Fin 3) {r : ℝ} (hr : r^2 = 1) :
    ∑ j, tip α β r i j ^ 2 = 1 := by
  rw [Fin.sum_univ_three, radius, hr]

theorem frame_separation (α β : ℝ) (i j : Fin 3) {r s : ℝ}
    (hr : r^2 = 1) (hs : s^2 = 1) :
    1/2 ≤ |dot (tip α β r i) (tip α β s j)| := by
  have he (q : ℝ) (k : Fin 3) : tip α β q k = q • tip α β 1 k := by
    funext x
    fin_cases x <;> simp [tip]
    ring
  have hr' : |r| = 1 := by rw [← Real.sqrt_sq_eq_abs, hr, Real.sqrt_one]
  have hs' : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have d : dot (tip α β r i) (tip α β s j) =
      r*s * dot (tip α β 1 i) (tip α β 1 j) := by
    rw [he r i, he s j, dot, dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [d, abs_mul, abs_mul, hr', hs', one_mul, one_mul, dot]
  by_cases h : i = j
  · subst j
    simp only [← sq, tip_unit α β i (show (1:ℝ)^2 = 1 by norm_num)]
    norm_num
  · rw [frame_product α β 1 i j h]
    norm_num

theorem chord_dot {x y : Vec} (hx : ∑ j, x j ^ 2 ≤ (1/10:ℝ)^2)
    (hy : ∑ j, y j ^ 2 = 1) : |dot x y| ≤ 1/10 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [hy, mul_one] at h
  unfold dot
  rw [abs_le]
  constructor <;> nlinarith only [h, hx]

/-- No two directions of a single rigid frame, even using opposite tips,
can both approach different lanes within Euclidean chord 0.1. -/
theorem impossible_pair {i j : Fin 3} (hij : i ≠ j)
    (h : a^2+b^2 = 1) {c d : ℝ} (h' : c^2+d^2 = 1)
    (α β : ℝ) (p q : Fin 3) {r s : ℝ} (hr : r^2 = 1) (hs : s^2 = 1)
    (hx : ∑ k, (tip α β r p k - lane i a b k)^2 ≤ (1/10:ℝ)^2)
    (hy : ∑ k, (tip α β s q k - lane j c d k)^2 ≤ (1/10:ℝ)^2) :
    False := by
  let u := tip α β r p
  let v := tip α β s q
  let x := lane i a b
  let y := lane j c d
  have e : dot u v = dot x y + dot (u-x) v + dot (v-y) x := by
    unfold dot
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.sub_apply]
    ring
  have lower : 1/2 ≤ |dot u v| := frame_separation α β p q hr hs
  have upper : |dot x y| ≤ 21/101 := lane_separation hij h h'
  have ex := chord_dot (x := u-x) hx (tip_unit α β q hs)
  have ey := chord_dot (x := v-y) hy (unit_lane i h)
  rw [e] at lower
  change |dot (u-x) v| ≤ _ at ex
  change |dot (v-y) x| ≤ _ at ey
  linarith only [lower, upper, ex, ey, abs_add_le (dot x y) (dot (u-x) v),
    abs_add_le (dot x y + dot (u-x) v) (dot (v-y) x)]

end
end ThreePins.SeedLane
