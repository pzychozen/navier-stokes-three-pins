module

public import ThreePins.Sweep

/-!
# Six azimuths on a tilted spiral

The coordinates x and y describe a horizontal unit bearing. The inclination
parameter b is signed height per unit horizontal radius. Scalar Taylor data
for the two horizontal components are arbitrary. No axisymmetry is required.
All estimates below concern a frozen snapshot.
-/

@[expose] public section
namespace ThreePins.Quadrature

noncomputable section

abbrev Angular := ℝ → ℝ → ℝ

/-- Bearings offset by 120° and −120° from (x,y). -/
def xp (x y : ℝ) := (-x - Real.sqrt 3*y)/2
def yp (x y : ℝ) := (-y + Real.sqrt 3*x)/2
def xm (x y : ℝ) := (-x + Real.sqrt 3*y)/2
def ym (x y : ℝ) := (-y - Real.sqrt 3*x)/2

def three (f : Angular) (x y : ℝ) : ℝ :=
  (f x y + f (xp x y) (yp x y) + f (xm x y) (ym x y))/3

/-- Opposite *azimuths* have the same signed elevation. At each azimuth
the two probe endpoints themselves are centrally opposite. -/
def pair (f : Angular) (x y : ℝ) : ℝ := (f x y + f (-x) (-y))/2

def six (f : Angular) : Angular := three (pair f)

def quad (a b c x y : ℝ) := a*x^2 + b*x*y + c*y^2
def quartic (a b c d e x y : ℝ) := a*x^4 + b*x^3*y + c*x^2*y^2 + d*x*y^3 + e*y^4

theorem quad_moment (a b c x y : ℝ) :
    three (quad a b c) x y = (a+c)/2*(x^2+y^2) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold three quad xp yp xm ym
  ring_nf
  rw [hs]
  ring

set_option maxHeartbeats 1200000 in
theorem quartic_moment (a b c d e x y : ℝ) :
    three (quartic a b c d e) x y = (3*a+c+3*e)/8*(x^2+y^2)^2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ht : Real.sqrt 3 ^ 4 = 9 := by
    rw [show 4 = 2*2 by decide, pow_mul, hs]
    norm_num
  unfold three quartic xp yp xm ym
  ring_nf
  rw [ht, hs]
  ring

/-- One scalar Taylor jet. Entries are partial derivatives at the origin.
Only orders one and three survive a centered difference. -/
structure Jet where
  dx : ℝ
  dy : ℝ
  dz : ℝ
  xxx : ℝ
  xxy : ℝ
  xyy : ℝ
  yyy : ℝ
  xxz : ℝ
  xyz : ℝ
  yyz : ℝ
  xzz : ℝ
  yzz : ℝ
  zzz : ℝ

def Jet.linear (u : Jet) (x y z : ℝ) := u.dx*x + u.dy*y + u.dz*z

def Jet.cubic (u : Jet) (x y z : ℝ) :=
  (u.xxx*x^3 + 3*u.xxy*x^2*y + 3*u.xyy*x*y^2 + u.yyy*y^3 +
    3*u.xxz*x^2*z + 6*u.xyz*x*y*z + 3*u.yyz*y^2*z +
    3*u.xzz*x*z^2 + 3*u.yzz*y*z^2 + u.zzz*z^3)/6

/-- Tangential projection onto (−y,x,0). The third velocity component
has zero coefficient in this projection. -/
def first (u v : Jet) (b x y : ℝ) := x * v.linear x y b - y * u.linear x y b
def third (u v : Jet) (b x y : ℝ) := x * v.cubic x y b - y * u.cubic x y b

/-- Spin is half the vertical component of curl. -/
def spin (u v : Jet) := (v.dx - u.dy)/2
def flatPart (u v : Jet) := (v.xxx - u.xxy + v.xyy - u.yyy)/2
def verticalPart (u v : Jet) := (v.xzz - u.yzz)/2
def lapSpin (u v : Jet) := flatPart u v + verticalPart u v

theorem mean_first (u v : Jet) (b : ℝ) {x y : ℝ} (h : x^2 + y^2 = 1) :
    six (first u v b) x y = spin u v := by
  have hp : pair (first u v b) = quad v.dx (v.dy - u.dx) (-u.dy) := by
    funext s t
    unfold pair first Jet.linear quad
    ring
  unfold six spin
  rw [hp, quad_moment, h]
  ring

/-- Pairing azimuths cancels the odd powers of b. The remaining fourth
and second angular moments need only the other two 120° turns. -/
theorem mean_third (u v : Jet) (b : ℝ) {x y : ℝ} (h : x^2 + y^2 = 1) :
    8 * six (third u v b) x y = flatPart u v + 4*b^2*verticalPart u v := by
  let P := quartic (v.xxx/6) (v.xxy/2-u.xxx/6) ((v.xyy-u.xxy)/2)
    (v.yyy/6-u.xyy/2) (-u.yyy/6)
  let Q := quad (v.xzz/2) ((v.yzz-u.xzz)/2) (-u.yzz/2)
  have hp : pair (third u v b) = fun s t => P s t + b^2*Q s t := by
    funext s t
    unfold pair third Jet.cubic P Q quad quartic
    ring
  have split : six (third u v b) x y = three P x y + b^2*three Q x y := by
    unfold six
    rw [hp]
    unfold three
    ring
  rw [split]
  unfold P Q flatPart verticalPart
  rw [quad_moment, quartic_moment, h]
  ring

theorem tilted_recovery (u v : Jet) {b x y : ℝ}
    (hb : b^2 = 1/4) (h : x^2 + y^2 = 1) :
    8 * six (third u v b) x y = lapSpin u v := by
  rw [mean_third u v b h, hb]
  unfold lapSpin
  ring

/-- The weight is forced as soon as the axial second derivative of spin
is nonzero. The sign of the elevation is immaterial. -/
theorem tilt_iff (u v : Jet) {b x y : ℝ} (hz : verticalPart u v ≠ 0)
    (h : x^2 + y^2 = 1) :
    8 * six (third u v b) x y = lapSpin u v ↔ b^2 = 1/4 := by
  refine ⟨fun eqn => ?_, fun hb => tilted_recovery u v hb h⟩
  rw [mean_third u v b h, lapSpin] at eqn
  apply mul_right_cancel₀ hz
  linarith

/-- Rotation in the horizontal plane by a bearing (x,y). -/
def rotate (x y : ℝ) (v : Vec) : Vec :=
  ![x * v 0 - y * v 1, y * v 0 + x * v 1, v 2]

def dot (u v : Vec) := u 0*v 0 + u 1*v 1 + u 2*v 2

theorem rotate_dot (u v : Vec) {x y : ℝ} (h : x^2+y^2 = 1) :
    dot (rotate x y u) (rotate x y v) = dot u v := by
  simp [dot, rotate]
  linear_combination (u 0*v 0 + u 1*v 1)*h

def pinA : Vec := ![1,0,0]
def pinB : Vec := ![-1/2,Real.sqrt (11/20),Real.sqrt (1/5)]
def pinC : Vec := ![-1/2,-Real.sqrt (11/20),-Real.sqrt (1/5)]

/-- These are unit directions with the original pairwise angles. -/
theorem rigid_frame {x y : ℝ} (h : x^2+y^2 = 1) :
    let a := rotate x y pinA
    let b := rotate x y pinB
    let c := rotate x y pinC
    dot a a = 1 ∧ dot b b = 1 ∧ dot c c = 1 ∧
      dot a b = -1/2 ∧ dot a c = -1/2 ∧ dot b c = -1/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 11/20 by norm_num)
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ 1/5 by norm_num)
  simp only [rotate_dot _ _ h]
  norm_num [dot, pinA, pinB, pinC, ← sq, -Real.sqrt_div, -Real.sqrt_div', hs, ht]

/-- At arbitrary physical length H, each inclined endpoint has horizontal
radius squared 4H²/5 and height squared H²/5. -/
theorem rigid_tilt (H : ℝ) {v : Vec} (hv : v = pinB ∨ v = pinC)
    {x y : ℝ} (h : x^2+y^2 = 1) :
    let p := H • rotate x y v
    (p 0)^2 + (p 1)^2 = 4*H^2/5 ∧ (p 2)^2 = H^2/5 := by
  have norm : dot (rotate x y v) (rotate x y v) = 1 := by
    rcases hv with rfl | rfl
    · exact (rigid_frame h).2.1
    · exact (rigid_frame h).2.2.1
  have z : (rotate x y v 2)^2 = 1/5 := by
    rcases hv with rfl | rfl <;> simp [rotate, pinB, pinC]
  unfold dot at norm
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor
  · linear_combination H^2*norm - H^2*z
  · linear_combination H^2*z

/-! ## From directional Taylor bounds to a complete scan -/

/-- The visited azimuths are generated by the three bearings and their negatives. -/
inductive Visit (x y : ℝ) : ℝ → ℝ → Prop where
  | initial : Visit x y x y
  | left : Visit x y (xp x y) (yp x y)
  | right : Visit x y (xm x y) (ym x y)
  | opposite {s t : ℝ} : Visit x y s t → Visit x y (-s) (-t)

theorem six_error {f g : Angular} {x y E : ℝ} (h : x^2+y^2 = 1)
    (hE : ∀ s t, Visit x y s t → s^2+t^2 = 1 → |f s t - g s t| ≤ E) :
    |six f x y - six g x y| ≤ E := by
  have hp (s t : ℝ) (vs : Visit x y s t) (hs : s^2+t^2 = 1) :
      |pair f s t - pair g s t| ≤ E := by
    obtain ⟨a,b⟩ := abs_le.mp (hE s t vs hs)
    obtain ⟨c,d⟩ := abs_le.mp (hE (-s) (-t) vs.opposite (by simpa only [neg_sq] using hs))
    unfold pair
    exact abs_le.mpr ⟨by linarith only [a,c], by linarith only [b,d]⟩
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h₁ : xp x y ^ 2 + yp x y ^ 2 = 1 := by
    unfold xp yp
    linear_combination h + (x^2+y^2)/4*hs
  have h₂ : xm x y ^ 2 + ym x y ^ 2 = 1 := by
    unfold xm ym
    linear_combination h + (x^2+y^2)/4*hs
  obtain ⟨a,b⟩ := abs_le.mp (hp _ _ .initial h)
  obtain ⟨c,d⟩ := abs_le.mp (hp _ _ .left h₁)
  obtain ⟨e,f'⟩ := abs_le.mp (hp _ _ .right h₂)
  unfold six three
  exact abs_le.mpr ⟨by linarith only [a,c,e], by linarith only [b,d,f']⟩

abbrev Field := ℝ → ℝ → ℝ → ℝ

/-- The same tangent is used at the two signed endpoints of this line. -/
def line (f g : Field) (b x y t : ℝ) :=
  x*g (t*x) (t*y) (t*b) - y*f (t*x) (t*y) (t*b)

/-- Pointwise Taylor data along each inclined line, with a uniform fifth-order
remainder bound. The even-order coefficients can vary freely with azimuth. -/
def TaylorFamily (f g : Field) (u v : Jet) (b R M : ℝ) : Prop :=
  ∀ x y, x^2+y^2 = 1 → ∃ a d e : ℝ, ∀ t : ℝ, |t| ≤ R →
    TaylorSample (line f g b x y) a (first u v b x y) d (third u v b x y) e M t

/-- H is an upper bound for horizontal radii. α may vary with the bearing. -/
def slope (f g : Field) (b q H : ℝ) (α : Angular) (x y : ℝ) :=
  let r := H * α x y
  (centered (line f g b x y) r - centered (line f g b x y) (q*r)) / ((1-q^2)*r^2)

def scan (f g : Field) (b q H : ℝ) (α : Angular) (x y : ℝ) :=
  8 * six (slope f g b q H α) x y

/-- Difference each direction at its own two radii before averaging.
No common radius across the six phases is needed. -/
theorem scan_error {f g : Field} {u v : Jet} {b q H R M x y : ℝ} {α : Angular}
    (family : TaylorFamily f g u v b R M) (hM : 0 ≤ M)
    (hb : b^2 = 1/4) (h : x^2+y^2 = 1) (hq : 0 < q) (hl : q < 1)
    (size : ∀ s t, s^2+t^2 = 1 → 0 < α s t ∧ α s t ≤ 1)
    (hH : 0 < H) (hR : H ≤ R) :
    |scan f g b q H α x y - lapSpin u v| ≤ 8 * (M/120 * H^2 * (1+q^4)/(1-q^2)) := by
  unfold scan
  rw [← tilted_recovery u v hb h, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply six_error h
  intro s t _ st
  let r := H * α s t
  obtain ⟨hp,ha⟩ := size s t st
  have hr : 0 < r := mul_pos hH hp
  have hr' : r ≤ H := mul_le_of_le_one_right hH.le ha
  obtain ⟨a,d,e,he⟩ := family s t st
  have bound (w : ℝ) (hw : 0 < w) (hw' : w ≤ H) :
      |centered (line f g b s t) w - (first u v b s t + third u v b s t*w^2)| ≤
        M/120*w^4 + 0/w := by
    rw [zero_div, add_zero]
    have pos : |w| ≤ R := (abs_of_pos hw).le.trans (hw'.trans hR)
    exact centered_taylor_bound hw (he w pos) (he (-w) (by rwa [abs_neg]))
  have two := Sweep.two_radius_noise hr hq hl (bound r hr hr')
    (bound (q*r) (mul_pos hq hr) ((mul_le_of_le_one_left hr.le hl.le).trans hr'))
  rw [zero_div, add_zero] at two
  have hd : 0 ≤ 1-q^2 := by nlinarith
  apply two.trans
  apply div_le_div_of_nonneg_right _ hd
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' 2) (by positivity)

open Filter Topology

/-- Starting azimuth and radial schedule can even depend on H. The smooth
snapshot and fixed ratio q are common across the shrinking experiments. -/
theorem scan_limit {f g : Field} {u v : Jet} {b q R M : ℝ} {x y : ℝ → ℝ} {α : ℝ → Angular}
    (family : TaylorFamily f g u v b R M) (hM : 0 ≤ M) (hR : 0 < R)
    (hb : b^2 = 1/4) (hq : 0 < q) (hl : q < 1)
    (bearing : ∀ H, 0 < H → x H ^ 2 + y H ^ 2 = 1)
    (size : ∀ H, 0 < H → ∀ s t, s^2+t^2 = 1 → 0 < α H s t ∧ α H s t ≤ 1) :
    Tendsto (fun H => scan f g b q H (α H) (x H) (y H)) (𝓝[>] 0) (𝓝 (lapSpin u v)) := by
  have small : Tendsto (fun H : ℝ => H) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have top : Tendsto (fun H : ℝ => 8 * (M/120 * H^2 * (1+q^4)/(1-q^2)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht := ((((small.pow 2).const_mul (M/120)).mul_const (1+q^4)).div_const
      (1-q^2)).const_mul 8
    simpa using ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · exact Eventually.of_forall (fun _ => dist_nonneg)
  filter_upwards [self_mem_nhdsWithin, small.eventually (gt_mem_nhds hR)] with H hp hs
  rw [Real.dist_eq]
  exact scan_error family hM hb (bearing H hp) hq hl (size H hp) hp (le_of_lt hs)

/-- Tangential projection of a bounded horizontal velocity error. -/
theorem projection_error {x y a b ε : ℝ} (h : x^2+y^2 = 1)
    (he : 0 ≤ ε) (hab : a^2+b^2 ≤ ε^2) : |x*b-y*a| ≤ ε := by
  have proj : (x*b-y*a)^2 + (x*a+y*b)^2 = a^2+b^2 := by
    linear_combination (a^2+b^2)*h
  have hs : (x*b-y*a)^2 ≤ ε^2 := by
    linarith only [proj, hab, sq_nonneg (x*a+y*b)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every sampled endpoint may have a different observational error. -/
theorem centered_error {f g : ℝ → ℝ} {r ε : ℝ} (hr : 0 < r)
    (he : ∀ w : ℝ, |w| = r → |g w - f w| ≤ ε) :
    |centered g r - centered f r| ≤ ε/r := by
  rw [show centered g r - centered f r =
      ((g r - f r) - (g (-r) - f (-r))) / (2*r) by unfold centered; ring]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*r)]
  calc
    _ ≤ (ε+ε)/(2*r) := div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (he r (abs_of_pos hr))
        (he (-r) (by rw [abs_neg, abs_of_pos hr])))) (by positivity)
    _ = _ := by ring

/-- Bound for the entire six-phase estimate from noisy Cartesian readings.
The error term uses the minimum first-turn radius m. -/
theorem noisy_scan_error {f g F G : Field} {u v : Jet} {b q H R M x y m ε : ℝ}
    {α : Angular} (family : TaylorFamily f g u v b R M) (hM : 0 ≤ M)
    (hb : b^2 = 1/4) (h : x^2+y^2 = 1) (hq : 0 < q) (hl : q < 1)
    (size : ∀ s t, Visit x y s t → m ≤ H * α s t ∧ H * α s t ≤ H)
    (hm : 0 < m) (hR : H ≤ R) (he : 0 ≤ ε)
    (noise : ∀ s t, Visit x y s t → ∀ w : ℝ,
      |w| = H * α s t ∨ |w| = q*(H * α s t) →
      (F (w*s) (w*t) (w*b) - f (w*s) (w*t) (w*b))^2 +
      (G (w*s) (w*t) (w*b) - g (w*s) (w*t) (w*b))^2 ≤ ε^2) :
    |scan F G b q H α x y - lapSpin u v| ≤
      8 * (M/120 * H^2 * (1+q^4)/(1-q^2) + ε/(q*(1-q)*m^3)) := by
  unfold scan
  rw [← tilted_recovery u v hb h, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply six_error h
  intro s t vs st
  let r := H * α s t
  obtain ⟨ha,hr'⟩ := size s t vs
  have hr : 0 < r := hm.trans_le ha
  obtain ⟨a,d,e,ht⟩ := family s t st
  have bound (w : ℝ) (hw : 0 < w) (hw' : w ≤ H) (tip : w = r ∨ w = q*r) :
      |centered (line F G b s t) w - (first u v b s t + third u v b s t*w^2)| ≤
        M/120*w^4 + ε/w := by
    have pos : |w| ≤ R := (abs_of_pos hw).le.trans (hw'.trans hR)
    have tr := centered_taylor_bound hw (ht w pos) (ht (-w) (by rwa [abs_neg]))
    rw [add_comm (M/120*w^4)]
    apply (abs_sub_le _ (centered (line f g b s t) w) _).trans
    apply add_le_add _ tr
    apply centered_error hw
    intro z hz
    have ub := projection_error st he (noise s t vs z (by rw [hz]; exact tip))
    unfold line
    convert ub using 2
    ring
  have two := Sweep.two_radius_noise hr hq hl (bound r hr hr' (Or.inl rfl))
    (bound (q*r) (mul_pos hq hr) ((mul_le_of_le_one_left hr.le hl.le).trans hr') (Or.inr rfl))
  have hd : 0 ≤ 1-q^2 := by nlinarith
  have hq' := mul_pos hq (sub_pos.mpr hl)
  apply two.trans
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hd
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' 2) (by positivity)
  · exact div_le_div_of_nonneg_left he (mul_pos hq' (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le ha 3) hq'.le)

/-! ## Cartesian Taylor data -/

/-- A component of the velocity before tangential projection. Its sampled
Taylor coefficients have the usual Cartesian directional contractions. -/
def ComponentTaylor (f : Field) (u : Jet) (b R M : ℝ) : Prop :=
  ∀ x y, x^2+y^2 = 1 → ∃ a d e : ℝ, ∀ t : ℝ, |t| ≤ R →
    TaylorSample (fun w => f (w*x) (w*y) (w*b))
      a (u.linear x y b) d (u.cubic x y b) e M t

/-- Separate remainder constants combine in Euclidean norm. -/
theorem component_projection {f g : Field} {u v : Jet} {b R M N : ℝ}
    (hf : ComponentTaylor f u b R M) (hg : ComponentTaylor g v b R N) :
    TaylorFamily f g u v b R (Real.sqrt (M^2+N^2)) := by
  intro x y h
  obtain ⟨a,d,e,he⟩ := hf x y h
  obtain ⟨c,i,j,hj⟩ := hg x y h
  refine ⟨x*c-y*a, x*i-y*d, x*j-y*e, ?_⟩
  intro t ht
  have sx := he t ht
  have sy := hj t ht
  unfold TaylorSample at sx sy ⊢
  have ex := pow_le_pow_left₀ (abs_nonneg _) sx 2
  have ey := pow_le_pow_left₀ (abs_nonneg _) sy 2
  rw [sq_abs] at ex ey
  have rhs : (M / 120 * |t| ^ 5)^2 + (N / 120 * |t| ^ 5)^2 =
      (Real.sqrt (M^2+N^2) / 120 * |t| ^ 5)^2 := by
    rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, div_pow, Real.sq_sqrt (by positivity)]
    ring
  have ub := projection_error h (by positivity) ((add_le_add ex ey).trans_eq rhs)
  unfold line first third
  convert ub using 2
  ring

/-- The two inclined pins may start at different bearings and use different
radial schedules. Their arithmetic mean has the same limit. -/
theorem both_pins_limit {f g : Field} {u v : Jet} {q R M N : ℝ} {x y X Y : ℝ → ℝ}
    {α β : ℝ → Angular} (hR : 0 < R) (hq : 0 < q) (hl : q < 1)
    (fp : ComponentTaylor f u (1/2) R M) (gp : ComponentTaylor g v (1/2) R N)
    (fm : ComponentTaylor f u (-1/2) R M) (gm : ComponentTaylor g v (-1/2) R N)
    (bearing : ∀ H, 0 < H → x H ^ 2 + y H ^ 2 = 1)
    (bearing' : ∀ H, 0 < H → X H ^ 2 + Y H ^ 2 = 1)
    (size : ∀ H, 0 < H → ∀ s t, s^2+t^2 = 1 → 0 < α H s t ∧ α H s t ≤ 1)
    (size' : ∀ H, 0 < H → ∀ s t, s^2+t^2 = 1 → 0 < β H s t ∧ β H s t ≤ 1) :
    Tendsto (fun H => (scan f g (1/2) q H (α H) (x H) (y H) +
      scan f g (-1/2) q H (β H) (X H) (Y H))/2) (𝓝[>] 0) (𝓝 (lapSpin u v)) := by
  have p := scan_limit (component_projection fp gp) (Real.sqrt_nonneg _) hR
    (by norm_num) hq hl bearing size
  have m := scan_limit (component_projection fm gm) (Real.sqrt_nonneg _) hR
    (by norm_num) hq hl bearing' size'
  have avg := (p.add m).div_const 2
  rw [show (lapSpin u v + lapSpin u v)/2 = lapSpin u v by ring] at avg
  exact avg

end
end ThreePins.Quadrature
