module

public import ThreePins.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Interleaved groups of six bearings

The sampled slope is signed height divided by horizontal radius. A continuous
law attains two slopes at alternating multiples of π/6. Each group has six
bearings separated by π/3. Changing the frame tilt can change a pin's
horizontal bearing relative to the rotor, so the two initial bearings may
be arbitrary. Each bearing and height slope must recur at the second scale.
-/

@[expose] public section
namespace ThreePins.TiltQuadrature
open ThreePins.Quadrature Real Filter Topology
noncomputable section

/-- A smooth interpolation in mechanical angle. -/
def law (p d θ : ℝ) := (p + d + (p-d)*cos (6*θ))/2

theorem continuous_law (p d : ℝ) : Continuous (law p d) := by
  unfold law
  fun_prop

theorem alternating_law (p d : ℝ) (j : ℕ) :
    law p d (j*π/3) = p ∧ law p d (j*π/3 + π/6) = d := by
  have h : cos ((↑(2*j : ℕ) : ℝ)*π) = 1 := by
    rw [Real.cos_nat_mul_pi, pow_mul]
    norm_num
  unfold law
  rw [show 6 * (↑j*π/3) = (↑(2*j : ℕ) : ℝ)*π by push_cast; ring,
      show 6 * (↑j*π/3 + π/6) = (↑(2*j : ℕ) : ℝ)*π + π by push_cast; ring,
      Real.cos_add_pi, h]
  constructor <;> ring

structure Bearing where
  x : ℝ
  y : ℝ
  unit : x^2+y^2=1

def direction (θ : ℝ) : Bearing :=
  ⟨cos θ,sin θ,by rw [add_comm, Real.sin_sq_add_cos_sq]⟩

def coefficient (u v : Jet) (p d : ℝ) (A B : Bearing) :=
  (8 * six (third u v p) A.x A.y + 8 * six (third u v d) B.x B.y)/2

/-- The leading bias is exactly the defect of the mean squared slope times
the vertical part of the spin Laplacian. -/
theorem bias (u v : Jet) (p d : ℝ) (A B : Bearing) :
    coefficient u v p d A B - lapSpin u v =
      (2*(p^2+d^2)-1)*verticalPart u v := by
  unfold coefficient lapSpin
  rw [mean_third u v p A.unit, mean_third u v d B.unit]
  ring

theorem interleaved_exact (u v : Jet) {p d : ℝ} (A B : Bearing)
    (balance : p^2+d^2=1/2) : coefficient u v p d A B = lapSpin u v := by
  apply sub_eq_zero.mp
  rw [bias, balance]
  ring

theorem balance_iff (u v : Jet) {p d : ℝ} (A B : Bearing) (hz : verticalPart u v ≠ 0) :
    coefficient u v p d A B = lapSpin u v ↔ p^2+d^2=1/2 := by
  rw [← sub_eq_zero, bias, mul_eq_zero, or_iff_left hz]
  constructor <;> intro h <;> linarith

/-- Opposite elevations and the mechanical half-step. Offsets i and j
account for the projected pin direction at each of the two tilt settings. -/
theorem opposite_heights (u v : Jet) {p d : ℝ} (balance : p^2+d^2=1/2)
    (θ i j : ℝ) :
    coefficient u v p d (direction (θ+i)) (direction (θ+π/6+j)) = lapSpin u v ∧
    coefficient u v (-p) (-d) (direction (θ-i)) (direction (θ+π/6-j)) = lapSpin u v := by
  exact ⟨interleaved_exact u v _ _ balance,
    interleaved_exact u v _ _ (by simpa only [neg_sq] using balance)⟩

theorem level_and_inclined (u v : Jet) (A B : Bearing) :
    coefficient u v 0 (1/√2) A B = lapSpin u v := by
  apply interleaved_exact
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-! ## Unequal horizontal radii and a two-scale derivative limit -/

structure Group where
  start : Bearing
  scale : Angular
  size : ∀ x y, x^2+y^2=1 → 0 < scale x y ∧ scale x y ≤ 1

def measure (f g : Field) (p q H : ℝ) (A : Group) :=
  scan f g p q H A.scale A.start.x A.start.y

def interleaved (f g : Field) (p d q H : ℝ) (A B : Group) :=
  (measure f g p q H A + measure f g d q H B)/2

def remainder (M H q : ℝ) := 8 * (M/120 * H^2 * (1+q^4)/(1-q^2))

/-- At one arbitrary slope the six-angle target retains the vertical bias.
The two radii in each chord are r and qr in the same direction. -/
theorem group_error {f g : Field} {u v : Jet} {p R M H q : ℝ}
    (family : TaylorFamily f g u v p R M) (hM : 0 ≤ M)
    (hq : 0 < q) (hl : q < 1) (hH : 0 < H) (hR : H ≤ R) (A : Group) :
    |measure f g p q H A - 8 * six (third u v p) A.start.x A.start.y| ≤
      remainder M H q := by
  unfold measure scan remainder
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply six_error A.start.unit
  intro s t _ st
  let r := H * A.scale s t
  obtain ⟨hp,ha⟩ := A.size s t st
  have hr : 0 < r := mul_pos hH hp
  have hr' : r ≤ H := mul_le_of_le_one_right hH.le ha
  obtain ⟨a,i,e,he⟩ := family s t st
  have bound (w : ℝ) (hw : 0 < w) (hw' : w ≤ H) :
      |centered (line f g p s t) w - (first u v p s t + third u v p s t*w^2)| ≤
        M/120*w^4 + 0/w := by
    rw [zero_div, add_zero]
    have pos : |w| ≤ R := (abs_of_pos hw).le.trans (hw'.trans hR)
    exact centered_taylor_bound hw (he w pos) (he (-w) (by rwa [abs_neg]))
  have two := Sweep.two_radius_noise hr hq hl (bound r hr hr')
    (bound (q*r) (mul_pos hq hr) ((mul_le_of_le_one_left hr.le hl.le).trans hr'))
  rw [zero_div, add_zero] at two
  apply two.trans
  apply div_le_div_of_nonneg_right _ (by nlinarith : 0 ≤ 1-q^2)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' 2) (by positivity)

/-- Equal group weights. Each group can use an independent radial schedule. -/
theorem interleaved_error {f g : Field} {u v : Jet} {p d R M H q : ℝ}
    (firstGroup : TaylorFamily f g u v p R M) (secondGroup : TaylorFamily f g u v d R M)
    (balance : p^2+d^2=1/2) (hM : 0 ≤ M) (hq : 0 < q) (hl : q < 1)
    (hH : 0 < H) (hR : H ≤ R) (A B : Group) :
    |interleaved f g p d q H A B - lapSpin u v| ≤ remainder M H q := by
  obtain ⟨a,b⟩ := abs_le.mp (group_error firstGroup hM hq hl hH hR A)
  obtain ⟨c,e⟩ := abs_le.mp (group_error secondGroup hM hq hl hH hR B)
  rw [← interleaved_exact u v A.start B.start balance]
  unfold interleaved coefficient
  exact abs_le.mpr ⟨by linarith only [a,c], by linarith only [b,e]⟩

/-- The motion and starting bearings can depend on the size of the probe. -/
theorem interleaved_limit {f g : Field} {u v : Jet} {p d R M q : ℝ}
    (firstGroup : TaylorFamily f g u v p R M) (secondGroup : TaylorFamily f g u v d R M)
    (balance : p^2+d^2=1/2) (hM : 0 ≤ M) (hq : 0 < q) (hl : q < 1)
    (hR : 0 < R) (A B : ℝ → Group) :
    Tendsto (fun H => interleaved f g p d q H (A H) (B H)) (𝓝[>] 0) (𝓝 (lapSpin u v)) := by
  have small : Tendsto (fun H : ℝ => H) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have top : Tendsto (fun H : ℝ => remainder M H q) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((((small.pow 2).const_mul (M/120)).mul_const (1+q^4)).div_const
      (1-q^2)).const_mul 8
    simpa [remainder] using ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ top
  filter_upwards [self_mem_nhdsWithin, small.eventually (gt_mem_nhds hR)] with H hp hs
  rw [Real.dist_eq]
  exact interleaved_error firstGroup secondGroup balance hM hq hl hp (le_of_lt hs) (A H) (B H)

/-! ## Any finite collection of six-angle groups -/

variable {ι : Type} [Fintype ι]

def weightedCoefficient (u v : Jet) (w b : ι → ℝ) (A : ι → Bearing) :=
  ∑ i, w i * (8 * six (third u v (b i)) (A i).x (A i).y)

/-- At a normalized weight sum, only the weighted second moment of
the slopes affects the vertical coefficient. -/
theorem weighted_mean_third (u v : Jet) (w b : ι → ℝ) (A : ι → Bearing)
    (total : ∑ i, w i = 1) :
    weightedCoefficient u v w b A =
      flatPart u v + 4 * (∑ i, w i * b i ^ 2) * verticalPart u v := by
  calc
    _ = ∑ i, (w i * flatPart u v + (w i * b i ^ 2) * (4 * verticalPart u v)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mean_third u v _ (A i).unit]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, total, ← Finset.sum_mul]
      ring

theorem weighted_recovery (u v : Jet) {w b : ι → ℝ} (A : ι → Bearing)
    (total : ∑ i, w i = 1) (balanced : ∑ i, w i * b i ^ 2 = 1/4) :
    weightedCoefficient u v w b A = lapSpin u v := by
  rw [weighted_mean_third _ _ _ _ _ total, balanced, lapSpin]
  ring

/-- The two signs describe the two inclined pins of the rocking frame.
The group at zero elevation gets eleven times the weight of the group
at elevation ±60°. -/
theorem full_amplitude (u v : Jet) {d : ℝ} (A B : Bearing)
    (hd : d = √3 ∨ d = -√3) :
    (11/12) * (8 * six (third u v 0) A.x A.y) +
    (1/12) * (8 * six (third u v d) B.x B.y) = lapSpin u v := by
  have sq : d^2 = 3 := by
    rcases hd with rfl | rfl <;> simp [Real.sq_sqrt]
  rw [mean_third u v 0 A.unit, mean_third u v d B.unit, sq, lapSpin]
  ring

def weightedScan (f g : Field) (q H : ℝ) (w b : ι → ℝ) (A : ι → Group) :=
  ∑ i, w i * measure f g (b i) q H (A i)

/-- Positive averaging preserves the same worst-case error constant. -/
theorem weighted_error {f g : Field} {u v : Jet} {w b : ι → ℝ} {R M H q : ℝ}
    (families : ∀ i, TaylorFamily f g u v (b i) R M) (nonneg : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (balanced : ∑ i, w i * b i ^ 2 = 1/4)
    (hM : 0 ≤ M) (hq : 0 < q) (hl : q < 1) (hH : 0 < H) (hR : H ≤ R)
    (A : ι → Group) :
    |weightedScan f g q H w b A - lapSpin u v| ≤ remainder M H q := by
  rw [← weighted_recovery u v (fun i => (A i).start) total balanced]
  unfold weightedScan weightedCoefficient
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound : ∑ i, w i * remainder M H q = remainder M H q := by
    rw [← Finset.sum_mul, total, one_mul]
  apply le_trans _ (le_of_eq bound)
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg i)]
  exact mul_le_mul_of_nonneg_left (group_error (families i) hM hq hl hH hR (A i)) (nonneg i)

/-- Each group uses its own recurring slope and its own radial schedule. -/
theorem weighted_limit {f g : Field} {u v : Jet} {w b : ι → ℝ} {R M q : ℝ}
    (families : ∀ i, TaylorFamily f g u v (b i) R M) (nonneg : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (balanced : ∑ i, w i * b i ^ 2 = 1/4)
    (hM : 0 ≤ M) (hq : 0 < q) (hl : q < 1) (hR : 0 < R)
    (A : ℝ → ι → Group) :
    Tendsto (fun H => weightedScan f g q H w b (A H)) (𝓝[>] 0) (𝓝 (lapSpin u v)) := by
  have small : Tendsto (fun H : ℝ => H) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have top : Tendsto (fun H : ℝ => remainder M H q) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((((small.pow 2).const_mul (M/120)).mul_const (1+q^4)).div_const
      (1-q^2)).const_mul 8
    simpa [remainder] using ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ top
  filter_upwards [self_mem_nhdsWithin, small.eventually (gt_mem_nhds hR)] with H hp hs
  rw [Real.dist_eq]
  exact weighted_error families nonneg total balanced hM hq hl hp (le_of_lt hs) (A H)

/-- The extremal mechanical tilt places the two endpoints directly above
and below the same projected point. Their common horizontal radius is H/2. -/
theorem upright_frame (H : ℝ) (A : Bearing) :
    let X := rotate A.x A.y pinA
    let B := rotate A.x A.y ![-1/2,0,√3/2]
    let C := rotate A.x A.y ![-1/2,0,-√3/2]
    dot X X = 1 ∧ dot X B = -1/2 ∧ dot X C = -1/2 ∧
    dot B B = 1 ∧ dot C C = 1 ∧ dot B C = -1/2 ∧
    (H*B 0)^2+(H*B 1)^2 = (H/2)^2 ∧ B 0 = C 0 ∧ B 1 = C 1 ∧
    H*B 2 = √3*(H/2) ∧ H*C 2 = -√3*(H/2) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp only [rotate_dot _ _ A.unit]
  simp [dot, pinA, rotate]
  constructor
  · linear_combination hs/4
  constructor
  · linear_combination hs/4
  constructor
  · linear_combination -hs/4
  constructor
  · linear_combination H^2/4*A.unit
  constructor <;> ring

/-- A concrete endpoint-to-limit claim at full amplitude. The same proof
works for d = √3 and d = −√3. -/
theorem full_amplitude_limit {f g : Field} {u v : Jet} {d R M q : ℝ}
    (level : TaylorFamily f g u v 0 R M) (high : TaylorFamily f g u v d R M)
    (hd : d = √3 ∨ d = -√3) (hM : 0 ≤ M) (hq : 0 < q) (hl : q < 1)
    (hR : 0 < R) (A B : ℝ → Group) :
    Tendsto (fun H => (11/12) * measure f g 0 q H (A H) +
      (1/12) * measure f g d q H (B H)) (𝓝[>] 0) (𝓝 (lapSpin u v)) := by
  let w : Fin 2 → ℝ := ![11/12,1/12]
  let b : Fin 2 → ℝ := ![0,d]
  have fam : ∀ i, TaylorFamily f g u v (b i) R M := by
    intro i
    fin_cases i
    · exact level
    · exact high
  have hn : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> norm_num [w]
  have tot : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_two]
  have bal : ∑ i, w i * (b i)^2 = 1/4 := by
    have sq : d^2 = 3 := by rcases hd with rfl | rfl <;> simp [Real.sq_sqrt]
    norm_num [w,b,Fin.sum_univ_two,sq]
  simpa [weightedScan, Fin.sum_univ_two, w, b] using weighted_limit fam hn tot bal hM hq hl hR
    (fun H => ![A H,B H])

end
end ThreePins.TiltQuadrature
