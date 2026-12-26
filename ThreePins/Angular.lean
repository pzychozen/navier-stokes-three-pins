module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.Ring.GeomSum

/-! # The angular remainder

Integral inequalities used after reducing a spherical scan to meridians.
The change to polar coordinates and the smoothness bounds are paper arguments.
No assumption about finiteness of a Navier–Stokes solution is discharged here.
-/
@[expose] public section
namespace ThreePins.Angular

open MeasureTheory Filter Topology

/-- A supporting linear bound, in cubed variables so there are no fractional
powers at a pole. -/
theorem support {f g w a b : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : f^3 ≤ g*w^2) :
    3*a^2*b*f ≤ b^3*g + 2*a^3*w := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ = (27*a^6*b^3)*f^3 := by ring
    _ ≤ (27*a^6*b^3)*(g*w^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have hs := mul_nonneg (sq_nonneg (b^3*g - a^3*w))
        (show 0 ≤ b^3*g + 8*a^3*w by positivity)
      linarith only [hs]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Weighted cubic Hölder estimate. In the paper f is the meridional
speed of change, g = f³ sin θ and w = 1/√(sin θ), away from the pole. -/
theorem meridian {f g w : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hw : Integrable w μ)
    (nf : 0 ≤ f) (ng : 0 ≤ g) (nw : 0 ≤ w)
    (h : ∀ᵐ x ∂μ, (f x)^3 ≤ g x * (w x)^2)
    (pos : 0 < ∫ x, w x ∂μ) :
    (∫ x, f x ∂μ)^3 ≤ (∫ x, g x ∂μ)*(∫ x, w x ∂μ)^2 := by
  let a := ∫ x, f x ∂μ
  let b := ∫ x, w x ∂μ
  have ha : 0 ≤ a := integral_nonneg nf
  have hb : 0 < b := pos
  have hlin := integral_mono_ae (hf.const_mul (3*a^2*b))
    ((hg.const_mul (b^3)).add (hw.const_mul (2*a^3))) (by
      filter_upwards [h] with x hx
      exact support (ng x) (nw x) ha hb.le hx)
  simp only [Pi.add_apply] at hlin
  rw [integral_add (hg.const_mul (b^3)) (hw.const_mul (2*a^3)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hlin
  change 3*a^2*b*a ≤ b^3*(∫ x, g x ∂μ) + 2*a^3*b at hlin
  change a^3 ≤ (∫ x, g x ∂μ)*b^2
  apply le_of_mul_le_mul_left _ hb
  linarith only [hlin]

/-- Integrate a meridian budget once pointwise control is known. -/
theorem integrate_budget {e j : X → ℝ} (k : ℝ)
    (he : Integrable (fun x => e x ^ 3) μ) (hj : Integrable j μ)
    (h : ∀ᵐ x ∂μ, e x ^ 3 ≤ k^2 * j x) :
    (∫ x, e x ^ 3 ∂μ) ≤ k^2 * (∫ x, j x ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono_ae he (hj.const_mul _) h

/-- Pointwise splitting with two positive budgets. -/
theorem split_cube {p d a b : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a^2*b^2)*(p+d)^3 ≤ ((a+b)^2*b^2)*p^3 + ((a+b)^2*a^2)*d^3 := by
  have h := mul_nonneg (sq_nonneg (b*p-a*d))
    (show 0 ≤ b*(2*a+b)*p+a*(a+2*b)*d by positivity)
  linarith only [h]

/-- A bound for the full cubed norm given integrable cubed majorants.
The two budgets can vanish. -/
theorem angular_budget {u p d : X → ℝ} {P D : ℝ}
    (hu : Integrable (fun x => (u x)^3) μ)
    (hp : Integrable (fun x => (p x)^3) μ)
    (hd : Integrable (fun x => (d x)^3) μ)
    (nu : 0 ≤ u) (np : 0 ≤ p) (nd : 0 ≤ d)
    (sum : ∀ᵐ x ∂μ, u x ≤ p x + d x)
    (nP : 0 ≤ P) (nD : 0 ≤ D)
    (bp : (∫ x, (p x)^3 ∂μ) ≤ P^3)
    (bd : (∫ x, (d x)^3 ∂μ) ≤ D^3) :
    (∫ x, (u x)^3 ∂μ) ≤ (P+D)^3 := by
  have upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (pa : P ≤ a) (db : D ≤ b) :
      (∫ x, (u x)^3 ∂μ) ≤ (a+b)^3 := by
    let L := (a+b)^2*b^2
    let R := (a+b)^2*a^2
    have h := integral_mono_ae (hu.const_mul (a^2*b^2))
      ((hp.const_mul L).add (hd.const_mul R)) (by
        filter_upwards [sum] with x hx
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nu x) hx 3)
          (show 0 ≤ a^2*b^2 by positivity)).trans (split_cube (np x) (nd x) ha.le hb.le))
    simp only [Pi.add_apply] at h
    rw [integral_add (hp.const_mul L) (hd.const_mul R),
      integral_const_mul, integral_const_mul, integral_const_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < a^2*b^2 by positivity)
    refine h.trans ?_
    calc
      _ ≤ L*a^3 + R*b^3 := add_le_add
        (mul_le_mul_of_nonneg_left (bp.trans (pow_le_pow_left₀ nP pa 3)) (by unfold L; positivity))
        (mul_le_mul_of_nonneg_left (bd.trans (pow_le_pow_left₀ nD db 3)) (by unfold R; positivity))
      _ = _ := by unfold L R; ring
  have lim : Tendsto (fun t : ℝ => ((P+t)+(D+t))^3) (𝓝[>] 0) (𝓝 ((P+D)^3)) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x:=P)).add h).add
      ((tendsto_const_nhds (x:=D)).add h)).pow 3
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have tp : 0 < t := ht
  exact upper (P+t) (D+t) (by positivity) (by positivity) (by linarith) (by linarith)

/-- One chain from pointwise excursion control through the angular integral
to the critical-norm estimate. P is the tip budget, J the angular derivative
budget, and c³ = I² where I is the meridian weight integral. -/
theorem measured_plus_angular {u p d j : X → ℝ} {P J c I : ℝ}
    (hu : Integrable (fun x => (u x)^3) μ)
    (hp : Integrable (fun x => (p x)^3) μ)
    (hd : Integrable (fun x => (d x)^3) μ)
    (hj : Integrable j μ)
    (nu : 0 ≤ u) (np : 0 ≤ p) (nd : 0 ≤ d)
    (sum : ∀ᵐ x ∂μ, u x ≤ p x + d x)
    (nP : 0 ≤ P) (nJ : 0 ≤ J) (nc : 0 ≤ c) (hc : c^3 = I^2)
    (bp : (∫ x, (p x)^3 ∂μ) ≤ P^3)
    (bj : (∫ x, j x ∂μ) ≤ J^3)
    (bound : ∀ᵐ x ∂μ, d x ^ 3 ≤ I^2 * j x) :
    (∫ x, (u x)^3 ∂μ) ≤ (P+c*J)^3 := by
  refine angular_budget hu hp hd nu np nd sum nP (mul_nonneg nc nJ) bp ?_
  rw [mul_pow, hc]
  exact (integrate_budget I hd hj bound).trans (mul_le_mul_of_nonneg_left bj (sq_nonneg I))

/-- Row estimate for the finite positive majorant of Paper II's recursive
stack. M can be any strictly positive upper bound for the mass of this row. -/
theorem row_cube {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {M : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hm : 0 < M)
    (mass : ∑ i ∈ s, w i ≤ M) :
    (∑ i ∈ s, w i * x i)^3 ≤ M^2 * ∑ i ∈ s, w i * (x i)^3 := by
  let a := ∑ i ∈ s, w i * x i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx i))
  have h : (3*a^2*M)*a ≤ M^3*(∑ i ∈ s, w i*(x i)^3)+2*a^3*(∑ i ∈ s, w i) := by
    change (3*a^2*M)*(∑ i ∈ s, w i * x i) ≤ _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => support (mul_nonneg (hw i) (pow_nonneg (hx i) 3))
      (hw i) ha hm.le (f:=w i * x i) (by apply le_of_eq; ring))
  change a^3 ≤ _
  apply le_of_mul_le_mul_left _ hm
  linarith only [h, mul_le_mul_of_nonneg_left mass (show 0 ≤ 2*a^3 by positivity)]

/-- A finite row of the two-sided geometric kernel, including boundary rows. -/
theorem geometric_mass {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) (n i : ℕ) :
    ∑ j ∈ Finset.range n, q ^ Nat.dist i j ≤ (1+q)/(1-q) := by
  have aux (k a : ℕ) :
      (1-q)*(∑ j ∈ Finset.range k, q ^ Nat.dist a j) ≤ 1+q-q^(a+1) := by
    induction k generalizing a with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      linarith [pow_le_one₀ hq hl.le (n := a+1)]
    | succ k ih =>
      cases a with
      | zero =>
        simp only [Nat.dist_zero_left, zero_add, pow_one]
        linarith only [mul_geom_sum q (k+1), pow_nonneg hq (k+1)]
      | succ a =>
        rw [Finset.sum_range_succ']
        simp only [Nat.dist_zero_right, Nat.dist_succ_succ, pow_succ]
        have t := ih a
        rw [pow_succ] at t
        linarith only [t]
  rw [le_div_iff₀ (sub_pos.mpr hl)]
  linarith only [aux n i, pow_nonneg hq (i+1)]

/-- Critical cubic convolution estimate for arbitrary finite truncations,
uniform in both sizes. This does not assert that a fluid has such a majorant. -/
theorem recursive_stack {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (m n : ℕ) :
    ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range n, q^Nat.dist i j * x j)^3 ≤
      ((1+q)/(1-q))^3 * ∑ j ∈ Finset.range n, (x j)^3 := by
  let M := (1+q)/(1-q)
  have hm : 0 < M := div_pos (by linarith) (by linarith)
  have col (j : ℕ) : ∑ i ∈ Finset.range m, q^Nat.dist i j * (x j)^3 ≤ M*(x j)^3 := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hx j) 3)
    simpa only [Nat.dist_comm j] using geometric_mass hq hl m j
  calc
    _ ≤ ∑ i ∈ Finset.range m, M^2 * ∑ j ∈ Finset.range n, q^Nat.dist i j * (x j)^3 :=
      Finset.sum_le_sum (fun i _ => row_cube _ (fun j => q^Nat.dist i j) x
        (fun _ => pow_nonneg hq _) hx hm (geometric_mass hq hl n i))
    _ = M^2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, q^Nat.dist i j * (x j)^3 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ M^2 * ∑ j ∈ Finset.range n, M*(x j)^3 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => col j)) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]; unfold M; ring

end ThreePins.Angular
