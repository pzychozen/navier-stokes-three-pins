module

public import ThreePins.Angular
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Paper II §17 and Paper III §15. The index set is the full integer line
so annuli larger than the original scale are included as well. -/

@[expose] public section
namespace ThreePins.Stack
open Filter Topology ThreePins.Angular
noncomputable section

theorem integer_mass {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) (s : Finset ℤ) (i : ℤ) :
    ∑ j ∈ s, q ^ (i-j).natAbs ≤ (1+q)/(1-q) := by
  let m := s.sup (fun j => (i-j).natAbs)
  let f := fun j : ℤ => (m + j - i).toNat
  have size (j : ℤ) (hj : j ∈ s) : (i-j).natAbs ≤ m :=
    Finset.le_sup (f := fun k => (i-k).natAbs) hj
  have inj : Set.InjOn f ↑s := by
    intro j hj k hk e
    have := size j hj
    have := size k hk
    unfold f at e
    omega
  have sub : s.image f ⊆ Finset.range (2*m+1) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have := size j hj
    rw [Finset.mem_range]
    unfold f
    omega
  calc
    _ = ∑ j ∈ s.image f, q ^ Nat.dist m j := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro j hj
      have := size j hj
      congr 1
      unfold f Nat.dist
      omega
    _ ≤ ∑ j ∈ Finset.range (2*m+1), q ^ Nat.dist m j :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := geometric_mass hq hl _ _

theorem finite_stack {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (x : ℤ → ℝ) (hx : ∀ i, 0 ≤ x i) (s t : Finset ℤ) :
    ∑ i ∈ s, (∑ j ∈ t, q^(i-j).natAbs * x j)^3 ≤
      ((1+q)/(1-q))^3 * ∑ j ∈ t, (x j)^3 := by
  let M := (1+q)/(1-q)
  have hm : 0 < M := div_pos (by linarith) (by linarith)
  have col (j : ℤ) : ∑ i ∈ s, q^(i-j).natAbs * (x j)^3 ≤ M*(x j)^3 := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hx j) 3)
    have swap (i : ℤ) : (j-i).natAbs = (i-j).natAbs := by omega
    simpa only [swap] using integer_mass hq hl s j
  calc
    _ ≤ ∑ i ∈ s, M^2 * ∑ j ∈ t, q^(i-j).natAbs * (x j)^3 :=
      Finset.sum_le_sum (fun i _ => row_cube _ (fun j => q^(i-j).natAbs) x
        (fun _ => pow_nonneg hq _) hx hm (integer_mass hq hl t i))
    _ = M^2 * ∑ j ∈ t, ∑ i ∈ s, q^(i-j).natAbs * (x j)^3 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ M^2 * ∑ j ∈ t, M*(x j)^3 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => col j)) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]; unfold M; ring

/-- Both series genuinely converge. No absolute summability of x is assumed. -/
theorem infinite_stack {q : ℝ} (hq : 0 ≤ q) (hl : q < 1)
    (x : ℤ → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : Summable fun j => x j ^ 3) :
    (∀ i : ℤ, Summable fun j => q^(i-j).natAbs * x j) ∧
    (Summable fun i : ℤ => (∑' j, q^(i-j).natAbs * x j)^3) ∧
    ∑' i : ℤ, (∑' j, q^(i-j).natAbs * x j)^3 ≤
      ((1+q)/(1-q))^3 * ∑' j, (x j)^3 := by
  let M := (1+q)/(1-q)
  let K := ∑' j, (x j)^3
  have hm : 0 < M := div_pos (by linarith) (by linarith)
  have truncated (s t : Finset ℤ) :
      ∑ i ∈ s, (∑ j ∈ t, q^(i-j).natAbs * x j)^3 ≤ M^3*K :=
    (finite_stack hq hl x hx s t).trans (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum t (fun j _ => pow_nonneg (hx j) 3)) (by positivity))
  have rows (i : ℤ) : Summable fun j => q^(i-j).natAbs * x j := by
    refine summable_of_sum_le (fun j => mul_nonneg (pow_nonneg hq _) (hx j))
      (c := 1+M^3*K) (fun t => ?_)
    have ht := truncated {i} t
    rw [Finset.sum_singleton] at ht
    let b := ∑ j ∈ t, q^(i-j).natAbs * x j
    have hn : 0 ≤ b := Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hq _) (hx j))
    change b^3 ≤ M^3*K at ht
    change b ≤ 1+M^3*K
    nlinarith [pow_nonneg hn 3, mul_nonneg (sq_nonneg (b-1)) (show 0 ≤ b+2 by linarith)]
  have bound (s : Finset ℤ) :
      ∑ i ∈ s, (∑' j, q^(i-j).natAbs * x j)^3 ≤ M^3*K := by
    have h : Tendsto (fun t : Finset ℤ => ∑ i ∈ s, (∑ j ∈ t, q^(i-j).natAbs * x j)^3)
        atTop (𝓝 (∑ i ∈ s, (∑' j, q^(i-j).natAbs * x j)^3)) :=
      tendsto_finsetSum _ (fun i _ => (rows i).hasSum.pow 3)
    exact le_of_tendsto h (Eventually.of_forall (truncated s))
  have nn : 0 ≤ fun i : ℤ => (∑' j, q^(i-j).natAbs * x j)^3 :=
    fun _ => pow_nonneg (tsum_nonneg (fun j => mul_nonneg (pow_nonneg hq _) (hx j))) _
  exact ⟨rows, summable_of_sum_le nn bound, Real.tsum_le_of_sum_le nn bound⟩

end
end ThreePins.Stack
