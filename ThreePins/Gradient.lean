module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Local reconstruction in an adapted orthonormal frame

Coordinates 0, 1 and 2 denote x, y and z. The third axis is normal to the
measurement plane. Matrices are functions of the component index followed
by the differentiation index. The input readings are indexed by pin first.
-/

@[expose] public section

namespace ThreePins

noncomputable section

abbrev Vec := Fin 3 → ℝ
abbrev Grad := Fin 3 → Vec

def pin : Fin 3 → Vec :=
  ![![1, 0, 0], ![-1/2, Real.sqrt 3/2, 0], ![-1/2, -Real.sqrt 3/2, 0]]

def normal : Vec := ![0, 0, 1]

def trace (G : Grad) : ℝ := G 0 0 + G 1 1 + G 2 2

/-- The two transverse components of curl vanish. Zero curl is included. -/
def Aligned (G : Grad) : Prop := G 0 2 = G 2 0 ∧ G 1 2 = G 2 1

/-- Each pin returns the entire velocity derivative vector. -/
def readings (G : Grad) : Fin 3 → Vec :=
  fun k i => G i 0 * pin k 0 + G i 1 * pin k 1

/-- Two thirds of the sum of the three outer products. -/
def transverse (v : Fin 3 → Vec) : Grad :=
  fun i j => 2/3 * (v 0 i * pin 0 j + v 1 i * pin 1 j + v 2 i * pin 2 j)

/-- Project away the third input direction. -/
def project (G : Grad) : Grad := fun i => ![G i 0, G i 1, 0]

/-- The transverse measurements determine the first two columns exactly. -/
theorem frame_recovery (G : Grad) : transverse (readings G) = project G := by
  funext i j
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases j <;> simp [project, transverse, readings, pin]
  · ring
  · linear_combination G i 1 / 3 * hs

/-- In coordinates this is H + (Hᵀ n − tr(H) n) nᵀ. -/
def complete (H : Grad) : Grad :=
  fun i j => H i j + (H 2 i - trace H * normal i) * normal j

theorem axial_strain (G : Grad) (h : trace G = 0) :
    -trace (transverse (readings G)) = G 2 2 := by
  rw [frame_recovery]
  simp [trace, project]
  unfold trace at h
  linear_combination -h

theorem reconstruct (G : Grad) (h : trace G = 0) (hc : Aligned G) :
    complete (transverse (readings G)) = G := by
  rw [frame_recovery]
  obtain ⟨hx,hy⟩ := hc
  funext i j
  fin_cases i <;> fin_cases j <;> simp [complete, project, trace, normal, hx, hy]
  unfold trace at h
  linear_combination -h

theorem unique (G F : Grad) (hg : trace G = 0) (cg : Aligned G)
    (hf : trace F = 0) (cf : Aligned F) (eqv : readings G = readings F) :
    G = F := by
  exact (reconstruct G hg cg).symm.trans ((congrArg (fun v => complete (transverse v))
    eqv).trans (reconstruct F hf cf))

/-- All transverse readings are blind to an arbitrary two-component shear. -/
def addShear (G : Grad) (p q : ℝ) : Grad :=
  fun i j => G i j + (![p,q,(0 : ℝ)] i) * normal j

theorem undetected_shear (G : Grad) (p q : ℝ) :
    readings (addShear G p q) = readings G ∧ trace (addShear G p q) = trace G ∧
    (addShear G p q = G ↔ p = 0 ∧ q = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · funext k i
    simp [readings, addShear, normal]
  · simp [trace, addShear, normal]
  · constructor
    · intro h
      have h₁ := congrFun (congrFun h 0) 2
      have h₂ := congrFun (congrFun h 1) 2
      simp [addShear, normal] at h₁ h₂
      exact ⟨h₁, h₂⟩
    · rintro ⟨rfl,rfl⟩
      funext i j
      fin_cases i <;> simp [addShear]

/-- Scalar longitudinal measurements discard rigid spin about the normal. -/
def longitudinal (G : Grad) : Fin 3 → ℝ :=
  fun k => pin k 0 * readings G k 0 + pin k 1 * readings G k 1

def axialSpin (w : ℝ) : Grad :=
  ![![0, -w, 0], ![w, 0, 0], ![0, 0, 0]]

theorem scalar_ambiguity (w : ℝ) (hw : w ≠ 0) :
    trace (axialSpin w) = 0 ∧ Aligned (axialSpin w) ∧
    longitudinal (axialSpin w) = longitudinal 0 ∧ axialSpin w ≠ 0 := by
  refine ⟨by simp [trace, axialSpin], by simp [Aligned, axialSpin], ?_, ?_⟩
  · funext k
    simp [longitudinal, readings, axialSpin]
    ring
  · intro he
    have h := congrFun (congrFun he 1) 0
    exact hw h

end
end ThreePins
