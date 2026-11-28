import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Notation

namespace DerivationTask

open Matrix

/-- Structure constants on `ℝⁿ`: `c i j k` is the `k`-th coordinate of `[e i, e j]`. -/
abbrev Brackets (n : ℕ) := Fin n → Fin n → Fin n → ℝ

/-- The bilinear bracket on `ℝⁿ` given by structure constants. -/
def bracket {n : ℕ} (c : Brackets n) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i, ∑ j, c i j k * x i * y j

theorem bracket_add_left {n : ℕ} (c : Brackets n) (x x' y : Fin n → ℝ) :
    bracket c (x + x') y = bracket c x y + bracket c x' y := by
  funext k
  simp [bracket, mul_add, add_mul, Finset.sum_add_distrib]

theorem bracket_add_right {n : ℕ} (c : Brackets n) (x y y' : Fin n → ℝ) :
    bracket c x (y + y') = bracket c x y + bracket c x y' := by
  funext k
  simp [bracket, mul_add, Finset.sum_add_distrib]

theorem bracket_smul_left {n : ℕ} (c : Brackets n) (a : ℝ) (x y : Fin n → ℝ) :
    bracket c (a • x) y = a • bracket c x y := by
  funext k
  simp only [bracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bracket_smul_right {n : ℕ} (c : Brackets n) (a : ℝ) (x y : Fin n → ℝ) :
    bracket c x (a • y) = a • bracket c x y := by
  funext k
  simp only [bracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The derivations of the bracket `c`: the matrices `D` with
`D [x, y] = [D x, y] + [x, D y]` for all `x` and `y`. -/
def derivations {n : ℕ} (c : Brackets n) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {D | ∀ x y, D *ᵥ bracket c x y = bracket c (D *ᵥ x) y + bracket c x (D *ᵥ y)}
  add_mem' := by
    intro D E hD hE x y
    rw [add_mulVec, add_mulVec, add_mulVec, hD x y, hE x y, bracket_add_left,
      bracket_add_right]
    abel
  zero_mem' := by
    intro x y
    simp only [zero_mulVec]
    funext k
    simp [bracket]
  smul_mem' := by
    intro a D hD x y
    rw [smul_mulVec, smul_mulVec, smul_mulVec, hD x y, bracket_smul_left, bracket_smul_right,
      smul_add]

/-- The family `[e₀, e₁] = ε e₂`, `[e₁, e₂] = e₀`, `[e₂, e₀] = e₁`. At `ε = 1` it is `so(3)`,
at `ε = 0` the Euclidean algebra `e(2)`. -/
def contraction (ε : ℝ) : Brackets 3 :=
  ![![![0, 0, 0], ![0, 0, ε], ![0, -1, 0]],
    ![![0, 0, -ε], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

end DerivationTask
