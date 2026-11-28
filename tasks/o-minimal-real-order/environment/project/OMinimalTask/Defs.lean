import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Order
import Mathlib.Data.EReal.Basic

namespace OMinimalTask

/-- A subset of `ℝ` that is a finite union of points and of open intervals `(a, b)` with
endpoints `-∞ ≤ a`, `b ≤ ∞` in the extended reals. -/
def IsFiniteUnionOfPointsAndIntervals (s : Set ℝ) : Prop :=
  ∃ (P : Finset ℝ) (I : Finset (EReal × EReal)),
    s = (P : Set ℝ) ∪ ⋃ p ∈ I, Real.toEReal ⁻¹' Set.Ioo p.1 p.2

end OMinimalTask
