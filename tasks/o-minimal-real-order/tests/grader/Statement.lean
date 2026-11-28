import OMinimalTask.Defs

open FirstOrder Language

namespace OMinimalTask

attribute [local instance] Language.orderStructure

/-- The order of the real line is o-minimal: every subset of `ℝ` that is definable with
parameters in the language of orders is a finite union of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_of_definable (s : Set ℝ)
    (hs : (Set.univ : Set ℝ).Definable₁ Language.order s) :
    IsFiniteUnionOfPointsAndIntervals s := by
  sorry

end OMinimalTask
