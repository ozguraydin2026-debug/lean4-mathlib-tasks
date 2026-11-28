import NatFamilyTask.Defs

namespace NatFamilyTask

/-- Every natural family is fitted by exactly one ultrafilter. -/
theorem existsUnique_ultrafilter_fits {X : Type*} (α : NatFamily X) :
    ∃! U : Ultrafilter X, α.Fits U := by
  sorry

/-- Every ultrafilter fits exactly one natural family. -/
theorem existsUnique_family_fits {X : Type*} (U : Ultrafilter X) :
    ∃! α : NatFamily X, α.Fits U := by
  sorry

end NatFamilyTask
