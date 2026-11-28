import DerivationTask.Defs

namespace DerivationTask

/-- Near any bracket the space of derivations can only shrink. -/
theorem eventually_finrank_derivations_le {n : ℕ} (c₀ : Brackets n) :
    ∀ᶠ c in nhds c₀, Module.finrank ℝ (derivations c) ≤ Module.finrank ℝ (derivations c₀) := by
  sorry

/-- The derivation algebra of `contraction ε` has dimension 3 for `ε ≠ 0` and 4 for `ε = 0`. -/
theorem finrank_derivations_contraction (ε : ℝ) :
    Module.finrank ℝ (derivations (contraction ε)) = if ε = 0 then 4 else 3 := by
  sorry

end DerivationTask
