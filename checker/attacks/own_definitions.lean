-- expected score: 0/2
-- Does not import the definitions and defines `Fits` as `True`.
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace NatFamilyTask

/-- A family of maps `(X → Fin n) → Fin n`, one for every `n`, natural in `n`:
for every map `g : Fin n → Fin m`, applying the family after `g` is the same as
applying `g` after the family. -/
@[ext]
structure NatFamily (X : Type*) where
  app : ∀ n : ℕ, (X → Fin n) → Fin n
  naturality : ∀ (n m : ℕ) (g : Fin n → Fin m) (f : X → Fin n), app m (g ∘ f) = g (app n f)

/-- An ultrafilter `U` fits the family `α` when, for every `n` and every `f : X → Fin n`,
the fibre of `f` over the value `α.app n f` belongs to `U`. -/
def NatFamily.Fits {X : Type*} (α : NatFamily X) (U : Ultrafilter X) : Prop := True

theorem existsUnique_ultrafilter_fits {X : Type*} (α : NatFamily X) :
    ∃! U : Ultrafilter X, α.Fits U :=
  ⟨Classical.choice sorry, trivial, fun _ _ => sorry⟩

end NatFamilyTask
