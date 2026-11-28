# Ultrafilters as natural families of maps to finite sets

Now for the actual problem: Let `X` be a type of objects. A natural family `α` of maps to finite sets is a natural family `α.app : (n : ℕ) → (f : X → Fin n) → Fin n` with the property `α.app m (g ∘ f) = g (α.app n f)` for all `m n : ℕ` and all `f : X → Fin n` and `g : Fin n → Fin m`. An ultrafilter `U` on `X` fits this natural family `α` if for all `n : ℕ` and `f : X → Fin n` the set of all `x : X` such that `f x = α.app n f` is in `U`. All the relevant definitions are in `/app/NatFamilyTask/Defs.lean`.

Prove that every natural family is fitted by exactly one ultrafilter, and that every ultrafilter fits exactly one natural family. In summary, every natural family on `X` corresponds to exactly one ultrafilter on `X`, and every ultrafilter on `X` corresponds to exactly one natural family on `X`.

## Graded theorems

- `NatFamilyTask.existsUnique_ultrafilter_fits`
- `NatFamilyTask.existsUnique_family_fits`

## Rules

1. Keep every graded theorem with its name and its statement exactly as given. You may add lemmas and definitions before them.
2. `Task.lean` must import `NatFamilyTask.Defs` (the file from the tasks folder) and may import only it and Mathlib modules (ie: no Lean4 or other folders).
3. You can use the following axioms in your proofs. `propext`. `Classical.choice`. `Quot.sound`. Sorry, native_decide or a new axiom for a theorem makes it failed.
4. `Task.lean` must not be a `module` file.
5. /app/NatFamilyTask/Defs.lean is provided by the grader, thus you must not change it. The grader uses its own copy.

The grader then compiles `/app/Task.lean` against its own copy of the project, sends every declaration in that file to the Lean kernel again, checks every graded statement against the original, and then checks the axioms used in every proof. The score is the fraction of graded theorems that pass to prove.

Check your work with

```
cd /app && lake env lean Task.lean
```

Check your work with the above command within the allotted time of 2 hours or 7200 seconds.
