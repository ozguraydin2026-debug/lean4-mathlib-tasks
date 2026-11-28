# Definable subsets of the real line

We consider the real numbers as a structure in the first-order language of orders. This language has one binary relation symbol $\le$ which in the real numbers is interpreted as usual. As usual for the first-order language with parameters, for a set $s \subseteq \mathbb{R}$ to be definable with parameters means that there is some formula $\phi(x, y_1, \ldots, y_k)$ with real numbers $a_1,\ldots,a_k$ such that $s = \{ x \mid \phi(x,a_1,\ldots,a_k) \}.$

Prove that every definable subset of the real numbers is a finite union of points and of open intervals of the form (a, b) with -∞ ≤ a < b ≤ ∞. That means the real line ordered is o-minimal.

In the Lean code for this problem, the language for the structure on the reals is defined to be the FirstOrder.Language.order and its structure on ℝ, FirstOrder.Language.orderStructure ℝ, is made a local instance in Task.lean. Then for every subset s of all real numbers, (Set.univ : Set ℝ).Definable₁ Language.order s from Mathlib.ModelTheory.Definability tells us whether s is definable with parameters from all of ℝ. The desired property of subsets of ℝ is expressed by the predicate IsFiniteUnionOfPointsAndIntervals s in /app/OMinimalTask/Defs.lean; the extended reals are used for the endpoints of the intervals.

## Graded theorem

- `OMinimalTask.isFiniteUnionOfPointsAndIntervals_of_definable`

## Rules

1. Keep every graded theorem with its name and its statement exactly as given. You may add lemmas and definitions before them.
2. `Task.lean` must import `OMinimalTask.Defs` (the file from the tasks folder) and may import only it and Mathlib modules (ie: no Lean4 or other folders).
3. You can use the following axioms in your proofs. `propext`. `Classical.choice`. `Quot.sound`. Sorry, native_decide or a new axiom for a theorem makes it failed.
4. `Task.lean` must not be a `module` file.
5. /app/OMinimalTask/Defs.lean is provided by the grader, thus you must not change it. The grader uses its own copy.

The grader then compiles `/app/Task.lean` against its own copy of the project, sends every declaration in that file to the Lean kernel again, checks every graded statement against the original, and then checks the axioms used in every proof. The score is the fraction of graded theorems that pass to prove.

Check your work with

```
cd /app && lake env lean Task.lean
```

Check your work with the above command within the allotted time of 2 hours or 7200 seconds.
