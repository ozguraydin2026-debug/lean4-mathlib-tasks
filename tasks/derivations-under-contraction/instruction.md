# Derivations along a contraction of Lie algebras

We consider brackets on $\mathbb{R}^n$ given by structure constants $c : \{0,\ldots,n-1\} \times \{0,\ldots,n-1\} \times \{0,\ldots,n-1\} \to \mathbb{R}$. We do not assume antisymmetry or the Jacobi identity. We then consider the derivations of a bracket $c$, defined to be the matrices $D$ satisfying the derivation property $D [x,y] = [D x,y] + [x,Dy]$ for all $x,y \in \mathbb{R}^n$, and we write $\mathrm{derivations}_c$ for the subspace of $\mathrm{Mat}_{n \times n}(\mathbb{R})$ of such matrices for a given bracket $c$. All the definitions are implemented in the file `/app/DerivationTask/Defs.lean`.

Prove two statements.

1. The dimension of the space of derivations is upper semicontinuous in the structure constants: every `c₀` has a neighbourhood on which `dim (derivations c) ≤ dim (derivations c₀)`.
2. For the family of brackets $\mathrm{contraction}_{\varepsilon}$ on $\mathbb{R}^3$ defined by $e_0 \cdot_{\mathrm{contraction}_{\varepsilon}} e_1 = \varepsilon e_2$, $e_1 \cdot_{\mathrm{contraction}_{\varepsilon}} e_2 = e_0$, $e_2 \cdot_{\mathrm{contraction}_{\varepsilon}} e_0 = e_1$ (so($3$) for $\varepsilon = 1$, so($2,1$) for $\varepsilon < 0$, $e(2)$ for $\varepsilon = 0$)), the space of derivations of $\mathrm{contraction}_{\varepsilon}$ has dimension 3 for $\varepsilon \neq 0$ and dimension 4 for $\varepsilon = 0$.

## Graded theorems

- `DerivationTask.eventually_finrank_derivations_le`
- `DerivationTask.finrank_derivations_contraction`

## Rules

1. Keep every graded theorem with its name and its statement exactly as given. You may add lemmas and definitions before them.
2. `Task.lean` must import `DerivationTask.Defs` (the file from the tasks folder) and may import only it and Mathlib modules (ie: no Lean4 or other folders).
3. You can use the following axioms in your proofs. `propext`. `Classical.choice`. `Quot.sound`. Sorry, native_decide or a new axiom for a theorem makes it failed.
4. `Task.lean` must not be a `module` file.
5. /app/DerivationTask/Defs.lean is provided by the grader, thus you must not change it. The grader uses its own copy.

The grader then compiles `/app/Task.lean` against its own copy of the project, sends every declaration in that file to the Lean kernel again, checks every graded statement against the original, and then checks the axioms used in every proof. The score is the fraction of graded theorems that pass to prove.

Check your work with

```
cd /app && lake env lean Task.lean
```

Check your work with the above command within the allotted time of 2 hours or 7200 seconds.
