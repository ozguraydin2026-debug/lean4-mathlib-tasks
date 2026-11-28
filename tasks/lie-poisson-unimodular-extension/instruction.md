# Divergence of Lie–Poisson Hamiltonian vector fields

The structure constants of a Lie algebra are given by $c^{i}_{jk}$, $i, j, k = 0, \ldots, n-1$, where $c^{i}_{jk}$ is the $k$-th coordinate of $[e^{i}, e^{j}]$. Here $e^{0}, \ldots, e^{n-1}$ are basis vectors of the given Lie algebra. We also use the trace of the adjoint action on the Lie algebra, denoted by $\chi^{i} = \mathrm{tr}(\mathrm{ad}(e^{i})) = \sum_{j} c^{i}_{jj}$. Here $\mathrm{tr}(\mathrm{ad}(e^{i}))$ is given by the Lean function trAd. The bracket on the space of polynomials in the dual space is given by $\{f,g\} = \sum_{i} \sum_{j} \pi^{i}_{j} * \partial_{i} f * \partial_{j} g$, where $\pi^{i}_{j} = \sum_{k} c^{i}_{jk} * x^{k}$. We also have the Hamiltonian fields $\{f,x^{j}\}$. In the formulas below the divergence is taken with respect to the coordinates and the corresponding coordinate volume $dx^{0} * \ldots * dx^{n-1}$. The definitions are given in /app/LiePoissonTask/Defs.lean.

Prove three statements.

1. The divergence of the Hamiltonian vector field of $f$ is $\sum_i\chi_i\partial_if$.
2. Extend the previously defined bracket with a new variable s, such that {x i,s} = χ i and {s,s} = 0. Check that the extended bracket satisfies the Jacobi identity on the generators x 0, …, x (n-1), s.
3. Every Hamiltonian vector field `X_F` of the extended bracket satisfies `div X_F = X_F(s)`. This means that the vector field `X_F` of the extended bracket has zero divergence with respect to the density `exp(-s)`.

## Graded theorems

- `LiePoissonTask.LieConstants.divergence_hamiltonian`
- `LiePoissonTask.LieConstants.extBracket_jacobi`
- `LiePoissonTask.LieConstants.divergence_extHamiltonian`

## Rules

1. Keep every graded theorem with its name and its statement exactly as given. You may add lemmas and definitions before them.
2. `Task.lean` must import `LiePoissonTask.Defs` (the file from the tasks folder) and may import only it and Mathlib modules (ie: no Lean4 or other folders).
3. You can use the following axioms in your proofs. `propext`. `Classical.choice`. `Quot.sound`. Sorry, native_decide or a new axiom for a theorem makes it failed.
4. `Task.lean` must not be a `module` file.
5. /app/LiePoissonTask/Defs.lean is provided by the grader, thus you must not change it. The grader uses its own copy.

The grader then compiles `/app/Task.lean` against its own copy of the project, sends every declaration in that file to the Lean kernel again, checks every graded statement against the original, and then checks the axioms used in every proof. The score is the fraction of graded theorems that pass to prove.

Check your work with

```
cd /app && lake env lean Task.lean
```

Check your work with the above command within the allotted time of 2 hours or 7200 seconds.
