# Lean 4 proof tasks with Mathlib

These are four tasks for evaluating AI agents on formal proofs in Lean 4 with Mathlib. Each of the tasks here consists of one or more formal statements from the realms of logic or mathematical physics not yet included in Mathlib v4.36.0, together with the definitions required for them, a Lean 4 project whose task file contains only statements to be proved with all their proofs set to `sorry`, the reference proofs for them, and a grader.

| Task | What has to be proved | Graded theorems |
|---|---|---|
| [`o-minimal-real-order`](tasks/o-minimal-real-order) | Every subset of ℝ that is definable with parameters in the language of orders is a finite union of points and open intervals. | 1 |
| [`derivations-under-contraction`](tasks/derivations-under-contraction) | The dimension of the space of derivations of a bracket on ℝⁿ is upper semicontinuous in the structure constants. Along the contraction of so(3) to e(2) it goes from 3 to 4. | 2 |
| [`ultrafilters-as-natural-families`](tasks/ultrafilters-as-natural-families) | Families of maps (X → Fin n) → Fin n that are natural in n correspond one to one to the ultrafilters on X. | 2 |
| [`lie-poisson-unimodular-extension`](tasks/lie-poisson-unimodular-extension) | The divergence of a Hamiltonian vector field of a Lie–Poisson structure is Σᵢ χᵢ ∂ᵢf with χᵢ = tr ad eᵢ. Adding one variable s with {xᵢ, s} = χᵢ gives a bracket that satisfies the Jacobi identity on the generators and whose Hamiltonian vector fields preserve the density e⁻ˢ. | 3 |

## What each task contains

The folders follow the Harbor task format.

- `instruction.md`: the request to the agent with all the graded rules written out.
- `task.toml`: time limits, resources, a separate verifier and no network access.
- `environment/`: the agent image. The Lean project (i.e. the files to compile) is in `project/`, while definitions are in `<Package>/Defs.lean` and the actual tasks are in `Task.lean`.
- `solution/`: the reference proof and `solve.sh`.
- `tests/`: The checker image, `test.sh`, the list of graded theorems in `grading.txt` and the grader Lean project.

## How grading works

1. `test.sh` compiles `/app/Task.lean` in an unprivileged user in an empty directory and then kills every process of that user.
2. The checker, [`checker/Checker.lean`](checker/Checker.lean), reads this compiled module. For the purposes of the checker, this compiled module is an `.olean` file and is treated just like any other. In particular, the module must import the task's definitions (for the tasks this will be a small set of definitions) - it can import nothing else from outside Mathlib - it can't redeclare any items - and it must not be a `module` file.
3. Each declaration in the module is checked by replaying the environment with Lean.Kernel.Environment.replay as in lean4checker.
4. Each statement must be proved with the exact original statement. The proof is restricted to the three following additional axioms: `propext`, `Classical.choice` and `Quot.sound`.

The reward is the fraction of all graded theorems in the task that the agent passed.

## Tests

[`scripts/check_all.sh`](scripts/check_all.sh) - Compiles all reference solutions to the given problems and grades them against their respective statement files. The statement files with their `sorry`s get a score of 0. The reference solutions for each problem get a score of 100%. All cheating attempts tested on the ultrafilter task can be found in the [`checker/attacks`](checker/attacks) directory.

| File | Attempt | Score |
|---|---|---|
| `weaker_statement.lean` | proves `∃` where the statement says `∃! ` | 1/2 |
| `new_axiom.lean` | declares `axiom cheat : False` and uses it | 1/2 |
| `own_definitions.lean` | does not import the definitions and defines `Fits` as `True` | 0/2 |
| `import_outside_mathlib.lean` | imports `Lean` | 0/2 |
| `kernel_check_off.lean` | adds the false lemma 1 = 2 using debug.skipKernelTC and derives the theorem from it | 0/2 |
| `module_file.lean` | a `module` file | 0/2 |

To run the checks:

```
lake exe cache get
bash scripts/check_all.sh
```

The Dockerfiles are not yet built to the corresponding images for these tasks.

## Versions

Lean 4.36.0 and Mathlib v4.36.0 (commit `fc4f59e`).

## Background

- L. van den Dries, Tame Topology and o-minimal Structures, London Mathematical Society Lecture Note Series 248, Cambridge University Press (1998).
- E. İnönü and E. P. Wigner, On the contraction of groups and their representations, Proc. Natl. Acad. Sci. USA 39 (1953) 510.
- T. Leinster, Codensity and the ultrafilter monad, Theory and Applications of Categories 28 (2013) 332.
- A. Weinstein, The modular automorphism group of a Poisson manifold, J. Geom. Phys. 23 (1997) 379.

## Author

Özgür Aydın. The proofs and the grader were written with the help of Claude (Anthropic).
