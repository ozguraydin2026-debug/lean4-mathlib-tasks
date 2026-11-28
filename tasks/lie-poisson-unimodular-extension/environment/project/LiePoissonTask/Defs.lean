import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Real.Basic

namespace LiePoissonTask

open MvPolynomial

/-- Structure constants of a real Lie algebra with basis `e 0, …, e (n-1)`:
`[e i, e j] = ∑ k, c i j k • e k`, antisymmetric and satisfying the Jacobi identity. -/
structure LieConstants (n : ℕ) where
  c : Fin n → Fin n → Fin n → ℝ
  antisymm : ∀ i j k, c i j k = - c j i k
  jacobi : ∀ i j k l, ∑ m, (c i j m * c m k l + c j k m * c m i l + c k i m * c m j l) = 0

namespace LieConstants

variable {n : ℕ} (L : LieConstants n)

/-- The trace of `ad (e i)`, that is `∑ j, c i j j`. -/
def trAd (i : Fin n) : ℝ := ∑ j, L.c i j j

/-- The Lie–Poisson structure on polynomial functions of the dual space:
`{x i, x j} = ∑ k, c i j k * x k`. -/
noncomputable def bivector (i j : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ k, C (L.c i j k) * X k

/-- The Lie–Poisson bracket `{f, g} = ∑ i, ∑ j, {x i, x j} * ∂ᵢ f * ∂ⱼ g`. -/
noncomputable def bracket (f g : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ j, L.bivector i j * pderiv i f * pderiv j g

/-- The Hamiltonian vector field of `f`; its `j`-th component is `{f, x j}`. -/
noncomputable def hamiltonian (f : MvPolynomial (Fin n) ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun j => L.bracket f (X j)

/-- The extended structure on polynomials in `x 0, …, x (n-1)` and one more variable `s`,
which is the variable `none`:
`{x i, x j} = ∑ k, c i j k * x k`, `{x i, s} = trAd i`, `{s, x j} = - trAd j`, `{s, s} = 0`. -/
noncomputable def extBivector :
    Option (Fin n) → Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ
  | some i, some j => ∑ k, C (L.c i j k) * X (some k)
  | some i, none => C (L.trAd i)
  | none, some j => - C (L.trAd j)
  | none, none => 0

/-- The bracket of the extended structure. -/
noncomputable def extBracket (F G : MvPolynomial (Option (Fin n)) ℝ) :
    MvPolynomial (Option (Fin n)) ℝ :=
  ∑ a, ∑ b, L.extBivector a b * pderiv a F * pderiv b G

/-- The Hamiltonian vector field of `F` for the extended structure. -/
noncomputable def extHamiltonian (F : MvPolynomial (Option (Fin n)) ℝ) :
    Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ :=
  fun b => L.extBracket F (X b)

end LieConstants

/-- The divergence of a polynomial vector field with respect to the coordinate volume. -/
noncomputable def divergence {σ : Type*} [Fintype σ] (V : σ → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ i, pderiv i (V i)

end LiePoissonTask
