import LiePoissonTask.Defs

namespace LiePoissonTask

open MvPolynomial

/-- The divergence of a Hamiltonian vector field of the Lie–Poisson structure is
`∑ i, trAd i * ∂ᵢ f`. -/
theorem LieConstants.divergence_hamiltonian {n : ℕ} (L : LieConstants n)
    (f : MvPolynomial (Fin n) ℝ) :
    divergence (L.hamiltonian f) = ∑ i, C (L.trAd i) * pderiv i f := by
  sorry

/-- The extended bracket satisfies the Jacobi identity on the generators `x i` and `s`. -/
theorem LieConstants.extBracket_jacobi {n : ℕ} (L : LieConstants n) (a b d : Option (Fin n)) :
    L.extBracket (X a) (L.extBracket (X b) (X d)) +
        L.extBracket (X b) (L.extBracket (X d) (X a)) +
      L.extBracket (X d) (L.extBracket (X a) (X b)) = 0 := by
  sorry

/-- Every Hamiltonian vector field of the extended structure satisfies `div X_F = X_F(s)`,
so it has zero divergence with respect to the density `exp (-s)`. -/
theorem LieConstants.divergence_extHamiltonian {n : ℕ} (L : LieConstants n)
    (F : MvPolynomial (Option (Fin n)) ℝ) :
    divergence (L.extHamiltonian F) = L.extHamiltonian F none := by
  sorry

end LiePoissonTask
