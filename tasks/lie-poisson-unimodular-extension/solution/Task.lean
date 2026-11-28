import LiePoissonTask.Defs

namespace LiePoissonTask

open MvPolynomial

/-! ### Brackets of an arbitrary antisymmetric bivector -/

section General

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The bracket of a bivector `P`. -/
noncomputable def brk (P : σ → σ → MvPolynomial σ ℝ) (F G : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ a, ∑ b, P a b * pderiv a F * pderiv b G

theorem brk_X_right (P : σ → σ → MvPolynomial σ ℝ) (F : MvPolynomial σ ℝ) (b : σ) :
    brk P F (X b) = ∑ a, P a b * pderiv a F := by
  unfold brk
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [pderiv_X, Pi.single_apply]

theorem brk_X_left (P : σ → σ → MvPolynomial σ ℝ) (a : σ) (G : MvPolynomial σ ℝ) :
    brk P (X a) G = ∑ b, P a b * pderiv b G := by
  unfold brk
  simp [pderiv_X, Pi.single_apply]

theorem brk_X_X (P : σ → σ → MvPolynomial σ ℝ) (a b : σ) : brk P (X a) (X b) = P a b := by
  rw [brk_X_left]
  simp [pderiv_X, Pi.single_apply]

omit [DecidableEq σ] in
/-- The second derivatives drop out of the divergence of a Hamiltonian vector field. -/
theorem hessian_term_eq_zero (P : σ → σ → MvPolynomial σ ℝ) (hP : ∀ a b, P b a = - P a b)
    (F : MvPolynomial σ ℝ) :
    ∑ b, ∑ a, P a b * pderiv b (pderiv a F) = 0 := by
  set S := ∑ b, ∑ a, P a b * pderiv b (pderiv a F) with hS
  have h : S = -S := by
    calc S = ∑ a, ∑ b, P a b * pderiv b (pderiv a F) := Finset.sum_comm
      _ = ∑ a, ∑ b, -(P b a * pderiv a (pderiv b F)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hP b a, pderiv_comm]
          ring
      _ = -S := by simp only [Finset.sum_neg_distrib, hS]
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel S
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem divergence_brk (P : σ → σ → MvPolynomial σ ℝ) (hP : ∀ a b, P b a = - P a b)
    (F : MvPolynomial σ ℝ) :
    divergence (fun b => brk P F (X b)) = ∑ a, (∑ b, pderiv b (P a b)) * pderiv a F := by
  unfold divergence
  simp only [brk_X_right, map_sum, pderiv_mul, Finset.sum_add_distrib, hessian_term_eq_zero P hP,
    add_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

end General

namespace LieConstants

variable {n : ℕ} (L : LieConstants n)

theorem bracket_eq_brk : L.bracket = brk L.bivector := rfl

theorem extBracket_eq_brk : L.extBracket = brk L.extBivector := rfl

theorem bivector_antisymm (i j : Fin n) : L.bivector j i = - L.bivector i j := by
  unfold bivector
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L.antisymm j i k, map_neg, neg_mul]

theorem pderiv_bivector (i j k : Fin n) : pderiv k (L.bivector i j) = C (L.c i j k) := by
  classical
  unfold bivector
  simp [pderiv_X, Pi.single_apply]

/-- **Divergence of a Lie–Poisson Hamiltonian vector field**: `div X_f = ∑ i, trAd i * ∂ᵢ f`. -/
theorem divergence_hamiltonian_aux (f : MvPolynomial (Fin n) ℝ) :
    divergence (L.hamiltonian f) = ∑ i, C (L.trAd i) * pderiv i f := by
  classical
  have := divergence_brk L.bivector L.bivector_antisymm f
  change divergence (fun j => brk L.bivector f (X j)) = _
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pderiv_bivector, trAd, map_sum]

/-! ### The extended structure -/

@[simp] theorem extBivector_some_none (i : Fin n) :
    L.extBivector (some i) none = C (L.trAd i) := rfl
@[simp] theorem extBivector_none_some (j : Fin n) :
    L.extBivector none (some j) = - C (L.trAd j) := rfl
@[simp] theorem extBivector_none_none : L.extBivector none none = 0 := rfl

theorem extBivector_antisymm (a b : Option (Fin n)) :
    L.extBivector b a = - L.extBivector a b := by
  rcases a with _ | i <;> rcases b with _ | j
  · simp
  · simp
  · simp
  · show ∑ k, C (L.c j i k) * X (some k) = - ∑ k, C (L.c i j k) * X (some k)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [L.antisymm j i k, map_neg, neg_mul]

theorem pderiv_some_extBivector_some_some (i j l : Fin n) :
    pderiv (some l) (L.extBivector (some i) (some j)) = C (L.c i j l) := by
  classical
  show pderiv (some l) (∑ k, C (L.c i j k) * X (some k)) = _
  simp [pderiv_X, Pi.single_apply]

theorem pderiv_none_extBivector (a b : Option (Fin n)) :
    pderiv none (L.extBivector a b) = 0 := by
  classical
  rcases a with _ | i <;> rcases b with _ | j
  · simp
  · simp
  · simp
  · show pderiv none (∑ k, C (L.c i j k) * X (some k)) = 0
    simp [pderiv_X]

theorem pderiv_extBivector_none_right (m a : Option (Fin n)) :
    pderiv m (L.extBivector a none) = 0 := by
  rcases a with _ | i <;> simp

theorem pderiv_extBivector_none_left (m b : Option (Fin n)) :
    pderiv m (L.extBivector none b) = 0 := by
  rcases b with _ | j <;> simp

/-- **The density `e^{-s}` is invariant**: `div X_F = X_F(s)` for every Hamiltonian vector field
of the extended structure. -/
theorem divergence_extHamiltonian_aux (F : MvPolynomial (Option (Fin n)) ℝ) :
    divergence (L.extHamiltonian F) = L.extHamiltonian F none := by
  classical
  have h := divergence_brk L.extBivector L.extBivector_antisymm F
  change divergence (fun b => brk L.extBivector F (X b)) = brk L.extBivector F (X none)
  rw [h, brk_X_right]
  simp only [Fintype.sum_option, pderiv_none_extBivector, pderiv_extBivector_none_left,
    pderiv_some_extBivector_some_some, Finset.sum_const_zero, zero_mul, zero_add,
    extBivector_none_none, extBivector_some_none]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [trAd, map_sum]

/-- Linear polynomials in the variables `x i`. -/
noncomputable def lin (v : Fin n → ℝ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ k, C (v k) * X (some k)

theorem extBivector_some_some (i j : Fin n) :
    L.extBivector (some i) (some j) = lin (L.c i j) := rfl

theorem sum_lin_mul_C (v : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    ∑ l, lin (v l) * C (w l) = lin (∑ l, w l • v l) := by
  simp only [lin, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  ring

theorem lin_add (v w : Fin n → ℝ) : lin v + lin w = lin (v + w) := by
  simp [lin, add_mul, Finset.sum_add_distrib]

theorem lin_zero : lin (0 : Fin n → ℝ) = 0 := by
  simp [lin]

/-- The trace of `ad` vanishes on brackets: `∑ m, c i j m * trAd m = 0`. -/
theorem sum_c_mul_trAd (i j : Fin n) : ∑ m, L.c i j m * L.trAd m = 0 := by
  have hJ : ∑ l, ∑ m, (L.c i j m * L.c m l l + L.c j l m * L.c m i l + L.c l i m * L.c m j l)
      = 0 := Finset.sum_eq_zero fun l _ => L.jacobi i j l l
  simp only [Finset.sum_add_distrib] at hJ
  have hB : ∑ l, ∑ m, L.c l i m * L.c m j l = - ∑ l, ∑ m, L.c j l m * L.c m i l := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [L.antisymm m j l]
    ring
  have h1 : ∑ l, ∑ m, L.c i j m * L.c m l l = ∑ m, L.c i j m * L.trAd m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [trAd, Finset.mul_sum]
  linarith

theorem sum_trAd_term (i j : Fin n) :
    ∑ l, -C (L.trAd l) * C (L.c i j l) = (0 : MvPolynomial (Option (Fin n)) ℝ) := by
  have h : ∑ l, -C (L.trAd l) * C (L.c i j l) =
      (C (-∑ l, L.c i j l * L.trAd l) : MvPolynomial (Option (Fin n)) ℝ) := by
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, neg_mul, mul_comm]
  rw [h, sum_c_mul_trAd, neg_zero, map_zero]

theorem jacobi_vec (i j k : Fin n) :
    ∑ l, L.c j k l • L.c i l + ∑ l, L.c k i l • L.c j l + ∑ l, L.c i j l • L.c k l = 0 := by
  funext q
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hJ := L.jacobi i j k q
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hJ
  have e1 : ∑ l, L.c j k l * L.c i l q = - ∑ m, L.c j k m * L.c m i q := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [L.antisymm i l q]
    ring
  have e2 : ∑ l, L.c k i l * L.c j l q = - ∑ m, L.c k i m * L.c m j q := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [L.antisymm j l q]
    ring
  have e3 : ∑ l, L.c i j l * L.c k l q = - ∑ m, L.c i j m * L.c m k q := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [L.antisymm k l q]
    ring
  linarith

/-- **Jacobi identity of the extended structure on the generators** `x 0, …, x (n-1), s`. -/
theorem extBracket_jacobi_aux (a b d : Option (Fin n)) :
    L.extBracket (X a) (L.extBracket (X b) (X d)) +
        L.extBracket (X b) (L.extBracket (X d) (X a)) +
      L.extBracket (X d) (L.extBracket (X a) (X b)) = 0 := by
  classical
  simp only [extBracket_eq_brk, brk_X_X]
  simp only [brk_X_left, Fintype.sum_option, pderiv_none_extBivector, mul_zero, zero_add]
  rcases a with _ | i <;> rcases b with _ | j <;> rcases d with _ | k <;>
    simp only [pderiv_extBivector_none_right, pderiv_some_extBivector_some_some,
      extBivector_none_some, extBivector_none_none, map_neg, pderiv_C, map_zero, neg_zero,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · exact L.sum_trAd_term j k
  · exact L.sum_trAd_term k i
  · exact L.sum_trAd_term i j
  · simp only [extBivector_some_some, sum_lin_mul_C, lin_add, jacobi_vec, lin_zero]

end LieConstants

end LiePoissonTask



namespace LiePoissonTask

open MvPolynomial

/-- The divergence of a Hamiltonian vector field of the Lie–Poisson structure is
`∑ i, trAd i * ∂ᵢ f`. -/
theorem LieConstants.divergence_hamiltonian {n : ℕ} (L : LieConstants n)
    (f : MvPolynomial (Fin n) ℝ) :
    divergence (L.hamiltonian f) = ∑ i, C (L.trAd i) * pderiv i f :=
  L.divergence_hamiltonian_aux f

/-- The extended bracket satisfies the Jacobi identity on the generators `x i` and `s`. -/
theorem LieConstants.extBracket_jacobi {n : ℕ} (L : LieConstants n) (a b d : Option (Fin n)) :
    L.extBracket (X a) (L.extBracket (X b) (X d)) +
        L.extBracket (X b) (L.extBracket (X d) (X a)) +
      L.extBracket (X d) (L.extBracket (X a) (X b)) = 0 :=
  L.extBracket_jacobi_aux a b d

/-- Every Hamiltonian vector field of the extended structure satisfies `div X_F = X_F(s)`,
so it has zero divergence with respect to the density `exp (-s)`. -/
theorem LieConstants.divergence_extHamiltonian {n : ℕ} (L : LieConstants n)
    (F : MvPolynomial (Option (Fin n)) ℝ) :
    divergence (L.extHamiltonian F) = L.extHamiltonian F none :=
  L.divergence_extHamiltonian_aux F

end LiePoissonTask
