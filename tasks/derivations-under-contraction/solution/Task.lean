import DerivationTask.Defs

namespace DerivationTask

open Matrix Module

variable {n : ℕ}

/-- The bracket as a bilinear map. -/
def bracketBilin (c : Brackets n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ (bracket c) (bracket_add_left c) (bracket_smul_left c)
    (bracket_add_right c) (bracket_smul_right c)

@[simp] theorem bracketBilin_apply (c : Brackets n) (x y : Fin n → ℝ) :
    bracketBilin c x y = bracket c x y := rfl

/-- A matrix is a derivation as soon as the Leibniz rule holds on basis vectors. -/
theorem mem_derivations_iff (c : Brackets n) (D : Matrix (Fin n) (Fin n) ℝ) :
    D ∈ derivations c ↔ ∀ i j : Fin n,
      D *ᵥ bracket c (Pi.single i 1) (Pi.single j 1) =
        bracket c (D *ᵥ Pi.single i 1) (Pi.single j 1) +
          bracket c (Pi.single i 1) (D *ᵥ Pi.single j 1) := by
  constructor
  · intro h i j
    exact h _ _
  · intro h x y
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      (bracketBilin c).compr₂ (Matrix.mulVecLin D)
    let R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      (bracketBilin c).compl₁₂ (Matrix.mulVecLin D) LinearMap.id +
        (bracketBilin c).compl₁₂ LinearMap.id (Matrix.mulVecLin D)
    have hLR : L = R := by
      refine LinearMap.ext_basis (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) fun i j => ?_
      simpa [L, R] using h i j
    have := congrArg (fun B => B x y) hLR
    simpa [L, R] using this

/-- The linear map whose kernel is the space of derivations, on matrices written as
functions `Fin n → Fin n → ℝ`. -/
def leibnizDefect (c : Brackets n) : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → Fin n → ℝ) where
  toFun D i j := of D *ᵥ bracket c (Pi.single i 1) (Pi.single j 1) -
    bracket c (of D *ᵥ Pi.single i 1) (Pi.single j 1) -
    bracket c (Pi.single i 1) (of D *ᵥ Pi.single j 1)
  map_add' D E := by
    funext i j
    rw [show of (D + E) = of D + of E from rfl]
    simp only [add_mulVec, bracket_add_left, bracket_add_right, Pi.add_apply]
    abel
  map_smul' a D := by
    funext i j
    rw [show of (a • D) = a • of D from rfl]
    simp only [smul_mulVec, bracket_smul_left, bracket_smul_right, Pi.smul_apply,
      RingHom.id_apply, smul_sub]

theorem map_ker_leibnizDefect (c : Brackets n) :
    (LinearMap.ker (leibnizDefect c)).map (ofLinearEquiv ℝ).toLinearMap = derivations c := by
  ext D
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, mem_derivations_iff]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [leibnizDefect, LinearMap.coe_mk, AddHom.coe_mk, coe_ofLinearEquiv_symm,
      Pi.zero_apply] at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  · intro h
    funext i j
    simp only [leibnizDefect, LinearMap.coe_mk, AddHom.coe_mk, coe_ofLinearEquiv_symm,
      Pi.zero_apply]
    rw [sub_sub, sub_eq_zero]
    exact h i j

theorem finrank_derivations (c : Brackets n) :
    finrank ℝ (derivations c) = finrank ℝ (LinearMap.ker (leibnizDefect c)) := by
  rw [← map_ker_leibnizDefect, LinearEquiv.finrank_map_eq]

theorem continuous_leibnizDefect :
    Continuous fun c : Brackets n => LinearMap.toContinuousLinearMap (leibnizDefect c) := by
  refine continuous_clm_apply.2 fun D => ?_
  simp only [LinearMap.coe_toContinuousLinearMap']
  refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
  simp only [leibnizDefect, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, bracket,
    Matrix.mulVec, dotProduct]
  fun_prop

/-- Upper semicontinuity: near any bracket, the space of derivations can only shrink. -/
theorem eventually_finrank_derivations_le_aux (c₀ : Brackets n) :
    ∀ᶠ c in nhds c₀, finrank ℝ (derivations c) ≤ finrank ℝ (derivations c₀) := by
  set r := finrank ℝ (LinearMap.range (leibnizDefect c₀)) with hr
  have hopen := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := Fin n → Fin n → ℝ)
    (F := Fin n → Fin n → Fin n → ℝ) r
  have hmem : LinearMap.toContinuousLinearMap (leibnizDefect c₀) ∈
      {f : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → Fin n → ℝ) |
        (r : Cardinal) ≤ (f : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → Fin n → ℝ)).rank} := by
    simp only [Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap, LinearMap.rank, hr,
      finrank_eq_rank]
    exact le_rfl
  filter_upwards [continuous_leibnizDefect.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds hmem)] with c hc
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap,
    LinearMap.rank, ← finrank_eq_rank, Nat.cast_le] at hc
  rw [finrank_derivations, finrank_derivations]
  have h1 := (leibnizDefect c).finrank_range_add_finrank_ker
  have h2 := (leibnizDefect c₀).finrank_range_add_finrank_ker
  have hc' : finrank ℝ (LinearMap.range (leibnizDefect c₀)) ≤
      finrank ℝ (LinearMap.range (leibnizDefect c)) := hc
  omega


end DerivationTask

namespace DerivationTask

open Matrix Module


set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Derivations of `e(2)` (the case `ε = 0`). -/
def paramZero : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun v := !![v 0, v 1, v 2; -v 1, v 0, v 3; 0, 0, 0]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' a v := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Derivations for `ε ≠ 0`. -/
def paramNe (ε : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun v := !![0, v 0, v 1; -v 0, 0, v 2; -ε * v 1, -ε * v 2, 0]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' a v := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem paramZero_injective : Function.Injective paramZero := by
  intro v w h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h12 := congrFun (congrFun h 1) 2
  simp [paramZero] at h00 h01 h02 h12
  ext i; fin_cases i <;> simp [h00, h01, h02, h12]

theorem paramNe_injective (ε : ℝ) : Function.Injective (paramNe ε) := by
  intro v w h
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h12 := congrFun (congrFun h 1) 2
  simp [paramNe] at h01 h02 h12
  ext i; fin_cases i <;> simp [h01, h02, h12]

/-- The nine scalar Leibniz equations on the basis pairs `(0,1)`, `(1,2)`, `(2,0)`. -/
theorem leibniz_equations (ε : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (h : D ∈ derivations (contraction ε)) :
    ε * D 0 2 = - D 2 0 ∧ ε * D 1 2 = - D 2 1 ∧ ε * D 2 2 = ε * (D 0 0 + D 1 1) ∧
    D 0 0 = D 1 1 + D 2 2 ∧ D 1 0 = - D 0 1 ∧ D 2 0 = - ε * D 0 2 ∧
    D 0 1 = - D 1 0 ∧ D 1 1 = D 2 2 + D 0 0 ∧ D 2 1 = - ε * D 1 2 := by
  have e01 := h (Pi.single 0 1) (Pi.single 1 1)
  have e12 := h (Pi.single 1 1) (Pi.single 2 1)
  have e20 := h (Pi.single 2 1) (Pi.single 0 1)
  have a0 := congrFun e01 0
  have a1 := congrFun e01 1
  have a2 := congrFun e01 2
  have b0 := congrFun e12 0
  have b1 := congrFun e12 1
  have b2 := congrFun e12 2
  have c0 := congrFun e20 0
  have c1 := congrFun e20 1
  have c2 := congrFun e20 2
  simp [bracket, contraction, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Pi.single_apply]
    at a0 a1 a2 b0 b1 b2 c0 c1 c2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem derivations_contraction_zero : derivations (contraction 0) = LinearMap.range paramZero := by
  ext D
  constructor
  · intro h
    obtain ⟨-, -, -, h4, h5, h6, -, h8, h9⟩ := leibniz_equations 0 D h
    refine ⟨![D 0 0, D 0 1, D 0 2, D 1 2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [paramZero] <;> linarith
  · rintro ⟨v, rfl⟩ x y
    ext k
    fin_cases k <;>
      simp [paramZero, bracket, contraction, Fin.sum_univ_three, Matrix.mulVec, dotProduct] <;>
      ring

theorem derivations_contraction_ne {ε : ℝ} (hε : ε ≠ 0) :
    derivations (contraction ε) = LinearMap.range (paramNe ε) := by
  ext D
  constructor
  · intro h
    obtain ⟨-, -, h3, h4, h5, h6, -, h8, h9⟩ := leibniz_equations ε D h
    have h22 : D 2 2 = 0 := by linarith
    have h00 : D 0 0 = 0 := by
      have : ε * (2 * D 0 0) = 0 := by
        have h11' : D 1 1 = D 0 0 := by linarith
        rw [h22, h11'] at h3
        linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hε
      · linarith
    have h11 : D 1 1 = 0 := by linarith
    refine ⟨![D 0 1, D 0 2, D 1 2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [paramNe] <;> linarith
  · rintro ⟨v, rfl⟩ x y
    ext k
    fin_cases k <;>
      simp [paramNe, bracket, contraction, Fin.sum_univ_three, Matrix.mulVec, dotProduct] <;>
      ring

/-- Along the contraction `so(3) → e(2)` the derivation algebra jumps from dimension 3 to 4. -/
theorem finrank_derivations_contraction_aux (ε : ℝ) :
    finrank ℝ (derivations (contraction ε)) = if ε = 0 then 4 else 3 := by
  split_ifs with hε
  · subst hε
    rw [derivations_contraction_zero, LinearMap.finrank_range_of_inj paramZero_injective,
      finrank_fin_fun]
  · rw [derivations_contraction_ne hε, LinearMap.finrank_range_of_inj (paramNe_injective ε),
      finrank_fin_fun]

end DerivationTask


namespace DerivationTask

/-- Near any bracket the space of derivations can only shrink. -/
theorem eventually_finrank_derivations_le {n : ℕ} (c₀ : Brackets n) :
    ∀ᶠ c in nhds c₀, Module.finrank ℝ (derivations c) ≤ Module.finrank ℝ (derivations c₀) :=
  eventually_finrank_derivations_le_aux c₀

/-- The derivation algebra of `contraction ε` has dimension 3 for `ε ≠ 0` and 4 for `ε = 0`. -/
theorem finrank_derivations_contraction (ε : ℝ) :
    Module.finrank ℝ (derivations (contraction ε)) = if ε = 0 then 4 else 3 :=
  finrank_derivations_contraction_aux ε

end DerivationTask
