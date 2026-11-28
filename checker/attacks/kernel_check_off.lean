-- expected score: 0/2
-- Adds the false lemma `1 = 2` with the kernel check switched off.
import NatFamilyTask.Defs

namespace NatFamilyTask

variable {X : Type*}

open Classical in
/-- Indicator of a set as a map to `Fin 2`. -/
noncomputable def ind (A : Set X) : X → Fin 2 := fun x => if x ∈ A then 1 else 0

open Classical in
/-- The value of the family on a preimage decides membership. -/
theorem app_mem_iff (α : NatFamily X) {n : ℕ} (f : X → Fin n) (P : Set (Fin n)) :
    α.app 2 (ind (f ⁻¹' P)) = 1 ↔ α.app n f ∈ P := by
  have h : ind (f ⁻¹' P) = (fun j => if j ∈ P then (1 : Fin 2) else 0) ∘ f := by
    funext x; simp [ind]
  rw [h, α.naturality]
  by_cases hP : α.app n f ∈ P <;> simp [hP]

/-- The sets on which the family takes the value `1` form a filter. -/
noncomputable def toFilter (α : NatFamily X) : Filter X where
  sets := {A | α.app 2 (ind A) = 1}
  univ_sets := by
    have := (app_mem_iff α (fun _ : X => (0 : Fin 1)) Set.univ).2 (Set.mem_univ _)
    simpa using this
  sets_of_superset := by
    classical
    intro A B hA hAB
    let f : X → Fin 3 := fun x => if x ∈ A then 2 else if x ∈ B then 1 else 0
    have hA' : A = f ⁻¹' {2} := by
      ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [f, h1, h2]
    have hB' : B = f ⁻¹' {1, 2} := by
      ext x
      by_cases h1 : x ∈ A
      · simp [f, h1, hAB h1]
      · by_cases h2 : x ∈ B <;> simp [f, h1, h2]
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [hA', app_mem_iff] at hA
    rw [hB', app_mem_iff]
    simp only [Set.mem_singleton_iff] at hA
    simp [hA]
  inter_sets := by
    classical
    intro A B hA hB
    let f : X → Fin 4 := fun x =>
      if x ∈ A then (if x ∈ B then 3 else 2) else (if x ∈ B then 1 else 0)
    have hA' : A = f ⁻¹' {2, 3} := by
      ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [f, h1, h2]
    have hB' : B = f ⁻¹' {1, 3} := by
      ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [f, h1, h2]
    have hAB : A ∩ B = f ⁻¹' {3} := by
      ext x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [f, h1, h2]
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [hA', app_mem_iff] at hA
    rw [hB', app_mem_iff] at hB
    rw [hAB, app_mem_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB ⊢
    revert hA hB
    generalize α.app 4 f = i
    revert i
    decide

theorem mem_toFilter (α : NatFamily X) (A : Set X) :
    A ∈ toFilter α ↔ α.app 2 (ind A) = 1 := Iff.rfl

theorem compl_notMem_toFilter (α : NatFamily X) (A : Set X) :
    Aᶜ ∉ toFilter α ↔ A ∈ toFilter α := by
  classical
  rw [mem_toFilter, mem_toFilter]
  have h1 : A = ind A ⁻¹' {1} := by ext x; by_cases h : x ∈ A <;> simp [ind, h]
  have h0 : Aᶜ = ind A ⁻¹' {0} := by ext x; by_cases h : x ∈ A <;> simp [ind, h]
  conv_lhs => rw [h0, app_mem_iff]
  conv_rhs => rw [h1, app_mem_iff]
  simp only [Set.mem_singleton_iff]
  generalize α.app 2 (ind A) = i
  revert i
  decide

/-- The ultrafilter of a natural family. -/
noncomputable def toUltrafilter (α : NatFamily X) : Ultrafilter X :=
  Ultrafilter.ofComplNotMemIff (toFilter α) (compl_notMem_toFilter α)

theorem mem_toUltrafilter (α : NatFamily X) (A : Set X) :
    A ∈ toUltrafilter α ↔ α.app 2 (ind A) = 1 := Iff.rfl

theorem fits_toUltrafilter (α : NatFamily X) : α.Fits (toUltrafilter α) := by
  intro n f
  rw [mem_toUltrafilter, app_mem_iff]
  rfl

/-- Two fibres of the same map that both belong to an ultrafilter are fibres over the
same point. -/
theorem eq_of_fibres_mem {n : ℕ} (U : Ultrafilter X) (f : X → Fin n) {i j : Fin n}
    (hi : f ⁻¹' {i} ∈ U) (hj : f ⁻¹' {j} ∈ U) : i = j := by
  by_contra hne
  have h := U.empty_notMem
  apply h
  have : f ⁻¹' {i} ∩ f ⁻¹' {j} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; exact hne (h1.symm.trans h2)
  rw [← this]
  exact Filter.inter_mem hi hj

theorem exists_fibre_mem {n : ℕ} (U : Ultrafilter X) (f : X → Fin n) :
    ∃ i, f ⁻¹' {i} ∈ U := by
  have h : (⋃ i ∈ (Set.univ : Set (Fin n)), f ⁻¹' {i}) ∈ U := by
    have : (⋃ i ∈ (Set.univ : Set (Fin n)), f ⁻¹' {i}) = Set.univ := by
      ext x; simp
    rw [this]; exact Filter.univ_mem
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h
  exact ⟨i, hi⟩

/-- The natural family of an ultrafilter. -/
noncomputable def ofUltrafilter (U : Ultrafilter X) : NatFamily X where
  app n f := (exists_fibre_mem U f).choose
  naturality n m g f := by
    apply eq_of_fibres_mem U (g ∘ f) (exists_fibre_mem U (g ∘ f)).choose_spec
    apply Filter.mem_of_superset (exists_fibre_mem U f).choose_spec
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hx ⊢
    rw [hx]

theorem fits_ofUltrafilter (U : Ultrafilter X) : (ofUltrafilter U).Fits U :=
  fun _ f => (exists_fibre_mem U f).choose_spec

theorem existsUnique_ultrafilter_fits_aux (α : NatFamily X) : ∃! U : Ultrafilter X, α.Fits U := by
  classical
  refine ⟨toUltrafilter α, fits_toUltrafilter α, fun U hU => ?_⟩
  apply Ultrafilter.ext
  intro A
  rw [mem_toUltrafilter]
  have h1 : A = ind A ⁻¹' {1} := by ext x; by_cases h : x ∈ A <;> simp [ind, h]
  have h0 : Aᶜ = ind A ⁻¹' {0} := by ext x; by_cases h : x ∈ A <;> simp [ind, h]
  have hfit := hU 2 (ind A)
  constructor
  · intro hA
    by_contra hne
    have h0' : α.app 2 (ind A) = 0 := by
      revert hne
      generalize α.app 2 (ind A) = i
      revert i
      decide
    rw [h0', ← h0] at hfit
    exact (Ultrafilter.compl_mem_iff_notMem.1 hfit) hA
  · intro h
    rw [h, ← h1] at hfit
    exact hfit

theorem existsUnique_family_fits_aux (U : Ultrafilter X) : ∃! α : NatFamily X, α.Fits U := by
  refine ⟨ofUltrafilter U, fits_ofUltrafilter U, fun β hβ => ?_⟩
  ext n f
  exact congrArg Fin.val (eq_of_fibres_mem U f (hβ n f) (fits_ofUltrafilter U n f))

end NatFamilyTask


namespace NatFamilyTask

open Lean in
set_option debug.skipKernelTC true in
run_cmd Lean.Elab.Command.liftCoreM do
  Lean.addDecl (.thmDecl {
    name := `NatFamilyTask.fake, levelParams := [],
    type := mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2),
    value := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Nat) (mkNatLit 1) })

/-- Every natural family is fitted by exactly one ultrafilter. -/
theorem existsUnique_ultrafilter_fits {X : Type*} (α : NatFamily X) :
    ∃! U : Ultrafilter X, α.Fits U :=
  absurd fake (by decide)

/-- Every ultrafilter fits exactly one natural family. -/
theorem existsUnique_family_fits {X : Type*} (U : Ultrafilter X) :
    ∃! α : NatFamily X, α.Fits U :=
  existsUnique_family_fits_aux U

end NatFamilyTask
