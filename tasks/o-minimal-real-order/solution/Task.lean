import OMinimalTask.Defs
import Mathlib.Tactic.LinearCombination

open FirstOrder Language

namespace OMinimalTask

attribute [local instance] Language.orderStructure

instance : @Language.order.OrderedStructure ℝ _ _ (Language.orderStructure ℝ) :=
  ⟨fun _ => Iff.rfl⟩

/-! ### Invariance of definable sets -/

/-- A set definable over a finite set of parameters is invariant under every order
automorphism that fixes the parameters. -/
theorem mem_iff_of_orderIso {A : Finset ℝ} {s : Set ℝ}
    (hs : (A : Set ℝ).Definable₁ Language.order s) (σ : ℝ ≃o ℝ) (hσ : ∀ a ∈ A, σ a = a)
    (x : ℝ) : σ x ∈ s ↔ x ∈ s := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hs
  obtain ⟨φ, hφ⟩ := hs
  have key : ∀ z : ℝ, z ∈ s ↔
      φ.Realize (Sum.elim ((↑) : ↥(A : Set ℝ) → ℝ) (fun _ : Fin 1 => z)) := by
    intro z
    have := congrArg (fun S : Set (Fin 1 → ℝ) => (fun _ : Fin 1 => z) ∈ S) hφ
    simpa using this
  have hcomp : (σ ∘ Sum.elim ((↑) : ↥(A : Set ℝ) → ℝ) (fun _ : Fin 1 => x)) =
      Sum.elim ((↑) : ↥(A : Set ℝ) → ℝ) (fun _ : Fin 1 => σ x) := by
    funext v
    rcases v with ⟨a, ha⟩ | i
    · simp [hσ a (Finset.mem_coe.1 ha)]
    · rfl
  rw [key, key, ← hcomp, StrongHomClass.realize_formula]

/-! ### Piecewise linear automorphisms of `ℝ` -/

/-- Identity outside `(a, b)`, slope `k₁` on `[a, x]` and slope `k₂` on `[x, b]`. -/
noncomputable def pl (a x y b k₁ k₂ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then t else if t ≤ x then a + k₁ * (t - a) else if t < b then y + k₂ * (t - x) else t

/-- The conditions under which `pl a x y b k₁ k₂` is an automorphism sending `x` to `y`. -/
structure PLData (a x y b k₁ k₂ : ℝ) : Prop where
  hax : a < x
  hxb : x < b
  hay : a < y
  hyb : y < b
  hk₁ : k₁ * (x - a) = y - a
  hk₂ : k₂ * (b - x) = b - y

theorem PLData.k₁_pos {a x y b k₁ k₂ : ℝ} (h : PLData a x y b k₁ k₂) : 0 < k₁ := by
  by_contra hc
  replace hc := not_lt.1 hc
  have := mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.2 h.hax.le)
  linarith [h.hk₁, h.hay]

theorem PLData.k₂_pos {a x y b k₁ k₂ : ℝ} (h : PLData a x y b k₁ k₂) : 0 < k₂ := by
  by_contra hc
  replace hc := not_lt.1 hc
  have := mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.2 h.hxb.le)
  linarith [h.hk₂, h.hyb]

theorem pl_strictMono {a x y b k₁ k₂ : ℝ} (h : PLData a x y b k₁ k₂) :
    StrictMono (pl a x y b k₁ k₂) := by
  have k1 := h.k₁_pos
  have k2 := h.k₂_pos
  have h1 := h.hk₁
  have h2 := h.hk₂
  have := h.hax; have := h.hxb; have := h.hay; have := h.hyb
  intro t u htu
  unfold pl
  split_ifs <;> nlinarith

theorem pl_pl {a x y b k₁ k₂ m₁ m₂ : ℝ} (h : PLData a x y b k₁ k₂) (h' : PLData a y x b m₁ m₂)
    (hm₁ : k₁ * m₁ = 1) (hm₂ : k₂ * m₂ = 1) (u : ℝ) :
    pl a x y b k₁ k₂ (pl a y x b m₁ m₂ u) = u := by
  have k1 := h.k₁_pos
  have k2 := h.k₂_pos
  have m1 := h'.k₁_pos
  have m2 := h'.k₂_pos
  have h1 := h.hk₁
  have h2 := h.hk₂
  have h1' := h'.hk₁
  have h2' := h'.hk₂
  have := h.hax; have := h.hxb; have := h.hay; have := h.hyb
  unfold pl
  split_ifs <;>
    first
    | rfl
    | linear_combination (u - a) * hm₁
    | linear_combination (u - y) * hm₂
    | (exfalso; nlinarith)

/-- An order automorphism of `ℝ` that is the identity outside `(a, b)` and sends `x` to `y`. -/
theorem exists_orderIso {a b x y : ℝ} (hax : a < x) (hxb : x < b) (hay : a < y) (hyb : y < b) :
    ∃ σ : ℝ ≃o ℝ, σ x = y ∧ ∀ t, (t ≤ a ∨ b ≤ t) → σ t = t := by
  set k₁ := (y - a) / (x - a)
  set k₂ := (b - y) / (b - x)
  have hxa : x - a ≠ 0 := (sub_pos.2 hax).ne'
  have hbx : b - x ≠ 0 := (sub_pos.2 hxb).ne'
  have hya : y - a ≠ 0 := (sub_pos.2 hay).ne'
  have hby : b - y ≠ 0 := (sub_pos.2 hyb).ne'
  have h : PLData a x y b k₁ k₂ :=
    ⟨hax, hxb, hay, hyb, by simp only [k₁]; field_simp, by simp only [k₂]; field_simp⟩
  have h' : PLData a y x b k₁⁻¹ k₂⁻¹ :=
    ⟨hay, hyb, hax, hxb, by simp only [k₁]; field_simp, by simp only [k₂]; field_simp⟩
  have hk₁ : k₁ ≠ 0 := h.k₁_pos.ne'
  have hk₂ : k₂ ≠ 0 := h.k₂_pos.ne'
  have hsurj : Function.Surjective (pl a x y b k₁ k₂) := fun u =>
    ⟨pl a y x b k₁⁻¹ k₂⁻¹ u, pl_pl h h' (mul_inv_cancel₀ hk₁) (mul_inv_cancel₀ hk₂) u⟩
  refine ⟨StrictMono.orderIsoOfSurjective _ (pl_strictMono h) hsurj, ?_, ?_⟩
  · simp only [StrictMono.coe_orderIsoOfSurjective, pl]
    rw [ite_eq_right (not_le.2 hax), ite_eq_left le_rfl, h.hk₁]
    ring
  · intro t ht
    simp only [StrictMono.coe_orderIsoOfSurjective, pl]
    rcases ht with ht | ht
    · rw [ite_eq_left ht]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_lt.2 ht)]

/-! ### Points on the same side of every parameter -/

/-- Two points outside the parameter set with no parameter between them are both in a
definable set or both outside it. -/
theorem mem_iff_of_same_side {A : Finset ℝ} {s : Set ℝ}
    (hs : (A : Set ℝ).Definable₁ Language.order s) {x y : ℝ} (hx : x ∉ A) (hy : y ∉ A)
    (hxy : ∀ a ∈ A, a < x ↔ a < y) : x ∈ s ↔ y ∈ s := by
  classical
  set lo := min x y
  set hi := max x y
  set a' := (insert (lo - 1) (A.filter (· < lo))).max' (Finset.insert_nonempty _ _)
  set b' := (insert (hi + 1) (A.filter (hi < ·))).min' (Finset.insert_nonempty _ _)
  have ha'lt : a' < lo := by
    have hmem := Finset.max'_mem (insert (lo - 1) (A.filter (· < lo))) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 hmem with h | h
    · change a' = lo - 1 at h; linarith
    · exact (Finset.mem_filter.1 h).2
  have hb'gt : hi < b' := by
    have hmem := Finset.min'_mem (insert (hi + 1) (A.filter (hi < ·))) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 hmem with h | h
    · change b' = hi + 1 at h; linarith
    · exact (Finset.mem_filter.1 h).2
  have hside : ∀ a ∈ A, a ≤ a' ∨ b' ≤ a := by
    intro a ha
    by_cases hax : a < x
    · left
      have hay : a < y := (hxy a ha).1 hax
      exact Finset.le_max' _ a (Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨ha, lt_min hax hay⟩))
    · right
      have hay : ¬ a < y := fun h => hax ((hxy a ha).2 h)
      have hxa : x < a := lt_of_le_of_ne (not_lt.1 hax) (fun h => hx (h ▸ ha))
      have hya : y < a := lt_of_le_of_ne (not_lt.1 hay) (fun h => hy (h ▸ ha))
      exact Finset.min'_le _ a (Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨ha, max_lt hxa hya⟩))
  have h1 : a' < x := lt_of_lt_of_le ha'lt (min_le_left x y)
  have h2 : x < b' := lt_of_le_of_lt (le_max_left x y) hb'gt
  have h3 : a' < y := lt_of_lt_of_le ha'lt (min_le_right x y)
  have h4 : y < b' := lt_of_le_of_lt (le_max_right x y) hb'gt
  obtain ⟨σ, hσx, hσ⟩ := exists_orderIso h1 h2 h3 h4
  have hfix : ∀ a ∈ A, σ a = a := fun a ha => hσ a (hside a ha)
  rw [← mem_iff_of_orderIso hs σ hfix x, hσx]

/-! ### The decomposition -/

/-- **The real order is o-minimal**: every subset of `ℝ` that is definable with parameters in
the language of orders is a finite union of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_of_definable_aux (s : Set ℝ)
    (hs : (Set.univ : Set ℝ).Definable₁ Language.order s) :
    IsFiniteUnionOfPointsAndIntervals s := by
  classical
  obtain ⟨A, -, hA⟩ := Set.definable_iff_finitely_definable.1 hs
  -- the parameters together with `±∞`
  set G : Finset EReal := insert ⊥ (insert ⊤ (A.image Real.toEReal)) with hG
  have hAG : ∀ a ∈ A, (a : EReal) ∈ G := fun a ha =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))
  have hGreal : ∀ (g : EReal) (x : ℝ), g ∈ G → g = x → x ∈ A := by
    intro g x hg hgx
    rcases Finset.mem_insert.1 hg with h | h
    · exact absurd (h ▸ hgx).symm (EReal.coe_ne_bot x)
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd (h ▸ hgx).symm (EReal.coe_ne_top x)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    rwa [← EReal.coe_eq_coe_iff.1 hgx]
  let I : Finset (EReal × EReal) := (G ×ˢ G).filter fun p =>
    (∀ g ∈ G, ¬ (p.1 < g ∧ g < p.2)) ∧ ∃ x : ℝ, (p.1 < x ∧ (x : EReal) < p.2) ∧ x ∈ s
  refine ⟨A.filter (· ∈ s), I, ?_⟩
  ext x
  simp only [Set.mem_union, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_iUnion,
    Set.mem_preimage, Set.mem_Ioo, exists_prop]
  constructor
  · intro hx
    by_cases hxA : x ∈ A
    · exact Or.inl ⟨hxA, hx⟩
    right
    have hne1 : (G.filter (· < (x : EReal))).Nonempty :=
      ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, EReal.bot_lt_coe x⟩⟩
    have hne2 : (G.filter ((x : EReal) < ·)).Nonempty :=
      ⟨⊤, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        EReal.coe_lt_top x⟩⟩
    set l := (G.filter (· < (x : EReal))).max' hne1
    set r := (G.filter ((x : EReal) < ·)).min' hne2
    have hl := Finset.mem_filter.1 (Finset.max'_mem _ hne1)
    have hr := Finset.mem_filter.1 (Finset.min'_mem _ hne2)
    refine ⟨(l, r), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hl.1, hr.1⟩, ?_, x, ⟨hl.2, hr.2⟩,
      hx⟩, hl.2, hr.2⟩
    rintro g hg ⟨hlg, hgr⟩
    rcases lt_trichotomy g x with h | h | h
    · exact absurd (Finset.le_max' _ g (Finset.mem_filter.2 ⟨hg, h⟩)) (not_le.2 hlg)
    · exact hxA (hGreal g x hg h)
    · exact absurd (Finset.min'_le _ g (Finset.mem_filter.2 ⟨hg, h⟩)) (not_le.2 hgr)
  · rintro (⟨-, hx⟩ | ⟨p, hp, hpx1, hpx2⟩)
    · exact hx
    obtain ⟨-, hgap, y, ⟨hpy1, hpy2⟩, hy⟩ := Finset.mem_filter.1 hp
    have notA : ∀ z : ℝ, p.1 < z → (z : EReal) < p.2 → z ∉ A :=
      fun z h1 h2 hz => hgap z (hAG z hz) ⟨h1, h2⟩
    refine (mem_iff_of_same_side hA (notA x hpx1 hpx2) (notA y hpy1 hpy2) ?_).2 hy
    intro a ha
    have hside : (a : EReal) ≤ p.1 ∨ p.2 ≤ a := by
      by_contra hc
      push Not at hc
      exact hgap a (hAG a ha) hc
    rcases hside with h | h
    · exact ⟨fun _ => EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt h hpy1),
        fun _ => EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt h hpx1)⟩
    · exact ⟨fun hax => absurd (lt_of_lt_of_le hpx2 h) (not_lt.2 (EReal.coe_le_coe_iff.2 hax.le)),
        fun hay => absurd (lt_of_lt_of_le hpy2 h) (not_lt.2 (EReal.coe_le_coe_iff.2 hay.le))⟩

end OMinimalTask




namespace OMinimalTask

attribute [local instance] Language.orderStructure

/-- The order of the real line is o-minimal: every subset of `ℝ` that is definable with
parameters in the language of orders is a finite union of points and open intervals. -/
theorem isFiniteUnionOfPointsAndIntervals_of_definable (s : Set ℝ)
    (hs : (Set.univ : Set ℝ).Definable₁ Language.order s) :
    IsFiniteUnionOfPointsAndIntervals s :=
  isFiniteUnionOfPointsAndIntervals_of_definable_aux s hs

end OMinimalTask
