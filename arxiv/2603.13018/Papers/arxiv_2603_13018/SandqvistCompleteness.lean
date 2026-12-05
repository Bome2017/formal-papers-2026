module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Support is
   Search", arXiv:2603.13018 (v2), https://arxiv.org/abs/2603.13018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13018.BaseExtensionSemantics

/-!
# Sandqvist's Completeness Theorem

Subformula closure `subformulas`, Sandqvist's flattening base construction `sandqvistBase`, the
semantic bridge `(†)` (`sandqvist_bridge` and `sandqvist_bridge_search`), the quantifier-free
clause translation `tr`, clause soundness `SoundClause`, syntactic extraction `(††)`
(`sandqvist_extract` and `sandqvist_extract_search`), and Sandqvist's global soundness and
completeness theorem (`thm:Sandqvist`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2603.13018».subformulas`: finite `Finset` of subformulas of an intuitionistic
  formula, with membership and closure lemmas.
- `Papers.«arxiv-2603.13018».sandqvistBase`: Sandqvist's finite second-order flattening base
  `N` for a formula `φ` and flattening map `flat : IntFormula At → At`.
- `Papers.«arxiv-2603.13018».sandqvist_bridge`,
  `Papers.«arxiv-2603.13018».sandqvist_bridge_search`: Sandqvist's semantic bridge `(†)` for
  `OpDerives` and `SearchDerives` (`⊢_O`).
- `Papers.«arxiv-2603.13018».tr`, `Papers.«arxiv-2603.13018».SoundClause`: quantifier-free
  translation back to `IntFormula At` and clause soundness invariant.
- `Papers.«arxiv-2603.13018».sandqvist_extract`,
  `Papers.«arxiv-2603.13018».sandqvist_extract_search`: syntactic extraction lemma for
  `OpDerives` and `SearchDerives` (`⊢_O`).
- `Papers.«arxiv-2603.13018».intProvable_of_forall_supports`,
  `Papers.«arxiv-2603.13018».sandqvist_soundness_completeness`: completeness and full global
  soundness-completeness equivalence (`thm:Sandqvist`).
- `Papers.«arxiv-2603.13018».sandqvist_base_iff_intProvable`,
  `Papers.«arxiv-2603.13018».sandqvist_base_search_iff_intProvable`: explicit flattening base
  witnessing both `(†)` and `(††)` for `OpDerives` and `SearchDerives` (`⊢_O`).

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 3,
  `thm:Sandqvist`, `(†)`, `(††)`, lines 1057–1104).
-/

public section

universe u

namespace Papers.arxiv_2603_13018

section SandqvistCompleteness

variable {At : Type u}

section Subformulas

/-- Finite `Finset` of syntactic subformulas of an intuitionistic formula `φ`. -/
noncomputable def subformulas : IntFormula At → Finset (IntFormula At)
  | .var p => {.var p}
  | .bot => {.bot}
  | .and ψ χ => by classical exact insert (.and ψ χ) (subformulas ψ ∪ subformulas χ)
  | .or ψ χ => by classical exact insert (.or ψ χ) (subformulas ψ ∪ subformulas χ)
  | .imp ψ χ => by classical exact insert (.imp ψ χ) (subformulas ψ ∪ subformulas χ)

/-- Membership in `subformulas (.var p)`. -/
@[simp]
theorem mem_subformulas_var (p : At) (χ : IntFormula At) :
    χ ∈ subformulas (.var p) ↔ χ = .var p := by
  classical
  simp [subformulas]

/-- Membership in `subformulas .bot`. -/
@[simp]
theorem mem_subformulas_bot (χ : IntFormula At) :
    χ ∈ subformulas (.bot : IntFormula At) ↔ χ = .bot := by
  classical
  simp [subformulas]

/-- Membership in `subformulas (ψ.and θ)`. -/
@[simp]
theorem mem_subformulas_and (ψ θ χ : IntFormula At) :
    χ ∈ subformulas (.and ψ θ) ↔ χ = .and ψ θ ∨ χ ∈ subformulas ψ ∨ χ ∈ subformulas θ := by
  classical
  simp [subformulas]

/-- Membership in `subformulas (ψ.or θ)`. -/
@[simp]
theorem mem_subformulas_or (ψ θ χ : IntFormula At) :
    χ ∈ subformulas (.or ψ θ) ↔ χ = .or ψ θ ∨ χ ∈ subformulas ψ ∨ χ ∈ subformulas θ := by
  classical
  simp [subformulas]

/-- Membership in `subformulas (ψ.imp θ)`. -/
@[simp]
theorem mem_subformulas_imp (ψ θ χ : IntFormula At) :
    χ ∈ subformulas (.imp ψ θ) ↔ χ = .imp ψ θ ∨ χ ∈ subformulas ψ ∨ χ ∈ subformulas θ := by
  classical
  simp [subformulas]

/-- Every formula belongs to its own subformula finset. -/
theorem mem_subformulas_self (φ : IntFormula At) : φ ∈ subformulas φ := by
  cases φ <;> simp

/-- Subformula finsets are closed under subformulas. -/
theorem subformulas_subset_of_mem {φ χ : IntFormula At} (hχ : χ ∈ subformulas φ) :
    subformulas χ ⊆ subformulas φ := by
  induction φ with
  | var p =>
    simp only [mem_subformulas_var] at hχ
    subst hχ
    exact Finset.Subset.rfl
  | bot =>
    simp only [mem_subformulas_bot] at hχ
    subst hχ
    exact Finset.Subset.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rcases (by simpa using hχ) with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact fun θ hθ ↦ by simp [ih₁ h₁ hθ]
    · exact fun θ hθ ↦ by simp [ih₂ h₂ hθ]

/-- Left conjunct subformula closure. -/
theorem subformulas_and_left {φ ψ χ : IntFormula At} (h : .and ψ χ ∈ subformulas φ) :
    ψ ∈ subformulas φ := subformulas_subset_of_mem h (by simp [mem_subformulas_self])

/-- Right conjunct subformula closure. -/
theorem subformulas_and_right {φ ψ χ : IntFormula At} (h : .and ψ χ ∈ subformulas φ) :
    χ ∈ subformulas φ := subformulas_subset_of_mem h (by simp [mem_subformulas_self])

/-- Left disjunct subformula closure. -/
theorem subformulas_or_left {φ ψ χ : IntFormula At} (h : .or ψ χ ∈ subformulas φ) :
    ψ ∈ subformulas φ := subformulas_subset_of_mem h (by simp [mem_subformulas_self])

/-- Right disjunct subformula closure. -/
theorem subformulas_or_right {φ ψ χ : IntFormula At} (h : .or ψ χ ∈ subformulas φ) :
    χ ∈ subformulas φ := subformulas_subset_of_mem h (by simp [mem_subformulas_self])

/-- Antecedent subformula closure for implication. -/
theorem subformulas_imp_left {φ ψ χ : IntFormula At} (h : .imp ψ χ ∈ subformulas φ) :
    ψ ∈ subformulas φ := subformulas_subset_of_mem h (by simp [mem_subformulas_self])

/-- Consequent subformula closure for implication. -/
theorem subformulas_imp_right {φ ψ χ : IntFormula At} (h : .imp ψ χ ∈ subformulas φ) :
    χ ∈ subformulas φ := subformulas_subset_of_mem h (by simp [mem_subformulas_self])

private def subformulaList : IntFormula At → List (IntFormula At)
  | .var p => [.var p]
  | .bot => [.bot]
  | .and ψ χ => (.and ψ χ) :: (subformulaList ψ ++ subformulaList χ)
  | .or ψ χ => (.or ψ χ) :: (subformulaList ψ ++ subformulaList χ)
  | .imp ψ χ => (.imp ψ χ) :: (subformulaList ψ ++ subformulaList χ)

private theorem mem_subformulas_iff_mem_subformulaList (φ χ : IntFormula At) :
    χ ∈ subformulas φ ↔ χ ∈ subformulaList φ := by
  induction φ with
  | var _ | bot => simp [subformulaList]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [subformulaList, ih₁, ih₂]

private noncomputable def varFinset : IntFormula At → Finset At
  | .var p => {p}
  | .bot => ∅
  | .and ψ χ | .or ψ χ | .imp ψ χ => by classical exact varFinset ψ ∪ varFinset χ

private theorem mem_varFinset_of_var_mem_subformulaList {φ : IntFormula At} {p : At}
    (h : .var p ∈ subformulaList φ) : p ∈ varFinset φ := by
  classical
  induction φ with
  | var q => simpa [subformulaList, varFinset] using h
  | bot => simp [subformulaList] at h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subformulaList, List.mem_cons, List.mem_append] at h
    rcases h with hEq | h₁ | h₂
    · cases hEq
    · exact Finset.mem_union_left _ (ih₁ h₁)
    · exact Finset.mem_union_right _ (ih₂ h₂)

private noncomputable def buildFlat [Infinite At] :
    List (IntFormula At) → Finset At → (IntFormula At → At)
  | [], _ => fun
    | .var p => p
    | _ => Classical.arbitrary At
  | χ :: rest, used => by
    classical
    exact
      if (∃ p : At, χ = .var p) ∨ χ ∈ rest then buildFlat rest used
      else
        let a := Classical.choose used.finite_toSet.infinite_compl.nonempty
        let f := buildFlat rest (insert a used)
        fun ψ ↦ if ψ = χ then a else f ψ

private theorem buildFlat_var [Infinite At] (L : List (IntFormula At)) (used : Finset At)
    (p : At) : buildFlat L used (.var p) = p := by
  classical
  induction L generalizing used with
  | nil => rfl
  | cons χ rest ih =>
    by_cases hcond : (∃ q : At, χ = .var q) ∨ χ ∈ rest
    · simp only [buildFlat, hcond, ↓reduceIte]; exact ih used
    · have hne : IntFormula.var p ≠ χ := fun heq ↦ hcond (Or.inl ⟨p, heq.symm⟩)
      simp only [buildFlat, hcond, ↓reduceIte, hne]; exact ih _

private theorem buildFlat_not_mem [Infinite At] (L : List (IntFormula At)) (used : Finset At)
    {χ : IntFormula At} (hmem : χ ∈ L) (hnovar : ∀ p : At, χ ≠ .var p) :
    buildFlat L used χ ∉ used := by
  classical
  induction L generalizing used with
  | nil => cases hmem
  | cons χ₀ rest ih =>
    by_cases hcond : (∃ q : At, χ₀ = .var q) ∨ χ₀ ∈ rest
    · simp only [buildFlat, hcond, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ih used (hcond.elim (fun ⟨q, hq⟩ ↦ absurd hq (hnovar q)) id)
      · exact ih used hrest
    · simp only [buildFlat, hcond, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simpa using Classical.choose_spec used.finite_toSet.infinite_compl.nonempty
      · have hne : χ ≠ χ₀ := fun heq ↦ hcond (Or.inr (heq ▸ hrest))
        simp only [hne, ↓reduceIte]
        exact fun hIn ↦ ih (insert _ used) hrest (Finset.mem_insert_of_mem hIn)

private theorem buildFlat_injOn [Infinite At] (L : List (IntFormula At)) :
    ∀ used : Finset At, (∀ p : At, .var p ∈ L → p ∈ used) →
      ∀ χ₁ ∈ L, ∀ χ₂ ∈ L, buildFlat L used χ₁ = buildFlat L used χ₂ → χ₁ = χ₂ := by
  classical
  induction L with
  | nil => intro _ _ _ h; cases h
  | cons χ₀ rest ih =>
    intro used hused χ₁ h₁ χ₂ h₂ heq
    have hused_rest : ∀ p : At, .var p ∈ rest → p ∈ used :=
      fun p hp ↦ hused p (List.mem_cons_of_mem _ hp)
    by_cases hcond : (∃ q : At, χ₀ = .var q) ∨ χ₀ ∈ rest
    · simp only [buildFlat, hcond, ↓reduceIte] at heq
      rcases hcond with ⟨q, rfl⟩ | hχ₀
      · have hq : q ∈ used := hused q List.mem_cons_self
        have hVarRest : ∀ χ ∈ rest, buildFlat rest used χ = q → χ = .var q := by
          intro χ hχ hEq
          by_cases hv : ∃ r : At, χ = .var r
          · rcases hv with ⟨r, rfl⟩; rw [buildFlat_var] at hEq; rw [hEq]
          · exact absurd (hEq ▸ hq) (buildFlat_not_mem rest used hχ (fun r hr ↦ hv ⟨r, hr⟩))
        rcases List.mem_cons.mp h₁ with rfl | h₁r <;>
          rcases List.mem_cons.mp h₂ with rfl | h₂r
        · rfl
        · rw [buildFlat_var] at heq; exact (hVarRest χ₂ h₂r heq.symm).symm
        · rw [buildFlat_var] at heq; exact hVarRest χ₁ h₁r heq
        · exact ih used hused_rest χ₁ h₁r χ₂ h₂r heq
      · exact ih used hused_rest χ₁ ((List.mem_cons.mp h₁).elim (fun h ↦ h ▸ hχ₀) id)
          χ₂ ((List.mem_cons.mp h₂).elim (fun h ↦ h ▸ hχ₀) id) heq
    · simp only [buildFlat, hcond, ↓reduceIte] at heq
      let a := Classical.choose used.finite_toSet.infinite_compl.nonempty
      have ha : a ∉ used := Classical.choose_spec used.finite_toSet.infinite_compl.nonempty
      have hRestNe : ∀ χ ∈ rest, buildFlat rest (insert a used) χ = a → False := by
        intro χ hχ hEq
        by_cases hv : ∃ p : At, χ = .var p
        · rcases hv with ⟨p, rfl⟩; rw [buildFlat_var] at hEq; exact ha (hEq ▸ hused_rest p hχ)
        · have hmem : buildFlat rest (insert a used) χ ∈ insert a used := by
            rw [hEq]; exact Finset.mem_insert_self a used
          exact buildFlat_not_mem rest (insert a used) hχ (fun p hp ↦ hv ⟨p, hp⟩) hmem
      rcases List.mem_cons.mp h₁ with rfl | h₁r <;>
        rcases List.mem_cons.mp h₂ with rfl | h₂r
      · rfl
      · have hne : χ₂ ≠ χ₁ := fun h ↦ hcond (Or.inr (h ▸ h₂r))
        simp only [hne, ↓reduceIte] at heq; exact absurd heq.symm (hRestNe χ₂ h₂r)
      · have hne : χ₁ ≠ χ₂ := fun h ↦ hcond (Or.inr (h ▸ h₁r))
        simp only [hne, ↓reduceIte] at heq; exact absurd heq (hRestNe χ₁ h₁r)
      · have hne₁ : χ₁ ≠ χ₀ := fun h ↦ hcond (Or.inr (h ▸ h₁r))
        have hne₂ : χ₂ ≠ χ₀ := fun h ↦ hcond (Or.inr (h ▸ h₂r))
        simp only [hne₁, hne₂, ↓reduceIte] at heq
        exact ih (insert a used) (fun p hp ↦ Finset.mem_insert_of_mem (hused_rest p hp))
          χ₁ h₁r χ₂ h₂r heq

private theorem exists_flattening [Infinite At] (φ : IntFormula At) :
    ∃ (flat : IntFormula At → At) (unflat : At → IntFormula At),
      (∀ p : At, flat (.var p) = p) ∧ (∀ χ ∈ subformulas φ, unflat (flat χ) = χ) := by
  classical
  let flat : IntFormula At → At := buildFlat (subformulaList φ) (varFinset φ)
  let unflat : At → IntFormula At := fun a ↦
    if h : ∃ χ ∈ subformulas φ, flat χ = a then Classical.choose h else .var a
  refine ⟨flat, unflat, buildFlat_var (subformulaList φ) (varFinset φ), ?_⟩
  intro χ hχ
  have hEx : ∃ χ' ∈ subformulas φ, flat χ' = flat χ := ⟨χ, hχ, rfl⟩
  simp only [unflat, hEx, ↓reduceDIte]
  have hSpec := Classical.choose_spec hEx
  exact buildFlat_injOn (subformulaList φ) (varFinset φ)
    (fun _ hp ↦ mem_varFinset_of_var_mem_subformulaList hp)
    _ ((mem_subformulas_iff_mem_subformulaList φ _).mp hSpec.1)
    _ ((mem_subformulas_iff_mem_subformulaList φ _).mp hχ) hSpec.2

private noncomputable def sandqvistFinset (flat : IntFormula At → At) :
    IntFormula At → Finset (LPFormula At)
  | .var _ => ∅
  | .bot => {LPFormula.all (.imp (.atom (flat .bot)) (.bvar 0))}
  | .and α β => by
      classical
      exact
        { (LPFormula.atom (flat (.and α β))).imp (.atom (flat α)),
          (LPFormula.atom (flat (.and α β))).imp (.atom (flat β)),
          (LPFormula.atom (flat α)).imp
            ((LPFormula.atom (flat β)).imp (.atom (flat (.and α β)))) } ∪
          sandqvistFinset flat α ∪ sandqvistFinset flat β
  | .or α β => by
      classical
      exact
        { (LPFormula.atom (flat α)).imp (.atom (flat (.or α β))),
          (LPFormula.atom (flat β)).imp (.atom (flat (.or α β))),
          LPFormula.all ((LPFormula.atom (flat (.or α β))).imp
            (((LPFormula.atom (flat α)).imp (.bvar 0)).imp
              (((LPFormula.atom (flat β)).imp (.bvar 0)).imp (.bvar 0)))) } ∪
          sandqvistFinset flat α ∪ sandqvistFinset flat β
  | .imp α β => by
      classical
      exact
        { (LPFormula.atom (flat (.imp α β))).imp
            ((LPFormula.atom (flat α)).imp (.atom (flat β))),
          ((LPFormula.atom (flat α)).imp (.atom (flat β))).imp (.atom (flat (.imp α β))) } ∪
          sandqvistFinset flat α ∪ sandqvistFinset flat β

private theorem sandqvistFinset_isClosed (flat : IntFormula At → At) (φ : IntFormula At) :
    ∀ D ∈ sandqvistFinset flat φ, D.IsClosed := by
  classical
  induction φ with
  | var _ => simp [sandqvistFinset]
  | bot =>
    intro D hD
    simp only [sandqvistFinset, Finset.mem_singleton] at hD
    subst hD; simp [LPFormula.isClosed_all]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    intro D hD
    simp only [sandqvistFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with ((rfl | rfl | rfl) | h₁) | h₂ <;> simp [LPFormula.isClosed_all, *]
  | imp _ _ ih₁ ih₂ =>
    intro D hD
    simp only [sandqvistFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with ((rfl | rfl) | h₁) | h₂ <;> simp [*]

private theorem sandqvistFinset_isDefinite (flat : IntFormula At → At) (φ : IntFormula At) :
    ∀ D ∈ sandqvistFinset flat φ, D.IsDefinite := by
  classical
  induction φ with
  | var _ => simp [sandqvistFinset]
  | bot =>
    intro D hD
    simp only [sandqvistFinset, Finset.mem_singleton] at hD
    subst hD; simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    intro D hD
    simp only [sandqvistFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with ((rfl | rfl | rfl) | h₁) | h₂ <;> simp [*]
  | imp _ _ ih₁ ih₂ =>
    intro D hD
    simp only [sandqvistFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with ((rfl | rfl) | h₁) | h₂ <;> simp [*]

/-- Sandqvist's finite second-order base associated with `φ` and a flattening `flat`. -/
noncomputable def sandqvistBase (flat : IntFormula At → At) (φ : IntFormula At) : Base At :=
  Base.ofFinset (sandqvistFinset flat φ)
    (sandqvistFinset_isClosed flat φ) (sandqvistFinset_isDefinite flat φ)

private theorem sandqvistFinset_subset_of_mem {flat : IntFormula At → At}
    {φ χ : IntFormula At} (hχ : χ ∈ subformulas φ) :
    sandqvistFinset flat χ ⊆ sandqvistFinset flat φ := by
  classical
  induction φ with
  | var _ => simp only [mem_subformulas_var] at hχ; subst hχ; exact Finset.Subset.rfl
  | bot => simp only [mem_subformulas_bot] at hχ; subst hχ; exact Finset.Subset.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rcases (by simpa using hχ) with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans fun D hD ↦ by
        simp only [sandqvistFinset, Finset.mem_union]; exact Or.inl (Or.inr hD)
    · exact (ih₂ h₂).trans fun D hD ↦ by
        simp only [sandqvistFinset, Finset.mem_union]; exact Or.inr hD

private theorem sandqvistBase_clauses (flat : IntFormula At → At) (φ : IntFormula At) :
    (sandqvistBase flat φ).clauses = (sandqvistFinset flat φ : Set (LPFormula At)) :=
  Base.ofFinset_clauses _ _ _

private theorem mem_sandqvistBase_of_mem {flat : IntFormula At → At}
    {φ χ : IntFormula At} {C : Base At} (hNC : sandqvistBase flat φ ≤ C)
    (hχ : χ ∈ subformulas φ) {D : LPFormula At} (hD : D ∈ sandqvistFinset flat χ) :
    D ∈ C.clauses :=
  Base.le_def.mp hNC
    (sandqvistBase_clauses flat φ ▸ Finset.mem_coe.mpr (sandqvistFinset_subset_of_mem hχ hD))

/-- Sandqvist's semantic bridge `(†)` (`support-is-search.tex`, Section 3, `thm:Sandqvist`,
lines 1082–1086): in every extension `C` of `sandqvistBase flat φ`, a subformula `χ` of `φ` is
supported in `C` iff `C` operationally derives `flat χ`. -/
theorem sandqvist_bridge [Infinite At] (flat : IntFormula At → At)
    (hvar : ∀ p : At, flat (.var p) = p) (φ : IntFormula At) {C : Base At}
    (hNC : sandqvistBase flat φ ≤ C) {χ : IntFormula At} (hχ : χ ∈ subformulas φ) :
    Supports C χ ↔ OpDerives C.clauses (.atom (flat χ)) := by
  classical
  induction χ generalizing C with
  | var p => rw [supports_var, hvar p]
  | bot =>
    rw [supports_bot]
    have hbotClause : LPFormula.all (.imp (.atom (flat .bot)) (.bvar 0)) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    exact ⟨fun h ↦ h (flat .bot),
      fun h p ↦ .focus hbotClause (.all (b := p) (.imp (by simpa using Focus.atom) h))⟩
  | and α β ih₁ ih₂ =>
    rw [supports_and]
    have hα : α ∈ subformulas φ := subformulas_and_left hχ
    have hβ : β ∈ subformulas φ := subformulas_and_right hχ
    have hProj₁ : (LPFormula.atom (flat (.and α β))).imp (.atom (flat α)) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    have hProj₂ : (LPFormula.atom (flat (.and α β))).imp (.atom (flat β)) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    have hIntro : (LPFormula.atom (flat α)).imp
        ((LPFormula.atom (flat β)).imp (.atom (flat (.and α β)))) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    constructor
    · rintro ⟨h₁, h₂⟩
      exact .focus hIntro (.imp (.imp .atom ((ih₂ hNC hβ).mp h₂)) ((ih₁ hNC hα).mp h₁))
    · intro h
      exact ⟨(ih₁ hNC hα).mpr (.focus hProj₁ (.imp .atom h)),
        (ih₂ hNC hβ).mpr (.focus hProj₂ (.imp .atom h))⟩
  | imp α β ih₁ ih₂ =>
    rw [supports_imp]
    have hα : α ∈ subformulas φ := subformulas_imp_left hχ
    have hβ : β ∈ subformulas φ := subformulas_imp_right hχ
    have hMP : (LPFormula.atom (flat (.imp α β))).imp
        ((LPFormula.atom (flat α)).imp (.atom (flat β))) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    have hIntro :
        ((LPFormula.atom (flat α)).imp (.atom (flat β))).imp (.atom (flat (.imp α β))) ∈
          C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    constructor
    · intro h
      apply OpDerives.focus hIntro; apply Focus.imp .atom; apply OpDerives.imp
      let D := C.extend (.atom (flat α)) (LPFormula.isClosed_atom _)
        ((LPFormula.isDefinite_atom _).mpr trivial)
      have hND : sandqvistBase flat φ ≤ D := hNC.trans (C.le_extend _ _ _)
      have hDα : OpDerives D.clauses (.atom (flat α)) := by
        refine .focus ?_ .atom
        simp only [D, Base.extend_clauses]
        exact Set.mem_insert _ _
      have hRes := (ih₂ hND hβ).mp (h D (C.le_extend _ _ _) ((ih₁ hND hα).mpr hDα))
      rwa [Base.extend_clauses] at hRes
    · intro h D hCD hDα
      have hND : sandqvistBase flat φ ≤ D := hNC.trans hCD
      exact (ih₂ hND hβ).mpr (.focus ((Base.le_def.mp hCD) hMP)
        (.imp (.imp .atom ((ih₁ hND hα).mp hDα))
          (opDerives_mono_finite (Base.le_def.mp hCD) D.finite h)))
  | or α β ih₁ ih₂ =>
    rw [supports_or]
    have hα : α ∈ subformulas φ := subformulas_or_left hχ
    have hβ : β ∈ subformulas φ := subformulas_or_right hχ
    have hInl : (LPFormula.atom (flat α)).imp (.atom (flat (.or α β))) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    have hInr : (LPFormula.atom (flat β)).imp (.atom (flat (.or α β))) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    have hElim : LPFormula.all ((LPFormula.atom (flat (.or α β))).imp
        (((LPFormula.atom (flat α)).imp (.bvar 0)).imp
          (((LPFormula.atom (flat β)).imp (.bvar 0)).imp (.bvar 0)))) ∈ C.clauses :=
      mem_sandqvistBase_of_mem hNC hχ (by simp [sandqvistFinset])
    constructor
    · intro h
      refine h C le_rfl (flat (.or α β)) ?_ ?_
      · exact fun D hCD hDα ↦
          .focus ((Base.le_def.mp hCD) hInl) (.imp .atom ((ih₁ (hNC.trans hCD) hα).mp hDα))
      · exact fun D hCD hDβ ↦
          .focus ((Base.le_def.mp hCD) hInr) (.imp .atom ((ih₂ (hNC.trans hCD) hβ).mp hDβ))
    · intro h D hCD p hp₁ hp₂
      have hND : sandqvistBase flat φ ≤ D := hNC.trans hCD
      have hDαp : OpDerives D.clauses ((LPFormula.atom (flat α)).imp (.atom p)) := by
        apply OpDerives.imp
        let E := D.extend (.atom (flat α)) (LPFormula.isClosed_atom _)
          ((LPFormula.isDefinite_atom _).mpr trivial)
        have hEα : OpDerives E.clauses (.atom (flat α)) := by
          refine .focus ?_ .atom
          simp only [E, Base.extend_clauses]
          exact Set.mem_insert _ _
        have hRes :=
          hp₁ E (D.le_extend _ _ _) ((ih₁ (hND.trans (D.le_extend _ _ _)) hα).mpr hEα)
        rwa [Base.extend_clauses] at hRes
      have hDβp : OpDerives D.clauses ((LPFormula.atom (flat β)).imp (.atom p)) := by
        apply OpDerives.imp
        let E := D.extend (.atom (flat β)) (LPFormula.isClosed_atom _)
          ((LPFormula.isDefinite_atom _).mpr trivial)
        have hEβ : OpDerives E.clauses (.atom (flat β)) := by
          refine .focus ?_ .atom
          simp only [E, Base.extend_clauses]
          exact Set.mem_insert _ _
        have hRes :=
          hp₂ E (D.le_extend _ _ _) ((ih₂ (hND.trans (D.le_extend _ _ _)) hβ).mpr hEβ)
        rwa [Base.extend_clauses] at hRes
      refine .focus ((Base.le_def.mp hCD) hElim) (.all (b := p) ?_)
      simpa using Focus.imp (.imp (.imp .atom hDβp) hDαp)
        (opDerives_mono_finite (Base.le_def.mp hCD) D.finite h)

/-- Sandqvist's semantic bridge `(†)` phrased via `SearchDerives` (`support-is-search.tex`,
Section 3, `thm:Sandqvist`, lines 1082–1086): in every extension `C` of `sandqvistBase flat φ`, a
subformula `χ` of `φ` is supported in `C` iff `C.clauses ⊢_O flat χ`. -/
theorem sandqvist_bridge_search [Infinite At] (flat : IntFormula At → At)
    (hvar : ∀ p : At, flat (.var p) = p) (φ : IntFormula At) {C : Base At}
    (hNC : sandqvistBase flat φ ≤ C) {χ : IntFormula At} (hχ : χ ∈ subformulas φ) :
    Supports C χ ↔ SearchDerives C.clauses (.atom (flat χ)) := by
  rw [sandqvist_bridge flat hvar φ hNC hχ, searchDerives_iff_opDerives]

end Subformulas

section Extraction

/-- Quantifier-free translation from `LPFormula At` to `IntFormula At` via `unflat`. -/
def tr (unflat : At → IntFormula At) : LPFormula At → IntFormula At
  | .atom a => unflat a
  | .bvar _ => .bot
  | .imp φ ψ => (tr unflat φ).imp (tr unflat ψ)
  | .and φ ψ => (tr unflat φ).and (tr unflat ψ)
  | .or φ ψ => (tr unflat φ).or (tr unflat ψ)
  | .all _ => .bot

/-- Translating an atom applies `unflat`. -/
@[simp] theorem tr_atom (unflat : At → IntFormula At) (a : At) :
    tr unflat (.atom a) = unflat a := by rfl

/-- Translating a bound variable returns `⊥`. -/
@[simp] theorem tr_bvar (unflat : At → IntFormula At) (n : ℕ) :
    tr unflat (.bvar n) = .bot := by rfl

/-- Translating an implication commutes with `IntFormula.imp`. -/
@[simp] theorem tr_imp (unflat : At → IntFormula At) (φ ψ : LPFormula At) :
    tr unflat (.imp φ ψ) = (tr unflat φ).imp (tr unflat ψ) := by rfl

/-- Translating a conjunction commutes with `IntFormula.and`. -/
@[simp] theorem tr_and (unflat : At → IntFormula At) (φ ψ : LPFormula At) :
    tr unflat (.and φ ψ) = (tr unflat φ).and (tr unflat ψ) := by rfl

/-- Translating a disjunction commutes with `IntFormula.or`. -/
@[simp] theorem tr_or (unflat : At → IntFormula At) (φ ψ : LPFormula At) :
    tr unflat (.or φ ψ) = (tr unflat φ).or (tr unflat ψ) := by rfl

/-- Translating a universal quantifier returns `⊥`. -/
@[simp] theorem tr_all (unflat : At → IntFormula At) (body : LPFormula At) :
    tr unflat (.all body) = .bot := by rfl

/-- A clause `D` is sound relative to `Γ` and `unflat` if it is quantifier-free and `tr`-provable
from `Γ`, or universally quantified over a quantifier-free body whose atomic instances are. -/
def SoundClause (unflat : At → IntFormula At) (Γ : Set (IntFormula At)) (D : LPFormula At) :
    Prop :=
  (D.IsQuantifierFree ∧ IntProvable Γ (tr unflat D)) ∨
    (∃ body : LPFormula At,
      D = .all body ∧ body.IsQuantifierFree ∧
        ∀ b : At, IntProvable Γ (tr unflat (body.openAtom b)))

/-- Definitional unfolding of `SoundClause`. -/
theorem soundClause_def (unflat : At → IntFormula At) (Γ : Set (IntFormula At))
    (D : LPFormula At) :
    SoundClause unflat Γ D =
      ((D.IsQuantifierFree ∧ IntProvable Γ (tr unflat D)) ∨
        (∃ body : LPFormula At,
          D = .all body ∧ body.IsQuantifierFree ∧
            ∀ b : At, IntProvable Γ (tr unflat (body.openAtom b)))) := by rfl

private theorem soundClause_mono {unflat : At → IntFormula At} {Γ Δ : Set (IntFormula At)}
    (hsub : Γ ⊆ Δ) {D : LPFormula At} (h : SoundClause unflat Γ D) :
    SoundClause unflat Δ D := by
  rcases h with ⟨hqf, hder⟩ | ⟨body, rfl, hqf, hinst⟩
  · exact Or.inl ⟨hqf, hder.mono hsub⟩
  · exact Or.inr ⟨body, rfl, hqf, fun b ↦ (hinst b).mono hsub⟩

/-- Sandqvist's syntactic extraction lemma `(††)` (`support-is-search.tex`, Section 3,
`thm:Sandqvist`, lines 1087–1091): any quantifier-free goal derived from clauses satisfying
`SoundClause unflat Γ` translates to an intuitionistically provable formula. -/
theorem sandqvist_extract (unflat : At → IntFormula At) {Γ : Set (IntFormula At)}
    {P : Set (LPFormula At)} {G : LPFormula At} (hP : ∀ D ∈ P, SoundClause unflat Γ D)
    (hG : G.IsQuantifierFree) (hder : OpDerives P G) :
    IntProvable Γ (tr unflat G) := by
  refine @OpDerives.rec At
    (fun P G _ ↦ ∀ Γ, (∀ D ∈ P, SoundClause unflat Γ D) →
      G.IsQuantifierFree → IntProvable Γ (tr unflat G))
    (fun P D a _ ↦ ∀ Γ, (∀ E ∈ P, SoundClause unflat Γ E) →
      SoundClause unflat Γ D → IntProvable Γ (unflat a))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ P G hder Γ hP hG
  · intro _ D _ hD _ ih Γ hP _; exact ih Γ hP (hP D hD)
  · intro _ _ _ _ _ ih₁ ih₂ Γ hP hqf
    exact IntProvable.and_intro (ih₁ Γ hP hqf.1) (ih₂ Γ hP hqf.2)
  · intro _ _ _ _ ih₁ Γ hP hqf; exact .mp (.axD1 _ _) (ih₁ Γ hP hqf.1)
  · intro _ _ _ _ ih₂ Γ hP hqf; exact .mp (.axD2 _ _) (ih₂ Γ hP hqf.2)
  · intro _ D _ _ ih₁ Γ hP hqf
    rw [tr_imp, ← IntProvable.insert_iff]
    refine ih₁ (insert (tr unflat D) Γ) (fun E hE ↦ ?_) hqf.2
    rcases Set.mem_insert_iff.mp hE with rfl | hEP
    · exact Or.inl ⟨hqf.1, .hyp (Set.mem_insert _ _)⟩
    · exact soundClause_mono (Set.subset_insert _ _) (hP E hEP)
  · intro _ _ _ _ _ _ _ _ _ hqf; exact hqf.elim
  · intro _ _ Γ _ hD
    rcases hD with ⟨_, hprov⟩ | ⟨_, heq, _⟩
    · exact hprov
    · cases heq
  · intro _ _ _ _ _ ih Γ hP hD
    rcases hD with ⟨hqf, hprov⟩ | ⟨_, heq, _⟩
    · exact ih Γ hP (Or.inl ⟨hqf.1, hprov.and_elim_left⟩)
    · cases heq
  · intro _ _ _ _ _ ih Γ hP hD
    rcases hD with ⟨hqf, hprov⟩ | ⟨_, heq, _⟩
    · exact ih Γ hP (Or.inl ⟨hqf.2, hprov.and_elim_right⟩)
    · cases heq
  · intro _ _ _ _ _ _ ihD ihG Γ hP hD
    rcases hD with ⟨hqf, hprov⟩ | ⟨_, heq, _⟩
    · exact ihD Γ hP (Or.inl ⟨hqf.2, .mp hprov (ihG Γ hP hqf.1)⟩)
    · cases heq
  · intro _ _ b _ _ ih Γ hP hD
    rcases hD with ⟨hqf, _⟩ | ⟨_, heq, hqf, hinst⟩
    · exact hqf.elim
    · cases heq; exact ih Γ hP (Or.inl ⟨LPFormula.isQuantifierFree_openAtom hqf, hinst b⟩)

/-- Sandqvist's syntactic extraction lemma `(††)` phrased via `SearchDerives`
(`support-is-search.tex`, Section 3, `thm:Sandqvist`, lines 1087–1091): any quantifier-free goal
derived by `SearchDerives P G` from clauses satisfying `SoundClause unflat Γ` translates to an
intuitionistically provable formula. -/
theorem sandqvist_extract_search (unflat : At → IntFormula At) {Γ : Set (IntFormula At)}
    {P : Set (LPFormula At)} {G : LPFormula At} (hP : ∀ D ∈ P, SoundClause unflat Γ D)
    (hG : G.IsQuantifierFree) (hder : SearchDerives P G) :
    IntProvable Γ (tr unflat G) :=
  sandqvist_extract unflat hP hG (searchDerives_iff_opDerives.mp hder)

private theorem intProvable_or_elim_curried {α β γ : IntFormula At} :
    IntProvable (∅ : Set (IntFormula At))
      ((α.or β).imp ((α.imp γ).imp ((β.imp γ).imp γ))) := by
  rw [← IntProvable.insert_iff, ← IntProvable.insert_iff, ← IntProvable.insert_iff]
  exact IntProvable.or_elim
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

private theorem soundClause_sandqvistFinset (flat : IntFormula At → At)
    (unflat : At → IntFormula At) :
    ∀ ψ : IntFormula At, (∀ χ ∈ subformulas ψ, unflat (flat χ) = χ) →
      ∀ D ∈ sandqvistFinset flat ψ, SoundClause unflat ∅ D := by
  classical
  intro ψ hψ D hD
  induction ψ with
  | var _ => simp [sandqvistFinset] at hD
  | bot =>
    simp only [sandqvistFinset, Finset.mem_singleton] at hD
    subst hD
    refine Or.inr ⟨.imp (.atom (flat .bot)) (.bvar 0), rfl, by simp, fun b ↦ ?_⟩
    simpa [hψ .bot (mem_subformulas_self .bot)] using IntProvable.axEFQ (unflat b)
  | and α β ih₁ ih₂ =>
    have hsub₁ : ∀ χ ∈ subformulas α, unflat (flat χ) = χ := fun χ hχ ↦ hψ χ (by simp [hχ])
    have hsub₂ : ∀ χ ∈ subformulas β, unflat (flat χ) = χ := fun χ hχ ↦ hψ χ (by simp [hχ])
    have hαβ : unflat (flat (.and α β)) = .and α β := hψ _ (mem_subformulas_self _)
    have hα : unflat (flat α) = α := hsub₁ _ (mem_subformulas_self _)
    have hβ : unflat (flat β) = β := hsub₂ _ (mem_subformulas_self _)
    simp only [sandqvistFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with ((rfl | rfl | rfl) | h₁) | h₂
    · exact Or.inl ⟨by simp, by simpa [hαβ, hα] using IntProvable.axC1 α β⟩
    · exact Or.inl ⟨by simp, by simpa [hαβ, hβ] using IntProvable.axC2 α β⟩
    · exact Or.inl ⟨by simp, by simpa [hαβ, hα, hβ] using IntProvable.axC3 α β⟩
    · exact ih₁ hsub₁ h₁
    · exact ih₂ hsub₂ h₂
  | or α β ih₁ ih₂ =>
    have hsub₁ : ∀ χ ∈ subformulas α, unflat (flat χ) = χ := fun χ hχ ↦ hψ χ (by simp [hχ])
    have hsub₂ : ∀ χ ∈ subformulas β, unflat (flat χ) = χ := fun χ hχ ↦ hψ χ (by simp [hχ])
    have hαβ : unflat (flat (.or α β)) = .or α β := hψ _ (mem_subformulas_self _)
    have hα : unflat (flat α) = α := hsub₁ _ (mem_subformulas_self _)
    have hβ : unflat (flat β) = β := hsub₂ _ (mem_subformulas_self _)
    simp only [sandqvistFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with ((rfl | rfl | rfl) | h₁) | h₂
    · exact Or.inl ⟨by simp, by simpa [hαβ, hα] using IntProvable.axD1 α β⟩
    · exact Or.inl ⟨by simp, by simpa [hαβ, hβ] using IntProvable.axD2 α β⟩
    · refine Or.inr ⟨_, rfl, by simp, fun b ↦ ?_⟩
      simpa [hαβ, hα, hβ] using
        intProvable_or_elim_curried (α := α) (β := β) (γ := unflat b)
    · exact ih₁ hsub₁ h₁
    · exact ih₂ hsub₂ h₂
  | imp α β ih₁ ih₂ =>
    have hsub₁ : ∀ χ ∈ subformulas α, unflat (flat χ) = χ := fun χ hχ ↦ hψ χ (by simp [hχ])
    have hsub₂ : ∀ χ ∈ subformulas β, unflat (flat χ) = χ := fun χ hχ ↦ hψ χ (by simp [hχ])
    have hαβ : unflat (flat (.imp α β)) = .imp α β := hψ _ (mem_subformulas_self _)
    have hα : unflat (flat α) = α := hsub₁ _ (mem_subformulas_self _)
    have hβ : unflat (flat β) = β := hsub₂ _ (mem_subformulas_self _)
    simp only [sandqvistFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with ((rfl | rfl) | h₁) | h₂
    · exact Or.inl ⟨by simp, by simpa [hαβ, hα, hβ] using IntProvable.imp_refl (α.imp β)⟩
    · exact Or.inl ⟨by simp, by simpa [hαβ, hα, hβ] using IntProvable.imp_refl (α.imp β)⟩
    · exact ih₁ hsub₁ h₁
    · exact ih₂ hsub₂ h₂

/-- Completeness of Sandqvist's base-extension semantics for intuitionistic propositional logic
(`support-is-search.tex`, Section 3, `thm:Sandqvist`, lines 1060–1100). -/
theorem intProvable_of_forall_supports [Infinite At] {φ : IntFormula At}
    (h : ∀ B : Base At, Supports B φ) : IntProvable (∅ : Set (IntFormula At)) φ := by
  obtain ⟨flat, unflat, hvar, hunflat⟩ := exists_flattening φ
  let N := sandqvistBase flat φ
  have hNder : OpDerives N.clauses (.atom (flat φ)) :=
    (sandqvist_bridge flat hvar φ (le_refl N) (mem_subformulas_self φ)).mp (h N)
  have hSound : ∀ D ∈ N.clauses, SoundClause unflat ∅ D := fun D hD ↦
    soundClause_sandqvistFinset flat unflat φ hunflat D
      (Finset.mem_coe.mp (sandqvistBase_clauses flat φ ▸ hD))
  have hExt := sandqvist_extract unflat hSound (by simp) hNder
  rwa [tr_atom, hunflat φ (mem_subformulas_self φ)] at hExt

/-- Sandqvist's global soundness and completeness theorem (`support-is-search.tex`, Section 3,
`thm:Sandqvist`, lines 1060–1068). -/
theorem sandqvist_soundness_completeness [Infinite At] (φ : IntFormula At) :
    IntProvable (∅ : Set (IntFormula At)) φ ↔ ∀ B : Base At, Supports B φ :=
  ⟨fun h B ↦ (supportsCtx_empty_iff B φ).mp (supportsCtx_of_intProvable h B),
    intProvable_of_forall_supports⟩

/-- Sandqvist's flattening base construction witnessing both the semantic bridge `(†)`
and the simulation equivalence `(††)` (`support-is-search.tex`, Section 3, `thm:Sandqvist`,
lines 1080–1092). -/
theorem sandqvist_base_iff_intProvable [Infinite At] (φ : IntFormula At) :
    ∃ flat : IntFormula At → At,
      (∀ p : At, flat (.var p) = p) ∧
      (∀ {C : Base At}, sandqvistBase flat φ ≤ C →
        ∀ {χ : IntFormula At}, χ ∈ subformulas φ →
          (Supports C χ ↔ OpDerives C.clauses (.atom (flat χ)))) ∧
      (OpDerives (sandqvistBase flat φ).clauses (.atom (flat φ)) ↔
        IntProvable (∅ : Set (IntFormula At)) φ) := by
  obtain ⟨flat, unflat, hvar, hunflat⟩ := exists_flattening φ
  refine ⟨flat, hvar, fun {_} hNC {_} hχ ↦ sandqvist_bridge flat hvar φ hNC hχ, ?_⟩
  constructor
  · intro hNder
    have hSound : ∀ D ∈ (sandqvistBase flat φ).clauses, SoundClause unflat ∅ D := fun D hD ↦
      soundClause_sandqvistFinset flat unflat φ hunflat D
        (Finset.mem_coe.mp (sandqvistBase_clauses flat φ ▸ hD))
    have hExt := sandqvist_extract unflat hSound (by simp) hNder
    rwa [tr_atom, hunflat φ (mem_subformulas_self φ)] at hExt
  · intro hProv
    have hSup : Supports (sandqvistBase flat φ) φ :=
      (supportsCtx_empty_iff (sandqvistBase flat φ) φ).mp
        (supportsCtx_of_intProvable hProv (sandqvistBase flat φ))
    exact (sandqvist_bridge flat hvar φ (le_refl _) (mem_subformulas_self φ)).mp hSup

/-- Sandqvist's flattening base construction phrased via `SearchDerives` (`⊢_O`), witnessing
both `(†)` and `(††)` (`support-is-search.tex`, Section 3, `thm:Sandqvist`, lines 1080–1092). -/
theorem sandqvist_base_search_iff_intProvable [Infinite At] (φ : IntFormula At) :
    ∃ flat : IntFormula At → At,
      (∀ p : At, flat (.var p) = p) ∧
      (∀ {C : Base At}, sandqvistBase flat φ ≤ C →
        ∀ {χ : IntFormula At}, χ ∈ subformulas φ →
          (Supports C χ ↔ SearchDerives C.clauses (.atom (flat χ)))) ∧
      (SearchDerives (sandqvistBase flat φ).clauses (.atom (flat φ)) ↔
        IntProvable (∅ : Set (IntFormula At)) φ) := by
  obtain ⟨flat, hvar, hbridge, hsim⟩ := sandqvist_base_iff_intProvable φ
  refine ⟨flat, hvar, fun {_} hNC {_} hχ ↦ ?_, ?_⟩
  · rw [hbridge hNC hχ, searchDerives_iff_opDerives]
  · rw [searchDerives_iff_opDerives, hsim]

end Extraction

end SandqvistCompleteness

end Papers.arxiv_2603_13018
