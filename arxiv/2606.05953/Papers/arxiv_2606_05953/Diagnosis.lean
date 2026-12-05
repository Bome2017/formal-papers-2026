module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joseph Vidal-Rosset,
"A Proof in Coq that Core Logic is not Paraconsistent", arXiv:2606.05953 (2026-07-17),
https://arxiv.org/abs/2606.05953. Original paper copyright (c) 2026 Joseph Vidal-Rosset,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_05953.Defs

/-!
# Diagnostic Comparison of Minimal, Core, and Intuitionistic Calculi

Proof-theoretic diagnosis comparing $\mathcal{F}_{\mathbf{M}}$, $\mathcal{F}_{\mathbb{C}}$,
and intuitionistic logic ($\mathbf{I}$): (1) subformula property in $\mathcal{F}_{\mathbf{M}}$
and non-grounding of $R\to_{\mathbb{C}}$; (2) equi-expressiveness of
$\mathbf{M} + R\to_{\mathbb{C}} + \mathrm{Cut}$ and $\mathbf{I} + \mathrm{Cut}$, Lewis-paradox
derivations, and subformula failure; (3) Tennant's restricted $\mathbb{C}ut$ loop and
underivability of Right Weakening on inconsistent contexts; (4) natural deduction equivalence
$\mathbf{M} + R\to_{\mathbb{C}} = \mathbf{I}$ and normalization failure for *ex falso quodlibet*.

## Source correspondence

* `core_logic_is_not_paraconsistent.tex`:
  `intCutDerivable_lewis_paradox`, `intCutDerivable_lewis_neg`, `MinimalNegRDerivable`,
  `minimalNegRDerivable_lewis_neg`.
* `core_logic_is_not_paraconsistent.tex`:
  `CoreDeriv.HasSubformulaProperty`, `CoreDeriv.hasSubformulaProperty_minimal`,
  `impRCore_not_grounding`, `CoreCutDeriv`, `IntCutDeriv`, `coreCutDerivable_iff_intCutDerivable`,
  `coreCutDerivable_claim1`, `no_subformula_coreCutDeriv_claim1`, `CoreRestrictedCutDeriv`,
  `coreRestrictedCut_loop_witness`, `not_coreRestrictedCutDerivable_claim1`, `NDMode`, `NDDeriv`,
  `nd_efq_of_minimalCore`, `ndDerivable_minimalCore_iff_intuitionistic`, `NDDeriv.IsNormal`,
  `not_exists_normal_ndDeriv_efq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05953

open CoreFormula (var)

universe u

private theorem cons_sub {α : Type u} {Γ Γ' : List (CoreFormula α)}
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') (ψ : CoreFormula α) : ∀ χ ∈ ψ :: Γ, χ ∈ ψ :: Γ' :=
  fun χ hχ ↦ List.mem_cons.mpr ((List.mem_cons.mp hχ).imp_right (hsub χ))

/-! ### Subformula Property in Minimal Fragment and Non-Grounding of $R\to_{\mathbb{C}}$ -/

namespace CoreDeriv
variable {α : Type u}

/-- A `CoreDeriv` tree satisfies the subformula property if every formula appearing in any of
its sequent nodes is a syntactic subformula of some formula in its endsequent `Γ ⊢ C`. -/
def HasSubformulaProperty {r : CoreReading} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : CoreDeriv r Γ C) : Prop :=
  ∀ χ ∈ d.allFormulas, ∃ ψ ∈ CoreFormula.sequentFormulas Γ C, χ.IsSubformula ψ

lemma hasSubformulaProperty_def {r : CoreReading} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : CoreDeriv r Γ C) : d.HasSubformulaProperty =
      ∀ χ ∈ d.allFormulas, ∃ ψ ∈ CoreFormula.sequentFormulas Γ C, χ.IsSubformula ψ := by rfl

@[simp, grind =] theorem hasSubformulaProperty_iff {r : CoreReading}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} {d : CoreDeriv r Γ C} :
    d.HasSubformulaProperty ↔
      ∀ χ ∈ d.allFormulas, ∃ ψ, (ψ ∈ Γ ∨ C = some ψ) ∧ χ.IsSubformula ψ := by
  simp only [HasSubformulaProperty, CoreFormula.mem_sequentFormulas_iff]

private theorem hasSubformulaProperty_of_eq_minimal {r : CoreReading}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (d : CoreDeriv r Γ C) (hr : r = .minimal) : d.HasSubformulaProperty := by
  induction d with
  | ax _ h => intro χ hχ; rw [allFormulas_ax] at hχ; exact ⟨χ, hχ, .refl χ⟩
  | negL φ h _ ih =>
    intro χ hχ; simp only [allFormulas_negL, Set.mem_union] at hχ
    rcases hχ with hχ | hχ
    · exact ⟨χ, hχ, .refl χ⟩
    · rcases ih hr χ hχ with ⟨ψ, hψ, hsub⟩
      simp only [CoreFormula.mem_sequentFormulas_iff, Option.some.injEq] at hψ
      rcases hψ with hψ | rfl
      · exact ⟨ψ, by simp [hψ], hsub⟩
      · exact ⟨φ.neg, by simp [h], hsub.neg_sub⟩
  | impR φ ψ _ ih =>
    intro χ hχ; simp only [allFormulas_impR, Set.mem_union] at hχ
    rcases hχ with hχ | hχ
    · exact ⟨χ, hχ, .refl χ⟩
    · rcases ih hr χ hχ with ⟨δ, hδ, hsub⟩
      simp only [CoreFormula.mem_sequentFormulas_iff, Option.some.injEq] at hδ
      rcases hδ with hδ | rfl
      · rcases List.mem_cons.mp hδ with heq | hδ
        · rw [heq] at hsub; exact ⟨φ.impl ψ, by simp, hsub.impl_left ψ⟩
        · exact ⟨δ, by simp [hδ], hsub⟩
      · exact ⟨φ.impl ψ, by simp, hsub.impl_right φ⟩
  | impL φ ψ h _ _ ih₁ ih₂ =>
    intro χ hχ; simp only [allFormulas_impL, Set.mem_union] at hχ
    rcases hχ with (hχ | hχ) | hχ
    · exact ⟨χ, hχ, .refl χ⟩
    · rcases ih₁ hr χ hχ with ⟨δ, hδ, hsub⟩
      simp only [CoreFormula.mem_sequentFormulas_iff, Option.some.injEq] at hδ
      rcases hδ with hδ | rfl
      · exact ⟨δ, by simp [hδ], hsub⟩
      · exact ⟨φ.impl ψ, by simp [h], hsub.impl_left ψ⟩
    · rcases ih₂ hr χ hχ with ⟨δ, hδ, hsub⟩
      simp only [CoreFormula.mem_sequentFormulas_iff] at hδ
      rcases hδ with hδ | hδ
      · rcases List.mem_cons.mp hδ with heq | hδ
        · rw [heq] at hsub; exact ⟨φ.impl ψ, by simp [h], hsub.impl_right φ⟩
        · exact ⟨δ, by simp [hδ], hsub⟩
      · exact ⟨δ, by simp [hδ], hsub⟩
  | impRCore _ _ _ => cases hr

/-- Every derivation in the minimal fragment satisfies the subformula property. -/
theorem hasSubformulaProperty_minimal {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (d : CoreDeriv .minimal Γ C) : d.HasSubformulaProperty :=
  hasSubformulaProperty_of_eq_minimal d rfl
end CoreDeriv

/-- The Core implication rule `impRCore` can introduce a succedent formula `var b` that occurs
nowhere in its premiss derivation tree. -/
theorem impRCore_not_grounding {α : Type u} {a b : α} (hab : a ≠ b) :
    ∃ (d₀ : CoreDeriv .core [var a, (var a).neg] none), var b ∉ d₀.allFormulas ∧
      ∃ d : CoreDeriv .core [(var a).neg] (some ((var a).impl (var b))),
        d = .impRCore (var a) (var b) d₀ := by
  let d₀ : CoreDeriv .core [var a, (var a).neg] none :=
    .negL (var a) (by simp) (.ax .core (by simp))
  refine ⟨d₀, ?_, .impRCore (var a) (var b) d₀, rfl⟩
  intro hmem
  simp only [d₀, CoreDeriv.allFormulas_negL, CoreDeriv.allFormulas_ax, Set.mem_union,
    CoreFormula.mem_sequentFormulas_iff, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((h | h) | h) | ((h | h) | h) <;> cases h <;> exact hab rfl

/-! ### Sequent Calculi with Cut: Core vs Intuitionistic and Subformula Failure -/

/-- Derivation trees for the Core fragment extended with unrestricted Cut. -/
inductive CoreCutDeriv {α : Type u} :
    List (CoreFormula α) → Option (CoreFormula α) → Type u
  /-- Identity rule: derives `Γ ⊢ φ` whenever `φ ∈ Γ`. -/
  | ax {Γ} {φ : CoreFormula α} (h : φ ∈ Γ) : CoreCutDeriv Γ (some φ)
  /-- Left negation rule: from `¬φ ∈ Γ` and `Γ ⊢ φ`, derives `Γ ⊢`. -/
  | negL {Γ} (φ : CoreFormula α) (h : φ.neg ∈ Γ) :
      CoreCutDeriv Γ (some φ) → CoreCutDeriv Γ none
  /-- Right implication rule: from `φ :: Γ ⊢ ψ`, derives `Γ ⊢ φ → ψ`. -/
  | impR {Γ} (φ ψ : CoreFormula α) :
      CoreCutDeriv (φ :: Γ) (some ψ) → CoreCutDeriv Γ (some (φ.impl ψ))
  /-- Left implication rule: from `φ → ψ ∈ Γ`, `Γ ⊢ φ`, and `ψ :: Γ ⊢ C`, derives `Γ ⊢ C`. -/
  | impL {Γ} (φ ψ : CoreFormula α) {C} (h : φ.impl ψ ∈ Γ) :
      CoreCutDeriv Γ (some φ) → CoreCutDeriv (ψ :: Γ) C → CoreCutDeriv Γ C
  /-- Core right implication rule: from `φ :: Γ ⊢`, derives `Γ ⊢ φ → ψ`. -/
  | impRCore {Γ} (φ ψ : CoreFormula α) :
      CoreCutDeriv (φ :: Γ) none → CoreCutDeriv Γ (some (φ.impl ψ))
  /-- Unrestricted Cut rule: from `Γ ⊢ φ` and `φ :: Γ ⊢ C`, derives `Γ ⊢ C`. -/
  | cut {Γ} (φ : CoreFormula α) {C} :
      CoreCutDeriv Γ (some φ) → CoreCutDeriv (φ :: Γ) C → CoreCutDeriv Γ C

/-- Sequent provability predicate in the Core fragment extended with Cut. -/
def CoreCutDerivable {α : Type u} (Γ : List (CoreFormula α))
    (C : Option (CoreFormula α)) : Prop := Nonempty (CoreCutDeriv Γ C)

lemma coreCutDerivable_def {α : Type u} (Γ : List (CoreFormula α))
    (C : Option (CoreFormula α)) : CoreCutDerivable Γ C = Nonempty (CoreCutDeriv Γ C) := by rfl

@[simp, grind =] theorem coreCutDerivable_iff {α : Type u} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} : CoreCutDerivable Γ C ↔ Nonempty (CoreCutDeriv Γ C) := Iff.rfl

namespace CoreCutDeriv
variable {α : Type u}

/-- Any `CoreCutDeriv` tree witnesses `CoreCutDerivable`. -/
theorem toCoreCutDerivable {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (d : CoreCutDeriv Γ C) : CoreCutDerivable Γ C := ⟨d⟩

/-- Rebuilds a `CoreCutDeriv` tree in any larger assumption list `Γ'`. -/
def mono {Γ Γ' : List (CoreFormula α)} {C : Option (CoreFormula α)} (d : CoreCutDeriv Γ C)
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') : CoreCutDeriv Γ' C :=
  match d with
  | .ax h => .ax (hsub _ h)
  | .negL φ h d₀ => .negL φ (hsub _ h) (d₀.mono hsub)
  | .impR φ ψ d₀ => .impR φ ψ (d₀.mono (cons_sub hsub φ))
  | .impL φ ψ h d₁ d₂ => .impL φ ψ (hsub _ h) (d₁.mono hsub) (d₂.mono (cons_sub hsub ψ))
  | .impRCore φ ψ d₀ => .impRCore φ ψ (d₀.mono (cons_sub hsub φ))
  | .cut φ d₁ d₂ => .cut φ (d₁.mono hsub) (d₂.mono (cons_sub hsub φ))

/-- Embeds any `CoreDeriv` tree into `CoreCutDeriv`. -/
def ofCoreDeriv {r : CoreReading} {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} :
    CoreDeriv r Γ C → CoreCutDeriv Γ C
  | .ax _ h => .ax h
  | .negL φ h d₀ => .negL φ h (ofCoreDeriv d₀)
  | .impR φ ψ d₀ => .impR φ ψ (ofCoreDeriv d₀)
  | .impL φ ψ h d₁ d₂ => .impL φ ψ h (ofCoreDeriv d₁) (ofCoreDeriv d₂)
  | .impRCore φ ψ d₀ => .impRCore φ ψ (ofCoreDeriv d₀)

/-- Set of all formulas occurring in any sequent node of a `CoreCutDeriv` tree. -/
def allFormulas {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} :
    CoreCutDeriv Γ C → Set (CoreFormula α)
  | .ax (Γ := Γ) (φ := φ) _ => CoreFormula.sequentFormulas Γ (some φ)
  | .negL (Γ := Γ) _ _ d => CoreFormula.sequentFormulas Γ none ∪ d.allFormulas
  | .impR (Γ := Γ) φ ψ d => CoreFormula.sequentFormulas Γ (some (φ.impl ψ)) ∪ d.allFormulas
  | .impL (Γ := Γ) (C := C) _ _ _ d₁ d₂ =>
      CoreFormula.sequentFormulas Γ C ∪ d₁.allFormulas ∪ d₂.allFormulas
  | .impRCore (Γ := Γ) φ ψ d => CoreFormula.sequentFormulas Γ (some (φ.impl ψ)) ∪ d.allFormulas
  | .cut (Γ := Γ) (C := C) _ d₁ d₂ =>
      CoreFormula.sequentFormulas Γ C ∪ d₁.allFormulas ∪ d₂.allFormulas

section AllF
variable {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}

@[simp, grind =] theorem allFormulas_ax {φ : CoreFormula α} (h : φ ∈ Γ) :
    (CoreCutDeriv.ax h).allFormulas = CoreFormula.sequentFormulas Γ (some φ) := by rfl
@[simp, grind =] theorem allFormulas_negL (φ : CoreFormula α) (h : φ.neg ∈ Γ)
    (d : CoreCutDeriv Γ (some φ)) : (CoreCutDeriv.negL φ h d).allFormulas =
      CoreFormula.sequentFormulas Γ none ∪ d.allFormulas := by rfl
@[simp, grind =] theorem allFormulas_impR (φ ψ : CoreFormula α)
    (d : CoreCutDeriv (φ :: Γ) (some ψ)) : (CoreCutDeriv.impR φ ψ d).allFormulas =
      CoreFormula.sequentFormulas Γ (some (φ.impl ψ)) ∪ d.allFormulas := by rfl
@[simp, grind =] theorem allFormulas_impL (φ ψ : CoreFormula α) (h : φ.impl ψ ∈ Γ)
    (d₁ : CoreCutDeriv Γ (some φ)) (d₂ : CoreCutDeriv (ψ :: Γ) C) :
    (CoreCutDeriv.impL φ ψ h d₁ d₂).allFormulas =
      CoreFormula.sequentFormulas Γ C ∪ d₁.allFormulas ∪ d₂.allFormulas := by rfl
@[simp, grind =] theorem allFormulas_impRCore (φ ψ : CoreFormula α)
    (d : CoreCutDeriv (φ :: Γ) none) : (CoreCutDeriv.impRCore φ ψ d).allFormulas =
      CoreFormula.sequentFormulas Γ (some (φ.impl ψ)) ∪ d.allFormulas := by rfl
@[simp, grind =] theorem allFormulas_cut (φ : CoreFormula α) (d₁ : CoreCutDeriv Γ (some φ))
    (d₂ : CoreCutDeriv (φ :: Γ) C) : (CoreCutDeriv.cut φ d₁ d₂).allFormulas =
      CoreFormula.sequentFormulas Γ C ∪ d₁.allFormulas ∪ d₂.allFormulas := by rfl

end AllF

/-- Every formula in the endsequent `Γ ⊢ C` belongs to `d.allFormulas`. -/
theorem sequentFormulas_subset_allFormulas {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (d : CoreCutDeriv Γ C) :
    CoreFormula.sequentFormulas Γ C ⊆ d.allFormulas := by
  cases d with
  | ax _ => exact Set.Subset.rfl
  | negL _ _ _ | impR _ _ _ | impRCore _ _ _ => exact Set.subset_union_left
  | impL _ _ _ _ _ | cut _ _ _ => exact Set.subset_union_left.trans Set.subset_union_left

/-- A `CoreCutDeriv` tree satisfies the subformula property if every formula in `d.allFormulas`
is a syntactic subformula of some formula in its endsequent `Γ ⊢ C`. -/
def HasSubformulaProperty {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (d : CoreCutDeriv Γ C) : Prop :=
  ∀ χ ∈ d.allFormulas, ∃ ψ ∈ CoreFormula.sequentFormulas Γ C, χ.IsSubformula ψ

lemma hasSubformulaProperty_def {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (d : CoreCutDeriv Γ C) : d.HasSubformulaProperty =
      ∀ χ ∈ d.allFormulas, ∃ ψ ∈ CoreFormula.sequentFormulas Γ C, χ.IsSubformula ψ := by rfl

@[simp, grind =] theorem hasSubformulaProperty_iff {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} {d : CoreCutDeriv Γ C} : d.HasSubformulaProperty ↔
      ∀ χ ∈ d.allFormulas, ∃ ψ, (ψ ∈ Γ ∨ C = some ψ) ∧ χ.IsSubformula ψ := by
  simp only [HasSubformulaProperty, CoreFormula.mem_sequentFormulas_iff]

end CoreCutDeriv

/-- Context monotonicity for `CoreCutDerivable`. -/
theorem CoreCutDerivable.mono {α : Type u} {Γ Γ' : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd : CoreCutDerivable Γ C) (hsub : ∀ φ ∈ Γ, φ ∈ Γ') :
    CoreCutDerivable Γ' C := let ⟨d⟩ := hd; ⟨d.mono hsub⟩

/-- Embeds `CoreDerivable` into `CoreCutDerivable`. -/
theorem CoreDerivable.toCoreCutDerivable {α : Type u} {r : CoreReading}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} (hd : CoreDerivable r Γ C) :
    CoreCutDerivable Γ C :=
  let ⟨d⟩ := coreDerivable_iff_nonempty_coreDeriv.mp hd; ⟨CoreCutDeriv.ofCoreDeriv d⟩

/-- Derivation trees for intuitionistic sequent calculus with Cut, replacing `impRCore` by
Right Weakening / *ex falso quodlibet* (`efq`). -/
inductive IntCutDeriv {α : Type u} :
    List (CoreFormula α) → Option (CoreFormula α) → Type u
  /-- Identity rule: derives `Γ ⊢ φ` whenever `φ ∈ Γ`. -/
  | ax {Γ} {φ : CoreFormula α} (h : φ ∈ Γ) : IntCutDeriv Γ (some φ)
  /-- Left negation rule: from `¬φ ∈ Γ` and `Γ ⊢ φ`, derives `Γ ⊢`. -/
  | negL {Γ} (φ : CoreFormula α) (h : φ.neg ∈ Γ) :
      IntCutDeriv Γ (some φ) → IntCutDeriv Γ none
  /-- Right implication rule: from `φ :: Γ ⊢ ψ`, derives `Γ ⊢ φ → ψ`. -/
  | impR {Γ} (φ ψ : CoreFormula α) :
      IntCutDeriv (φ :: Γ) (some ψ) → IntCutDeriv Γ (some (φ.impl ψ))
  /-- Left implication rule: from `φ → ψ ∈ Γ`, `Γ ⊢ φ`, and `ψ :: Γ ⊢ C`, derives `Γ ⊢ C`. -/
  | impL {Γ} (φ ψ : CoreFormula α) {C} (h : φ.impl ψ ∈ Γ) :
      IntCutDeriv Γ (some φ) → IntCutDeriv (ψ :: Γ) C → IntCutDeriv Γ C
  /-- Right weakening / *ex falso quodlibet*: from `Γ ⊢`, derives `Γ ⊢ ψ`. -/
  | efq {Γ} (ψ : CoreFormula α) : IntCutDeriv Γ none → IntCutDeriv Γ (some ψ)
  /-- Unrestricted Cut rule: from `Γ ⊢ φ` and `φ :: Γ ⊢ C`, derives `Γ ⊢ C`. -/
  | cut {Γ} (φ : CoreFormula α) {C} :
      IntCutDeriv Γ (some φ) → IntCutDeriv (φ :: Γ) C → IntCutDeriv Γ C

/-- Sequent provability predicate in the intuitionistic sequent calculus with Cut. -/
def IntCutDerivable {α : Type u} (Γ : List (CoreFormula α))
    (C : Option (CoreFormula α)) : Prop := Nonempty (IntCutDeriv Γ C)

lemma intCutDerivable_def {α : Type u} (Γ : List (CoreFormula α)) (C : Option (CoreFormula α)) :
    IntCutDerivable Γ C = Nonempty (IntCutDeriv Γ C) := by rfl

@[simp, grind =] theorem intCutDerivable_iff {α : Type u} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} : IntCutDerivable Γ C ↔ Nonempty (IntCutDeriv Γ C) := Iff.rfl

namespace IntCutDeriv
variable {α : Type u}

/-- Any `IntCutDeriv` tree witnesses `IntCutDerivable`. -/
theorem toIntCutDerivable {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (d : IntCutDeriv Γ C) : IntCutDerivable Γ C := ⟨d⟩

/-- Rebuilds an `IntCutDeriv` tree in any larger assumption list `Γ'`. -/
def mono {Γ Γ' : List (CoreFormula α)} {C : Option (CoreFormula α)} (d : IntCutDeriv Γ C)
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') : IntCutDeriv Γ' C :=
  match d with
  | .ax h => .ax (hsub _ h)
  | .negL φ h d₀ => .negL φ (hsub _ h) (d₀.mono hsub)
  | .impR φ ψ d₀ => .impR φ ψ (d₀.mono (cons_sub hsub φ))
  | .impL φ ψ h d₁ d₂ => .impL φ ψ (hsub _ h) (d₁.mono hsub) (d₂.mono (cons_sub hsub ψ))
  | .efq ψ d₀ => .efq ψ (d₀.mono hsub)
  | .cut φ d₁ d₂ => .cut φ (d₁.mono hsub) (d₂.mono (cons_sub hsub φ))
end IntCutDeriv

/-- Context monotonicity for `IntCutDerivable`. -/
theorem IntCutDerivable.mono {α : Type u} {Γ Γ' : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd : IntCutDerivable Γ C) (hsub : ∀ φ ∈ Γ, φ ∈ Γ') :
    IntCutDerivable Γ' C := let ⟨d⟩ := hd; ⟨d.mono hsub⟩

/-- Translates `CoreCutDeriv` into `IntCutDeriv` via `efq` and `impR`. -/
def CoreCutDeriv.toIntCutDeriv {α : Type u} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} : CoreCutDeriv Γ C → IntCutDeriv Γ C
  | .ax h => .ax h
  | .negL φ h d₀ => .negL φ h d₀.toIntCutDeriv
  | .impR φ ψ d₀ => .impR φ ψ d₀.toIntCutDeriv
  | .impL φ ψ h d₁ d₂ => .impL φ ψ h d₁.toIntCutDeriv d₂.toIntCutDeriv
  | .impRCore φ ψ d₀ => .impR φ ψ (.efq ψ d₀.toIntCutDeriv)
  | .cut φ d₁ d₂ => .cut φ d₁.toIntCutDeriv d₂.toIntCutDeriv

/-- Translates `IntCutDeriv` into `CoreCutDeriv` via `impRCore`, `impL`, and `cut` on `ψ → ψ`. -/
def IntCutDeriv.toCoreCutDeriv {α : Type u} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} : IntCutDeriv Γ C → CoreCutDeriv Γ C
  | .ax h => .ax h
  | .negL φ h d₀ => .negL φ h d₀.toCoreCutDeriv
  | .impR φ ψ d₀ => .impR φ ψ d₀.toCoreCutDeriv
  | .impL φ ψ h d₁ d₂ => .impL φ ψ h d₁.toCoreCutDeriv d₂.toCoreCutDeriv
  | .efq (Γ := Γ) ψ d₀ =>
    let idF := ψ.impl ψ
    let dLeft := .impRCore idF ψ (d₀.toCoreCutDeriv.mono fun _ hχ ↦ List.mem_cons_of_mem _ hχ)
    let dId : CoreCutDeriv (idF.impl ψ :: Γ) (some idF) := .impR ψ ψ (.ax List.mem_cons_self)
    .cut (idF.impl ψ) dLeft (.impL idF ψ List.mem_cons_self dId (.ax List.mem_cons_self))
  | .cut φ d₁ d₂ => .cut φ d₁.toCoreCutDeriv d₂.toCoreCutDeriv

/-- Equi-expressiveness between Core logic with Cut and intuitionistic logic with Cut. -/
theorem coreCutDerivable_iff_intCutDerivable {α : Type u} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} : CoreCutDerivable Γ C ↔ IntCutDerivable Γ C :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toIntCutDeriv⟩, fun ⟨d⟩ ↦ ⟨d.toCoreCutDeriv⟩⟩

/-- Derivability of the Lewis paradox sequent `[¬a, a] ⊢ b` in `CoreCutDeriv`. -/
theorem coreCutDerivable_claim1 {α : Type u} (a b : α) :
    CoreCutDerivable [(var a).neg, var a] (some (var b)) :=
  ⟨.cut ((var a).impl (var b))
    (.impRCore (var a) (var b) (.negL (var a) (by simp) (.ax (by simp))))
    (.impL (var a) (var b) (by simp) (.ax (by simp)) (.ax (by simp)))⟩

/-- Derivability of `[¬a, a] ⊢ b` in intuitionistic sequent calculus via `efq`. -/
theorem intCutDerivable_lewis_paradox {α : Type u} (a b : α) :
    IntCutDerivable [(var a).neg, var a] (some (var b)) :=
  ⟨.efq (var b) (.negL (var a) (by simp) (.ax (by simp)))⟩

/-- Derivability of `[¬a, a] ⊢ ¬b` in intuitionistic sequent calculus. -/
theorem intCutDerivable_lewis_neg {α : Type u} (a b : α) :
    IntCutDerivable [(var a).neg, var a] (some (var b).neg) :=
  ⟨.efq (var b).neg (.negL (var a) (by simp) (.ax (by simp)))⟩

private theorem isSubformula_mem_triple {α : Type u} {a b : α} {χ ψ : CoreFormula α}
    (hsub : χ.IsSubformula ψ) :
    (ψ = var a ∨ ψ = (var a).neg ∨ ψ = var b) →
      (χ = var a ∨ χ = (var a).neg ∨ χ = var b) := by
  rw [CoreFormula.isSubformula_iff] at hsub
  induction hsub using Relation.ReflTransGen.head_induction_on with
  | refl => exact id
  | @head x y hstep _ ih =>
    intro hψ; rcases ih hψ with rfl | rfl | rfl
    · simp only [CoreFormula.immediateSubformula_var] at hstep
    · simp only [CoreFormula.immediateSubformula_neg] at hstep; exact Or.inl hstep
    · simp only [CoreFormula.immediateSubformula_var] at hstep

private theorem coreCutDeriv_no_var_b_of_allFormulas {α : Type u} {a b : α} (hab : a ≠ b) :
    ∀ {Γ C} (d : CoreCutDeriv Γ C),
      (∀ χ ∈ d.allFormulas, χ = var a ∨ χ = (var a).neg ∨ χ = var b) →
      (∀ χ ∈ Γ, χ = var a ∨ χ = (var a).neg) → C ≠ some (var b) := by
  intro Γ C d hall hΓ hC
  induction d with
  | ax h =>
    rcases hΓ (var b) (Option.some.inj hC ▸ h) with h1 | h2
    · exact hab (CoreFormula.var.inj h1).symm
    · cases h2
  | negL _ _ _ => cases hC
  | impR _ _ _ | impRCore _ _ _ => cases Option.some.inj hC
  | impL φ ψ h _ _ => rcases hΓ (φ.impl ψ) h with h1 | h1 <;> cases h1
  | @cut _ φ _ d₁ d₂ ih₁ ih₂ =>
    have hφ_all : φ ∈ d₁.allFormulas :=
      d₁.sequentFormulas_subset_allFormulas (CoreFormula.mem_sequentFormulas_iff.mpr (Or.inr rfl))
    have hall₁ : ∀ χ ∈ d₁.allFormulas, χ = var a ∨ χ = (var a).neg ∨ χ = var b :=
      fun χ hχ ↦ hall χ (by simp only [CoreCutDeriv.allFormulas_cut, Set.mem_union]; tauto)
    have hall₂ : ∀ χ ∈ d₂.allFormulas, χ = var a ∨ χ = (var a).neg ∨ χ = var b :=
      fun χ hχ ↦ hall χ (by simp only [CoreCutDeriv.allFormulas_cut, Set.mem_union]; tauto)
    rcases hall₁ φ hφ_all with rfl | rfl | rfl
    · exact ih₂ hall₂ (fun χ hχ ↦ (List.mem_cons.mp hχ).elim Or.inl (hΓ χ)) hC
    · exact ih₂ hall₂ (fun χ hχ ↦ (List.mem_cons.mp hχ).elim Or.inr (hΓ χ)) hC
    · exact ih₁ hall₁ hΓ rfl

/-- No `CoreCutDeriv` tree deriving `[¬a, a] ⊢ b` (with `a ≠ b`) satisfies the subformula
property. -/
theorem no_subformula_coreCutDeriv_claim1 {α : Type u} {a b : α} (hab : a ≠ b)
    (d : CoreCutDeriv [(var a).neg, var a] (some (var b))) : ¬ d.HasSubformulaProperty := by
  intro hsub
  refine coreCutDeriv_no_var_b_of_allFormulas hab d (fun χ hχ ↦ ?_) (fun χ hχ ↦ ?_) rfl
  · rcases CoreCutDeriv.hasSubformulaProperty_iff.mp hsub χ hχ with ⟨ψ, hψ, hχψ⟩
    refine isSubformula_mem_triple hχψ ?_
    rcases hψ with hψ | hψ
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl <;> simp
    · cases Option.some.inj hψ; simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ; exact Or.symm hχ

/-- Minimal sequent provability extended with right negation `negR`. -/
inductive MinimalNegRDerivable {α : Type u} :
    List (CoreFormula α) → Option (CoreFormula α) → Prop
  /-- Identity rule: `Γ ⊢ φ` whenever `φ ∈ Γ`. -/
  | ax {Γ} {φ : CoreFormula α} (h : φ ∈ Γ) : MinimalNegRDerivable Γ (some φ)
  /-- Left negation rule: from `¬φ ∈ Γ` and `Γ ⊢ φ`, infer `Γ ⊢`. -/
  | negL {Γ} (φ : CoreFormula α) (h : φ.neg ∈ Γ) :
      MinimalNegRDerivable Γ (some φ) → MinimalNegRDerivable Γ none
  /-- Right implication rule: from `φ :: Γ ⊢ ψ`, infer `Γ ⊢ φ → ψ`. -/
  | impR {Γ} (φ ψ : CoreFormula α) :
      MinimalNegRDerivable (φ :: Γ) (some ψ) → MinimalNegRDerivable Γ (some (φ.impl ψ))
  /-- Left implication rule: from `φ → ψ ∈ Γ`, `Γ ⊢ φ`, and `ψ :: Γ ⊢ C`, infer `Γ ⊢ C`. -/
  | impL {Γ} (φ ψ : CoreFormula α) {C} (h : φ.impl ψ ∈ Γ) :
      MinimalNegRDerivable Γ (some φ) → MinimalNegRDerivable (ψ :: Γ) C → MinimalNegRDerivable Γ C
  /-- Right negation rule: from `ψ :: Γ ⊢`, infer `Γ ⊢ ¬ψ`. -/
  | negR {Γ} (ψ : CoreFormula α) :
      MinimalNegRDerivable (ψ :: Γ) none → MinimalNegRDerivable Γ (some ψ.neg)

/-- Context monotonicity (Left Weakening) for `MinimalNegRDerivable`. -/
theorem MinimalNegRDerivable.mono {α : Type u} {Γ Γ' : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd : MinimalNegRDerivable Γ C)
    (hsub : ∀ φ ∈ Γ, φ ∈ Γ') : MinimalNegRDerivable Γ' C := by
  induction hd generalizing Γ' with
  | ax h => exact .ax (hsub _ h)
  | negL φ h _ ih => exact .negL φ (hsub _ h) (ih hsub)
  | impR φ ψ _ ih => exact .impR φ ψ (ih (cons_sub hsub φ))
  | impL φ ψ h _ _ ih₁ ih₂ => exact .impL φ ψ (hsub _ h) (ih₁ hsub) (ih₂ (cons_sub hsub ψ))
  | negR ψ _ ih => exact .negR ψ (ih (cons_sub hsub ψ))

private theorem minimalNegRDerivable_of_eq_minimal {α : Type u} {r : CoreReading}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (hd : CoreDerivable r Γ C) (hr : r = .minimal) : MinimalNegRDerivable Γ C := by
  induction hd with
  | ax _ h => exact .ax h
  | negL φ h _ ih => exact .negL φ h (ih hr)
  | impR φ ψ _ ih => exact .impR φ ψ (ih hr)
  | impL φ ψ h _ _ ih₁ ih₂ => exact .impL φ ψ h (ih₁ hr) (ih₂ hr)
  | impRCore _ _ _ => cases hr

/-- Every sequent derivable in the minimal reading is derivable in `MinimalNegRDerivable`. -/
theorem MinimalNegRDerivable.ofCoreMinimal {α : Type u} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} (hd : CoreDerivable .minimal Γ C) :
    MinimalNegRDerivable Γ C := minimalNegRDerivable_of_eq_minimal hd rfl

/-- Derivation of `[¬a, a] ⊢ ¬b` in minimal logic via Left Weakening and right negation. -/
theorem minimalNegRDerivable_lewis_neg {α : Type u} (a b : α) :
    MinimalNegRDerivable [(var a).neg, var a] (some (var b).neg) :=
  .negR (var b) ((MinimalNegRDerivable.negL (var a) (by simp) (.ax (by simp))).mono
    fun _ hχ ↦ List.mem_cons_of_mem _ hχ)

/-! ### Tennant's Restricted $\mathbb{C}ut$ Loop and Underivability -/

/-- Derivation trees for the Core fragment extended with Tennant's restricted Cut: cutting on a
formula `φ` preserves `some ψ` only when `Γ` is Core-consistent, and otherwise contracts to
`none`. -/
inductive CoreRestrictedCutDeriv {α : Type u} :
    List (CoreFormula α) → Option (CoreFormula α) → Type u
  /-- Identity rule: derives `Γ ⊢ φ` whenever `φ ∈ Γ`. -/
  | ax {Γ} {φ : CoreFormula α} (h : φ ∈ Γ) : CoreRestrictedCutDeriv Γ (some φ)
  /-- Left negation rule: from `¬φ ∈ Γ` and `Γ ⊢ φ`, derives `Γ ⊢`. -/
  | negL {Γ} (φ : CoreFormula α) (h : φ.neg ∈ Γ) :
      CoreRestrictedCutDeriv Γ (some φ) → CoreRestrictedCutDeriv Γ none
  /-- Right implication rule: from `φ :: Γ ⊢ ψ`, derives `Γ ⊢ φ → ψ`. -/
  | impR {Γ} (φ ψ : CoreFormula α) :
      CoreRestrictedCutDeriv (φ :: Γ) (some ψ) → CoreRestrictedCutDeriv Γ (some (φ.impl ψ))
  /-- Left implication rule: from `φ → ψ ∈ Γ`, `Γ ⊢ φ`, and `ψ :: Γ ⊢ C`, derives `Γ ⊢ C`. -/
  | impL {Γ} (φ ψ : CoreFormula α) {C} (h : φ.impl ψ ∈ Γ) : CoreRestrictedCutDeriv Γ (some φ) →
      CoreRestrictedCutDeriv (ψ :: Γ) C → CoreRestrictedCutDeriv Γ C
  /-- Core right implication rule: from `φ :: Γ ⊢`, derives `Γ ⊢ φ → ψ`. -/
  | impRCore {Γ} (φ ψ : CoreFormula α) :
      CoreRestrictedCutDeriv (φ :: Γ) none → CoreRestrictedCutDeriv Γ (some (φ.impl ψ))
  /-- Consistent restricted Cut: cuts `Γ ⊢ φ` and `φ :: Γ ⊢ ψ` when `Γ` is `.core`-consistent. -/
  | cutConsistent {Γ} (φ ψ : CoreFormula α) (hcons : ¬ CoreDerivable .core Γ none) :
      CoreRestrictedCutDeriv Γ (some φ) → CoreRestrictedCutDeriv (φ :: Γ) (some ψ) →
      CoreRestrictedCutDeriv Γ (some ψ)
  /-- Inconsistent restricted Cut: cuts `Γ ⊢ φ` and `φ :: Γ ⊢ C` back to `Γ ⊢`. -/
  | cutInconsistent {Γ} (φ : CoreFormula α) {C} (hinc : CoreDerivable .core Γ none) :
      CoreRestrictedCutDeriv Γ (some φ) → CoreRestrictedCutDeriv (φ :: Γ) C →
      CoreRestrictedCutDeriv Γ none

/-- Embeds any `CoreDeriv .core` tree into `CoreRestrictedCutDeriv`. -/
def CoreRestrictedCutDeriv.ofCoreDeriv {α : Type u} {Γ : List (CoreFormula α)}
    {C : Option (CoreFormula α)} : CoreDeriv .core Γ C → CoreRestrictedCutDeriv Γ C
  | .ax _ h => .ax h
  | .negL φ h d₀ => .negL φ h (ofCoreDeriv d₀)
  | .impR φ ψ d₀ => .impR φ ψ (ofCoreDeriv d₀)
  | .impL φ ψ h d₁ d₂ => .impL φ ψ h (ofCoreDeriv d₁) (ofCoreDeriv d₂)
  | .impRCore φ ψ d₀ => .impRCore φ ψ (ofCoreDeriv d₀)

/-- Sequent provability predicate in the Core fragment with restricted Cut. -/
def CoreRestrictedCutDerivable {α : Type u} (Γ : List (CoreFormula α))
    (C : Option (CoreFormula α)) : Prop := Nonempty (CoreRestrictedCutDeriv Γ C)

lemma coreRestrictedCutDerivable_def {α : Type u} (Γ : List (CoreFormula α))
    (C : Option (CoreFormula α)) :
    CoreRestrictedCutDerivable Γ C = Nonempty (CoreRestrictedCutDeriv Γ C) := by rfl

@[simp, grind =] theorem coreRestrictedCutDerivable_iff {α : Type u}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)} :
    CoreRestrictedCutDerivable Γ C ↔ Nonempty (CoreRestrictedCutDeriv Γ C) := Iff.rfl

/-- Any `CoreRestrictedCutDeriv` tree witnesses `CoreRestrictedCutDerivable`. -/
theorem CoreRestrictedCutDeriv.toCoreRestrictedCutDerivable {α : Type u}
    {Γ : List (CoreFormula α)} {C : Option (CoreFormula α)}
    (d : CoreRestrictedCutDeriv Γ C) : CoreRestrictedCutDerivable Γ C := ⟨d⟩

/-- Tennant's restricted Cut fixed-point loop: cutting `[¬a] ⊢ a → b` (from `[a, ¬a] ⊢`)
against `[a → b, a] ⊢ b` returns the identical input sequent `[a, ¬a] ⊢`. -/
theorem coreRestrictedCut_loop_witness {α : Type u} (a b : α) :
    CoreDerivable .core [var a, (var a).neg] none ∧
    CoreDerivable .core [(var a).neg] (some ((var a).impl (var b))) ∧
    CoreDerivable .core [(var a).impl (var b), var a] (some (var b)) ∧
    ∃ (hinc : CoreDerivable .core [var a, (var a).neg] none)
      (d₁ : CoreRestrictedCutDeriv [var a, (var a).neg] (some ((var a).impl (var b))))
      (d₂ : CoreRestrictedCutDeriv
        (((var a).impl (var b)) :: [var a, (var a).neg]) (some (var b)))
      (d : CoreRestrictedCutDeriv [var a, (var a).neg] none),
      d = .cutInconsistent ((var a).impl (var b)) hinc d₁ d₂ := by
  let dIn : CoreDeriv .core [var a, (var a).neg] none :=
    .negL (var a) (by simp) (.ax .core (by simp))
  let dLeft : CoreDeriv .core [(var a).neg] (some ((var a).impl (var b))) :=
    .impRCore (var a) (var b) dIn
  let dRight : CoreDeriv .core [(var a).impl (var b), var a] (some (var b)) :=
    .impL (var a) (var b) (by simp) (.ax .core (by simp)) (.ax .core (by simp))
  refine ⟨dIn.toCoreDerivable, dLeft.toCoreDerivable, dRight.toCoreDerivable,
    ⟨dIn.toCoreDerivable,
      .ofCoreDeriv (dLeft.mono fun _ hχ ↦ List.mem_cons_of_mem _ hχ),
      .ofCoreDeriv (dRight.mono fun χ hχ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ ⊢
        rcases hχ with rfl | rfl <;> simp),
      _, rfl⟩⟩

/-- Restricted Cut blocks Right Weakening on inconsistent contexts: `[¬a, a] ⊢ b` is not
derivable in `CoreRestrictedCutDeriv` whenever `a ≠ b`. -/
theorem not_coreRestrictedCutDerivable_claim1 {α : Type u} {a b : α} (hab : a ≠ b) :
    ¬ CoreRestrictedCutDerivable [(var a).neg, var a] (some (var b)) := by
  rintro ⟨d⟩; cases d with
  | ax h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    (rcases h with h1 | h1 <;> cases h1); exact hab rfl
  | impL _ _ h _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h1 <;> cases h1
  | cutConsistent _ _ hcons _ _ =>
    exact hcons (.negL (var a) (by simp) (.ax .core (by simp)))

/-! ### Natural Deduction ($\mathbf{M} + R\to_{\mathbb{C}} = \mathbf{I}$) & Normalization -/

/-- Natural deduction system selector distinguishing minimal logic, minimal logic extended with
Core implication introduction, and intuitionistic logic. -/
inductive NDMode : Type
  /-- Minimal natural deduction with `ax`, `impIntro`, and `impElim`. -/
  | minimal : NDMode
  /-- Minimal natural deduction extended with Core implication introduction `impIntroCore`. -/
  | minimalCore : NDMode
  /-- Intuitionistic natural deduction extending minimal logic with `efq`. -/
  | intuitionistic : NDMode
  deriving DecidableEq, Inhabited

/-- Natural deduction derivation trees with distinguished absurdity atom `botAtom`. -/
inductive NDDeriv {α : Type u} :
    NDMode → α → List (CoreFormula α) → CoreFormula α → Type u
  /-- Assumption rule: derives `φ` from `Γ` whenever `φ ∈ Γ`. -/
  | ax {m} {botAtom : α} {Γ} {φ : CoreFormula α} (h : φ ∈ Γ) : NDDeriv m botAtom Γ φ
  /-- Implication introduction: from `φ :: Γ ⊢ ψ`, derives `Γ ⊢ φ → ψ`. -/
  | impIntro {m} {botAtom : α} {Γ} (φ ψ : CoreFormula α) :
      NDDeriv m botAtom (φ :: Γ) ψ → NDDeriv m botAtom Γ (φ.impl ψ)
  /-- Implication elimination: from `Γ ⊢ φ → ψ` and `Γ ⊢ φ`, derives `Γ ⊢ ψ`. -/
  | impElim {m} {botAtom : α} {Γ} {φ ψ : CoreFormula α} :
      NDDeriv m botAtom Γ (φ.impl ψ) → NDDeriv m botAtom Γ φ → NDDeriv m botAtom Γ ψ
  /-- Core implication introduction: in `.minimalCore`, from `φ :: Γ ⊢ botAtom`, derives
  `Γ ⊢ φ → ψ`. -/
  | impIntroCore {botAtom : α} {Γ} (φ ψ : CoreFormula α) :
      NDDeriv .minimalCore botAtom (φ :: Γ) (var botAtom) →
      NDDeriv .minimalCore botAtom Γ (φ.impl ψ)
  /-- Intuitionistic *ex falso quodlibet*: in `.intuitionistic`, from `Γ ⊢ botAtom`, derives
  `Γ ⊢ ψ`. -/
  | efq {botAtom : α} {Γ} (ψ : CoreFormula α) :
      NDDeriv .intuitionistic botAtom Γ (var botAtom) → NDDeriv .intuitionistic botAtom Γ ψ

/-- Provability predicate for natural deduction in mode `m` with absurdity atom `botAtom`. -/
def NDDerivable {α : Type u} (m : NDMode) (botAtom : α) (Γ : List (CoreFormula α))
    (φ : CoreFormula α) : Prop := Nonempty (NDDeriv m botAtom Γ φ)

lemma ndDerivable_def {α : Type u} (m : NDMode) (botAtom : α) (Γ : List (CoreFormula α))
    (φ : CoreFormula α) : NDDerivable m botAtom Γ φ = Nonempty (NDDeriv m botAtom Γ φ) := by rfl

@[simp, grind =] theorem ndDerivable_iff {α : Type u} {m : NDMode} {botAtom : α}
    {Γ : List (CoreFormula α)} {φ : CoreFormula α} :
    NDDerivable m botAtom Γ φ ↔ Nonempty (NDDeriv m botAtom Γ φ) := Iff.rfl

namespace NDDeriv
variable {α : Type u}

/-- Any `NDDeriv` tree witnesses `NDDerivable`. -/
theorem toNDDerivable {m : NDMode} {botAtom : α} {Γ : List (CoreFormula α)}
    {φ : CoreFormula α} (d : NDDeriv m botAtom Γ φ) : NDDerivable m botAtom Γ φ := ⟨d⟩

/-- Rebuilds an `NDDeriv` tree in any larger assumption list `Γ'`. -/
def mono {m : NDMode} {botAtom : α} {Γ Γ' : List (CoreFormula α)} {φ : CoreFormula α}
    (d : NDDeriv m botAtom Γ φ) (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') : NDDeriv m botAtom Γ' φ :=
  match d with
  | .ax h => .ax (hsub _ h)
  | .impIntro φ ψ d₀ => .impIntro φ ψ (d₀.mono (cons_sub hsub φ))
  | .impElim d₁ d₂ => .impElim (d₁.mono hsub) (d₂.mono hsub)
  | .impIntroCore φ ψ d₀ => .impIntroCore φ ψ (d₀.mono (cons_sub hsub φ))
  | .efq ψ d₀ => .efq ψ (d₀.mono hsub)

/-- Translates any `.minimalCore` deduction into `.intuitionistic`. -/
def toIntuitionistic {botAtom : α} {Γ : List (CoreFormula α)} {φ : CoreFormula α} :
    NDDeriv .minimalCore botAtom Γ φ → NDDeriv .intuitionistic botAtom Γ φ
  | .ax h => .ax h
  | .impIntro φ ψ d₀ => .impIntro φ ψ d₀.toIntuitionistic
  | .impElim d₁ d₂ => .impElim d₁.toIntuitionistic d₂.toIntuitionistic
  | .impIntroCore φ ψ d₀ => .impIntro φ ψ (.efq ψ d₀.toIntuitionistic)

/-- Translates any `.intuitionistic` deduction into `.minimalCore`. -/
def toMinimalCore {botAtom : α} {Γ : List (CoreFormula α)} {φ : CoreFormula α} :
    NDDeriv .intuitionistic botAtom Γ φ → NDDeriv .minimalCore botAtom Γ φ
  | .ax h => .ax h
  | .impIntro φ ψ d₀ => .impIntro φ ψ d₀.toMinimalCore
  | .impElim d₁ d₂ => .impElim d₁.toMinimalCore d₂.toMinimalCore
  | .efq ψ d₀ =>
    let dBot := d₀.toMinimalCore
    .impElim (.impIntroCore (var botAtom) ψ (dBot.mono fun _ hχ ↦ List.mem_cons_of_mem _ hχ))
      dBot

/-- Predicate identifying natural deduction trees whose root rule is an introduction rule. -/
def isIntro {m : NDMode} {botAtom : α} {Γ : List (CoreFormula α)} {φ : CoreFormula α} :
    NDDeriv m botAtom Γ φ → Prop
  | .ax _ | .impElim _ _ | .efq _ _ => False
  | .impIntro _ _ _ | .impIntroCore _ _ _ => True

lemma isIntro_def {m : NDMode} {botAtom : α} {Γ : List (CoreFormula α)} {φ : CoreFormula α}
    (d : NDDeriv m botAtom Γ φ) : d.isIntro = match d with
      | .ax _ | .impElim _ _ | .efq _ _ => False
      | .impIntro _ _ _ | .impIntroCore _ _ _ => True := by cases d <;> rfl

/-- Normality predicate for natural deduction trees: no major premiss of `impElim` is an
introduction, and all immediate subderivations are normal. -/
def IsNormal {m : NDMode} {botAtom : α} {Γ : List (CoreFormula α)} {φ : CoreFormula α} :
    NDDeriv m botAtom Γ φ → Prop
  | .ax _ => True
  | .impIntro _ _ d | .impIntroCore _ _ d | .efq _ d => d.IsNormal
  | .impElim d₁ d₂ => ¬ d₁.isIntro ∧ d₁.IsNormal ∧ d₂.IsNormal

lemma isNormal_def {m : NDMode} {botAtom : α} {Γ : List (CoreFormula α)} {φ : CoreFormula α}
    (d : NDDeriv m botAtom Γ φ) : d.IsNormal = match d with
      | .ax _ => True
      | .impIntro _ _ d₀ | .impIntroCore _ _ d₀ | .efq _ d₀ => d₀.IsNormal
      | .impElim d₁ d₂ => ¬ d₁.isIntro ∧ d₁.IsNormal ∧ d₂.IsNormal := by cases d <;> rfl

section Eval
variable {m : NDMode} {botAtom : α} {Γ : List (CoreFormula α)}

@[simp, grind =] theorem isIntro_ax {φ : CoreFormula α} (h : φ ∈ Γ) :
    (NDDeriv.ax (m := m) (botAtom := botAtom) h).isIntro ↔ False := Iff.rfl
@[simp, grind =] theorem isIntro_impIntro (φ ψ : CoreFormula α)
    (d : NDDeriv m botAtom (φ :: Γ) ψ) : (NDDeriv.impIntro φ ψ d).isIntro ↔ True := Iff.rfl
@[simp, grind =] theorem isIntro_impElim {φ ψ : CoreFormula α}
    (d₁ : NDDeriv m botAtom Γ (φ.impl ψ)) (d₂ : NDDeriv m botAtom Γ φ) :
    (NDDeriv.impElim d₁ d₂).isIntro ↔ False := Iff.rfl
@[simp, grind =] theorem isIntro_impIntroCore (φ ψ : CoreFormula α)
    (d : NDDeriv .minimalCore botAtom (φ :: Γ) (var botAtom)) :
    (NDDeriv.impIntroCore φ ψ d).isIntro ↔ True := Iff.rfl
@[simp, grind =] theorem isIntro_efq (ψ : CoreFormula α)
    (d : NDDeriv .intuitionistic botAtom Γ (var botAtom)) :
    (NDDeriv.efq ψ d).isIntro ↔ False := Iff.rfl

@[simp, grind =] theorem isNormal_ax {φ : CoreFormula α} (h : φ ∈ Γ) :
    (NDDeriv.ax (m := m) (botAtom := botAtom) h).IsNormal ↔ True := Iff.rfl
@[simp, grind =] theorem isNormal_impIntro (φ ψ : CoreFormula α)
    (d : NDDeriv m botAtom (φ :: Γ) ψ) : (NDDeriv.impIntro φ ψ d).IsNormal ↔ d.IsNormal := Iff.rfl
@[simp, grind =] theorem isNormal_impElim {φ ψ : CoreFormula α}
    (d₁ : NDDeriv m botAtom Γ (φ.impl ψ)) (d₂ : NDDeriv m botAtom Γ φ) :
    (NDDeriv.impElim d₁ d₂).IsNormal ↔ ¬ d₁.isIntro ∧ d₁.IsNormal ∧ d₂.IsNormal := Iff.rfl
@[simp, grind =] theorem isNormal_impIntroCore (φ ψ : CoreFormula α)
    (d : NDDeriv .minimalCore botAtom (φ :: Γ) (var botAtom)) :
    (NDDeriv.impIntroCore φ ψ d).IsNormal ↔ d.IsNormal := Iff.rfl
@[simp, grind =] theorem isNormal_efq (ψ : CoreFormula α)
    (d : NDDeriv .intuitionistic botAtom Γ (var botAtom)) :
    (NDDeriv.efq ψ d).IsNormal ↔ d.IsNormal := Iff.rfl

end Eval
end NDDeriv

/-- Context monotonicity for `NDDerivable`. -/
theorem NDDerivable.mono {α : Type u} {m : NDMode} {botAtom : α}
    {Γ Γ' : List (CoreFormula α)} {φ : CoreFormula α} (hd : NDDerivable m botAtom Γ φ)
    (hsub : ∀ ψ ∈ Γ, ψ ∈ Γ') : NDDerivable m botAtom Γ' φ := let ⟨d⟩ := hd; ⟨d.mono hsub⟩

/-- Derivability of *ex falso quodlibet* from `[var botAtom]` in `.minimalCore` via an
irreducible detour through `(var botAtom).impl ψ`. -/
theorem nd_efq_of_minimalCore {α : Type u} (botAtom : α) (ψ : CoreFormula α) :
    NDDerivable .minimalCore botAtom [var botAtom] ψ :=
  ⟨.impElim (.impIntroCore (var botAtom) ψ (.ax List.mem_cons_self)) (.ax List.mem_cons_self)⟩

/-- Equivalence of derivability between minimal natural deduction extended with `impIntroCore`
and intuitionistic natural deduction. -/
theorem ndDerivable_minimalCore_iff_intuitionistic {α : Type u} (botAtom : α)
    (Γ : List (CoreFormula α)) (φ : CoreFormula α) :
    NDDerivable .minimalCore botAtom Γ φ ↔ NDDerivable .intuitionistic botAtom Γ φ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toIntuitionistic⟩, fun ⟨d⟩ ↦ ⟨d.toMinimalCore⟩⟩

private theorem normal_nonIntro_from_bot_eq_bot {α : Type u} {m : NDMode} {botAtom : α}
    {Γ : List (CoreFormula α)} {φ : CoreFormula α} (d : NDDeriv m botAtom Γ φ)
    (hm : m = .minimalCore) (hΓ : Γ = [var botAtom])
    (hnintro : ¬ d.isIntro) (hnorm : d.IsNormal) : φ = var botAtom := by
  induction d with
  | ax h => subst hΓ; exact List.mem_singleton.mp h
  | impIntro _ _ _ | impIntroCore _ _ _ => exact False.elim (hnintro (by simp))
  | efq _ _ => cases hm
  | impElim d₁ _ ih₁ _ =>
    rw [NDDeriv.isNormal_impElim] at hnorm; cases ih₁ hm hΓ hnorm.1 hnorm.2.1

/-- Normalization fails for *ex falso quodlibet* in `.minimalCore`: no normal derivation from
`[var botAtom]` can conclude `var b` when `b ≠ botAtom`. -/
theorem not_exists_normal_ndDeriv_efq {α : Type u} {botAtom b : α} (hneq : b ≠ botAtom) :
    ¬ ∃ d : NDDeriv .minimalCore botAtom [var botAtom] (var b), d.IsNormal := by
  rintro ⟨d, hnorm⟩
  have hnintro : ¬ d.isIntro := by cases d with | ax _ => simp | impElim _ _ => simp
  exact hneq (CoreFormula.var.inj (normal_nonIntro_from_bot_eq_bot d rfl rfl hnintro hnorm))

end Papers.arxiv_2606_05953
