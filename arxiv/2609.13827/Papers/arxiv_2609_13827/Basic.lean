module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad ja'afari kalvan, Ehsan Shahoseini,
   "One-Point Metrizable Coarsenings: Gauges and Local Metric Preservation", arXiv:2609.13827,
   https://arxiv.org/abs/2609.13827v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# One-Point Localized Metrizable Coarsenings and Closed Discrete Subsets

This module defines one-point localized metrizable coarsenings of a topology `τ` at a prescribed
point `a : X`, their strict variant, the bundled family `LocalizedMetrizableCoarsening τ a`
ordered by open-set inclusion, and the existence of countably infinite closed discrete subsets in
the punctured space `X \ {a}` when `(X, τ)` is noncompact and metrizable.

Note on order conventions: in Mathlib, `TopologicalSpace X` carries the reverse-inclusion order, so
`τ ≤ σ` means `∀ U, IsOpen[σ] U → IsOpen[τ] U` (i.e., `σ` is coarser than `τ`, written `σ ⊆ τ` as
open-set families). By contrast, the bundled type `LocalizedMetrizableCoarsening τ a` is equipped
with the open-set inclusion `PartialOrder`, where `σ₁ ≤ σ₂` means `σ₂.top ≤ σ₁.top` and `τ` itself
is the greatest element `⊤`.

## Main declarations

* `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening`: predicate stating that `σ` is
  metrizable, coarser than `τ` (`τ ≤ σ`), and induces the same subspace topology as `τ` on `{a}ᶜ`.
* `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening.nhds_eq_of_ne`: local topology
  agreement `@nhds X σ x = @nhds X τ x` at every point `x ≠ a`.
* `Papers.arxiv_2609_13827.IsStrictLocalizedMetrizableCoarsening`: predicate stating that `σ` is a
  localized metrizable coarsening of `τ` at `a` with `σ ≠ τ` (equivalently `τ < σ`).
* `Papers.arxiv_2609_13827.LocalizedMetrizableCoarsening`: bundled member of `ℒ^m_a(τ)`,
  equipped with the open-set inclusion `PartialOrder` and `OrderTop` instance.
* `Papers.arxiv_2609_13827.exists_countable_infinite_isClosed_discrete_compl_singleton`: in a
  noncompact metrizable space `X`, `{a}ᶜ` contains a countably infinite closed discrete subset.
* `Papers.arxiv_2609_13827.exists_injective_seq_isClosed_discrete_compl_singleton`: injective
  sequence formulation producing `x : ℕ → X` in `{a}ᶜ` with closed discrete range.
* `Papers.arxiv_2609_13827.exists_injective_seq_isClosed_discrete_compl_singleton_real`: concrete
  non-vacuity witness on `ℝ` punctured at `0`.

## Source correspondence

* Equation (1.1) and surrounding definition (Section 1):
  `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening`,
  `Papers.arxiv_2609_13827.IsStrictLocalizedMetrizableCoarsening`,
  `Papers.arxiv_2609_13827.LocalizedMetrizableCoarsening`,
  `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening.nhds_eq_of_ne`.
* Lemma 2.1 (Section 2):
  `Papers.arxiv_2609_13827.exists_countable_infinite_isClosed_discrete_compl_singleton`,
  `Papers.arxiv_2609_13827.exists_injective_seq_isClosed_discrete_compl_singleton`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13827

open Filter Set Topology TopologicalSpace

/-! ### Unbundled one-point localized metrizable coarsenings -/

/-- A topology `σ` on `X` is a *one-point localized metrizable coarsening* of `τ` at `a` if `σ` is
metrizable, coarser than `τ` (`τ ≤ σ` in Mathlib's reverse-inclusion order on
`TopologicalSpace X`, meaning every `σ`-open set is `τ`-open), and agrees with `τ` on the subspace
`{a}ᶜ = X \ {a}`. -/
@[expose, nolint defsWithUnderscore]
def IsLocalizedMetrizableCoarsening {X : Type*} (τ : TopologicalSpace X) (a : X)
    (σ : TopologicalSpace X) : Prop :=
  @MetrizableSpace X σ ∧ τ ≤ σ ∧
    σ.induced ((↑) : ({a}ᶜ : Set X) → X) = τ.induced ((↑) : ({a}ᶜ : Set X) → X)

/-- Unfolding characterization of `IsLocalizedMetrizableCoarsening`. -/
lemma isLocalizedMetrizableCoarsening_def {X : Type*} (τ : TopologicalSpace X) (a : X)
    (σ : TopologicalSpace X) :
    IsLocalizedMetrizableCoarsening τ a σ ↔
      @MetrizableSpace X σ ∧ τ ≤ σ ∧
        σ.induced ((↑) : ({a}ᶜ : Set X) → X) = τ.induced ((↑) : ({a}ᶜ : Set X) → X) :=
  Iff.rfl

@[simp, grind =]
theorem isLocalizedMetrizableCoarsening_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ : TopologicalSpace X} :
    IsLocalizedMetrizableCoarsening τ a σ ↔
      @MetrizableSpace X σ ∧ τ ≤ σ ∧
        σ.induced ((↑) : ({a}ᶜ : Set X) → X) = τ.induced ((↑) : ({a}ᶜ : Set X) → X) :=
  Iff.rfl

/-- Every localized metrizable coarsening `σ` is a metrizable topology. -/
theorem IsLocalizedMetrizableCoarsening.metrizableSpace {X : Type*} {τ : TopologicalSpace X}
    {a : X} {σ : TopologicalSpace X} (h : IsLocalizedMetrizableCoarsening τ a σ) :
    @MetrizableSpace X σ :=
  h.1

/-- A localized metrizable coarsening `σ` of `τ` is coarser than `τ` (`τ ≤ σ` in Mathlib's
reverse-inclusion order on `TopologicalSpace X`). -/
theorem IsLocalizedMetrizableCoarsening.le {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ : TopologicalSpace X} (h : IsLocalizedMetrizableCoarsening τ a σ) : τ ≤ σ :=
  h.2.1

/-- Every set open in a localized metrizable coarsening `σ` of `τ` is open in `τ`. -/
theorem IsLocalizedMetrizableCoarsening.isOpen_of_isOpen {X : Type*} {τ : TopologicalSpace X}
    {a : X} {σ : TopologicalSpace X} {U : Set X} (h : IsLocalizedMetrizableCoarsening τ a σ)
    (hU : IsOpen[σ] U) : IsOpen[τ] U :=
  h.le U hU

/-- The identity map `(X, τ) → (X, σ)` is continuous when `σ` is a localized metrizable coarsening
of `τ`. -/
theorem IsLocalizedMetrizableCoarsening.continuous_id {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ : TopologicalSpace X} (h : IsLocalizedMetrizableCoarsening τ a σ) :
    @Continuous X X τ σ id :=
  continuous_id_of_le h.le

/-- A localized metrizable coarsening `σ` of `τ` at `a` induces the same subspace topology as `τ`
on `{a}ᶜ`. -/
theorem IsLocalizedMetrizableCoarsening.induced_compl_eq {X : Type*} {τ : TopologicalSpace X}
    {a : X} {σ : TopologicalSpace X} (h : IsLocalizedMetrizableCoarsening τ a σ) :
    σ.induced ((↑) : ({a}ᶜ : Set X) → X) = τ.induced ((↑) : ({a}ᶜ : Set X) → X) :=
  h.2.2

/-- The singleton `{a}` is closed in any localized metrizable coarsening `σ` at `a`. -/
theorem IsLocalizedMetrizableCoarsening.isClosed_singleton {X : Type*} {τ : TopologicalSpace X}
    {a : X} {σ : TopologicalSpace X} (h : IsLocalizedMetrizableCoarsening τ a σ) :
    IsClosed[σ] ({a} : Set X) := by
  let := σ
  have := h.metrizableSpace
  exact _root_.isClosed_singleton

/-- The punctured space `{a}ᶜ` is open in any localized metrizable coarsening `σ` at `a`. -/
theorem IsLocalizedMetrizableCoarsening.isOpen_compl_singleton {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsLocalizedMetrizableCoarsening τ a σ) : IsOpen[σ] ({a}ᶜ : Set X) :=
  h.isClosed_singleton.isOpen_compl

/-- A subset `U` not containing `a` is `σ`-open if and only if it is `τ`-open. -/
theorem IsLocalizedMetrizableCoarsening.isOpen_iff_of_notMem {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X} {U : Set X}
    (h : IsLocalizedMetrizableCoarsening τ a σ) (ha : a ∉ U) :
    IsOpen[σ] U ↔ IsOpen[τ] U := by
  refine ⟨h.isOpen_of_isOpen, fun hU ↦ ?_⟩
  have hsub : IsOpen[σ.induced ((↑) : ({a}ᶜ : Set X) → X)] (((↑) : ({a}ᶜ : Set X) → X) ⁻¹' U) := by
    rw [h.induced_compl_eq]
    exact ⟨U, hU, rfl⟩
  rcases hsub with ⟨W, hW, hWU⟩
  have hUW : U = W ∩ {a}ᶜ := by
    ext x
    rcases eq_or_ne x a with rfl | hx
    · simp [ha]
    · have hx' : (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' W ↔
          (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' U := by
        rw [hWU]
      simpa [hx] using hx'.symm
  rw [hUW]
  exact @IsOpen.inter X σ W {a}ᶜ hW h.isOpen_compl_singleton

/-- Ambient neighborhood filters of `σ` and `τ` coincide at every point `x ≠ a`. -/
theorem IsLocalizedMetrizableCoarsening.nhds_eq_of_ne {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsLocalizedMetrizableCoarsening τ a σ) {x : X} (hx : x ≠ a) :
    @nhds X σ x = @nhds X τ x := by
  refine le_antisymm (fun s hs ↦ ?_) (nhds_mono h.le)
  rw [@mem_nhds_iff X τ] at hs
  rcases hs with ⟨U, hUs, hU, hxU⟩
  have haU : a ∉ U ∩ {a}ᶜ := fun hmem ↦ hmem.2 rfl
  have hU_tau : IsOpen[τ] (U ∩ {a}ᶜ) :=
    @IsOpen.inter X τ U {a}ᶜ hU (h.isOpen_of_isOpen h.isOpen_compl_singleton)
  have hU_sigma : IsOpen[σ] (U ∩ {a}ᶜ) := (h.isOpen_iff_of_notMem haU).mpr hU_tau
  exact (@mem_nhds_iff X σ x s).mpr ⟨U ∩ {a}ᶜ, inter_subset_left.trans hUs, hU_sigma, hxU, hx⟩

/-- Every metrizable topology `τ` is a localized metrizable coarsening of itself at `a`. -/
theorem isLocalizedMetrizableCoarsening_refl {X : Type*} {τ : TopologicalSpace X}
    [@MetrizableSpace X τ] (a : X) : IsLocalizedMetrizableCoarsening τ a τ :=
  ⟨‹_›, le_rfl, rfl⟩

/-! ### Strict one-point localized metrizable coarsenings -/

/-- A topology `σ` on `X` is a *strict one-point localized metrizable coarsening* of `τ` at `a` if
`σ` is a localized metrizable coarsening of `τ` at `a` and `σ ≠ τ` (equivalently `τ < σ` in
Mathlib's reverse-inclusion order on `TopologicalSpace X`). -/
@[expose, nolint defsWithUnderscore]
def IsStrictLocalizedMetrizableCoarsening {X : Type*} (τ : TopologicalSpace X) (a : X)
    (σ : TopologicalSpace X) : Prop :=
  IsLocalizedMetrizableCoarsening τ a σ ∧ σ ≠ τ

/-- Unfolding characterization of `IsStrictLocalizedMetrizableCoarsening`. -/
lemma isStrictLocalizedMetrizableCoarsening_def {X : Type*} (τ : TopologicalSpace X) (a : X)
    (σ : TopologicalSpace X) :
    IsStrictLocalizedMetrizableCoarsening τ a σ ↔
      IsLocalizedMetrizableCoarsening τ a σ ∧ σ ≠ τ :=
  Iff.rfl

@[simp, grind =]
theorem isStrictLocalizedMetrizableCoarsening_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ : TopologicalSpace X} :
    IsStrictLocalizedMetrizableCoarsening τ a σ ↔
      IsLocalizedMetrizableCoarsening τ a σ ∧ σ ≠ τ :=
  Iff.rfl

/-- Characterization of `IsStrictLocalizedMetrizableCoarsening` via strict inequality `τ < σ` in
Mathlib's reverse-inclusion order on `TopologicalSpace X`. -/
theorem isStrictLocalizedMetrizableCoarsening_iff_lt {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ : TopologicalSpace X} :
    IsStrictLocalizedMetrizableCoarsening τ a σ ↔
      IsLocalizedMetrizableCoarsening τ a σ ∧ τ < σ :=
  ⟨fun ⟨h, hne⟩ ↦ ⟨h, lt_of_le_of_ne h.le hne.symm⟩, fun ⟨h, hlt⟩ ↦ ⟨h, hlt.ne'⟩⟩

/-- A strict localized metrizable coarsening is a localized metrizable coarsening. -/
theorem IsStrictLocalizedMetrizableCoarsening.isLocalizedMetrizableCoarsening {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsStrictLocalizedMetrizableCoarsening τ a σ) :
    IsLocalizedMetrizableCoarsening τ a σ :=
  h.1

/-- A strict localized metrizable coarsening `σ` of `τ` satisfies `σ ≠ τ`. -/
theorem IsStrictLocalizedMetrizableCoarsening.ne {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ : TopologicalSpace X} (h : IsStrictLocalizedMetrizableCoarsening τ a σ) : σ ≠ τ :=
  h.2

/-- A strict localized metrizable coarsening `σ` of `τ` is strictly coarser than `τ` (`τ < σ` in
Mathlib's reverse-inclusion order on `TopologicalSpace X`). -/
theorem IsStrictLocalizedMetrizableCoarsening.lt {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ : TopologicalSpace X} (h : IsStrictLocalizedMetrizableCoarsening τ a σ) : τ < σ :=
  lt_of_le_of_ne h.isLocalizedMetrizableCoarsening.le h.ne.symm

/-- If `σ` is a strict localized metrizable coarsening of `τ`, there exists a `τ`-open set that is
not `σ`-open. -/
theorem IsStrictLocalizedMetrizableCoarsening.exists_isOpen_not_isOpen {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsStrictLocalizedMetrizableCoarsening τ a σ) :
    ∃ U : Set X, IsOpen[τ] U ∧ ¬ IsOpen[σ] U := by
  have hnot : ¬ σ ≤ τ := not_le_of_gt h.lt
  rw [← isOpen_implies_isOpen_iff] at hnot
  push Not at hnot
  exact hnot

/-- No topology is a strict localized metrizable coarsening of itself. -/
theorem not_isStrictLocalizedMetrizableCoarsening_self {X : Type*} {τ : TopologicalSpace X}
    {a : X} : ¬ IsStrictLocalizedMetrizableCoarsening τ a τ :=
  fun h ↦ h.ne rfl

/-! ### Bundled family `ℒ^m_a(τ)` ordered by open-set inclusion -/

/-- Bundled one-point localized metrizable coarsening of `τ` at `a`, representing an element of
the family `ℒ^m_a(τ)` ordered by open-set inclusion. -/
@[ext]
structure LocalizedMetrizableCoarsening {X : Type*} (τ : TopologicalSpace X) (a : X) where
  /-- The underlying topology on `X`. -/
  top : TopologicalSpace X
  /-- Proof that `top` is a one-point localized metrizable coarsening of `τ` at `a`. -/
  isLocalized : IsLocalizedMetrizableCoarsening τ a top

attribute [nolint defsWithUnderscore] LocalizedMetrizableCoarsening.top

namespace LocalizedMetrizableCoarsening

/-- Open-set inclusion `PartialOrder` on `LocalizedMetrizableCoarsening τ a`: `σ₁ ≤ σ₂` means every
`σ₁.top`-open set is `σ₂.top`-open, i.e., `σ₂.top ≤ σ₁.top` in Mathlib's reverse-inclusion order
on `TopologicalSpace X`. -/
@[nolint defsWithUnderscore]
instance {X : Type*} {τ : TopologicalSpace X} {a : X} :
    PartialOrder (LocalizedMetrizableCoarsening τ a) where
  le σ₁ σ₂ := σ₂.top ≤ σ₁.top
  lt σ₁ σ₂ := σ₂.top < σ₁.top
  le_refl _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁₂ h₂₁ := LocalizedMetrizableCoarsening.ext (le_antisymm h₂₁ h₁₂)

@[simp, grind =]
theorem le_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ₁ σ₂ : LocalizedMetrizableCoarsening τ a} :
    σ₁ ≤ σ₂ ↔ σ₂.top ≤ σ₁.top :=
  Iff.rfl

/-- Inclusion of open-set families: `σ₁ ≤ σ₂` in `LocalizedMetrizableCoarsening τ a` holds if and
only if every `σ₁.top`-open set is `σ₂.top`-open. -/
theorem le_iff_forall_isOpen {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ₁ σ₂ : LocalizedMetrizableCoarsening τ a} :
    σ₁ ≤ σ₂ ↔ ∀ U, IsOpen[σ₁.top] U → IsOpen[σ₂.top] U :=
  Iff.rfl

@[simp, grind =]
theorem lt_iff {X : Type*} {τ : TopologicalSpace X} {a : X}
    {σ₁ σ₂ : LocalizedMetrizableCoarsening τ a} :
    σ₁ < σ₂ ↔ σ₂.top < σ₁.top :=
  Iff.rfl

/-- The underlying topology `σ.top` of a bundled localized metrizable coarsening is metrizable. -/
theorem metrizableSpace {X : Type*} {τ : TopologicalSpace X} {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) : @MetrizableSpace X σ.top :=
  σ.isLocalized.metrizableSpace

/-- A metrizable topology `τ` bundled as a localized metrizable coarsening of itself at `a`. -/
@[expose, nolint defsWithUnderscore]
def self {X : Type*} (τ : TopologicalSpace X) [@MetrizableSpace X τ] (a : X) :
    LocalizedMetrizableCoarsening τ a where
  top := τ
  isLocalized := isLocalizedMetrizableCoarsening_refl a

@[simp, grind =]
theorem self_top {X : Type*} (τ : TopologicalSpace X) [@MetrizableSpace X τ] (a : X) :
    (self τ a).top = τ :=
  rfl

/-- Under open-set inclusion, `τ` itself (`self τ a`) is the greatest element `⊤` of
`LocalizedMetrizableCoarsening τ a`. -/
@[nolint defsWithUnderscore]
instance {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ] {a : X} :
    OrderTop (LocalizedMetrizableCoarsening τ a) where
  top := self τ a
  le_top σ := σ.isLocalized.le

@[simp, grind =]
theorem top_top {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ] {a : X} :
    (⊤ : LocalizedMetrizableCoarsening τ a).top = τ :=
  rfl

/-- An element `σ` of `LocalizedMetrizableCoarsening τ a` satisfies `σ < ⊤` in the open-set
inclusion order if and only if `σ.top` is a strict localized metrizable coarsening of `τ` at
`a`. -/
theorem lt_top_iff_isStrict {X : Type*} {τ : TopologicalSpace X} [@MetrizableSpace X τ] {a : X}
    {σ : LocalizedMetrizableCoarsening τ a} :
    σ < ⊤ ↔ IsStrictLocalizedMetrizableCoarsening τ a σ.top := by
  rw [lt_iff, top_top, isStrictLocalizedMetrizableCoarsening_iff_lt]
  exact ⟨fun h ↦ ⟨σ.isLocalized, h⟩, fun h ↦ h.2⟩

end LocalizedMetrizableCoarsening

/-! ### Countably infinite closed discrete subsets in noncompact metrizable spaces -/

/-- In every noncompact metrizable space `X`, for any point `a : X` there exists an injective
sequence in `{a}ᶜ` whose range is closed and discrete. -/
theorem exists_injective_seq_isClosed_discrete_compl_singleton {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] (hnc : ¬ CompactSpace X) (a : X) :
    ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ≠ a) ∧
      IsClosed (Set.range x) ∧ DiscreteTopology (Set.range x) := by
  have hnot_cc : ¬ IsCountablyCompact (Set.univ : Set X) := by
    rw [isCountablyCompact_iff_isSeqCompact, ← isCompact_iff_isSeqCompact, isCompact_univ_iff]
    exact hnc
  rw [isCountablyCompact_iff_infinite_subset_has_accPt] at hnot_cc
  push Not at hnot_cc
  rcases hnot_cc with ⟨B, -, hB_inf, hB_noAcc⟩
  have hBa_inf : (B \ {a}).Infinite := hB_inf.sdiff (Set.finite_singleton a)
  let e := hBa_inf.natEmbedding
  let x : ℕ → X := fun n ↦ (e n : X)
  have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hx_ne : ∀ n, x n ≠ a := fun n ↦ (e n).2.2
  have hrange_sub : Set.range x ⊆ B := by
    rintro _ ⟨n, rfl⟩
    exact (e n).2.1
  have hnoAcc : ∀ y : X, ¬ AccPt y (𝓟 (Set.range x)) :=
    fun y hy ↦ hB_noAcc y trivial (hy.mono (principal_mono.mpr hrange_sub))
  refine ⟨x, hx_inj, hx_ne, ?_, ?_⟩
  · exact isClosed_iff_accPt.mpr fun y hy ↦ False.elim (hnoAcc y hy)
  · exact discreteTopology_of_noAccPts fun y _ ↦ hnoAcc y

/-- In every noncompact metrizable space `X`, the complement `{a}ᶜ` of any point `a : X` contains a
countably infinite closed discrete subset. -/
theorem exists_countable_infinite_isClosed_discrete_compl_singleton {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] (hnc : ¬ CompactSpace X) (a : X) :
    ∃ D : Set X, D ⊆ {a}ᶜ ∧ D.Countable ∧ D.Infinite ∧ IsClosed D ∧ DiscreteTopology D := by
  rcases exists_injective_seq_isClosed_discrete_compl_singleton hnc a with
    ⟨x, hx_inj, hx_ne, hclosed, hdisc⟩
  refine ⟨Set.range x, ?_, Set.countable_range x, Set.infinite_range_of_injective hx_inj,
    hclosed, hdisc⟩
  rintro _ ⟨n, rfl⟩
  exact hx_ne n

/-- Concrete non-vacuity witness on `ℝ`: there exists an injective sequence of nonzero real numbers
whose range is closed and discrete in `ℝ`. -/
theorem exists_injective_seq_isClosed_discrete_compl_singleton_real :
    ∃ x : ℕ → ℝ, Function.Injective x ∧ (∀ n, x n ≠ (0 : ℝ)) ∧
      IsClosed (Set.range x) ∧ DiscreteTopology (Set.range x) :=
  exists_injective_seq_isClosed_discrete_compl_singleton
    (not_compactSpace_iff.mpr inferInstance) (0 : ℝ)

end Papers.arxiv_2609_13827
