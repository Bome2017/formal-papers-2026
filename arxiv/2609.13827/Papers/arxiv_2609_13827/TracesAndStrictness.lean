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

public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2609_13827.Basic
public import Papers.arxiv_2609_13827.Gauges

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2609_13827.HausdorffMetric
import Papers.arxiv_2609_13827.Preservation

/-!
# Extension Traces, Strictness Criterion, and Compactness Characterizations

This module formalizes Section 4 of `arXiv:2609.13827`:

1. **Extension traces and Alexander one-point extensions**: defines extension traces on
   `Y = X \ {a}`, the sublevel trace `sublevelTrace s n = {y ∈ Y | s y < 2 ^ (-(n + 1))}` of a
   continuous gauge `s ∈ 𝒢_a(τ)`, and the Alexander one-point extension topology
   `extensionTopology τY a U`. Proves Alexander's metrization theorem (`[HJW, Theorem 3.3]`) for
   an extension trace on `{a}ᶜ`, shows that when `a` is nonisolated in `τ_s`, `sublevelTrace s`
   is an extension trace generating `τ_s`, characterizes when an extension trace defines a
   localized metrizable coarsening in `ℒ^m_a(τ)`, and establishes the isolated vs. nonisolated
   comparison at `a`.
2. **Strictness criterion**: characterizes strict localized metrizable coarsenings `σ ⊂neq τ` via
   vanishing infimum of a representing gauge `s` outside a `τ`-open neighborhood of `a` (both as a
   guarded `ℝ`-infimum, as an `ℝ≥0∞`-infimum, and via metric balls `d₀(x, a) ≥ r`), and via
   countably infinite `τ`-closed discrete sequences in `X \ {a}` converging to `a` in `σ`.
3. **Localized compactness and preservation consequences**: characterizes noncompactness of a
   metrizable (and completely metrizable, or Polish) space `(X, τ)` by the existence of a strict
   one-point localized coarsening at a prescribed point `a : X` (and by the existence of any
   strictly coarser metrizable, completely metrizable, or Polish topology).

## Main declarations

* `Papers.arxiv_2609_13827.IsExtensionTrace`: sequence `(U n)` of nonempty open sets with
  `closure (U (n + 1)) ⊆ U n` and `⋂ n, U n = ∅`.
* `Papers.arxiv_2609_13827.sublevelTrace`: sublevel trace `{y ∈ {a}ᶜ | s y < (1 / 2) ^ (n + 1)}`.
* `Papers.arxiv_2609_13827.extensionTopology`: Alexander one-point extension topology on `X`.
* `Papers.arxiv_2609_13827.extensionTopology_metrizableSpace_of_metrizableSpace`,
  `Papers.arxiv_2609_13827.extensionTopology_metrizableSpace`: Alexander's metrization theorem
  for extension traces on `{a}ᶜ`.
* `Papers.arxiv_2609_13827.sublevelTrace_isExtensionTrace`,
  `Papers.arxiv_2609_13827.extensionTopology_sublevelTrace_eq`,
  `Papers.arxiv_2609_13827.isLocalizedMetrizableCoarsening_extensionTopology_iff`:
  coarsening constraint on extension traces.
* `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening.not_isOpen_singleton_of_not_isOpen`,
  `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening.isOpen_singleton_iff_eq`:
  comparison of isolated and nonisolated basepoints.
* `Papers.arxiv_2609_13827.strictness_criterion_tfae`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_seq_tendsto`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_metric_iInf_eq_zero`:
  strictness criteria for localized metrizable coarsenings.
* `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_strictLocalized`,
  `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_metrizable_lt`,
  `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_strict_completelyMetrizable`,
  `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_strict_polish`:
  localized compactness characterizations.

## Source correspondence

* Equation (4.1), `[HJW, Theorem 3.3]` (Alexander's metrization theorem), and
  Proposition 4.1:
  `Papers.arxiv_2609_13827.IsExtensionTrace`,
  `Papers.arxiv_2609_13827.sublevelTrace`,
  `Papers.arxiv_2609_13827.extensionTopology`,
  `Papers.arxiv_2609_13827.extensionTopology_metrizableSpace_of_metrizableSpace`,
  `Papers.arxiv_2609_13827.extensionTopology_metrizableSpace`,
  `Papers.arxiv_2609_13827.sublevelTrace_isExtensionTrace`,
  `Papers.arxiv_2609_13827.extensionTopology_sublevelTrace_eq`,
  `Papers.arxiv_2609_13827.isLocalizedMetrizableCoarsening_extensionTopology_iff`.
* Remark 4.2:
  `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening.not_isOpen_singleton_of_not_isOpen`,
  `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening.nhdsWithin_compl_singleton_neBot`,
  `Papers.arxiv_2609_13827.IsLocalizedMetrizableCoarsening.isOpen_singleton_iff_eq`,
  `Papers.arxiv_2609_13827.LocalizedMetrizableCoarsening.isOpen_singleton_iff_eq_top`.
* Theorem 4.3:
  `Papers.arxiv_2609_13827.strictness_criterion_tfae`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_isOpen_forall_lt`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_isOpen_sInf_eq_zero`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_isOpen_iInf_eq_zero`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_seq_tendsto`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_metric_forall_lt`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_metric_sInf_eq_zero`,
  `Papers.arxiv_2609_13827.isStrictLocalizedMetrizableCoarsening_iff_exists_metric_iInf_eq_zero`.
* Corollary 4.4 and Section 4.3 preservation consequences:
  `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_strictLocalized`,
  `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_metrizable_lt`,
  `Papers.arxiv_2609_13827.LocalizedMetrizableCoarsening.borel_eq`,
  `Papers.arxiv_2609_13827.LocalizedMetrizableCoarsening.isCompletelyMetrizableSpace`,
  `Papers.arxiv_2609_13827.LocalizedMetrizableCoarsening.polishSpace`,
  `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_strict_completelyMetrizable`,
  `Papers.arxiv_2609_13827.not_compactSpace_iff_exists_strict_polish`.

## Formalization Notes

- Alexander's metrization theorem (`[HJW, Theorem 3.3]`) for extension traces on `{a}ᶜ` is proved
  directly (`extensionTopology_metrizableSpace_of_metrizableSpace`,
  `extensionTopology_metrizableSpace`), so Proposition 4.1
  (`isLocalizedMetrizableCoarsening_extensionTopology_iff`) holds unconditionally.
- Natural-number indexing of sequences and extension traces is 0-based (`ℕ`) rather than 1-based.
-/

public section

namespace Papers.arxiv_2609_13827

open Filter Set Topology TopologicalSpace

/-! ### Extension Traces and Alexander One-Point Extensions -/

/-- An *extension trace* on a topological space `Y` is a sequence `(U n)` of nonempty open subsets
satisfying `closure (U (n + 1)) ⊆ U n` for every `n : ℕ` and `⋂ n, U n = ∅`. -/
@[expose, nolint defsWithUnderscore]
def IsExtensionTrace {Y : Type*} [TopologicalSpace Y] (U : ℕ → Set Y) : Prop :=
  (∀ n, (U n).Nonempty) ∧ (∀ n, IsOpen (U n)) ∧
    (∀ n, closure (U (n + 1)) ⊆ U n) ∧ (⋂ n, U n = ∅)

/-- Unfolding characterization of `IsExtensionTrace`. -/
lemma isExtensionTrace_def {Y : Type*} [TopologicalSpace Y] (U : ℕ → Set Y) :
    IsExtensionTrace U ↔
      (∀ n, (U n).Nonempty) ∧ (∀ n, IsOpen (U n)) ∧
        (∀ n, closure (U (n + 1)) ⊆ U n) ∧ (⋂ n, U n = ∅) :=
  Iff.rfl

@[grind =]
theorem isExtensionTrace_iff {Y : Type*} [TopologicalSpace Y] {U : ℕ → Set Y} :
    IsExtensionTrace U ↔
      (∀ n, (U n).Nonempty) ∧ (∀ n, IsOpen (U n)) ∧
        (∀ n, closure (U (n + 1)) ⊆ U n) ∧ (⋂ n, U n = ∅) :=
  Iff.rfl

theorem IsExtensionTrace.nonempty {Y : Type*} [TopologicalSpace Y] {U : ℕ → Set Y}
    (h : IsExtensionTrace U) (n : ℕ) : (U n).Nonempty :=
  h.1 n

theorem IsExtensionTrace.isOpen {Y : Type*} [TopologicalSpace Y] {U : ℕ → Set Y}
    (h : IsExtensionTrace U) (n : ℕ) : IsOpen (U n) :=
  h.2.1 n

theorem IsExtensionTrace.closure_succ_subset {Y : Type*} [TopologicalSpace Y] {U : ℕ → Set Y}
    (h : IsExtensionTrace U) (n : ℕ) : closure (U (n + 1)) ⊆ U n :=
  h.2.2.1 n

theorem IsExtensionTrace.iInter_eq_empty {Y : Type*} [TopologicalSpace Y] {U : ℕ → Set Y}
    (h : IsExtensionTrace U) : ⋂ n, U n = ∅ :=
  h.2.2.2

theorem IsExtensionTrace.antitone {Y : Type*} [TopologicalSpace Y] {U : ℕ → Set Y}
    (h : IsExtensionTrace U) : Antitone U :=
  antitone_nat_of_succ_le fun n ↦ subset_closure.trans (h.closure_succ_subset n)

/-- The sublevel trace `U_n(s) = {y ∈ X \ {a} | s y < (1 / 2) ^ (n + 1)}` associated to a
continuous gauge `s` at `a`. -/
@[expose, nolint defsWithUnderscore]
def sublevelTrace {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (n : ℕ) : Set ({a}ᶜ : Set X) :=
  {y : ({a}ᶜ : Set X) | s y < (1 / 2 : ℝ) ^ (n + 1)}

/-- Function-level unfolding of `sublevelTrace`. -/
lemma sublevelTrace_def {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) :
    sublevelTrace s = fun n ↦ {y : ({a}ᶜ : Set X) | s y < (1 / 2 : ℝ) ^ (n + 1)} :=
  rfl

@[simp, grind =]
theorem mem_sublevelTrace {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (n : ℕ) (y : ({a}ᶜ : Set X)) :
    y ∈ sublevelTrace s n ↔ s y < (1 / 2 : ℝ) ^ (n + 1) := by
  exact (Iff.rfl : s y < (1 / 2 : ℝ) ^ (n + 1) ↔ s y < (1 / 2 : ℝ) ^ (n + 1))

theorem sublevelTrace_antitone {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) : Antitone (sublevelTrace s) := by
  refine antitone_nat_of_succ_le fun n y hy ↦ ?_
  rw [mem_sublevelTrace s] at hy ⊢
  have hpow : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (n + 1))
  linarith

/-- The Alexander one-point extension topology on `X` induced by a topology `τY` on `{a}ᶜ` and a
sequence `U : ℕ → Set ({a}ᶜ : Set X)`, where neighborhoods of `a` are generated by
`insert a ((↑) '' (⋂ k ≤ n, U k))` (which simplifies to `insert a ((↑) '' U n)` when `U` is
antitone). -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def extensionTopology {X : Type*} (a : X) (τY : TopologicalSpace ({a}ᶜ : Set X))
    (U : ℕ → Set ({a}ᶜ : Set X)) : TopologicalSpace X where
  IsOpen W := IsOpen[τY] (((↑) : ({a}ᶜ : Set X) → X) ⁻¹' W) ∧
    (a ∈ W → ∃ n : ℕ, insert a ((↑) '' (⋂ k ≤ n, U k)) ⊆ W)
  isOpen_univ := ⟨@isOpen_univ ({a}ᶜ : Set X) τY, fun _ ↦ ⟨0, subset_univ _⟩⟩
  isOpen_inter W₁ W₂ h₁ h₂ := by
    refine ⟨@IsOpen.inter ({a}ᶜ : Set X) τY _ _ h₁.1 h₂.1, fun ha ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := h₁.2 ha.1
    obtain ⟨n₂, hn₂⟩ := h₂.2 ha.2
    refine ⟨max n₁ n₂, subset_inter ?_ ?_⟩
    · have hsub : (⋂ k ≤ max n₁ n₂, U k) ⊆ ⋂ k ≤ n₁, U k := by
        intro y hy
        simp only [mem_iInter] at hy ⊢
        exact fun k hk ↦ hy k (le_trans hk (le_max_left n₁ n₂))
      exact (insert_subset_insert (image_mono hsub)).trans hn₁
    · have hsub : (⋂ k ≤ max n₁ n₂, U k) ⊆ ⋂ k ≤ n₂, U k := by
        intro y hy
        simp only [mem_iInter] at hy ⊢
        exact fun k hk ↦ hy k (le_trans hk (le_max_right n₁ n₂))
      exact (insert_subset_insert (image_mono hsub)).trans hn₂
  isOpen_sUnion 𝒮 h𝒮 := by
    refine ⟨?_, fun ha ↦ ?_⟩
    · rw [preimage_sUnion]
      exact @isOpen_biUnion ({a}ᶜ : Set X) (Set X) τY _ _ fun W hW ↦ (h𝒮 W hW).1
    · rcases mem_sUnion.mp ha with ⟨W, hW, haW⟩
      obtain ⟨n, hn⟩ := (h𝒮 W hW).2 haW
      exact ⟨n, hn.trans (subset_sUnion_of_mem hW)⟩

/-- Open-set characterization of `extensionTopology` when `U` is antitone. -/
theorem extensionTopology_isOpen_iff {X : Type*} {a : X} {τY : TopologicalSpace ({a}ᶜ : Set X)}
    {U : ℕ → Set ({a}ᶜ : Set X)} (hU : Antitone U) (W : Set X) :
    IsOpen[extensionTopology a τY U] W ↔
      IsOpen[τY] (((↑) : ({a}ᶜ : Set X) → X) ⁻¹' W) ∧
        (a ∈ W → ∃ n : ℕ, insert a ((↑) '' U n) ⊆ W) := by
  have hbi : ∀ n : ℕ, (⋂ k ≤ n, U k) = U n := by
    intro n
    ext y
    simp only [mem_iInter]
    exact ⟨fun h ↦ h n le_rfl, fun hy k hk ↦ hU hk hy⟩
  change IsOpen[τY] (((↑) : ({a}ᶜ : Set X) → X) ⁻¹' W) ∧
      (a ∈ W → ∃ n : ℕ, insert a ((↑) '' (⋂ k ≤ n, U k)) ⊆ W) ↔ _
  simp only [hbi]

/-- Each basic set `insert a ((↑) '' U n)` is open in `extensionTopology a τY U` when `U` is
antitone and consists of `τY`-open sets. -/
theorem extensionTopology_isOpen_basic {X : Type*} {a : X} {τY : TopologicalSpace ({a}ᶜ : Set X)}
    {U : ℕ → Set ({a}ᶜ : Set X)} (hU_open : ∀ n, IsOpen[τY] (U n)) (hU_anti : Antitone U)
    (n : ℕ) :
    IsOpen[extensionTopology a τY U] (insert a ((↑) '' U n)) := by
  rw [extensionTopology_isOpen_iff hU_anti]
  refine ⟨?_, fun _ ↦ ⟨n, Subset.rfl⟩⟩
  have hpre : ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' (insert a ((↑) '' U n)) = U n := by
    ext y
    simp [show (y : X) ≠ a from y.2]
  rw [hpre]
  exact hU_open n

/-- The Alexander one-point extension topology `extensionTopology a τY U` induces `τY` on `{a}ᶜ`. -/
theorem extensionTopology_induced_compl_eq {X : Type*} {a : X}
    {τY : TopologicalSpace ({a}ᶜ : Set X)} (U : ℕ → Set ({a}ᶜ : Set X)) :
    (extensionTopology a τY U).induced ((↑) : ({a}ᶜ : Set X) → X) = τY := by
  ext V
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact hW.1
  · intro hV
    refine ⟨((↑) : ({a}ᶜ : Set X) → X) '' V, ⟨?_, fun ha ↦ ?_⟩,
      preimage_image_eq V Subtype.val_injective⟩
    · rwa [preimage_image_eq V Subtype.val_injective]
    · rcases ha with ⟨y, -, hya⟩
      exact False.elim (y.2 hya)

/-! ### Coarsening Constraint on Traces -/

private lemma nhdsWithin_compl_singleton_neBot_iff_not_isOpen {X : Type*}
    (σ : TopologicalSpace X) (a : X) :
    (@nhdsWithin X σ a {a}ᶜ).NeBot ↔ ¬ IsOpen[σ] ({a} : Set X) := by
  let : TopologicalSpace X := σ
  constructor
  · intro h hopen
    have h1 : ({a} : Set X) ∈ nhdsWithin a {a}ᶜ := mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds rfl)
    have h2 : ({a}ᶜ : Set X) ∈ nhdsWithin a {a}ᶜ := self_mem_nhdsWithin
    have h3 : ({a} ∩ {a}ᶜ : Set X) ∈ nhdsWithin a {a}ᶜ := inter_mem h1 h2
    rw [inter_compl_self] at h3
    exact h.ne (empty_mem_iff_bot.mp h3)
  · intro hnot
    rw [neBot_iff]
    intro hbot
    have hemp : (∅ : Set X) ∈ nhdsWithin a {a}ᶜ := by
      rw [hbot]
      trivial
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hemp
    rcases hemp with ⟨U, hU_nhds, hU_sub⟩
    have hU_eq : U = {a} := by
      ext x
      refine ⟨fun hxU ↦ ?_, fun hxa ↦ hxa ▸ mem_of_mem_nhds hU_nhds⟩
      by_contra hxa
      exact hU_sub ⟨hxU, hxa⟩
    rw [hU_eq] at hU_nhds
    refine hnot (isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_)
    rw [mem_singleton_iff.mp hx]
    exact hU_nhds

/-- If `a` is nonisolated in `τ_s`, then `sublevelTrace s` is an extension trace on `{a}ᶜ`
equipped with the `τ`-subspace topology. -/
theorem sublevelTrace_isExtensionTrace {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    (hnoniso : (@nhdsWithin X (gaugeTop hd hd1 s) a {a}ᶜ).NeBot) :
    @IsExtensionTrace ({a}ᶜ : Set X) (τ.induced ((↑) : ({a}ᶜ : Set X) → X))
      (sublevelTrace s) := by
  have hnot_open : ¬ IsOpen[gaugeTop hd hd1 s] ({a} : Set X) :=
    (nhdsWithin_compl_singleton_neBot_iff_not_isOpen (gaugeTop hd hd1 s) a).mp hnoniso
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsub : {x : X | s x < (1 / 2 : ℝ) ^ (n + 1)} ⊆ ({a} : Set X) := by
      intro x hx
      by_contra hxa
      have hmem : (⟨x, hxa⟩ : ({a}ᶜ : Set X)) ∈ sublevelTrace s n := hx
      rw [hempty] at hmem
      exact hmem
    have hmem_nhds : ({a} : Set X) ∈ @nhds X (gaugeTop hd hd1 s) a :=
      (gaugeTop_mem_nhds_self_iff hd hd1 s {a}).mpr
        ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity, hsub⟩
    let : TopologicalSpace X := gaugeTop hd hd1 s
    refine hnot_open (isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_)
    rw [mem_singleton_iff.mp hx]
    exact hmem_nhds
  · let : TopologicalSpace X := τ
    have hcont : Continuous (fun y : ({a}ᶜ : Set X) ↦ s y) :=
      s.continuous.comp continuous_subtype_val
    exact isOpen_lt hcont continuous_const
  · let : TopologicalSpace X := τ
    have hcont : Continuous (fun y : ({a}ᶜ : Set X) ↦ s y) :=
      s.continuous.comp continuous_subtype_val
    have hclosed : IsClosed {y : ({a}ᶜ : Set X) | s y ≤ (1 / 2 : ℝ) ^ (n + 2)} :=
      isClosed_le hcont continuous_const
    have hsub : sublevelTrace s (n + 1) ⊆ {y : ({a}ᶜ : Set X) | s y ≤ (1 / 2 : ℝ) ^ (n + 2)} := by
      intro y hy
      exact le_of_lt (show s y < (1 / 2 : ℝ) ^ (n + 2) from hy)
    refine (hclosed.closure_subset_iff.mpr hsub).trans fun y hy ↦ ?_
    rw [mem_sublevelTrace]
    have hpow : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (n + 1))
    linarith [show s y ≤ (1 / 2 : ℝ) ^ (n + 2) from hy]
  · ext y
    simp only [mem_iInter, mem_sublevelTrace, mem_empty_iff_false, iff_false, not_forall, not_lt]
    have hpos : 0 < s y := s.pos_of_ne y.2
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    exact ⟨n, hpow.trans hn.le⟩

private lemma insert_image_sublevelTrace_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (n : ℕ) :
    insert a (((↑) : ({a}ᶜ : Set X) → X) '' sublevelTrace s n) =
      {x : X | s x < (1 / 2 : ℝ) ^ (n + 1)} := by
  ext x
  simp only [mem_insert_iff, mem_image, mem_sublevelTrace, mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · rw [s.at_self]
      positivity
    · exact hy
  · intro hx
    rcases eq_or_ne x a with rfl | hxa
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hxa⟩, hx, rfl⟩

/-- For every continuous gauge `s ∈ 𝒢_a(τ)`, the Alexander one-point extension topology induced by
`sublevelTrace s` coincides with `τ_s`. -/
theorem extensionTopology_sublevelTrace_eq {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a) :
    extensionTopology a (τ.induced ((↑) : ({a}ᶜ : Set X) → X)) (sublevelTrace s) =
      gaugeTop hd hd1 s := by
  have hmet_tau : @MetrizableSpace X τ := by
    let : MetricSpace X := d
    cases hd
    infer_instance
  have ht1_tau : @T1Space X τ := by
    let : TopologicalSpace X := τ
    infer_instance
  ext W
  rw [extensionTopology_isOpen_iff (sublevelTrace_antitone s) W,
    gaugeTop_isOpen_iff hd hd1 s W]
  constructor
  · rintro ⟨hWY, haW⟩
    have hW_tau : IsOpen[τ] W := by
      rcases hWY with ⟨V, hV_tau, hVW⟩
      have hV_eq : V ∩ {a}ᶜ = W ∩ {a}ᶜ := by
        ext x
        by_cases hx : x = a
        · simp [hx]
        · have hx' : (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' V ↔
              (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' W := by
            rw [hVW]
          simpa [hx] using hx'
      have hW_compl : IsOpen[τ] (W ∩ {a}ᶜ) := by
        rw [← hV_eq]
        let : TopologicalSpace X := τ
        exact hV_tau.inter isOpen_compl_singleton
      by_cases ha : a ∈ W
      · obtain ⟨n, hn⟩ := haW ha
        rw [insert_image_sublevelTrace_eq s n] at hn
        have hsub_open : IsOpen[τ] {x : X | s x < (1 / 2 : ℝ) ^ (n + 1)} := by
          let : TopologicalSpace X := τ
          exact isOpen_lt s.continuous continuous_const
        have hW_eq : W = (W ∩ {a}ᶜ) ∪ {x : X | s x < (1 / 2 : ℝ) ^ (n + 1)} := by
          ext x
          by_cases hx : x = a
          · subst hx
            simp [ha, s.at_self]
          · simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_singleton_iff, hx,
              not_false_eq_true, and_true, mem_ofPred_eq]
            exact ⟨fun hxW ↦ Or.inl hxW, fun h ↦ h.elim id (fun h' ↦ hn h')⟩
        rw [hW_eq]
        let : TopologicalSpace X := τ
        exact hW_compl.union hsub_open
      · have hW_eq : W = W ∩ {a}ᶜ := by
          ext x
          by_cases hx : x = a <;> simp [hx, ha]
        rwa [hW_eq]
    refine ⟨hW_tau, ?_⟩
    by_cases ha : a ∈ W
    · right
      obtain ⟨n, hn⟩ := haW ha
      rw [insert_image_sublevelTrace_eq s n] at hn
      exact ⟨ha, (1 / 2 : ℝ) ^ (n + 1), by positivity, hn⟩
    · exact Or.inl ha
  · rintro ⟨hW_tau, ha | ⟨ha, ε, hε, hsub⟩⟩
    · refine ⟨?_, fun haW ↦ False.elim (ha haW)⟩
      let : TopologicalSpace X := τ
      exact hW_tau.preimage continuous_subtype_val
    · refine ⟨?_, fun _ ↦ ?_⟩
      · let : TopologicalSpace X := τ
        exact hW_tau.preimage continuous_subtype_val
      · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨n, ?_⟩
        rw [insert_image_sublevelTrace_eq s n]
        intro x hx
        have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
        exact hsub (lt_of_lt_of_le hx (hpow.trans hn.le))

private lemma exists_trace_gauge {Y : Type*} [MetricSpace Y] {U : ℕ → Set Y}
    (hU : IsExtensionTrace U) :
    ∃ sY : Y → ℝ, Continuous sY ∧ (∀ y, 0 < sY y) ∧
      (∀ n : ℕ, {y : Y | sY y < (1 / 2 : ℝ) ^ (n + 1)} ⊆ U n) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ n : ℕ, ∀ y ∈ U n, sY y < ε) := by
  classical
  let f : ℕ → Y → ℝ := fun n y ↦
    if _ : (U n)ᶜ.Nonempty then
      Metric.infDist y (closure (U (n + 1))) /
        (Metric.infDist y (closure (U (n + 1))) + Metric.infDist y (U n)ᶜ)
    else 0
  have hdenom_pos : ∀ (n : ℕ) (hne : (U n)ᶜ.Nonempty) (y : Y),
      0 < Metric.infDist y (closure (U (n + 1))) + Metric.infDist y (U n)ᶜ := by
    intro n hne y
    have hA_ne : (closure (U (n + 1))).Nonempty := (hU.nonempty (n + 1)).mono subset_closure
    have hB_closed : IsClosed (U n)ᶜ := (hU.isOpen n).isClosed_compl
    by_cases hyA : y ∈ closure (U (n + 1))
    · have hyB : y ∉ closure (U n)ᶜ := by
        rw [hB_closed.closure_eq]
        exact fun hyc ↦ hyc (hU.closure_succ_subset n hyA)
      have hpos : 0 < Metric.infDist y (U n)ᶜ :=
        (Metric.infDist_pos_iff_notMem_closure hne).mp hyB
      linarith [Metric.infDist_nonneg (x := y) (s := closure (U (n + 1)))]
    · have hyA' : y ∉ closure (closure (U (n + 1))) := by rwa [closure_closure]
      have hpos : 0 < Metric.infDist y (closure (U (n + 1))) :=
        (Metric.infDist_pos_iff_notMem_closure hA_ne).mp hyA'
      linarith [Metric.infDist_nonneg (x := y) (s := (U n)ᶜ)]
  have hf_cont : ∀ n : ℕ, Continuous (f n) := by
    intro n
    dsimp only [f]
    split_ifs with hne
    · refine Continuous.div (Metric.continuous_infDist_pt _)
        ((Metric.continuous_infDist_pt _).add (Metric.continuous_infDist_pt _))
        fun y ↦ (hdenom_pos n hne y).ne'
    · exact continuous_const
  have hf_bounds : ∀ (n : ℕ) (y : Y), 0 ≤ f n y ∧ f n y ≤ 1 := by
    intro n y
    dsimp only [f]
    split_ifs with hne
    · have hpos := hdenom_pos n hne y
      refine ⟨div_nonneg Metric.infDist_nonneg hpos.le,
        div_le_one_of_le₀ (le_add_of_nonneg_right Metric.infDist_nonneg) hpos.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf_succ : ∀ (n : ℕ) {y : Y}, y ∈ U (n + 1) → f n y = 0 := by
    intro n y hy
    dsimp only [f]
    split_ifs with hne
    · have h0 : Metric.infDist y (closure (U (n + 1))) = 0 :=
        Metric.infDist_zero_of_mem (subset_closure hy)
      simp [h0]
    · rfl
  have hf_compl : ∀ (n : ℕ) {y : Y}, y ∉ U n → f n y = 1 := by
    intro n y hy
    have hne : (U n)ᶜ.Nonempty := ⟨y, hy⟩
    dsimp only [f]
    simp only [hne, dite_true]
    have h0 : Metric.infDist y (U n)ᶜ = 0 := Metric.infDist_zero_of_mem hy
    have hpos : 0 < Metric.infDist y (closure (U (n + 1))) := by
      have h := hdenom_pos n hne y
      linarith
    rw [h0, add_zero, div_self hpos.ne']
  have hgeom_hasSum : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have h := hasSum_geometric_two' (1 : ℝ)
    have heq : (fun n : ℕ ↦ (1 : ℝ) / 2 / 2 ^ n) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
      ext n
      rw [div_eq_mul_inv, one_div, ← inv_pow, pow_succ']
    rwa [← heq]
  have hgeom_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := hgeom_hasSum.summable
  let sY : Y → ℝ := fun y ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * f n y
  have hsY_summable : ∀ y : Y, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * f n y) := by
    intro y
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (hf_bounds n y).1)
      (fun n ↦ mul_le_of_le_one_right (by positivity) (hf_bounds n y).2)
      hgeom_sum
  refine ⟨sY, ?_, ?_, ?_, ?_⟩
  · refine continuous_tsum (fun n ↦ continuous_const.mul (hf_cont n)) hgeom_sum fun n y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hf_bounds n y).1)]
    exact mul_le_of_le_one_right (by positivity) (hf_bounds n y).2
  · intro y
    have hy_not_iInter : y ∉ ⋂ n, U n := by
      rw [hU.iInter_eq_empty]
      exact notMem_empty y
    rw [mem_iInter, not_forall] at hy_not_iInter
    rcases hy_not_iInter with ⟨n, hy_not⟩
    have hle : (1 / 2 : ℝ) ^ (n + 1) * f n y ≤ sY y :=
      (hsY_summable y).le_tsum n fun k _ ↦ mul_nonneg (by positivity) (hf_bounds k y).1
    rw [hf_compl n hy_not, mul_one] at hle
    exact lt_of_lt_of_le (by positivity) hle
  · intro n y hy_lt
    have hy_lt' : sY y < (1 / 2 : ℝ) ^ (n + 1) := hy_lt
    by_contra hy_not
    have hle : (1 / 2 : ℝ) ^ (n + 1) * f n y ≤ sY y :=
      (hsY_summable y).le_tsum n fun k _ ↦ mul_nonneg (by positivity) (hf_bounds k y).1
    rw [hf_compl n hy_not, mul_one] at hle
    linarith
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n + 1, fun y hy ↦ ?_⟩
    have hsplit := (hsY_summable y).sum_add_tsum_nat_add (n + 1)
    have hfin0 : (∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (k + 1) * f k y) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hyk : y ∈ U (k + 1) := hU.antitone hk hy
      rw [hf_succ k hyk, mul_zero]
    have htail_eq :
        (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (k + 1))) =
          fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (n + 1) + 1) := by
      ext k
      rw [← pow_add]
      ring_nf
    have htail_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (n + 1) + 1)) := by
      rw [← htail_eq]
      exact hgeom_sum.mul_left _
    have htail_le :
        (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (n + 1) + 1) * f (k + (n + 1)) y) ≤
          ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (n + 1) + 1) := by
      refine Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (by positivity)
        (hf_bounds (k + (n + 1)) y).2) ?_ htail_sum
      exact Summable.comp_injective (hsY_summable y) (add_left_injective (n + 1))
    have htail_val : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (n + 1) + 1)) = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [← htail_eq, hgeom_sum.tsum_mul_left, hgeom_hasSum.tsum_eq, mul_one]
    have hle_pow : sY y ≤ (1 / 2 : ℝ) ^ (n + 1) := by
      change (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * f k y) ≤ _
      rw [← hsplit, hfin0, zero_add]
      exact htail_le.trans_eq htail_val
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    exact lt_of_le_of_lt (hle_pow.trans hpow) hn

private lemma extensionTopology_metrizableSpace_of_metricSpace {X : Type*} {a : X}
    [dY : MetricSpace ({a}ᶜ : Set X)]
    (hdY1 : ∀ x y : ({a}ᶜ : Set X), @dist ({a}ᶜ : Set X) dY.toDist x y ≤ 1)
    {U : ℕ → Set ({a}ᶜ : Set X)}
    (hU : @IsExtensionTrace ({a}ᶜ : Set X) dY.toUniformSpace.toTopologicalSpace U) :
    @MetrizableSpace X (extensionTopology a dY.toUniformSpace.toTopologicalSpace U) := by
  classical
  let dDist : X → X → ℝ := fun x y ↦
    if hx : x = a then (if y = a then 0 else 1)
    else if hy : y = a then 1
    else @dist ({a}ᶜ : Set X) dY.toDist ⟨x, hx⟩ ⟨y, hy⟩
  let d : MetricSpace X :=
    { dist := dDist
      dist_self := fun x ↦ by
        dsimp only [dDist]
        by_cases hx : x = a <;> simp [hx]
      dist_comm := fun x y ↦ by
        dsimp only [dDist]
        by_cases hx : x = a <;> by_cases hy : y = a
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy, dist_comm]
      dist_triangle := fun x y z ↦ by
        dsimp only [dDist]
        by_cases hx : x = a <;> by_cases hy : y = a <;> by_cases hz : z = a
        · simp [hx, hy, hz]
        · simp [hx, hy, hz]
        · simp [hx, hy, hz]
        · simp only [hx, hy, hz, dite_true, dite_false, ite_false]
          linarith [@dist_nonneg _ dY.toPseudoMetricSpace ⟨y, hy⟩ ⟨z, hz⟩]
        · simp [hx, hy, hz]
        · simp only [hx, hy, hz, dite_true, dite_false, ite_true, ite_false]
          linarith [hdY1 ⟨x, hx⟩ ⟨z, hz⟩]
        · simp only [hx, hy, hz, dite_true, dite_false, ite_true, ite_false]
          linarith [@dist_nonneg _ dY.toPseudoMetricSpace ⟨x, hx⟩ ⟨y, hy⟩]
        · simp only [hx, hy, hz, dite_false]
          exact @dist_triangle _ dY.toPseudoMetricSpace ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        dsimp only [dDist] at h
        by_cases hx : x = a <;> by_cases hy : y = a
        · exact hx.trans hy.symm
        · simp [hx, hy] at h
        · simp [hx, hy] at h
        · simp only [hx, hy, dite_false] at h
          exact congrArg Subtype.val (eq_of_dist_eq_zero h)
      edist_dist := fun x y ↦ by
        have hnn : 0 ≤ dDist x y := by
          dsimp only [dDist]
          split_ifs
          · exact le_rfl
          · exact zero_le_one
          · exact zero_le_one
          · exact dist_nonneg
        rw [ENNReal.ofReal_eq_coe_nnreal hnn] }
  have hd_le_one : ∀ x y : X, @dist X d.toDist x y ≤ 1 := fun x y ↦ by
    change dDist x y ≤ 1
    dsimp only [dDist]
    split_ifs
    · norm_num
    · exact le_rfl
    · exact le_rfl
    · exact hdY1 _ _
  have hdist_sub : ∀ {x y : X} (hx : x ≠ a) (hy : y ≠ a),
      @dist X d.toDist x y = @dist ({a}ᶜ : Set X) dY.toDist ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    change dDist x y = _
    dsimp only [dDist]
    simp [hx, hy]
  obtain ⟨sY, hsY_cont, hsY_pos, hsY_sublevel_subset, hsY_trace_subset⟩ :=
    @exists_trace_gauge ({a}ᶜ : Set X) dY U hU
  let s : X → ℝ := fun x ↦ if hx : x = a then 0 else sY ⟨x, hx⟩
  have hs_nonneg : ∀ x : X, 0 ≤ s x := fun x ↦ by
    by_cases hx : x = a
    · simp [s, hx]
    · simp [s, hx, (hsY_pos ⟨x, hx⟩).le]
  have hs_at_a : s a = 0 := by simp [s]
  have hs_pos_of_ne : ∀ {x : X}, x ≠ a → 0 < s x := fun {x} hx ↦ by
    simp only [s, hx, dite_false]
    exact hsY_pos ⟨x, hx⟩
  have hs_coe : ∀ {x : X} (hx : x ≠ a), s x = sY ⟨x, hx⟩ := fun {x} hx ↦ by
    simp only [s, hx, dite_false]
  let φ : X → MetricCone X := fun x ↦ MetricCone.mk x ⟨s x, hs_nonneg x⟩
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    rcases Quotient.exact (s := coneSetoid X) hxy with ⟨hx0, hy0⟩ | ⟨hxy', _⟩
    · have hx_a : x = a := by
        by_contra hx
        exact (hs_pos_of_ne hx).ne' hx0
      have hy_a : y = a := by
        by_contra hy
        exact (hs_pos_of_ne hy).ne' hy0
      exact hx_a.trans hy_a.symm
    · exact hxy'
  let ρ : MetricSpace X := @MetricSpace.induced X (MetricCone X) φ hφ_inj
    (@coneMetricSpace X d hd_le_one)
  have hρ_dist : ∀ x y : X,
      @dist X ρ.toDist x y = |s x - s y| + min (s x) (s y) * @dist X d.toDist x y :=
    fun _ _ ↦ rfl
  have hρ_dist_a : ∀ x : X, @dist X ρ.toDist a x = s x := fun x ↦ by
    rw [hρ_dist, hs_at_a, zero_sub, abs_neg, abs_of_nonneg (hs_nonneg x),
      min_eq_left (hs_nonneg x), zero_mul, add_zero]
  have hρ_dist_right_a : ∀ x : X, @dist X ρ.toDist x a = s x := fun x ↦ by
    rw [@dist_comm X ρ.toPseudoMetricSpace x a, hρ_dist_a]
  have hU_anti : Antitone U :=
    @IsExtensionTrace.antitone ({a}ᶜ : Set X) dY.toUniformSpace.toTopologicalSpace U hU
  have htop_eq :
      ρ.toUniformSpace.toTopologicalSpace =
        extensionTopology a dY.toUniformSpace.toTopologicalSpace U := by
    ext W
    rw [@extensionTopology_isOpen_iff X a dY.toUniformSpace.toTopologicalSpace U hU_anti W]
    let : MetricSpace X := ρ
    rw [Metric.isOpen_iff]
    constructor
    · intro hW
      refine ⟨?_, fun haW ↦ ?_⟩
      · rw [@Metric.isOpen_iff ({a}ᶜ : Set X) dY.toPseudoMetricSpace]
        intro y hyW
        obtain ⟨ε, hε, hball⟩ := hW (y : X) hyW
        have hsY_at :
            @ContinuousAt ({a}ᶜ : Set X) ℝ dY.toUniformSpace.toTopologicalSpace _ sY y :=
          @Continuous.continuousAt ({a}ᶜ : Set X) ℝ dY.toUniformSpace.toTopologicalSpace _ sY y
            hsY_cont
        obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
          (@Metric.continuousAt_iff ({a}ᶜ : Set X) ℝ dY.toPseudoMetricSpace _ sY y).mp
            hsY_at (ε / 2) (half_pos hε)
        have hsy_pos : 0 < sY y := hsY_pos y
        refine ⟨min δ₁ (ε / (2 * sY y)), lt_min hδ₁ (div_pos hε (by positivity)), fun z hz ↦ ?_⟩
        rw [@Metric.mem_ball ({a}ᶜ : Set X) dY.toPseudoMetricSpace] at hz
        have h1 : @dist X ρ.toDist (z : X) (y : X) ≤
            |sY z - sY y| + sY y * @dist ({a}ᶜ : Set X) dY.toDist z y := by
          rw [hρ_dist, hs_coe z.2, hs_coe y.2, hdist_sub z.2 y.2]
          have hd_nn : 0 ≤ @dist ({a}ᶜ : Set X) dY.toDist z y :=
            @dist_nonneg ({a}ᶜ : Set X) dY.toPseudoMetricSpace z y
          linarith [mul_le_mul_of_nonneg_right (min_le_right (sY z) (sY y)) hd_nn]
        have h2 : |sY z - sY y| < ε / 2 := by
          simpa [Real.dist_eq] using hδ₁_spec (lt_of_lt_of_le hz (min_le_left _ _))
        have h3 : sY y * @dist ({a}ᶜ : Set X) dY.toDist z y < ε / 2 := by
          have hz2 : @dist ({a}ᶜ : Set X) dY.toDist z y < ε / (2 * sY y) :=
            lt_of_lt_of_le hz (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at hz2
          linarith
        exact hball (show @dist X ρ.toDist (z : X) (y : X) < ε by linarith)
      · obtain ⟨ε, hε, hball⟩ := hW a haW
        obtain ⟨n, hn⟩ := hsY_trace_subset hε
        refine ⟨n, ?_⟩
        rintro x (rfl | ⟨y, hy, rfl⟩)
        · exact haW
        · refine hball ?_
          rw [Metric.mem_ball, hρ_dist_right_a, hs_coe y.2]
          exact hn y hy
    · rintro ⟨hWY, haW⟩ x hxW
      rcases eq_or_ne x a with hxa_eq | hxa
      · rw [hxa_eq] at hxW ⊢
        obtain ⟨n, hn⟩ := haW hxW
        refine ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity, fun z hz ↦ ?_⟩
        rw [Metric.mem_ball, hρ_dist_right_a] at hz
        by_cases hza : z = a
        · rwa [hza]
        · rw [hs_coe hza] at hz
          exact hn (Or.inr ⟨⟨z, hza⟩, hsY_sublevel_subset n hz, rfl⟩)
      · rw [@Metric.isOpen_iff ({a}ᶜ : Set X) dY.toPseudoMetricSpace] at hWY
        obtain ⟨δ, hδ, hball⟩ := hWY ⟨x, hxa⟩ hxW
        have hsx_pos : 0 < s x := hs_pos_of_ne hxa
        refine ⟨min (s x / 2) (s x / 2 * δ), lt_min (half_pos hsx_pos) (by positivity),
          fun z hz ↦ ?_⟩
        rw [Metric.mem_ball] at hz
        have hzx1 : @dist X ρ.toDist z x < s x / 2 := lt_of_lt_of_le hz (min_le_left _ _)
        have hzx2 : @dist X ρ.toDist z x < s x / 2 * δ := lt_of_lt_of_le hz (min_le_right _ _)
        have hxz1 : @dist X ρ.toDist x z < s x / 2 := by
          rwa [@dist_comm X ρ.toPseudoMetricSpace x z]
        have hxz2 : @dist X ρ.toDist x z < s x / 2 * δ := by
          rwa [@dist_comm X ρ.toPseudoMetricSpace x z]
        have hd_nn : 0 ≤ @dist X d.toDist x z := @dist_nonneg X d.toPseudoMetricSpace x z
        have hmin_nn : 0 ≤ min (s x) (s z) := le_min (hs_nonneg x) (hs_nonneg z)
        rw [hρ_dist] at hxz1 hxz2
        have habs_lt : |s x - s z| < s x / 2 := by nlinarith [mul_nonneg hmin_nn hd_nn]
        have hsz_gt : s x / 2 < s z := by linarith [le_abs_self (s x - s z)]
        have hza : z ≠ a := fun h ↦ by
          rw [h, hs_at_a] at hsz_gt
          linarith
        have hmin_ge : s x / 2 ≤ min (s x) (s z) := le_min (half_le_self (hs_nonneg x)) hsz_gt.le
        have hmul_lt : s x / 2 * @dist X d.toDist x z < s x / 2 * δ := by
          have hlow : s x / 2 * @dist X d.toDist x z ≤
              |s x - s z| + min (s x) (s z) * @dist X d.toDist x z := by
            nlinarith [abs_nonneg (s x - s z), mul_le_mul_of_nonneg_right hmin_ge hd_nn]
          exact lt_of_le_of_lt hlow hxz2
        have hd_lt : @dist ({a}ᶜ : Set X) dY.toDist ⟨z, hza⟩ ⟨x, hxa⟩ < δ := by
          rw [← hdist_sub hza hxa, @dist_comm X d.toPseudoMetricSpace z x]
          exact lt_of_mul_lt_mul_left hmul_lt (half_pos hsx_pos).le
        exact hball hd_lt
  rw [← htop_eq]
  let : MetricSpace X := ρ
  infer_instance

/-- Alexander's metrization theorem for an extension trace on `{a}ᶜ` (cf. `[HJW, Theorem 3.3]`):
if `τY` is a metrizable topology on `{a}ᶜ` and `U` is an extension trace on `{a}ᶜ`, then the
one-point extension topology `extensionTopology a τY U` on `X` is metrizable. -/
theorem extensionTopology_metrizableSpace_of_metrizableSpace {X : Type*} {a : X}
    (τY : TopologicalSpace ({a}ᶜ : Set X)) [@MetrizableSpace ({a}ᶜ : Set X) τY]
    {U : ℕ → Set ({a}ᶜ : Set X)} (hU : @IsExtensionTrace ({a}ᶜ : Set X) τY U) :
    @MetrizableSpace X (extensionTopology a τY U) := by
  obtain ⟨dY, hdY, hdY1⟩ := @exists_compatible_metric_le_one ({a}ᶜ : Set X) τY ‹_›
  rw [← hdY]
  exact @extensionTopology_metrizableSpace_of_metricSpace X a dY hdY1 U (hdY ▸ hU)

/-- When `(X, τ)` is metrizable and `U` is an extension trace on `{a}ᶜ` with its `τ`-subspace
topology, `extensionTopology a (τ.induced (↑)) U` is metrizable. -/
theorem extensionTopology_metrizableSpace {X : Type*}
    [τ : TopologicalSpace X] [MetrizableSpace X] {a : X} {U : ℕ → Set ({a}ᶜ : Set X)}
    (hU : @IsExtensionTrace ({a}ᶜ : Set X) (τ.induced ((↑) : ({a}ᶜ : Set X) → X)) U) :
    @MetrizableSpace X (extensionTopology a (τ.induced ((↑) : ({a}ᶜ : Set X) → X)) U) :=
  extensionTopology_metrizableSpace_of_metrizableSpace _ hU

/-- An extension trace `U` on `{a}ᶜ` defines a one-point localized metrizable coarsening in
`ℒ^m_a(τ)` if and only if `insert a ((↑) '' U n)` is `τ`-open for every `n : ℕ`. -/
theorem isLocalizedMetrizableCoarsening_extensionTopology_iff {X : Type*}
    [τ : TopologicalSpace X] [MetrizableSpace X] {a : X} {U : ℕ → Set ({a}ᶜ : Set X)}
    (hU : @IsExtensionTrace ({a}ᶜ : Set X) (τ.induced ((↑) : ({a}ᶜ : Set X) → X)) U) :
    IsLocalizedMetrizableCoarsening τ a
        (extensionTopology a (τ.induced ((↑) : ({a}ᶜ : Set X) → X)) U) ↔
      ∀ n : ℕ, IsOpen[τ] (insert a (((↑) : ({a}ᶜ : Set X) → X) '' U n)) := by
  let τY : TopologicalSpace ({a}ᶜ : Set X) := τ.induced ((↑) : ({a}ᶜ : Set X) → X)
  have hmet : @MetrizableSpace X (extensionTopology a τY U) :=
    extensionTopology_metrizableSpace hU
  constructor
  · intro hloc n
    exact hloc.isOpen_of_isOpen
      (@extensionTopology_isOpen_basic X a τY U (fun m ↦ hU.isOpen m) hU.antitone n)
  · intro hbasic
    refine ⟨hmet, fun W hW ↦ ?_, @extensionTopology_induced_compl_eq X a τY U⟩
    rw [@extensionTopology_isOpen_iff X a τY U hU.antitone W] at hW
    rcases hW with ⟨hWY, haW⟩
    rcases hWY with ⟨V, hV_tau, hVW⟩
    have hV_eq : V ∩ {a}ᶜ = W ∩ {a}ᶜ := by
      ext x
      by_cases hx : x = a
      · simp [hx]
      · have hx' : (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' V ↔
            (⟨x, hx⟩ : ({a}ᶜ : Set X)) ∈ ((↑) : ({a}ᶜ : Set X) → X) ⁻¹' W := by
          rw [hVW]
        simpa [hx] using hx'
    have hW_compl : IsOpen[τ] (W ∩ {a}ᶜ) := by
      rw [← hV_eq]
      exact hV_tau.inter isOpen_compl_singleton
    by_cases ha : a ∈ W
    · obtain ⟨n, hn⟩ := haW ha
      have hW_eq : W = insert a (((↑) : ({a}ᶜ : Set X) → X) '' U n) ∪ (W ∩ {a}ᶜ) := by
        ext x
        by_cases hx : x = a
        · subst hx
          simp [ha]
        · simp only [mem_union, mem_insert_iff, mem_image, mem_inter_iff, mem_compl_iff,
            mem_singleton_iff, hx, false_or, not_false_eq_true, and_true]
          exact ⟨fun hxW ↦ Or.inr hxW,
            fun h ↦ h.elim (fun ⟨y, hy, hyx⟩ ↦ hn (Or.inr ⟨y, hy, hyx⟩)) id⟩
      rw [hW_eq]
      exact (hbasic n).union hW_compl
    · have hW_eq : W = W ∩ {a}ᶜ := by
        ext x
        by_cases hx : x = a <;> simp [hx, ha]
      rwa [hW_eq]

/-- Characterization of when a topology `σ` generated by an extension trace `U` on `{a}ᶜ` belongs
to `ℒ^m_a(τ)`. -/
theorem isLocalizedMetrizableCoarsening_iff_of_eq_extensionTopology {X : Type*}
    [τ : TopologicalSpace X] [MetrizableSpace X] {a : X} {U : ℕ → Set ({a}ᶜ : Set X)}
    (hU : @IsExtensionTrace ({a}ᶜ : Set X) (τ.induced ((↑) : ({a}ᶜ : Set X) → X)) U)
    {σ : TopologicalSpace X}
    (hgen : σ = extensionTopology a (τ.induced ((↑) : ({a}ᶜ : Set X) → X)) U) :
    IsLocalizedMetrizableCoarsening τ a σ ↔
      ∀ n : ℕ, IsOpen[τ] (insert a (((↑) : ({a}ᶜ : Set X) → X) '' U n)) := by
  subst hgen
  exact isLocalizedMetrizableCoarsening_extensionTopology_iff hU

/-! ### Comparison of Isolated and Nonisolated Basepoints -/

/-- If `a` is nonisolated in `τ`, then `a` remains nonisolated in every one-point localized
metrizable coarsening `σ` of `τ` at `a`. -/
theorem IsLocalizedMetrizableCoarsening.not_isOpen_singleton_of_not_isOpen {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsLocalizedMetrizableCoarsening τ a σ) (ha : ¬ IsOpen[τ] ({a} : Set X)) :
    ¬ IsOpen[σ] ({a} : Set X) :=
  fun hσ ↦ ha (h.isOpen_of_isOpen hσ)

/-- Neighborhood-filter formulation of nonisolation preservation: if `{a}ᶜ` accumulates at `a` in
`τ`, it also accumulates at `a` in every localized metrizable coarsening `σ` at `a`. -/
theorem IsLocalizedMetrizableCoarsening.nhdsWithin_compl_singleton_neBot {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsLocalizedMetrizableCoarsening τ a σ) (ha : (@nhdsWithin X τ a {a}ᶜ).NeBot) :
    (@nhdsWithin X σ a {a}ᶜ).NeBot :=
  ha.mono (inf_le_inf_right _ (nhds_mono h.le))

/-- If `a` is nonisolated in `τ`, then `{a}ᶜ` is dense in `(X, σ)` for every localized metrizable
coarsening `σ` at `a`. -/
theorem IsLocalizedMetrizableCoarsening.dense_compl_singleton_of_not_isOpen {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsLocalizedMetrizableCoarsening τ a σ) (ha : ¬ IsOpen[τ] ({a} : Set X)) :
    @Dense X σ ({a}ᶜ : Set X) := by
  let : TopologicalSpace X := σ
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_cases hU_sub : U ⊆ ({a} : Set X)
  · rcases hUne with ⟨x, hxU⟩
    have hxa : x = a := mem_singleton_iff.mp (hU_sub hxU)
    have hU_eq : U = {a} := Subset.antisymm hU_sub (singleton_subset_iff.mpr (hxa ▸ hxU))
    exact False.elim (h.not_isOpen_singleton_of_not_isOpen ha (hU_eq ▸ hU))
  · rw [not_subset] at hU_sub
    rcases hU_sub with ⟨x, hxU, hxa⟩
    exact ⟨x, hxU, hxa⟩

/-- If `a` is isolated in `τ`, then `a` remains isolated in a localized metrizable coarsening `σ`
of `τ` at `a` if and only if `σ = τ`. -/
theorem IsLocalizedMetrizableCoarsening.isOpen_singleton_iff_eq {X : Type*}
    {τ : TopologicalSpace X} {a : X} {σ : TopologicalSpace X}
    (h : IsLocalizedMetrizableCoarsening τ a σ) (ha : IsOpen[τ] ({a} : Set X)) :
    IsOpen[σ] ({a} : Set X) ↔ σ = τ := by
  refine ⟨fun ha_sig ↦ le_antisymm ?_ h.le, fun heq ↦ heq ▸ ha⟩
  have hcompl_tau : IsOpen[τ] ({a}ᶜ : Set X) := h.isOpen_of_isOpen h.isOpen_compl_singleton
  intro W hW
  have hW_compl : IsOpen[σ] (W ∩ {a}ᶜ) := by
    refine (h.isOpen_iff_of_notMem (U := W ∩ {a}ᶜ) fun hmem ↦ hmem.2 rfl).mpr ?_
    exact @IsOpen.inter X τ W {a}ᶜ hW hcompl_tau
  by_cases haW : a ∈ W
  · have hW_eq : W = (W ∩ {a}ᶜ) ∪ {a} := by
      ext x
      by_cases hx : x = a <;> simp [hx, haW]
    rw [hW_eq]
    let : TopologicalSpace X := σ
    exact hW_compl.union ha_sig
  · have hW_eq : W = W ∩ {a}ᶜ := by
      ext x
      by_cases hx : x = a <;> simp [hx, haW]
    rwa [hW_eq]

/-- Bundled form of isolated-point rigidity: if `a` is isolated in `τ`, then `τ` (`⊤`) is the
unique element of `LocalizedMetrizableCoarsening τ a` in which `a` remains isolated. -/
theorem LocalizedMetrizableCoarsening.isOpen_singleton_iff_eq_top {X : Type*}
    {τ : TopologicalSpace X} [@MetrizableSpace X τ] {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) (ha : IsOpen[τ] ({a} : Set X)) :
    IsOpen[σ.top] ({a} : Set X) ↔ σ = ⊤ := by
  rw [σ.isLocalized.isOpen_singleton_iff_eq ha, LocalizedMetrizableCoarsening.ext_iff,
    LocalizedMetrizableCoarsening.top_top]

/-! ### Strictness Criterion -/

private lemma forall_lt_iff_nonempty_sInf_eq_zero {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (U : Set X) :
    (∀ δ > 0, ∃ x ∉ U, s x < δ) ↔ Uᶜ.Nonempty ∧ sInf (s '' Uᶜ) = 0 := by
  have hbdd : BddBelow (s '' Uᶜ) := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact s.nonneg x⟩
  constructor
  · intro h
    obtain ⟨x₀, hx₀U, -⟩ := h 1 zero_lt_one
    have hne : Uᶜ.Nonempty := ⟨x₀, hx₀U⟩
    refine ⟨hne, le_antisymm ?_ ?_⟩
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨x, hxU, hxlt⟩ := h δ hδ
      have hle : sInf (s '' Uᶜ) ≤ s x := csInf_le hbdd ⟨x, hxU, rfl⟩
      linarith
    · refine Real.sInf_nonneg ?_
      rintro _ ⟨x, -, rfl⟩
      exact s.nonneg x
  · rintro ⟨hne, hinf⟩ δ hδ
    have hne_img : (s '' Uᶜ).Nonempty := hne.image s
    have hlt : sInf (s '' Uᶜ) < δ := by linarith
    obtain ⟨_, ⟨x, hxU, rfl⟩, hxlt⟩ := exists_lt_of_csInf_lt hne_img hlt
    exact ⟨x, hxU, hxlt⟩

private lemma forall_lt_iff_iInf_ennreal_eq_zero {X : Type*} {τ : TopologicalSpace X} {a : X}
    (s : ContinuousGauge τ a) (U : Set X) :
    (∀ δ > 0, ∃ x ∉ U, s x < δ) ↔
      (⨅ x : {x : X // x ∉ U}, ENNReal.ofReal (s x)) = 0 := by
  constructor
  · intro h
    rw [← le_zero_iff]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨x, hxU, hxlt⟩ := h (ε : ℝ) (NNReal.coe_pos.mpr hε)
    have hle : (⨅ y : {y : X // y ∉ U}, ENNReal.ofReal (s y)) ≤ ENNReal.ofReal (s x) :=
      iInf_le (fun y : {y : X // y ∉ U} ↦ ENNReal.ofReal (s y)) ⟨x, hxU⟩
    have hofReal : ENNReal.ofReal (s x) ≤ (ε : ENNReal) :=
      (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr hxlt.le
    simpa only [zero_add] using hle.trans hofReal
  · intro hinf δ hδ
    have hlt : (⨅ x : {x : X // x ∉ U}, ENNReal.ofReal (s x)) < ENNReal.ofReal δ := by
      rw [hinf]
      exact ENNReal.ofReal_pos.mpr hδ
    obtain ⟨⟨x, hxU⟩, hxlt⟩ := iInf_lt_iff.mp hlt
    exact ⟨x, hxU, (ENNReal.ofReal_lt_ofReal_iff hδ).mp hxlt⟩

private lemma exists_seq_tendsto_of_exists_isOpen_forall_lt {X : Type*} {τ : TopologicalSpace X}
    {a : X} {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top)
    (hU_ex : ∃ U : Set X, IsOpen[τ] U ∧ a ∈ U ∧ ∀ δ > 0, ∃ x ∉ U, s x < δ) :
    ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ≠ a) ∧
      IsClosed[τ] (Set.range x) ∧ @DiscreteTopology (Set.range x) (τ.induced (↑)) ∧
      Tendsto x atTop (@nhds X σ.top a) := by
  rcases hU_ex with ⟨U, hU_tau, haU, hU_inf⟩
  choose y hy_notU hy_lt using fun n : ℕ ↦ hU_inf (1 / (n + 1 : ℝ)) (by positivity)
  have hy_ne : ∀ n, y n ≠ a := fun n hya ↦ hy_notU n (hya ▸ haU)
  have hy_pos : ∀ n, 0 < s (y n) := fun n ↦ s.pos_of_ne (hy_ne n)
  have hsy_tendsto : Tendsto (fun n ↦ s (y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ s.nonneg (y n)) (fun n ↦ (hy_lt n).le)
  have hy_tendsto : Tendsto y atTop (@nhds X σ.top a) := by
    rw [← hσ, @tendsto_iff_dist_tendsto_zero X ℕ (gaugeMetric hd hd1 s).toPseudoMetricSpace]
    have heq : (fun n ↦ @dist X (gaugeMetric hd hd1 s).toDist (y n) a) = fun n ↦ s (y n) :=
      funext fun n ↦ gaugeMetric_dist_self_right hd hd1 s (y n)
    rwa [heq]
  have hextract : ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun n ↦ s (y (φ n))) := by
    have hstep : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ s (y k) < s (y m) := by
      intro m
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hsy_tendsto) (s (y m)) (hy_pos m)
      refine ⟨max (m + 1) M, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _), ?_⟩
      have hdist := hM (max (m + 1) M) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    choose next hnext_gt hnext_lt using hstep
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
    exact ⟨φ, strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n),
      strictAnti_nat_of_succ_lt fun n ↦ hnext_lt (φ n)⟩
  rcases hextract with ⟨φ, hφ_mono, hφ_anti⟩
  let x : ℕ → X := fun n ↦ y (φ n)
  have hx_inj : Function.Injective x := fun m n hmn ↦
    hφ_anti.injective (congrArg s hmn)
  have hx_ne : ∀ n, x n ≠ a := fun n ↦ hy_ne (φ n)
  have hx_notU : ∀ n, x n ∉ U := fun n ↦ hy_notU (φ n)
  have hx_tendsto : Tendsto x atTop (@nhds X σ.top a) :=
    hy_tendsto.comp hφ_mono.tendsto_atTop
  have hmet_tau : @MetrizableSpace X τ := by
    let : MetricSpace X := d
    cases hd
    infer_instance
  have hfc_tau : @FirstCountableTopology X τ := by
    let : TopologicalSpace X := τ
    infer_instance
  have ht2_tau : @T2Space X τ := by
    let : TopologicalSpace X := τ
    infer_instance
  have ht2_sig : @T2Space X σ.top := by
    let : TopologicalSpace X := σ.top
    have : MetrizableSpace X := σ.metrizableSpace
    infer_instance
  have hnoAcc : ∀ b : X, ¬ @AccPt X τ b (𝓟 (Set.range x)) := by
    intro b hb
    have hba : b ≠ a := by
      intro hba
      subst hba
      have hmem : U ∈ @nhds X τ b := @IsOpen.mem_nhds X τ b U hU_tau haU
      rw [@accPt_iff_nhds X τ] at hb
      rcases hb U hmem with ⟨z, ⟨hzU, ⟨n, rfl⟩⟩, -⟩
      exact hx_notU n hzU
    have hb_clos : b ∈ @closure X τ (Set.range x \ {b}) := by
      rw [@mem_closure_iff_nhds X τ]
      intro V hV
      rw [@accPt_iff_nhds X τ] at hb
      rcases hb V hV with ⟨z, ⟨hzV, hzx⟩, hzb⟩
      exact ⟨z, hzV, hzx, hzb⟩
    obtain ⟨z, hz_mem, hz_tendsto⟩ :=
      @mem_closure_iff_seq_limit X τ inferInstance (Set.range x \ {b}) b |>.mp hb_clos
    choose ψ hψ using fun k : ℕ ↦ (hz_mem k).1
    have hψ_atTop : Tendsto ψ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      have hfin : {k : ℕ | ψ k ≤ M}.Finite := by
        have hsub : {k : ℕ | ψ k ≤ M} ⊆ ⋃ m ∈ Finset.range (M + 1), {k : ℕ | ψ k = m} := by
          intro k hk
          simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq]
          exact ⟨ψ k, Nat.lt_succ_of_le hk, rfl⟩
        refine Finite.subset (Finset.finite_toSet _ |>.biUnion fun m _ ↦ ?_) hsub
        by_contra hinf
        have hinf' : {k : ℕ | ψ k = m}.Infinite := hinf
        let e := hinf'.natEmbedding
        have he_atTop : Tendsto (fun j ↦ (e j).1) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro B
          obtain ⟨K, hK⟩ := ((Finset.range (B + 1)).preimage (fun j ↦ (e j).1)
            (Subtype.val_injective.comp e.injective).injOn).bddAbove
          refine ⟨K + 1, fun j hj ↦ ?_⟩
          by_contra hlt
          have hmem_pre : j ∈ (Finset.range (B + 1)).preimage (fun j ↦ (e j).1)
              (Subtype.val_injective.comp e.injective).injOn :=
            Finset.mem_preimage.mpr (Finset.mem_range.mpr (by omega))
          have hj_le : j ≤ K := hK hmem_pre
          omega
        have hsubseq : Tendsto (fun j ↦ z (e j)) atTop (@nhds X τ b) :=
          hz_tendsto.comp he_atTop
        have hconst : (fun j ↦ z (e j)) = fun _ ↦ x m := by
          ext j
          rw [← hψ (e j), (e j).2]
        rw [hconst] at hsubseq
        have hxm_eq_b : x m = b := by
          let : TopologicalSpace X := τ
          exact tendsto_const_nhds_iff.mp hsubseq
        have hk0 : z (e 0) = b := by
          rw [← hψ (e 0), (e 0).2, hxm_eq_b]
        exact (hz_mem (e 0)).2 hk0
      obtain ⟨N, hN⟩ := hfin.bddAbove
      refine ⟨N + 1, fun k hk ↦ ?_⟩
      by_contra hlt
      have hk_le : k ≤ N := hN (show ψ k ≤ M by omega)
      omega
    have hz_sig_b : Tendsto z atTop (@nhds X σ.top b) :=
      hz_tendsto.mono_right (nhds_mono σ.isLocalized.le)
    have hz_sig_a : Tendsto z atTop (@nhds X σ.top a) := by
      have hz_eq : z = x ∘ ψ := funext fun k ↦ (hψ k).symm
      rw [hz_eq]
      exact hx_tendsto.comp hψ_atTop
    let : TopologicalSpace X := σ.top
    exact hba (tendsto_nhds_unique hz_sig_b hz_sig_a)
  let : TopologicalSpace X := τ
  refine ⟨x, hx_inj, hx_ne, ?_, ?_, hx_tendsto⟩
  · exact isClosed_iff_accPt.mpr fun b hb ↦ False.elim (hnoAcc b hb)
  · exact discreteTopology_of_noAccPts fun b _ ↦ hnoAcc b

/-- Five-way equivalence characterizing when a one-point localized metrizable coarsening
`σ ∈ ℒ^m_a(τ)` represented by a continuous gauge `s` is strict (`σ ⊂neq τ`). -/
theorem strictness_criterion_tfae {X : Type*} {τ : TopologicalSpace X} {a : X}
    {d : MetricSpace X} (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top) :
    [ IsStrictLocalizedMetrizableCoarsening τ a σ.top,
      ∃ U : Set X, IsOpen[τ] U ∧ a ∈ U ∧ ∀ δ > 0, ∃ x ∉ U, s x < δ,
      ∃ U : Set X, IsOpen[τ] U ∧ a ∈ U ∧ Uᶜ.Nonempty ∧ sInf (s '' Uᶜ) = 0,
      ∃ U : Set X, IsOpen[τ] U ∧ a ∈ U ∧ (⨅ x : {x : X // x ∉ U}, ENNReal.ofReal (s x)) = 0,
      ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ≠ a) ∧
        IsClosed[τ] (Set.range x) ∧ @DiscreteTopology (Set.range x) (τ.induced (↑)) ∧
        Tendsto x atTop (@nhds X σ.top a)
    ].TFAE := by
  tfae_have 1 → 2 := by
    intro hstrict
    by_contra hno
    push Not at hno
    refine hstrict.ne (le_antisymm ?_ σ.isLocalized.le)
    rw [← hσ]
    intro U hU
    rw [gaugeTop_isOpen_iff hd hd1 s U]
    refine ⟨hU, ?_⟩
    by_cases ha : a ∈ U
    · obtain ⟨δ, hδ, hspec⟩ := hno U hU ha
      refine Or.inr ⟨ha, δ, hδ, fun x hx ↦ ?_⟩
      by_contra hxU
      exact not_lt_of_ge (hspec x hxU) hx
    · exact Or.inl ha
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨U, hU, ha, h⟩
      exact ⟨U, hU, ha, (forall_lt_iff_nonempty_sInf_eq_zero s U).mp h⟩
    · rintro ⟨U, hU, ha, h⟩
      exact ⟨U, hU, ha, (forall_lt_iff_nonempty_sInf_eq_zero s U).mpr h⟩
  tfae_have 2 ↔ 4 := by
    constructor
    · rintro ⟨U, hU, ha, h⟩
      exact ⟨U, hU, ha, (forall_lt_iff_iInf_ennreal_eq_zero s U).mp h⟩
    · rintro ⟨U, hU, ha, h⟩
      exact ⟨U, hU, ha, (forall_lt_iff_iInf_ennreal_eq_zero s U).mpr h⟩
  tfae_have 2 → 5 := exists_seq_tendsto_of_exists_isOpen_forall_lt hd hd1 s hσ
  tfae_have 5 → 1 := by
    rintro ⟨x, -, hx_ne, hclosed, -, hx_tendsto⟩
    refine ⟨σ.isLocalized, fun heq ↦ ?_⟩
    rw [heq] at hx_tendsto
    have ha_mem : a ∈ (Set.range x)ᶜ := by
      rintro ⟨n, hn⟩
      exact hx_ne n hn
    have hopen : IsOpen[τ] (Set.range x)ᶜ := @IsClosed.isOpen_compl X τ (Set.range x) hclosed
    have hev : ∀ᶠ n in atTop, x n ∈ (Set.range x)ᶜ :=
      hx_tendsto (@IsOpen.mem_nhds X τ a (Set.range x)ᶜ hopen ha_mem)
    rw [eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    exact hN N le_rfl ⟨N, rfl⟩
  tfae_finish

/-- Strictness criterion via existence of a `τ`-open neighborhood `U` of `a` outside which `s`
takes arbitrarily small positive values. -/
theorem isStrictLocalizedMetrizableCoarsening_iff_exists_isOpen_forall_lt {X : Type*}
    {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top) :
    IsStrictLocalizedMetrizableCoarsening τ a σ.top ↔
      ∃ U : Set X, IsOpen[τ] U ∧ a ∈ U ∧ ∀ δ > 0, ∃ x ∉ U, s x < δ :=
  (strictness_criterion_tfae hd hd1 s hσ).out 1 2

/-- Strictness criterion via guarded `ℝ`-infimum `sInf (s '' Uᶜ) = 0` outside a `τ`-open
neighborhood `U` of `a`. -/
theorem isStrictLocalizedMetrizableCoarsening_iff_exists_isOpen_sInf_eq_zero {X : Type*}
    {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top) :
    IsStrictLocalizedMetrizableCoarsening τ a σ.top ↔
      ∃ U : Set X, IsOpen[τ] U ∧ a ∈ U ∧ Uᶜ.Nonempty ∧ sInf (s '' Uᶜ) = 0 :=
  (strictness_criterion_tfae hd hd1 s hσ).out 1 3

/-- Strictness criterion via `ℝ≥0∞`-infimum `⨅ x : {x // x ∉ U}, ENNReal.ofReal (s x) = 0`. -/
theorem isStrictLocalizedMetrizableCoarsening_iff_exists_isOpen_iInf_eq_zero {X : Type*}
    {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top) :
    IsStrictLocalizedMetrizableCoarsening τ a σ.top ↔
      ∃ U : Set X, IsOpen[τ] U ∧ a ∈ U ∧
        (⨅ x : {x : X // x ∉ U}, ENNReal.ofReal (s x)) = 0 :=
  (strictness_criterion_tfae hd hd1 s hσ).out 1 4

/-- Strictness criterion via a countably infinite `τ`-closed discrete sequence in `{a}ᶜ`
converging to `a` in `σ`. -/
theorem isStrictLocalizedMetrizableCoarsening_iff_exists_seq_tendsto {X : Type*}
    [τ : TopologicalSpace X] [MetrizableSpace X] {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) :
    IsStrictLocalizedMetrizableCoarsening τ a σ.top ↔
      ∃ x : ℕ → X, Function.Injective x ∧ (∀ n, x n ≠ a) ∧
        IsClosed[τ] (Set.range x) ∧ @DiscreteTopology (Set.range x) (τ.induced (↑)) ∧
        Tendsto x atTop (@nhds X σ.top a) := by
  obtain ⟨d, hd, hd1⟩ := @exists_compatible_metric_le_one X τ ‹_›
  obtain ⟨s, hs⟩ := exists_gauge_eq hd hd1 σ
  have hσ : gaugeTop hd hd1 s = σ.top := congrArg LocalizedMetrizableCoarsening.top hs
  exact (strictness_criterion_tfae hd hd1 s hσ).out 1 5

/-- Metric formulation of the strictness criterion: for any compatible metric `d₀` of `τ`,
`σ ⊂neq τ` holds if and only if there exists `r > 0` such that `s` takes arbitrarily small
values on `{x | r ≤ d₀(x, a)}`. -/
theorem isStrictLocalizedMetrizableCoarsening_iff_exists_metric_forall_lt {X : Type*}
    {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top)
    (d₀ : MetricSpace X) (hd₀ : d₀.toUniformSpace.toTopologicalSpace = τ) :
    IsStrictLocalizedMetrizableCoarsening τ a σ.top ↔
      ∃ r > 0, ∀ δ > 0, ∃ x : X, r ≤ @dist X d₀.toDist x a ∧ s x < δ := by
  rw [isStrictLocalizedMetrizableCoarsening_iff_exists_isOpen_forall_lt hd hd1 s hσ]
  constructor
  · rintro ⟨U, hU_tau, haU, hU_inf⟩
    have hmem : U ∈ @nhds X d₀.toUniformSpace.toTopologicalSpace a := by
      rw [hd₀]
      exact @IsOpen.mem_nhds X τ a U hU_tau haU
    let : MetricSpace X := d₀
    rw [Metric.mem_nhds_iff] at hmem
    rcases hmem with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun δ hδ ↦ ?_⟩
    obtain ⟨x, hxU, hxlt⟩ := hU_inf δ hδ
    refine ⟨x, ?_, hxlt⟩
    by_contra hlt
    push Not at hlt
    exact hxU (hball (Metric.mem_ball.mpr hlt))
  · rintro ⟨r, hr, hinf⟩
    let : MetricSpace X := d₀
    refine ⟨Metric.ball a r, ?_, Metric.mem_ball_self hr, fun δ hδ ↦ ?_⟩
    · rw [← hd₀]
      exact Metric.isOpen_ball
    · obtain ⟨x, hxr, hxlt⟩ := hinf δ hδ
      exact ⟨x, fun hxball ↦ not_lt_of_ge hxr (Metric.mem_ball.mp hxball), hxlt⟩

/-- Guarded `ℝ`-infimum metric formulation of the strictness criterion. -/
theorem isStrictLocalizedMetrizableCoarsening_iff_exists_metric_sInf_eq_zero {X : Type*}
    {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top)
    (d₀ : MetricSpace X) (hd₀ : d₀.toUniformSpace.toTopologicalSpace = τ) :
    IsStrictLocalizedMetrizableCoarsening τ a σ.top ↔
      ∃ r > 0, {x : X | r ≤ @dist X d₀.toDist x a}.Nonempty ∧
        sInf (s '' {x : X | r ≤ @dist X d₀.toDist x a}) = 0 := by
  rw [isStrictLocalizedMetrizableCoarsening_iff_exists_metric_forall_lt hd hd1 s hσ d₀ hd₀]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have heq : ({x : X | @dist X d₀.toDist x a < r})ᶜ = {x : X | r ≤ @dist X d₀.toDist x a} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
  have hiff := forall_lt_iff_nonempty_sInf_eq_zero s {x : X | @dist X d₀.toDist x a < r}
  rw [heq] at hiff
  simpa only [mem_ofPred_eq, not_lt] using hiff

/-- `ℝ≥0∞`-infimum metric formulation of the strictness criterion (`inf ∅ = +∞`). -/
theorem isStrictLocalizedMetrizableCoarsening_iff_exists_metric_iInf_eq_zero {X : Type*}
    {τ : TopologicalSpace X} {a : X} {d : MetricSpace X}
    (hd : d.toUniformSpace.toTopologicalSpace = τ)
    (hd1 : ∀ x y : X, @dist X d.toDist x y ≤ 1) (s : ContinuousGauge τ a)
    {σ : LocalizedMetrizableCoarsening τ a} (hσ : gaugeTop hd hd1 s = σ.top)
    (d₀ : MetricSpace X) (hd₀ : d₀.toUniformSpace.toTopologicalSpace = τ) :
    IsStrictLocalizedMetrizableCoarsening τ a σ.top ↔
      ∃ r > 0,
        (⨅ x : {x : X // r ≤ @dist X d₀.toDist x a}, ENNReal.ofReal (s x)) = 0 := by
  rw [isStrictLocalizedMetrizableCoarsening_iff_exists_metric_forall_lt hd hd1 s hσ d₀ hd₀]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have hiff := forall_lt_iff_iInf_ennreal_eq_zero s {x : X | @dist X d₀.toDist x a < r}
  let hequiv : {x : X // x ∉ {x : X | @dist X d₀.toDist x a < r}} ≃
      {x : X // r ≤ @dist X d₀.toDist x a} :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  have hinf_eq :
      (⨅ x : {x : X // x ∉ {x : X | @dist X d₀.toDist x a < r}}, ENNReal.ofReal (s x)) =
        ⨅ x : {x : X // r ≤ @dist X d₀.toDist x a}, ENNReal.ofReal (s x) :=
    hequiv.iInf_congr fun _ ↦ rfl
  rw [hinf_eq] at hiff
  simpa only [mem_ofPred_eq, not_lt] using hiff

/-! ### Localized Compactness Characterizations and Preservation Consequences -/

/-- A metrizable space `(X, τ)` is noncompact if and only if there exists a strict one-point
localized metrizable coarsening in `LocalizedMetrizableCoarsening τ a` at a prescribed point `a`. -/
theorem not_compactSpace_iff_exists_strictLocalized {X : Type*}
    [τ : TopologicalSpace X] [MetrizableSpace X] (a : X) :
    (¬ @CompactSpace X τ) ↔
      ∃ σ : LocalizedMetrizableCoarsening τ a, IsStrictLocalizedMetrizableCoarsening τ a σ.top := by
  constructor
  · intro hnc
    rcases exists_strictLocalizedMetrizableCoarsening_local_isometry hnc a
      (metrizableSpaceMetric X) rfl with
      ⟨_, _, _, _, _, hspec⟩
    obtain ⟨p, _, hstrict, _, _, _⟩ :=
      hspec (fun n ↦ 1 / (n + 1 : ℝ)) (fun n ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨⟨p.toUniformSpace.toTopologicalSpace, hstrict.isLocalizedMetrizableCoarsening⟩,
      hstrict⟩
  · rintro ⟨σ, hstrict⟩ hcomp
    obtain ⟨x, hx_inj, -, hclosed, hdisc, -⟩ :=
      (isStrictLocalizedMetrizableCoarsening_iff_exists_seq_tendsto σ).mp hstrict
    have hcomp_range : IsCompact (Set.range x) := hclosed.isCompact
    have hfin : (Set.range x).Finite :=
      hcomp_range.finite (isDiscrete_iff_discreteTopology.mpr hdisc)
    exact Set.infinite_range_of_injective hx_inj hfin

/-- A metrizable topology `τ` on `X` admits a strictly coarser metrizable topology (`τ < σ`) if
and only if `(X, τ)` is noncompact. -/
theorem not_compactSpace_iff_exists_metrizable_lt {X : Type*}
    [τ : TopologicalSpace X] [MetrizableSpace X] :
    (¬ @CompactSpace X τ) ↔
      ∃ σ : TopologicalSpace X, @MetrizableSpace X σ ∧ τ < σ := by
  constructor
  · intro hnc
    have hne : Nonempty X := by
      by_contra hempty
      have : IsEmpty X := not_nonempty_iff.mp hempty
      exact hnc inferInstance
    obtain ⟨σ, hstrict⟩ :=
      (not_compactSpace_iff_exists_strictLocalized (Classical.arbitrary X)).mp hnc
    exact ⟨σ.top, σ.metrizableSpace, hstrict.lt⟩
  · rintro ⟨σ, hmet_sig, hlt⟩ hcomp
    have ht2_sig : @T2Space X σ := by
      let : TopologicalSpace X := σ
      infer_instance
    refine hlt.not_ge fun U hU ↦ ?_
    have hclosed_tau : IsClosed[τ] Uᶜ := @IsOpen.isClosed_compl X τ U hU
    have hcomp_tau : @IsCompact X τ Uᶜ := by
      let : TopologicalSpace X := τ
      exact hclosed_tau.isCompact
    have hcomp_sig : @IsCompact X σ (id '' Uᶜ) :=
      @IsCompact.image X X τ σ Uᶜ id hcomp_tau (continuous_id_of_le hlt.le)
    rw [image_id] at hcomp_sig
    have hclosed_sig : IsClosed[σ] Uᶜ := @IsCompact.isClosed X σ ht2_sig Uᶜ hcomp_sig
    have hopen_compl : IsOpen[σ] Uᶜᶜ := @IsClosed.isOpen_compl X σ Uᶜ hclosed_sig
    rwa [compl_compl] at hopen_compl

/-- Every member of `LocalizedMetrizableCoarsening τ a` generates the same Borel `σ`-algebra
as `τ`. -/
theorem LocalizedMetrizableCoarsening.borel_eq {X : Type*}
    {τ : TopologicalSpace X} [@MetrizableSpace X τ] {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) :
    @borel X σ.top = @borel X τ := by
  have : @MetrizableSpace X σ.top := σ.metrizableSpace
  exact borel_eq_of_induced_compl_singleton_eq σ.isLocalized.induced_compl_eq

/-- If `(X, τ)` is completely metrizable, then every `σ ∈ LocalizedMetrizableCoarsening τ a` is
completely metrizable. -/
theorem LocalizedMetrizableCoarsening.isCompletelyMetrizableSpace {X : Type*}
    {τ : TopologicalSpace X} [@IsCompletelyMetrizableSpace X τ] {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) :
    @IsCompletelyMetrizableSpace X σ.top := by
  have : @MetrizableSpace X τ := by
    let : TopologicalSpace X := τ
    infer_instance
  have : @MetrizableSpace X σ.top := σ.metrizableSpace
  exact (isCompletelyMetrizableSpace_iff_of_induced_compl_singleton_eq
    σ.isLocalized.induced_compl_eq).mpr ‹@IsCompletelyMetrizableSpace X τ›

/-- If `(X, τ)` is Polish, then every `σ ∈ LocalizedMetrizableCoarsening τ a` is Polish. -/
theorem LocalizedMetrizableCoarsening.polishSpace {X : Type*}
    {τ : TopologicalSpace X} [@PolishSpace X τ] {a : X}
    (σ : LocalizedMetrizableCoarsening τ a) :
    @PolishSpace X σ.top := by
  have : @MetrizableSpace X τ := by
    let : TopologicalSpace X := τ
    infer_instance
  have : @MetrizableSpace X σ.top := σ.metrizableSpace
  exact (polishSpace_iff_of_induced_compl_singleton_eq
    σ.isLocalized.induced_compl_eq).mpr ‹@PolishSpace X τ›

/-- A completely metrizable space `(X, τ)` is noncompact if and only if it admits a strict
one-point localized completely metrizable coarsening at a prescribed point `a`. -/
theorem not_compactSpace_iff_exists_strict_completelyMetrizable {X : Type*}
    [τ : TopologicalSpace X] [@IsCompletelyMetrizableSpace X τ] (a : X) :
    (¬ @CompactSpace X τ) ↔
      ∃ σ : LocalizedMetrizableCoarsening τ a,
        IsStrictLocalizedMetrizableCoarsening τ a σ.top ∧
          @IsCompletelyMetrizableSpace X σ.top := by
  have : MetrizableSpace X := inferInstance
  rw [not_compactSpace_iff_exists_strictLocalized a]
  exact ⟨fun ⟨σ, hstrict⟩ ↦ ⟨σ, hstrict, σ.isCompletelyMetrizableSpace⟩,
    fun ⟨σ, hstrict, _⟩ ↦ ⟨σ, hstrict⟩⟩

/-- A Polish space `(X, τ)` is noncompact if and only if it admits a strict one-point localized
Polish coarsening at a prescribed point `a`. -/
theorem not_compactSpace_iff_exists_strict_polish {X : Type*}
    [τ : TopologicalSpace X] [@PolishSpace X τ] (a : X) :
    (¬ @CompactSpace X τ) ↔
      ∃ σ : LocalizedMetrizableCoarsening τ a,
        IsStrictLocalizedMetrizableCoarsening τ a σ.top ∧
          @PolishSpace X σ.top := by
  have : MetrizableSpace X := inferInstance
  rw [not_compactSpace_iff_exists_strictLocalized a]
  exact ⟨fun ⟨σ, hstrict⟩ ↦ ⟨σ, hstrict, σ.polishSpace⟩,
    fun ⟨σ, hstrict, _⟩ ↦ ⟨σ, hstrict⟩⟩

end Papers.arxiv_2609_13827
