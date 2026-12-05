module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246 (v1),
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.StrongMaximal.DyadicGrid
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Antichain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shadow, $\eta$-Sparsity, Property $(P_2)$, and Variational Selection

This module develops the variational selection machinery for Córdoba–Fefferman $(P_2)$ rectangle
families and maximal-by-inclusion antichain extraction:

1. **Shadows, $\eta$-sparsity, and Property $(P_2)$** (`MeasureTheory.rectShadow`,
   `MeasureTheory.IsEtaSparse`, `MeasureTheory.IsP2Family`): structural properties of finite set
   unions, disjoint measurable core subsets carrying at least an $\eta$-fraction of each member's
   measure, and the $(P_2)$ overlap bound `μ (R ∩ rectShadow (ℱ.erase R)) ≤ μ R / 2`, together with
   its `1 / 2`-sparsity and inclusion-antichain consequences.
2. **Maximal-by-inclusion antichain extraction** (`MeasureTheory.maximalRects`): extracting the
   inclusion-maximal elements of any finite family `ℰ` of sets yields an antichain with the same
   shadow as `ℰ`.
3. **One-pass variational selection** (`MeasureTheory.exists_isP2Family_subset_of_finite_measure`,
   `MeasureTheory.p2_variational_selection`, `MeasureTheory.p2_variational_selection_sdiff`):
   minimizing the functional `Φ(ℱ) = (1 / 2) ∑_{R ∈ ℱ} μ(R) - μ(sh(ℱ))` over all subcollections of
   `ℰ` produces a $(P_2)$ subcollection `𝒢 ⊆ ℰ` capturing at least half the measure of every
   unselected member `R ∈ ℰ \ 𝒢`.
4. **Concrete two-dimensional benchmarks** (`MeasureTheory.isP2Family_unitSquares_benchmark`,
   `MeasureTheory.not_isP2Family_nestedSquares_benchmark`,
   `MeasureTheory.p2_variational_selection_nestedSquares_benchmark`): verifying non-vacuity and
   sharpness on unit and nested axis-parallel squares in `ℝ²`.

## Main declarations

* `Papers.arxiv_2609_17246.rectShadow`, `Papers.arxiv_2609_17246.rectShadow_erase_union_self`,
  `Papers.arxiv_2609_17246.measure_rectShadow_ne_top`: shadow of a finite family of sets.
* `Papers.arxiv_2609_17246.IsEtaSparse`: $\eta$-sparsity of a finite family of sets with respect
  to `μ`.
* `Papers.arxiv_2609_17246.IsP2Family`,
  `Papers.arxiv_2609_17246.IsP2Family.volume_diff_rectShadow_erase_ge`,
  `Papers.arxiv_2609_17246.IsP2Family.isEtaSparse_half`,
  `Papers.arxiv_2609_17246.IsP2Family.isAntichain`,
  `Papers.arxiv_2609_17246.IsP2Family.isAntichain_of_isAxisParallelRect`,
  `Papers.arxiv_2609_17246.IsP2Family.isAntichain_of_isDyadicRect`: Property $(P_2)$ and its
  sparsity and antichain consequences.
* `Papers.arxiv_2609_17246.maximalRects`,
  `Papers.arxiv_2609_17246.isAntichain_maximalRects`,
  `Papers.arxiv_2609_17246.exists_mem_maximalRects_superset`,
  `Papers.arxiv_2609_17246.rectShadow_maximalRects`: inclusion-maximal antichain extraction
  preserving the shadow.
* `Papers.arxiv_2609_17246.exists_isP2Family_subset_of_finite_measure`,
  `Papers.arxiv_2609_17246.p2_variational_selection`,
  `Papers.arxiv_2609_17246.p2_variational_selection_sdiff`: variational selection of a $(P_2)$
  subcollection.
* `Papers.arxiv_2609_17246.isP2Family_unitSquares_benchmark`,
  `Papers.arxiv_2609_17246.not_isP2Family_nestedSquares_benchmark`,
  `Papers.arxiv_2609_17246.p2_variational_selection_nestedSquares_benchmark`: two-dimensional
  benchmarks.

## Source correspondence

* `\label{P2}` (`arXiv:2609.17246v1`, Section 2): `Papers.arxiv_2609_17246.IsEtaSparse`,
  `Papers.arxiv_2609_17246.rectShadow`, `Papers.arxiv_2609_17246.IsP2Family`.
* `\label{p2_variational_selection}` (`arXiv:2609.17246v1`, Section 2):
  `Papers.arxiv_2609_17246.exists_isP2Family_subset_of_finite_measure`,
  `Papers.arxiv_2609_17246.p2_variational_selection`,
  `Papers.arxiv_2609_17246.p2_variational_selection_sdiff`.
* `\label{p2_weighted_selection}` (`arXiv:2609.17246v1`, Section 2, maximal antichain step):
  `Papers.arxiv_2609_17246.maximalRects`, `Papers.arxiv_2609_17246.isAntichain_maximalRects`,
  `Papers.arxiv_2609_17246.rectShadow_maximalRects`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2609_17246

/-! ### 1. Shadow, $\eta$-Sparsity, and Property $(P_2)$ -/

section ShadowAndP2

variable {α : Type*}

/-- The shadow `sh(ℰ) = ⋃ R ∈ ℰ, R` of a finite family of subsets `ℰ : Finset (Set α)`. -/
def rectShadow (ℰ : Finset (Set α)) : Set α :=
  ⋃ R ∈ ℰ, R

theorem rectShadow_def (ℰ : Finset (Set α)) :
    rectShadow ℰ = ⋃ R ∈ ℰ, R :=
  rfl

@[simp]
theorem mem_rectShadow_iff {ℰ : Finset (Set α)} {x : α} :
    x ∈ rectShadow ℰ ↔ ∃ R ∈ ℰ, x ∈ R := by
  simp [rectShadow]

/-- Every member of `ℰ` is contained in `rectShadow ℰ`. -/
theorem subset_rectShadow {ℰ : Finset (Set α)} {R : Set α} (hR : R ∈ ℰ) :
    R ⊆ rectShadow ℰ :=
  fun _ hx ↦ mem_rectShadow_iff.mpr ⟨R, hR, hx⟩

@[simp, grind =]
theorem rectShadow_empty : rectShadow (∅ : Finset (Set α)) = ∅ := by
  simp [rectShadow]

@[simp, grind =]
theorem rectShadow_singleton (R : Set α) : rectShadow ({R} : Finset (Set α)) = R := by
  simp [rectShadow]

@[simp, grind =]
theorem rectShadow_insert [DecidableEq (Set α)] (R : Set α) (ℰ : Finset (Set α)) :
    rectShadow (insert R ℰ) = R ∪ rectShadow ℰ := by
  ext x
  simp

@[simp, grind =]
theorem rectShadow_union [DecidableEq (Set α)] (ℱ 𝒢 : Finset (Set α)) :
    rectShadow (ℱ ∪ 𝒢) = rectShadow ℱ ∪ rectShadow 𝒢 := by
  ext x
  simp only [mem_rectShadow_iff, Finset.mem_union, mem_union]
  constructor
  · rintro ⟨R, hR | hR, hx⟩
    · exact Or.inl ⟨R, hR, hx⟩
    · exact Or.inr ⟨R, hR, hx⟩
  · rintro (⟨R, hR, hx⟩ | ⟨R, hR, hx⟩)
    · exact ⟨R, Or.inl hR, hx⟩
    · exact ⟨R, Or.inr hR, hx⟩

/-- Monotonicity of `rectShadow` under inclusion of finite collections. -/
theorem rectShadow_mono {ℱ 𝒢 : Finset (Set α)} (h : ℱ ⊆ 𝒢) :
    rectShadow ℱ ⊆ rectShadow 𝒢 :=
  fun _ hx ↦ let ⟨R, hR, hxR⟩ := mem_rectShadow_iff.mp hx; mem_rectShadow_iff.mpr ⟨R, h hR, hxR⟩

/-- The shadow of a finite collection of measurable sets is measurable. -/
theorem measurableSet_rectShadow [MeasurableSpace α] {ℰ : Finset (Set α)}
    (hℰ : ∀ R ∈ ℰ, MeasurableSet R) :
    MeasurableSet (rectShadow ℰ) :=
  MeasurableSet.biUnion ℰ.countable_toSet hℰ

/-- Splitting off a member `R ∈ ℱ` decomposes `rectShadow ℱ` as `rectShadow (ℱ.erase R) ∪ R`. -/
theorem rectShadow_erase_union_self [DecidableEq (Set α)] {ℱ : Finset (Set α)} {R : Set α}
    (hR : R ∈ ℱ) :
    rectShadow (ℱ.erase R) ∪ R = rectShadow ℱ := by
  rw [Set.union_comm, ← rectShadow_insert, Finset.insert_erase hR]

/-- Union bound for the measure of `rectShadow ℰ`. -/
theorem measure_rectShadow_le_sum [MeasurableSpace α] (μ : Measure α) (ℰ : Finset (Set α)) :
    μ (rectShadow ℰ) ≤ ∑ R ∈ ℰ, μ R := by
  simpa only [rectShadow_def, id_eq] using measure_biUnion_finset_le ℰ id

/-- The shadow of a finite family of finite-measure sets has finite measure. -/
theorem measure_rectShadow_ne_top [MeasurableSpace α] {μ : Measure α} {ℰ : Finset (Set α)}
    (hℰ : ∀ R ∈ ℰ, μ R ≠ ∞) :
    μ (rectShadow ℰ) ≠ ∞ :=
  ((measure_rectShadow_le_sum μ ℰ).trans_lt
    (ENNReal.sum_lt_top.mpr fun R hR ↦ (hℰ R hR).lt_top)).ne

/-- A finite family `ℱ` of sets is `η`-sparse with respect to a measure `μ` if there exist
pairwise disjoint measurable subsets `E R ⊆ R` (`R ∈ ℱ`) satisfying `η * μ R ≤ μ (E R)`. -/
def IsEtaSparse [MeasurableSpace α] (μ : Measure α) (η : ℝ≥0∞) (ℱ : Finset (Set α)) : Prop :=
  ∃ E : Set α → Set α, (ℱ : Set (Set α)).PairwiseDisjoint E ∧
    ∀ R ∈ ℱ, MeasurableSet (E R) ∧ E R ⊆ R ∧ η * μ R ≤ μ (E R)

theorem isEtaSparse_def [MeasurableSpace α] (μ : Measure α) (η : ℝ≥0∞) (ℱ : Finset (Set α)) :
    IsEtaSparse μ η ℱ =
      (∃ E : Set α → Set α, (ℱ : Set (Set α)).PairwiseDisjoint E ∧
        ∀ R ∈ ℱ, MeasurableSet (E R) ∧ E R ⊆ R ∧ η * μ R ≤ μ (E R)) :=
  rfl

@[simp]
theorem isEtaSparse_iff [MeasurableSpace α] (μ : Measure α) (η : ℝ≥0∞) (ℱ : Finset (Set α)) :
    IsEtaSparse μ η ℱ ↔
      ∃ E : Set α → Set α, (ℱ : Set (Set α)).PairwiseDisjoint E ∧
        ∀ R ∈ ℱ, MeasurableSet (E R) ∧ E R ⊆ R ∧ η * μ R ≤ μ (E R) :=
  Iff.rfl

@[simp 1100]
theorem isEtaSparse_empty [MeasurableSpace α] (μ : Measure α) (η : ℝ≥0∞) :
    IsEtaSparse μ η ∅ :=
  ⟨fun _ ↦ ∅, by simp, by simp⟩

/-- Sparsity is monotone nonincreasing in the sparsity constant `η`. -/
theorem IsEtaSparse.mono_eta [MeasurableSpace α] {μ : Measure α} {η₁ η₂ : ℝ≥0∞}
    {ℱ : Finset (Set α)} (h : IsEtaSparse μ η₂ ℱ) (hη : η₁ ≤ η₂) :
    IsEtaSparse μ η₁ ℱ := by
  obtain ⟨E, hdisj, hE⟩ := h
  exact ⟨E, hdisj, fun R hR ↦ ⟨(hE R hR).1, (hE R hR).2.1,
    (mul_le_mul_left hη (μ R)).trans (hE R hR).2.2⟩⟩

/-- Every subcollection of an `η`-sparse finite family is `η`-sparse. -/
theorem IsEtaSparse.subset [MeasurableSpace α] {μ : Measure α} {η : ℝ≥0∞}
    {ℱ 𝒢 : Finset (Set α)} (h : IsEtaSparse μ η 𝒢) (hsub : ℱ ⊆ 𝒢) :
    IsEtaSparse μ η ℱ := by
  obtain ⟨E, hdisj, hE⟩ := h
  exact ⟨E, hdisj.subset hsub, fun R hR ↦ hE R (hsub hR)⟩

/-- Property `(P₂)` for a finite family `ℱ : Finset (Set α)` with respect to `μ`: each `R ∈ ℱ`
overlaps the shadow of `ℱ \ {R}` in measure at most `μ R / 2`. -/
def IsP2Family [MeasurableSpace α] (μ : Measure α) (ℱ : Finset (Set α)) : Prop :=
  let _ := Classical.decEq (Set α)
  ∀ R ∈ ℱ, μ (R ∩ rectShadow (ℱ.erase R)) ≤ μ R / 2

theorem isP2Family_def [MeasurableSpace α] (μ : Measure α) (ℱ : Finset (Set α)) :
    IsP2Family μ ℱ =
      (let _ := Classical.decEq (Set α)
       ∀ R ∈ ℱ, μ (R ∩ rectShadow (ℱ.erase R)) ≤ μ R / 2) :=
  rfl

@[simp]
theorem isP2Family_iff [MeasurableSpace α] [DecidableEq (Set α)]
    (μ : Measure α) (ℱ : Finset (Set α)) :
    IsP2Family μ ℱ ↔ ∀ R ∈ ℱ, μ (R ∩ rectShadow (ℱ.erase R)) ≤ μ R / 2 := by
  classical
  rw [isP2Family_def]
  convert Iff.rfl

/-- Characterization of `IsP2Family` without requiring `[DecidableEq (Set α)]`. -/
theorem isP2Family_iff_biUnion [MeasurableSpace α] (μ : Measure α) (ℱ : Finset (Set α)) :
    IsP2Family μ ℱ ↔ ∀ R ∈ ℱ, μ (R ∩ ⋃ S ∈ ℱ, ⋃ (_ : S ≠ R), S) ≤ μ R / 2 := by
  classical
  rw [isP2Family_iff]
  refine forall₂_congr fun R _ ↦ ?_
  have hset : R ∩ rectShadow (ℱ.erase R) = R ∩ ⋃ S ∈ ℱ, ⋃ (_ : S ≠ R), S := by
    ext x
    simp only [mem_inter_iff, mem_rectShadow_iff, Finset.mem_erase, ne_eq, mem_iUnion, exists_prop]
    exact ⟨fun ⟨hxR, S, ⟨hne, hS⟩, hxS⟩ ↦ ⟨hxR, S, hS, hne, hxS⟩,
      fun ⟨hxR, S, hS, hne, hxS⟩ ↦ ⟨hxR, S, ⟨hne, hS⟩, hxS⟩⟩
  rw [hset]

@[simp 1100]
theorem isP2Family_empty [MeasurableSpace α] (μ : Measure α) : IsP2Family μ ∅ := by
  classical simp

@[simp 1100]
theorem isP2Family_singleton [MeasurableSpace α] (μ : Measure α) (R : Set α) :
    IsP2Family μ {R} := by
  classical simp

/-- Every subcollection of a `(P₂)` family is also a `(P₂)` family. -/
theorem IsP2Family.subset [MeasurableSpace α] {μ : Measure α} {ℱ 𝒢 : Finset (Set α)}
    (hℱ : IsP2Family μ ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsP2Family μ 𝒢 := by
  classical
  rw [isP2Family_iff] at hℱ ⊢
  intro R hR
  refine (measure_mono (Set.inter_subset_inter_right R (rectShadow_mono ?_))).trans
    (hℱ R (hsub hR))
  exact Finset.erase_subset_erase R hsub

/-- In a `(P₂)` family of measurable sets, every finite-measure member `R ∈ ℱ` retains at least
half of its measure outside the shadow of `ℱ.erase R`. -/
theorem IsP2Family.volume_diff_rectShadow_erase_ge [MeasurableSpace α] [DecidableEq (Set α)]
    {μ : Measure α} {ℱ : Finset (Set α)} (hℱ : IsP2Family μ ℱ)
    {R : Set α} (hR : R ∈ ℱ) (hℱ_meas : ∀ S ∈ ℱ, MeasurableSet S) (hR_top : μ R ≠ ∞) :
    μ R / 2 ≤ μ (R \ rectShadow (ℱ.erase R)) := by
  have hU_meas : MeasurableSet (rectShadow (ℱ.erase R)) :=
    measurableSet_rectShadow fun S hS ↦ hℱ_meas S (Finset.erase_subset R ℱ hS)
  have hpart : μ (R ∩ rectShadow (ℱ.erase R)) + μ (R \ rectShadow (ℱ.erase R)) = μ R :=
    measure_inter_add_sdiff R hU_meas
  have hle : μ (R ∩ rectShadow (ℱ.erase R)) ≤ μ R / 2 := (isP2Family_iff μ ℱ).mp hℱ R hR
  have hhalf_top : μ R / 2 ≠ ∞ := ENNReal.div_ne_top hR_top (by norm_num)
  have hsum : μ R / 2 + μ R / 2 ≤ μ R / 2 + μ (R \ rectShadow (ℱ.erase R)) := by
    calc
      μ R / 2 + μ R / 2 = μ R := ENNReal.add_halves (μ R)
      _ = μ (R ∩ rectShadow (ℱ.erase R)) + μ (R \ rectShadow (ℱ.erase R)) := hpart.symm
      _ ≤ μ R / 2 + μ (R \ rectShadow (ℱ.erase R)) :=
        add_le_add_left hle (μ (R \ rectShadow (ℱ.erase R)))
  exact (ENNReal.add_le_add_iff_left hhalf_top).mp hsum

/-- Every `(P₂)` family of measurable finite-measure sets is `(1 / 2)`-sparse. -/
theorem IsP2Family.isEtaSparse_half [MeasurableSpace α] {μ : Measure α} {ℱ : Finset (Set α)}
    (hℱ : IsP2Family μ ℱ) (hℱ_fin : ∀ R ∈ ℱ, MeasurableSet R ∧ μ R ≠ ∞) :
    IsEtaSparse μ (1 / 2) ℱ := by
  classical
  refine ⟨fun R ↦ R \ rectShadow (ℱ.erase R), ?_, fun R hR ↦ ?_⟩
  · intro R hR S hS hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hxR hxS
    exact hxS.2 (subset_rectShadow (Finset.mem_erase.mpr ⟨hne, hR⟩) hxR.1)
  · have hR_meas : MeasurableSet R := (hℱ_fin R hR).1
    have hR_top : μ R ≠ ∞ := (hℱ_fin R hR).2
    have hU_meas : MeasurableSet (rectShadow (ℱ.erase R)) :=
      measurableSet_rectShadow fun T hT ↦ (hℱ_fin T (Finset.erase_subset R ℱ hT)).1
    refine ⟨hR_meas.diff hU_meas, Set.sdiff_subset, ?_⟩
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact hℱ.volume_diff_rectShadow_erase_ge hR (fun T hT ↦ (hℱ_fin T hT).1) hR_top

/-- Every `(P₂)` family whose members have strictly positive finite measure is an inclusion
antichain. -/
theorem IsP2Family.isAntichain [MeasurableSpace α] {μ : Measure α} {ℱ : Finset (Set α)}
    (hℱ : IsP2Family μ ℱ) (hℱ_pos : ∀ R ∈ ℱ, 0 < μ R ∧ μ R ≠ ∞) :
    IsAntichain (· ⊆ ·) (ℱ : Set (Set α)) := by
  classical
  intro R hR S hS hne hsub
  have hinter : R ∩ rectShadow (ℱ.erase R) = R := by
    rw [Set.inter_eq_left]
    exact hsub.trans (subset_rectShadow (Finset.mem_erase.mpr ⟨hne.symm, hS⟩))
  have hle : μ R ≤ μ R / 2 := by
    calc
      μ R = μ (R ∩ rectShadow (ℱ.erase R)) := by rw [hinter]
      _ ≤ μ R / 2 := (isP2Family_iff μ ℱ).mp hℱ R hR
  exact absurd (ENNReal.half_lt_self (hℱ_pos R hR).1.ne' (hℱ_pos R hR).2) (not_lt_of_ge hle)

/-- Every `(P₂)` family of axis-parallel rectangles in `ℝ^d` is an inclusion antichain. -/
theorem IsP2Family.isAntichain_of_isAxisParallelRect {d : ℕ} {ℱ : Finset (Set (Fin d → ℝ))}
    (hℱ : IsP2Family volume ℱ) (hrect : ∀ R ∈ ℱ, IsAxisParallelRect d R) :
    IsAntichain (· ⊆ ·) (ℱ : Set (Set (Fin d → ℝ))) :=
  hℱ.isAntichain fun R hR ↦ ⟨(hrect R hR).volume_pos, (hrect R hR).volume_ne_top⟩

/-- Every `(P₂)` family of product dyadic rectangles in `ℝ^d` is an inclusion antichain. -/
theorem IsP2Family.isAntichain_of_isDyadicRect {d : ℕ} {𝒟 : Fin d → DyadicGrid}
    {ℱ : Finset (Set (Fin d → ℝ))} (hℱ : IsP2Family volume ℱ)
    (hrect : ∀ R ∈ ℱ, IsDyadicRect 𝒟 R) :
    IsAntichain (· ⊆ ·) (ℱ : Set (Set (Fin d → ℝ))) :=
  hℱ.isAntichain_of_isAxisParallelRect fun R hR ↦ (hrect R hR).isAxisParallelRect

end ShadowAndP2

/-! ### 2. Maximal-by-Inclusion Antichain Extraction -/

section MaximalAntichain

variable {α : Type*}

/-- The subcollection of elements in `ℰ : Finset (Set α)` that are maximal with respect to set
inclusion. -/
noncomputable def maximalRects (ℰ : Finset (Set α)) : Finset (Set α) := by
  classical exact ℰ.filter (fun R ↦ ∀ S ∈ ℰ, R ⊆ S → R = S)

theorem maximalRects_def (ℰ : Finset (Set α)) :
    maximalRects ℰ = (by classical exact ℰ.filter (fun R ↦ ∀ S ∈ ℰ, R ⊆ S → R = S)) :=
  rfl

@[simp]
theorem mem_maximalRects_iff {ℰ : Finset (Set α)} {R : Set α} :
    R ∈ maximalRects ℰ ↔ R ∈ ℰ ∧ ∀ S ∈ ℰ, R ⊆ S → R = S := by
  classical
  rw [maximalRects_def, Finset.mem_filter]

/-- `maximalRects ℰ` is a subcollection of `ℰ`. -/
theorem maximalRects_subset (ℰ : Finset (Set α)) : maximalRects ℰ ⊆ ℰ :=
  fun _ hR ↦ (mem_maximalRects_iff.mp hR).1

/-- The collection `maximalRects ℰ` of inclusion-maximal elements of `ℰ` is an antichain under
set inclusion. -/
theorem isAntichain_maximalRects (ℰ : Finset (Set α)) :
    IsAntichain (· ⊆ ·) (maximalRects ℰ : Set (Set α)) := by
  intro R hR S hS hne hsub
  exact hne ((mem_maximalRects_iff.mp hR).2 S (maximalRects_subset ℰ hS) hsub)

/-- Every member `R ∈ ℰ` is contained in at least one inclusion-maximal member
`S ∈ maximalRects ℰ`. -/
theorem exists_mem_maximalRects_superset {ℰ : Finset (Set α)} {R : Set α} (hR : R ∈ ℰ) :
    ∃ S ∈ maximalRects ℰ, R ⊆ S := by
  classical
  let 𝒜 : Finset (Set α) := ℰ.filter (fun S ↦ R ⊆ S)
  let score : Set α → ℕ := fun S ↦ (ℰ.filter (fun T ↦ T ⊆ S)).card
  have h𝒜_ne : 𝒜.Nonempty := ⟨R, Finset.mem_filter.mpr ⟨hR, Subset.rfl⟩⟩
  obtain ⟨M, hM𝒜, hM_max⟩ := Finset.exists_max_image 𝒜 score h𝒜_ne
  obtain ⟨hMℰ, hRM⟩ := Finset.mem_filter.mp hM𝒜
  refine ⟨M, mem_maximalRects_iff.mpr ⟨hMℰ, fun S hS hMS ↦ ?_⟩, hRM⟩
  by_contra hne
  have hS𝒜 : S ∈ 𝒜 := Finset.mem_filter.mpr ⟨hS, hRM.trans hMS⟩
  have hssub : ℰ.filter (fun T ↦ T ⊆ M) ⊂ ℰ.filter (fun T ↦ T ⊆ S) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨S, Finset.mem_filter.mpr ⟨hS, Subset.rfl⟩, fun hSM ↦ ?_⟩
      exact hne (Subset.antisymm hMS (Finset.mem_filter.mp hSM).2)
    · intro T hT
      obtain ⟨hTℰ, hTM⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hTℰ, hTM.trans hMS⟩
  exact not_lt_of_ge (hM_max S hS𝒜) (Finset.card_lt_card hssub)

@[simp]
theorem rectShadow_maximalRects (ℰ : Finset (Set α)) :
    rectShadow (maximalRects ℰ) = rectShadow ℰ := by
  refine Subset.antisymm (rectShadow_mono (maximalRects_subset ℰ)) fun x hx ↦ ?_
  obtain ⟨R, hR, hxR⟩ := mem_rectShadow_iff.mp hx
  obtain ⟨S, hS, hRS⟩ := exists_mem_maximalRects_superset hR
  exact mem_rectShadow_iff.mpr ⟨S, hS, hRS hxR⟩

end MaximalAntichain

/-! ### 3. One-Pass Variational Selection for Property $(P_2)$ -/

section VariationalSelection

/-- **Variational selection on an arbitrary finite-measure family.** Given a finite collection `ℰ`
of measurable finite-measure sets with respect to `μ`, there exists a `(P₂)` subcollection
`𝒢 ⊆ ℰ` such that every unselected set `R ∈ ℰ` satisfies `μ R / 2 ≤ μ (R ∩ rectShadow 𝒢)`. -/
theorem exists_isP2Family_subset_of_finite_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ℰ : Finset (Set α)) (hℰ : ∀ R ∈ ℰ, MeasurableSet R ∧ μ R ≠ ∞) :
    ∃ 𝒢 ⊆ ℰ, IsP2Family μ 𝒢 ∧
      ∀ R ∈ ℰ, R ∉ 𝒢 → μ R / 2 ≤ μ (R ∩ rectShadow 𝒢) := by
  classical
  let Φ : Finset (Set α) → ℝ := fun ℱ ↦
    (1 / 2 : ℝ) * (∑ R ∈ ℱ, (μ R).toReal) - (μ (rectShadow ℱ)).toReal
  obtain ⟨𝒢, h𝒢_pow, h𝒢_min⟩ :=
    Finset.exists_min_image ℰ.powerset Φ ⟨∅, Finset.empty_mem_powerset ℰ⟩
  have h𝒢ℰ : 𝒢 ⊆ ℰ := Finset.mem_powerset.mp h𝒢_pow
  have hshadow_ne_top : ∀ ℱ ⊆ ℰ, μ (rectShadow ℱ) ≠ ∞ := fun ℱ hℱℰ ↦
    ne_top_of_le_ne_top (measure_rectShadow_ne_top fun R hR ↦ (hℰ R hR).2)
      (measure_mono (rectShadow_mono hℱℰ))
  have hΦ_diff : ∀ ℱ ⊆ ℰ, ∀ R ∈ ℰ, R ∉ ℱ →
      Φ (insert R ℱ) - Φ ℱ = (μ (R ∩ rectShadow ℱ)).toReal - (1 / 2 : ℝ) * (μ R).toReal := by
    intro ℱ hℱℰ R hRℰ hR_not
    set U : Set α := rectShadow ℱ
    have hR_top : μ R ≠ ∞ := (hℰ R hRℰ).2
    have hU_meas : MeasurableSet U :=
      measurableSet_rectShadow fun S hS ↦ (hℰ S (hℱℰ hS)).1
    have hU_top : μ U ≠ ∞ := hshadow_ne_top ℱ hℱℰ
    have hRU_top : μ (R ∪ U) ≠ ∞ :=
      ((measure_union_le R U).trans_lt (ENNReal.add_lt_top.mpr ⟨hR_top.lt_top, hU_top.lt_top⟩)).ne
    have hRint_top : μ (R ∩ U) ≠ ∞ :=
      ne_top_of_le_ne_top hR_top (measure_mono Set.inter_subset_left)
    have hmeas_eq : μ (R ∪ U) + μ (R ∩ U) = μ R + μ U :=
      measure_union_add_inter R hU_meas
    have hreal_eq :
        (μ (R ∪ U)).toReal + (μ (R ∩ U)).toReal = (μ R).toReal + (μ U).toReal := by
      have h1 := congrArg ENNReal.toReal hmeas_eq
      rwa [ENNReal.toReal_add hRU_top hRint_top, ENNReal.toReal_add hR_top hU_top] at h1
    have hsum_ins :
        ∑ S ∈ insert R ℱ, (μ S).toReal = (μ R).toReal + ∑ S ∈ ℱ, (μ S).toReal :=
      Finset.sum_insert hR_not
    have hsh_ins : rectShadow (insert R ℱ) = R ∪ U := rectShadow_insert R ℱ
    dsimp only [Φ]
    rw [hsum_ins, hsh_ins]
    linarith
  have hP2 : IsP2Family μ 𝒢 := by
    rw [isP2Family_iff]
    intro R hR𝒢
    let 𝒢' : Finset (Set α) := 𝒢.erase R
    have h𝒢'ℰ : 𝒢' ⊆ ℰ := (Finset.erase_subset R 𝒢).trans h𝒢ℰ
    have hR_not : R ∉ 𝒢' := Finset.notMem_erase R 𝒢
    have hins_eq : insert R 𝒢' = 𝒢 := Finset.insert_erase hR𝒢
    have hmin_le : Φ (insert R 𝒢') ≤ Φ 𝒢' := by
      rw [hins_eq]
      exact h𝒢_min 𝒢' (Finset.mem_powerset.mpr h𝒢'ℰ)
    have hdiff := hΦ_diff 𝒢' h𝒢'ℰ R (h𝒢ℰ hR𝒢) hR_not
    have hreal_le : (μ (R ∩ rectShadow 𝒢')).toReal ≤ (1 / 2 : ℝ) * (μ R).toReal := by
      linarith
    have hR_top : μ R ≠ ∞ := (hℰ R (h𝒢ℰ hR𝒢)).2
    have hRint_top : μ (R ∩ rectShadow 𝒢') ≠ ∞ :=
      ne_top_of_le_ne_top hR_top (measure_mono Set.inter_subset_left)
    have hof := ENNReal.ofReal_le_ofReal hreal_le
    rw [ENNReal.ofReal_toReal hRint_top,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hR_top] at hof
    simpa [one_div, mul_comm, div_eq_mul_inv] using hof
  refine ⟨𝒢, h𝒢ℰ, hP2, fun R hRℰ hR_not ↦ ?_⟩
  have hins_pow : insert R 𝒢 ∈ ℰ.powerset :=
    Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hRℰ, h𝒢ℰ⟩)
  have hmin_le : Φ 𝒢 ≤ Φ (insert R 𝒢) := h𝒢_min (insert R 𝒢) hins_pow
  have hdiff := hΦ_diff 𝒢 h𝒢ℰ R hRℰ hR_not
  have hreal_le : (1 / 2 : ℝ) * (μ R).toReal ≤ (μ (R ∩ rectShadow 𝒢)).toReal := by
    linarith
  have hR_top : μ R ≠ ∞ := (hℰ R hRℰ).2
  have hRint_top : μ (R ∩ rectShadow 𝒢) ≠ ∞ :=
    ne_top_of_le_ne_top hR_top (measure_mono Set.inter_subset_left)
  have hof := ENNReal.ofReal_le_ofReal hreal_le
  rw [ENNReal.ofReal_toReal hRint_top,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hR_top] at hof
  simpa [one_div, mul_comm, div_eq_mul_inv] using hof

/-- **One-pass variational selection for finite collections of axis-parallel rectangles.** For any
finite collection `ℰ` of axis-parallel rectangles in `ℝ^d`, there exists a `(P₂)` subcollection
`𝒢 ⊆ ℰ` such that every `R ∈ ℰ` outside `𝒢` satisfies
`volume R / 2 ≤ volume (R ∩ rectShadow 𝒢)`. -/
theorem p2_variational_selection {d : ℕ} (ℰ : Finset (Set (Fin d → ℝ)))
    (hℰ : ∀ R ∈ ℰ, IsAxisParallelRect d R) :
    ∃ 𝒢 ⊆ ℰ, IsP2Family volume 𝒢 ∧
      ∀ R ∈ ℰ, R ∉ 𝒢 → volume R / 2 ≤ volume (R ∩ rectShadow 𝒢) :=
  exists_isP2Family_subset_of_finite_measure volume ℰ fun R hR ↦
    ⟨(hℰ R hR).measurableSet, (hℰ R hR).volume_ne_top⟩

/-- Set-difference `ℰ \ 𝒢` formulation of `MeasureTheory.p2_variational_selection` under
`[DecidableEq (Set (Fin d → ℝ))]`. -/
theorem p2_variational_selection_sdiff {d : ℕ} [DecidableEq (Set (Fin d → ℝ))]
    (ℰ : Finset (Set (Fin d → ℝ))) (hℰ : ∀ R ∈ ℰ, IsAxisParallelRect d R) :
    ∃ 𝒢 ⊆ ℰ, IsP2Family volume 𝒢 ∧
      ∀ R ∈ ℰ \ 𝒢, volume R / 2 ≤ volume (R ∩ rectShadow 𝒢) := by
  obtain ⟨𝒢, h𝒢ℰ, hP2, hrem⟩ := p2_variational_selection ℰ hℰ
  exact ⟨𝒢, h𝒢ℰ, hP2, fun R hR ↦
    hrem R (Finset.mem_sdiff.mp hR).1 (Finset.mem_sdiff.mp hR).2⟩

end VariationalSelection

/-! ### 4. Concrete Two-Dimensional Benchmarks -/

section Benchmarks

private lemma volume_box2 {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (_ : y₀ ≤ y₁) :
    volume (Set.univ.pi ![Ico x₀ x₁, Ico y₀ y₁]) = ENNReal.ofReal ((x₁ - x₀) * (y₁ - y₀)) := by
  rw [volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.volume_Ico]
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hx)]

private lemma inter_box2 {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ} :
    Set.univ.pi ![Ico a₀ a₁, Ico b₀ b₁] ∩ Set.univ.pi ![Ico c₀ c₁, Ico d₀ d₁] =
      Set.univ.pi ![Ico (max a₀ c₀) (min a₁ c₁), Ico (max b₀ d₀) (min b₁ d₁)] := by
  ext x
  simp only [mem_inter_iff, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Ico, max_le_iff]
  constructor
  · rintro ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, ⟨⟨hc0, hc1⟩, ⟨hd0, hd1⟩⟩⟩
    exact ⟨⟨⟨ha0, hc0⟩, lt_min ha1 hc1⟩, ⟨⟨hb0, hd0⟩, lt_min hb1 hd1⟩⟩
  · rintro ⟨⟨⟨ha0, hc0⟩, ha1c1⟩, ⟨⟨hb0, hd0⟩, hb1d1⟩⟩
    exact ⟨⟨⟨ha0, ha1c1.trans_le (min_le_left _ _)⟩,
        ⟨hb0, hb1d1.trans_le (min_le_left _ _)⟩⟩,
      ⟨⟨hc0, ha1c1.trans_le (min_le_right _ _)⟩,
        ⟨hd0, hb1d1.trans_le (min_le_right _ _)⟩⟩⟩

/-- Positive benchmark on `ℝ²`: the two unit squares `[0, 1) × [0, 1)` and `[1/2, 3/2) × [0, 1)`
are axis-parallel rectangles forming a `(P₂)` family with equality `1 / 2 ≤ 1 / 2`. -/
theorem isP2Family_unitSquares_benchmark :
    let _ := Classical.decEq (Set (Fin 2 → ℝ))
    let Q₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 1]
    let Q₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (1 / 2) (3 / 2), Ico 0 1]
    IsAxisParallelRect 2 Q₁ ∧ IsAxisParallelRect 2 Q₂ ∧
      IsP2Family volume ({Q₁, Q₂} : Finset (Set (Fin 2 → ℝ))) := by
  classical
  let Q₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 1]
  let Q₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (1 / 2) (3 / 2), Ico 0 1]
  have hrect1 : IsAxisParallelRect 2 Q₁ := by
    convert isAxisParallelRect_pi_Ico (a := ![0, 0]) (b := ![1, 1]) (fun i ↦ by
      fin_cases i <;> norm_num) using 1
    ext x
    simp [Q₁, Fin.forall_fin_two]
  have hrect2 : IsAxisParallelRect 2 Q₂ := by
    convert isAxisParallelRect_pi_Ico (a := ![1 / 2, 0]) (b := ![3 / 2, 1]) (fun i ↦ by
      fin_cases i <;> norm_num) using 1
    ext x
    simp [Q₂, Fin.forall_fin_two]
  have hne : Q₁ ≠ Q₂ := by
    intro heq
    have h0 : (0 : Fin 2 → ℝ) ∈ Q₁ := by simp [Q₁, Fin.forall_fin_two]
    rw [heq] at h0
    have h0' := h0 0 trivial
    norm_num at h0'
  have hvol1 : volume Q₁ = 1 := by
    rw [show Q₁ = Set.univ.pi ![Ico (0 : ℝ) 1, Ico 0 1] from rfl,
      volume_box2 zero_le_one zero_le_one]
    norm_num
  have hvol2 : volume Q₂ = 1 := by
    rw [show Q₂ = Set.univ.pi ![Ico (1 / 2 : ℝ) (3 / 2), Ico 0 1] from rfl,
      volume_box2 (by norm_num) zero_le_one]
    norm_num
  have hinter : volume (Q₁ ∩ Q₂) = (1 : ℝ≥0∞) / 2 := by
    have hinter_eq : Q₁ ∩ Q₂ = Set.univ.pi ![Ico (1 / 2 : ℝ) 1, Ico 0 1] := by
      dsimp only [Q₁, Q₂]
      rw [inter_box2]
      norm_num
    rw [hinter_eq, volume_box2 (by norm_num) zero_le_one]
    norm_num [ENNReal.ofReal_div_of_pos]
  have herase1 : ({Q₁, Q₂} : Finset (Set (Fin 2 → ℝ))).erase Q₁ = {Q₂} := by
    ext R
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
  have herase2 : ({Q₁, Q₂} : Finset (Set (Fin 2 → ℝ))).erase Q₂ = {Q₁} := by
    ext R
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right h1, fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
  refine ⟨hrect1, hrect2, ?_⟩
  rw [isP2Family_iff]
  intro R hR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl
  · change volume (Q₁ ∩ rectShadow (({Q₁, Q₂} : Finset (Set (Fin 2 → ℝ))).erase Q₁)) ≤
      volume Q₁ / 2
    rw [herase1, rectShadow_singleton, hinter, hvol1]
  · change volume (Q₂ ∩ rectShadow (({Q₁, Q₂} : Finset (Set (Fin 2 → ℝ))).erase Q₂)) ≤
      volume Q₂ / 2
    rw [herase2, rectShadow_singleton, Set.inter_comm, hinter, hvol2]

/-- Negative benchmark on `ℝ²`: the nested squares `[0, 1) × [0, 1)` and `[0, 2) × [0, 2)` fail
Property `(P₂)`. -/
theorem not_isP2Family_nestedSquares_benchmark :
    let _ := Classical.decEq (Set (Fin 2 → ℝ))
    let S₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 1]
    let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 2, Ico 0 2]
    IsAxisParallelRect 2 S₁ ∧ IsAxisParallelRect 2 S₂ ∧
      ¬ IsP2Family volume ({S₁, S₂} : Finset (Set (Fin 2 → ℝ))) := by
  classical
  let S₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 1]
  let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 2, Ico 0 2]
  have hrect1 : IsAxisParallelRect 2 S₁ := by
    convert isAxisParallelRect_pi_Ico (a := ![0, 0]) (b := ![1, 1]) (fun i ↦ by
      fin_cases i <;> norm_num) using 1
    ext x
    simp [S₁, Fin.forall_fin_two]
  have hrect2 : IsAxisParallelRect 2 S₂ := by
    convert isAxisParallelRect_pi_Ico (a := ![0, 0]) (b := ![2, 2]) (fun i ↦ by
      fin_cases i <;> norm_num) using 1
    ext x
    simp [S₂, Fin.forall_fin_two]
  have hne : S₁ ≠ S₂ := by
    intro heq
    have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ S₂ := by simp [S₂, Fin.forall_fin_two]
    rw [← heq] at h1
    have h1' := h1 0 trivial
    norm_num at h1'
  have hsub : S₁ ⊆ S₂ := by
    intro x hx
    simp only [S₁, S₂, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Ico] at hx ⊢
    exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
  have hvol1 : volume S₁ = 1 := by
    rw [show S₁ = Set.univ.pi ![Ico (0 : ℝ) 1, Ico 0 1] from rfl,
      volume_box2 zero_le_one zero_le_one]
    norm_num
  have herase1 : ({S₁, S₂} : Finset (Set (Fin 2 → ℝ))).erase S₁ = {S₂} := by
    ext R
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
  refine ⟨hrect1, hrect2, fun hP2 ↦ ?_⟩
  rw [isP2Family_iff] at hP2
  have hle : volume (S₁ ∩ rectShadow (({S₁, S₂} : Finset (Set (Fin 2 → ℝ))).erase S₁)) ≤
      volume S₁ / 2 := hP2 S₁ (Finset.mem_insert_self S₁ {S₂})
  rw [herase1, rectShadow_singleton, Set.inter_eq_left.mpr hsub, hvol1] at hle
  have hlt : (1 : ℝ≥0∞) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  exact hlt.not_ge hle

/-- Variational selection benchmark on `ℝ²`: on the nested pair
`ℰ = {[0, 1) × [0, 1), [0, 2) × [0, 2)}`, `MeasureTheory.p2_variational_selection` produces a
subcollection `𝒢 ⊆ ℰ` satisfying the variational selection property, and the unique such
subcollection is `{[0, 2) × [0, 2)}`. -/
theorem p2_variational_selection_nestedSquares_benchmark :
    let _ := Classical.decEq (Set (Fin 2 → ℝ))
    let S₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 1]
    let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 2, Ico 0 2]
    let ℰ : Finset (Set (Fin 2 → ℝ)) := {S₁, S₂}
    (∃ 𝒢 ⊆ ℰ, IsP2Family volume 𝒢 ∧
        ∀ R ∈ ℰ, R ∉ 𝒢 → volume R / 2 ≤ volume (R ∩ rectShadow 𝒢)) ∧
      (∀ 𝒢 ⊆ ℰ, IsP2Family volume 𝒢 →
        (∀ R ∈ ℰ, R ∉ 𝒢 → volume R / 2 ≤ volume (R ∩ rectShadow 𝒢)) → 𝒢 = {S₂}) := by
  classical
  let S₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 1, Ico 0 1]
  let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico 0 2, Ico 0 2]
  let ℰ : Finset (Set (Fin 2 → ℝ)) := {S₁, S₂}
  obtain ⟨hrect1, hrect2, hnotP2⟩ := not_isP2Family_nestedSquares_benchmark
  have hℰ : ∀ R ∈ ℰ, IsAxisParallelRect 2 R := by
    intro R hR
    simp only [ℰ, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl
    · exact hrect1
    · exact hrect2
  refine ⟨p2_variational_selection ℰ hℰ, fun 𝒢 h𝒢ℰ h𝒢P2 h𝒢rem ↦ ?_⟩
  have hvol1 : volume S₁ = 1 := by
    rw [show S₁ = Set.univ.pi ![Ico (0 : ℝ) 1, Ico 0 1] from rfl,
      volume_box2 zero_le_one zero_le_one]
    norm_num
  have hvol2 : volume S₂ = 4 := by
    rw [show S₂ = Set.univ.pi ![Ico (0 : ℝ) 2, Ico 0 2] from rfl,
      volume_box2 (by norm_num) (by norm_num)]
    norm_num
  have hS2_mem : S₂ ∈ 𝒢 := by
    by_contra hS2_not
    have h𝒢_sub1 : 𝒢 ⊆ {S₁} := by
      intro R hR
      have hRℰ := h𝒢ℰ hR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hRℰ
      rcases hRℰ with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hR hS2_not
    have hrem2 := h𝒢rem S₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self S₂)) hS2_not
    have hle : volume (S₂ ∩ rectShadow 𝒢) ≤ 1 := by
      calc
        volume (S₂ ∩ rectShadow 𝒢) ≤ volume (rectShadow 𝒢) := measure_mono Set.inter_subset_right
        _ ≤ volume (rectShadow ({S₁} : Finset (Set (Fin 2 → ℝ)))) :=
          measure_mono (rectShadow_mono h𝒢_sub1)
        _ = 1 := by rw [rectShadow_singleton, hvol1]
    have hge : (2 : ℝ≥0∞) ≤ volume S₂ / 2 := by
      rw [hvol2, show (4 : ℝ≥0∞) / 2 = 2 by
        rw [ENNReal.div_eq_inv_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero (ENNReal.natCast_ne_top 2), one_mul]]
    have h21 : (2 : ℝ≥0∞) ≤ 1 := hge.trans (hrem2.trans hle)
    exact absurd h21 (by norm_num)
  have hS1_not : S₁ ∉ 𝒢 := by
    intro hS1_mem
    have hℰ_sub : ℰ ⊆ 𝒢 := by
      intro R hR
      simp only [ℰ, Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl
      · exact hS1_mem
      · exact hS2_mem
    exact hnotP2 (Finset.Subset.antisymm h𝒢ℰ hℰ_sub ▸ h𝒢P2)
  ext R
  simp only [Finset.mem_singleton]
  constructor
  · intro hR
    have hRℰ := h𝒢ℰ hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hRℰ
    rcases hRℰ with rfl | rfl
    · exact absurd hR hS1_not
    · rfl
  · rintro rfl
    exact hS2_mem

end Benchmarks

end Papers.arxiv_2609_17246
