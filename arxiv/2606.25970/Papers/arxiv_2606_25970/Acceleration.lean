module

/- Source paper attribution (adapted work):
   Adapted from: Siqiao Li, Mahnam Saeednia, Patrick Stokkink,
   "Dominance-Based Feasibility Inference for Packing-Constrained Pickup and Delivery Problems",
   arXiv:2606.25970 (2026), https://arxiv.org/abs/2606.25970.
   Copyright (c) 2026 Siqiao Li, Mahnam Saeednia, Patrick Stokkink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Acceleration Strategies and Experimental Scaling Analysis (`arXiv:2606.25970`)

Formalization of Sections 5.1--5.3, Electronic Companion EC.1, and Sections 6.1.1--6.1.3 of
Siqiao Li, Mahnam Saeednia, and Patrick Stokkink, *Dominance-Based Feasibility Inference for
Packing-Constrained Pickup and Delivery Problems* (`arXiv:2606.25970`,
`1main.tex`, `3electronic_companion.tex`).

## Main declarations

- **Descriptor-based candidate retrieval (§5.1 & EC.1)**:
  `totalItemArea`, `maxItemSide`, `maxItemArea`, `totalItemArea_le_of_binFit`,
  `maxItemSide_le_of_binFit`, `maxItemArea_le_of_binFit`, `bucketIndex`, `bucketIndex_mono`,
  `descriptorClass`, `descriptorUpperUnion`, `retrievedCandidates`, `coe_retrievedCandidates`,
  `mem_retrievedCandidates_of_le`, `mem_retrievedCandidates_of_binFit`, `baselineAreaBucketWidth`,
  `baselineAreaBucketWidth_baseline`, `rangeBucketWidth`.
- **Storage and candidate retrieval thresholds (§5.2)**:
  `cappedCandidateCount`, `admittedToRepo`, `admittedToRepo_anti_thresh`.
- **Hot-store-biased candidate ordering (§5.3)**:
  `hotStoreIndex`, `hotStoreProb`, `hotStoreIndex_mem_Icc`, `hotStoreIndex_eq_iff`,
  `volume_hotStoreIndex_eq`, `volume_hotStoreIndex_le`, `hotStoreProb_pos`, `sum_hotStoreProb`,
  `hotStoreProb_one`, `hotStoreProb_strictAnti`, `hotStoreCDF_eq`, `hotStoreCDF_strictMono_alpha`,
  `hotStoreCDF_rpow_strictMono_alpha`, `hotStoreProb_two_four_one`, `hotStoreProb_one_four_one`.
- **Item-size scaling conservation (§6.1.1)**:
  `enlargeScaleFactor`, `item_scale_conservation`, `one_le_enlargeScaleFactor`,
  `enlargeScaleFactor_eq_one_iff`, `enlargeScaleFactor_strictAntiOn`, `weighted_area_conservation`.
- **Item-shape regularization (§6.1.2)**:
  `aspectRatio`, `aspectRatio_eq_one_iff`, `regAspectRatio`, `regWidthCont`, `regHeightCont`,
  `regWidth`, `regHeight`, `one_le_aspectRatio`, `one_le_regAspectRatio`,
  `regAspectRatio_le_aspectRatio`, `regAspectRatio_anti`, `regWidthCont_zero`,
  `regHeightCont_zero`, `regWidth_one_eq_regHeight_one`, `regWidthCont_mul_regHeightCont`,
  `regHeightCont_le_regWidthCont`, `regHeight_le_regWidth`, `area_le_regWidth_mul_regHeight`.
- **Time-weighted verification cost (§6.1.3)**:
  `verificationBurden`, `min_le_verificationBurden`, `verificationBurden_le_max`,
  `verificationBurden_benchmark_sub`, `verificationBurden_lt_benchmark`,
  `verificationBurden_mono_times`.

## Source correspondence

- `1main.tex` §5.1 (`\label{sec:strategies_descriptor}`, lines 367--373) and
  `3electronic_companion.tex` EC.1 (`\label{sec:supp_descriptor_retrieval}`, lines 20--72):
  `totalItemArea`, `maxItemSide`, `maxItemArea`, `bucketIndex`, `descriptorClass`,
  `descriptorUpperUnion`, `retrievedCandidates`, `coe_retrievedCandidates`,
  `mem_retrievedCandidates_of_le`, `baselineAreaBucketWidth`, `rangeBucketWidth`.
- `1main.tex` §5.2 (`\label{sec:strategies_threshold}`, lines 374--383):
  `cappedCandidateCount`, `admittedToRepo`.
- `1main.tex` §5.3 (`\label{sec:strategies_hot_store}`, lines 384--398):
  `hotStoreIndex`, `hotStoreProb`, `hotStoreIndex_mem_Icc`, `hotStoreIndex_eq_iff`,
  `volume_hotStoreIndex_eq`, `hotStoreProb_pos`, `sum_hotStoreProb`, `hotStoreProb_one`,
  `hotStoreProb_strictAnti`, `hotStoreCDF_eq`, `hotStoreCDF_strictMono_alpha`.
- `1main.tex` §6.1.1 (`\label{sec:re_benchmark_item}`, Eq. `\eqref{eq:item_scale_factor}`,
  lines 413--420): `enlargeScaleFactor`, `item_scale_conservation`, `one_le_enlargeScaleFactor`,
  `enlargeScaleFactor_eq_one_iff`, `enlargeScaleFactor_strictAntiOn`, `weighted_area_conservation`.
- `1main.tex` §6.1.2 (`\label{sec:re_benchmark_reg}`, lines 449--462): `aspectRatio`,
  `regAspectRatio`, `regWidthCont`, `regHeightCont`, `regWidth`, `regHeight`,
  `one_le_aspectRatio`, `one_le_regAspectRatio`, `regAspectRatio_le_aspectRatio`,
  `regWidthCont_zero`, `regHeightCont_zero`, `regWidth_one_eq_regHeight_one`,
  `regWidthCont_mul_regHeightCont`, `area_le_regWidth_mul_regHeight`.
- `1main.tex` §6.1.3 (`\label{sec:re_benchmark_burden}`, lines 491--501): `verificationBurden`,
  `min_le_verificationBurden`, `verificationBurden_le_max`, `verificationBurden_benchmark_sub`,
  `verificationBurden_lt_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PackingPDP

section Descriptors

/-! ### Descriptor-Based Candidate Retrieval (§5.1 & EC.1) -/

/-- Total item area `A(ψ) = ∑_{i ∈ items} w_i * h_i` for a finite item set. -/
noncomputable def totalItemArea {ι : Type*} (items : Finset ι) (w h : ι → ℝ) : ℝ :=
  ∑ i ∈ items, w i * h i

/-- Function-level unfolding of `PackingPDP.totalItemArea`. -/
theorem totalItemArea_def {ι : Type*} (items : Finset ι) :
    totalItemArea items = fun w h ↦ ∑ i ∈ items, w i * h i := rfl

/-- Pointwise evaluation of `PackingPDP.totalItemArea`. -/
@[simp, grind =] theorem totalItemArea_apply {ι : Type*} (items : Finset ι) (w h : ι → ℝ) :
    totalItemArea items w h = ∑ i ∈ items, w i * h i := rfl

/-- Nonnegativity of `PackingPDP.totalItemArea` when all item widths and heights are
nonnegative. -/
theorem totalItemArea_nonneg {ι : Type*} {items : Finset ι} {w h : ι → ℝ}
    (hw : ∀ i ∈ items, 0 ≤ w i) (hh : ∀ i ∈ items, 0 ≤ h i) :
    0 ≤ totalItemArea items w h :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hh i hi)

/-- Maximum item side length `S(ψ) = max_{i ∈ items} max(w_i, h_i)`, defaulting to `0` on an
empty item set. -/
noncomputable def maxItemSide {ι : Type*} (items : Finset ι) (w h : ι → ℝ) : ℝ :=
  if hne : items.Nonempty then items.sup' hne (fun i ↦ max (w i) (h i)) else 0

/-- Function-level unfolding of `PackingPDP.maxItemSide`. -/
theorem maxItemSide_def {ι : Type*} (items : Finset ι) :
    maxItemSide items =
      fun w h ↦ if hne : items.Nonempty then items.sup' hne (fun i ↦ max (w i) (h i)) else 0 := rfl

/-- Pointwise evaluation of `PackingPDP.maxItemSide` on the empty item set. -/
@[simp] theorem maxItemSide_empty {ι : Type*} (w h : ι → ℝ) :
    maxItemSide (∅ : Finset ι) w h = 0 := by
  simp [maxItemSide]

/-- Pointwise evaluation of `PackingPDP.maxItemSide` on a nonempty item set. -/
theorem maxItemSide_of_nonempty {ι : Type*} {items : Finset ι} (hne : items.Nonempty)
    (w h : ι → ℝ) :
    maxItemSide items w h = items.sup' hne (fun i ↦ max (w i) (h i)) := by
  simp [maxItemSide, hne]

/-- Every item's largest side is bounded by `PackingPDP.maxItemSide`. -/
theorem le_maxItemSide {ι : Type*} {items : Finset ι} {w h : ι → ℝ} {i : ι}
    (hi : i ∈ items) : max (w i) (h i) ≤ maxItemSide items w h := by
  rw [maxItemSide_of_nonempty ⟨i, hi⟩]
  exact Finset.le_sup' (fun j ↦ max (w j) (h j)) hi

/-- Nonnegativity of `PackingPDP.maxItemSide` when every item has at least one nonnegative side. -/
theorem maxItemSide_nonneg {ι : Type*} {items : Finset ι} {w h : ι → ℝ}
    (hdim : ∀ i ∈ items, 0 ≤ max (w i) (h i)) :
    0 ≤ maxItemSide items w h := by
  by_cases hne : items.Nonempty
  · obtain ⟨i, hi⟩ := hne
    exact le_trans (hdim i hi) (le_maxItemSide hi)
  · simp [maxItemSide, hne]

/-- Maximum single-item area `M(ψ) = max_{i ∈ items} (w_i * h_i)`, defaulting to `0` on an
empty item set. -/
noncomputable def maxItemArea {ι : Type*} (items : Finset ι) (w h : ι → ℝ) : ℝ :=
  if hne : items.Nonempty then items.sup' hne (fun i ↦ w i * h i) else 0

/-- Function-level unfolding of `PackingPDP.maxItemArea`. -/
theorem maxItemArea_def {ι : Type*} (items : Finset ι) :
    maxItemArea items =
      fun w h ↦ if hne : items.Nonempty then items.sup' hne (fun i ↦ w i * h i) else 0 := rfl

/-- Pointwise evaluation of `PackingPDP.maxItemArea` on the empty item set. -/
@[simp] theorem maxItemArea_empty {ι : Type*} (w h : ι → ℝ) :
    maxItemArea (∅ : Finset ι) w h = 0 := by
  simp [maxItemArea]

/-- Pointwise evaluation of `PackingPDP.maxItemArea` on a nonempty item set. -/
theorem maxItemArea_of_nonempty {ι : Type*} {items : Finset ι} (hne : items.Nonempty)
    (w h : ι → ℝ) :
    maxItemArea items w h = items.sup' hne (fun i ↦ w i * h i) := by
  simp [maxItemArea, hne]

/-- Every item's area is bounded by `PackingPDP.maxItemArea`. -/
theorem le_maxItemArea {ι : Type*} {items : Finset ι} {w h : ι → ℝ} {i : ι}
    (hi : i ∈ items) : w i * h i ≤ maxItemArea items w h := by
  rw [maxItemArea_of_nonempty ⟨i, hi⟩]
  exact Finset.le_sup' (fun j ↦ w j * h j) hi

/-- Nonnegativity of `PackingPDP.maxItemArea` when all item widths and heights are nonnegative. -/
theorem maxItemArea_nonneg {ι : Type*} {items : Finset ι} {w h : ι → ℝ}
    (hw : ∀ i ∈ items, 0 ≤ w i) (hh : ∀ i ∈ items, 0 ≤ h i) :
    0 ≤ maxItemArea items w h := by
  by_cases hne : items.Nonempty
  · obtain ⟨i, hi⟩ := hne
    exact le_trans (mul_nonneg (hw i hi) (hh i hi)) (le_maxItemArea hi)
  · simp [maxItemArea, hne]

/-- Necessary total-area dominance condition: if pieces in `itemsJ` are assigned to bins in
`itemsI` so that the area packed into each bin `i ∈ itemsI` does not exceed `wI i * hI i`, then
`totalItemArea itemsJ wJ hJ ≤ totalItemArea itemsI wI hI`. -/
theorem totalItemArea_le_of_binFit {ιJ ιI : Type*} {itemsJ : Finset ιJ} {itemsI : Finset ιI}
    {wJ hJ : ιJ → ℝ} {wI hI : ιI → ℝ} {f : ιJ → ιI}
    (hf_mem : ∀ j ∈ itemsJ, f j ∈ itemsI)
    (hf_area : ∀ i ∈ itemsI,
      (by classical exact ∑ j ∈ itemsJ.filter (fun j ↦ f j = i), wJ j * hJ j) ≤ wI i * hI i) :
    totalItemArea itemsJ wJ hJ ≤ totalItemArea itemsI wI hI := by
  classical
  simp only [totalItemArea_apply]
  rw [← Finset.sum_fiberwise_of_maps_to hf_mem (fun j ↦ wJ j * hJ j)]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa [Finset.filter_comm] using hf_area i hi

/-- Necessary maximum-side-length dominance condition: if each piece `j ∈ itemsJ` fits inside its
assigned bin `f j ∈ itemsI` up to 90-degree rotation, then
`maxItemSide itemsJ wJ hJ ≤ maxItemSide itemsI wI hI`. -/
theorem maxItemSide_le_of_binFit {ιJ ιI : Type*} {itemsJ : Finset ιJ} {itemsI : Finset ιI}
    {wJ hJ : ιJ → ℝ} {wI hI : ιI → ℝ} {f : ιJ → ιI}
    (hf_mem : ∀ j ∈ itemsJ, f j ∈ itemsI)
    (hdimI : ∀ i ∈ itemsI, 0 ≤ max (wI i) (hI i))
    (hf_side : ∀ j ∈ itemsJ, max (wJ j) (hJ j) ≤ max (wI (f j)) (hI (f j))) :
    maxItemSide itemsJ wJ hJ ≤ maxItemSide itemsI wI hI := by
  by_cases hne : itemsJ.Nonempty
  · rw [maxItemSide_of_nonempty hne]
    refine Finset.sup'_le hne _ fun j hj ↦ ?_
    exact le_trans (hf_side j hj) (le_maxItemSide (hf_mem j hj))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, maxItemSide_empty]
    exact maxItemSide_nonneg hdimI

/-- Necessary maximum-single-item-area dominance condition: if every piece `j ∈ itemsJ` fits
inside its assigned bin `f j ∈ itemsI` up to 90-degree rotation and item dimensions are
nonnegative, then `maxItemArea itemsJ wJ hJ ≤ maxItemArea itemsI wI hI`. -/
theorem maxItemArea_le_of_binFit {ιJ ιI : Type*} {itemsJ : Finset ιJ} {itemsI : Finset ιI}
    {wJ hJ : ιJ → ℝ} {wI hI : ιI → ℝ} {f : ιJ → ιI}
    (hf_mem : ∀ j ∈ itemsJ, f j ∈ itemsI)
    (hwJ : ∀ j ∈ itemsJ, 0 ≤ wJ j) (hhJ : ∀ j ∈ itemsJ, 0 ≤ hJ j)
    (hwI : ∀ i ∈ itemsI, 0 ≤ wI i) (hhI : ∀ i ∈ itemsI, 0 ≤ hI i)
    (hf_rot : ∀ j ∈ itemsJ,
      min (wJ j) (hJ j) ≤ min (wI (f j)) (hI (f j)) ∧
      max (wJ j) (hJ j) ≤ max (wI (f j)) (hI (f j))) :
    maxItemArea itemsJ wJ hJ ≤ maxItemArea itemsI wI hI := by
  by_cases hne : itemsJ.Nonempty
  · rw [maxItemArea_of_nonempty hne]
    refine Finset.sup'_le hne _ fun j hj ↦ ?_
    have hminJ_nonneg : 0 ≤ min (wJ j) (hJ j) := le_min (hwJ j hj) (hhJ j hj)
    have hmaxJ_nonneg : 0 ≤ max (wJ j) (hJ j) := le_max_of_le_left (hwJ j hj)
    have hminI_nonneg : 0 ≤ min (wI (f j)) (hI (f j)) := le_trans hminJ_nonneg (hf_rot j hj).1
    have hprodJ : wJ j * hJ j = min (wJ j) (hJ j) * max (wJ j) (hJ j) :=
      (min_mul_max (wJ j) (hJ j)).symm
    have hprodI : wI (f j) * hI (f j) = min (wI (f j)) (hI (f j)) * max (wI (f j)) (hI (f j)) :=
      (min_mul_max (wI (f j)) (hI (f j))).symm
    have hle : wJ j * hJ j ≤ wI (f j) * hI (f j) := by
      rw [hprodJ, hprodI]
      exact mul_le_mul (hf_rot j hj).1 (hf_rot j hj).2 hmaxJ_nonneg hminI_nonneg
    exact le_trans hle (le_maxItemArea (hf_mem j hj))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, maxItemArea_empty]
    exact maxItemArea_nonneg hwI hhI

/-- Discretized descriptor bucket index `o_X(x) = ⌊x / Δ_X⌋`. -/
noncomputable def bucketIndex (Δ x : ℝ) : ℤ := Int.floor (x / Δ)

/-- Function-level unfolding of `PackingPDP.bucketIndex`. -/
theorem bucketIndex_def (Δ : ℝ) : bucketIndex Δ = fun x ↦ Int.floor (x / Δ) := rfl

/-- Pointwise evaluation of `PackingPDP.bucketIndex`. -/
@[simp, grind =] theorem bucketIndex_apply (Δ x : ℝ) :
    bucketIndex Δ x = Int.floor (x / Δ) := rfl

/-- Monotonicity of `PackingPDP.bucketIndex` for any positive bucket width `0 < Δ`. -/
theorem bucketIndex_mono {Δ x y : ℝ} (hΔ : 0 < Δ) (hxy : x ≤ y) :
    bucketIndex Δ x ≤ bucketIndex Δ y :=
  Int.floor_mono (div_le_div_of_nonneg_right hxy hΔ.le)

/-- Discretized descriptor index class `𝒪_X(η) = {r ∈ repo : bucketIndex Δ (d r) = η}`. -/
noncomputable def descriptorClass {α : Type*} (repo : Finset α) (d : α → ℝ) (Δ : ℝ)
    (η : ℤ) : Finset α := by
  classical
  exact repo.filter (fun r ↦ bucketIndex Δ (d r) = η)

/-- Function-level unfolding of `PackingPDP.descriptorClass`. -/
theorem descriptorClass_def {α : Type*} (repo : Finset α) (d : α → ℝ) (Δ : ℝ) :
    descriptorClass repo d Δ =
      fun η ↦ by classical exact repo.filter (fun r ↦ bucketIndex Δ (d r) = η) := rfl

/-- Membership characterization for `PackingPDP.descriptorClass`. -/
@[simp, grind =] theorem mem_descriptorClass {α : Type*} {repo : Finset α} {d : α → ℝ}
    {Δ : ℝ} {η : ℤ} {r : α} :
    r ∈ descriptorClass repo d Δ η ↔ r ∈ repo ∧ bucketIndex Δ (d r) = η :=
  Finset.mem_filter

/-- Every descriptor class is a subset of the repository. -/
theorem descriptorClass_subset {α : Type*} (repo : Finset α) (d : α → ℝ) (Δ : ℝ) (η : ℤ) :
    descriptorClass repo d Δ η ⊆ repo := by
  intro r hr
  exact (mem_descriptorClass.mp hr).1

/-- Distinct bucket indices yield disjoint descriptor classes. -/
theorem pairwiseDisjoint_descriptorClass {α : Type*} (repo : Finset α) (d : α → ℝ) (Δ : ℝ)
    {η₁ η₂ : ℤ} (hη : η₁ ≠ η₂) :
    Disjoint (descriptorClass repo d Δ η₁) (descriptorClass repo d Δ η₂) := by
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  exact hη ((mem_descriptorClass.mp hr₁).2.symm.trans (mem_descriptorClass.mp hr₂).2)

/-- The union of all descriptor classes `𝒪_X(η)` over `η : ℤ` recovers the repository. -/
theorem iUnion_descriptorClass_eq {α : Type*} (repo : Finset α) (d : α → ℝ) (Δ : ℝ) :
    ⋃ η : ℤ, (descriptorClass repo d Δ η : Set α) = (repo : Set α) := by
  ext r
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_descriptorClass]
  exact ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ ⟨bucketIndex Δ (d r), hr, rfl⟩⟩

/-- Upper union of descriptor classes `⋃_{η ≥ η₀} 𝒪_X(η)`. -/
noncomputable def descriptorUpperUnion {α : Type*} (repo : Finset α) (d : α → ℝ) (Δ : ℝ)
    (η₀ : ℤ) : Set α :=
  ⋃ (η : ℤ) (_ : η₀ ≤ η), (descriptorClass repo d Δ η : Set α)

/-- Function-level unfolding of `PackingPDP.descriptorUpperUnion`. -/
theorem descriptorUpperUnion_def {α : Type*} (repo : Finset α) (d : α → ℝ) (Δ : ℝ) :
    descriptorUpperUnion repo d Δ =
      fun η₀ ↦ ⋃ (η : ℤ) (_ : η₀ ≤ η), (descriptorClass repo d Δ η : Set α) := rfl

/-- Membership characterization for `PackingPDP.descriptorUpperUnion`. -/
@[simp, grind =] theorem mem_descriptorUpperUnion {α : Type*} {repo : Finset α} {d : α → ℝ}
    {Δ : ℝ} {η₀ : ℤ} {r : α} :
    r ∈ descriptorUpperUnion repo d Δ η₀ ↔ r ∈ repo ∧ η₀ ≤ bucketIndex Δ (d r) := by
  simp only [descriptorUpperUnion, Set.mem_iUnion, Finset.mem_coe, mem_descriptorClass]
  constructor
  · rintro ⟨η, hη, hr, rfl⟩
    exact ⟨hr, hη⟩
  · rintro ⟨hr, hη⟩
    exact ⟨bucketIndex Δ (d r), hη, hr, rfl⟩

/-- Equivalence between `PackingPDP.descriptorUpperUnion` and the subtype-indexed union over
`{η : ℤ // η₀ ≤ η}`. -/
theorem descriptorUpperUnion_eq_iUnion_subtype {α : Type*} (repo : Finset α) (d : α → ℝ)
    (Δ : ℝ) (η₀ : ℤ) :
    descriptorUpperUnion repo d Δ η₀ =
      ⋃ η : {η : ℤ // η₀ ≤ η}, (descriptorClass repo d Δ η.1 : Set α) := by
  ext r
  simp [descriptorUpperUnion]

/-- Descriptor-based candidate retrieval set `𝒞(ψ)` consisting of all repository elements whose
discretized area, maximum-side, and maximum-item-area bucket indices are at least those of `ψ`. -/
noncomputable def retrievedCandidates {α : Type*} (repo : Finset α) (dA dS dM : α → ℝ)
    (ΔA ΔS ΔM : ℝ) (ψ : α) : Finset α := by
  classical
  exact repo.filter fun r ↦
    bucketIndex ΔA (dA ψ) ≤ bucketIndex ΔA (dA r) ∧
    bucketIndex ΔS (dS ψ) ≤ bucketIndex ΔS (dS r) ∧
    bucketIndex ΔM (dM ψ) ≤ bucketIndex ΔM (dM r)

/-- Function-level unfolding of `PackingPDP.retrievedCandidates`. -/
theorem retrievedCandidates_def {α : Type*} (repo : Finset α) (dA dS dM : α → ℝ)
    (ΔA ΔS ΔM : ℝ) :
    retrievedCandidates repo dA dS dM ΔA ΔS ΔM =
      fun ψ ↦ by
        classical
        exact repo.filter fun r ↦
          bucketIndex ΔA (dA ψ) ≤ bucketIndex ΔA (dA r) ∧
          bucketIndex ΔS (dS ψ) ≤ bucketIndex ΔS (dS r) ∧
          bucketIndex ΔM (dM ψ) ≤ bucketIndex ΔM (dM r) := rfl

/-- Membership characterization for `PackingPDP.retrievedCandidates`. -/
@[simp, grind =] theorem mem_retrievedCandidates {α : Type*} {repo : Finset α}
    {dA dS dM : α → ℝ} {ΔA ΔS ΔM : ℝ} {ψ r : α} :
    r ∈ retrievedCandidates repo dA dS dM ΔA ΔS ΔM ψ ↔
      r ∈ repo ∧
      bucketIndex ΔA (dA ψ) ≤ bucketIndex ΔA (dA r) ∧
      bucketIndex ΔS (dS ψ) ≤ bucketIndex ΔS (dS r) ∧
      bucketIndex ΔM (dM ψ) ≤ bucketIndex ΔM (dM r) :=
  Finset.mem_filter

/-- Every retrieved candidate belongs to the repository. -/
theorem retrievedCandidates_subset {α : Type*} (repo : Finset α) (dA dS dM : α → ℝ)
    (ΔA ΔS ΔM : ℝ) (ψ : α) :
    retrievedCandidates repo dA dS dM ΔA ΔS ΔM ψ ⊆ repo := by
  intro r hr
  exact (mem_retrievedCandidates.mp hr).1

/-- Exact expression of `PackingPDP.retrievedCandidates` as the intersection of the three
`PackingPDP.descriptorUpperUnion` sets. -/
theorem coe_retrievedCandidates_eq_inter_descriptorUpperUnion {α : Type*} (repo : Finset α)
    (dA dS dM : α → ℝ) (ΔA ΔS ΔM : ℝ) (ψ : α) :
    (retrievedCandidates repo dA dS dM ΔA ΔS ΔM ψ : Set α) =
      descriptorUpperUnion repo dA ΔA (bucketIndex ΔA (dA ψ)) ∩
      descriptorUpperUnion repo dS ΔS (bucketIndex ΔS (dS ψ)) ∩
      descriptorUpperUnion repo dM ΔM (bucketIndex ΔM (dM ψ)) := by
  ext r
  simp only [Finset.mem_coe, mem_retrievedCandidates, Set.mem_inter_iff, mem_descriptorUpperUnion]
  tauto

/-- Exact set-theoretic identity matching Electronic Companion EC.1: `retrievedCandidates` equals
the triple intersection of upper unions of descriptor index classes `𝒪_A(η)`, `𝒪_S(η)`, and
`𝒪_M(η)`. -/
theorem coe_retrievedCandidates {α : Type*} (repo : Finset α) (dA dS dM : α → ℝ)
    (ΔA ΔS ΔM : ℝ) (ψ : α) :
    (retrievedCandidates repo dA dS dM ΔA ΔS ΔM ψ : Set α) =
      (⋃ (η : ℤ) (_ : bucketIndex ΔA (dA ψ) ≤ η), (descriptorClass repo dA ΔA η : Set α)) ∩
      (⋃ (η : ℤ) (_ : bucketIndex ΔS (dS ψ) ≤ η), (descriptorClass repo dS ΔS η : Set α)) ∩
      (⋃ (η : ℤ) (_ : bucketIndex ΔM (dM ψ) ≤ η), (descriptorClass repo dM ΔM η : Set α)) :=
  coe_retrievedCandidates_eq_inter_descriptorUpperUnion repo dA dS dM ΔA ΔS ΔM ψ

/-- Zero false negatives for descriptor-based retrieval: any repository member `r` whose three
descriptors dominate those of `ψ` is retained in `retrievedCandidates` whenever `ΔA, ΔS, ΔM > 0`. -/
theorem mem_retrievedCandidates_of_le {α : Type*} {repo : Finset α} {dA dS dM : α → ℝ}
    {ΔA ΔS ΔM : ℝ} {ψ r : α} (hr : r ∈ repo)
    (hΔA : 0 < ΔA) (hΔS : 0 < ΔS) (hΔM : 0 < ΔM)
    (hA : dA ψ ≤ dA r) (hS : dS ψ ≤ dS r) (hM : dM ψ ≤ dM r) :
    r ∈ retrievedCandidates repo dA dS dM ΔA ΔS ΔM ψ :=
  mem_retrievedCandidates.mpr
    ⟨hr, bucketIndex_mono hΔA hA, bucketIndex_mono hΔS hS, bucketIndex_mono hΔM hM⟩

/-- End-to-end zero false negatives under concrete bin-piece dominance conditions: if `ψ` embeds
into `r ∈ repo` via a bin assignment satisfying side, rotation, and per-bin area constraints, then
`r` is retrieved by `retrievedCandidates` under `totalItemArea`, `maxItemSide`, and
`maxItemArea`. -/
theorem mem_retrievedCandidates_of_binFit {α ι : Type*} {repo : Finset α}
    (items : α → Finset ι) (w h : ι → ℝ) {ΔA ΔS ΔM : ℝ} {ψ r : α}
    (hr : r ∈ repo) (hΔA : 0 < ΔA) (hΔS : 0 < ΔS) (hΔM : 0 < ΔM)
    (hwψ : ∀ j ∈ items ψ, 0 ≤ w j) (hhψ : ∀ j ∈ items ψ, 0 ≤ h j)
    (hwr : ∀ i ∈ items r, 0 ≤ w i) (hhr : ∀ i ∈ items r, 0 ≤ h i)
    {f : ι → ι} (hf_mem : ∀ j ∈ items ψ, f j ∈ items r)
    (hf_rot : ∀ j ∈ items ψ,
      min (w j) (h j) ≤ min (w (f j)) (h (f j)) ∧
      max (w j) (h j) ≤ max (w (f j)) (h (f j)))
    (hf_area : ∀ i ∈ items r,
      (by classical exact ∑ j ∈ (items ψ).filter (fun j ↦ f j = i), w j * h j) ≤ w i * h i) :
    r ∈ retrievedCandidates repo
      (fun s ↦ totalItemArea (items s) w h)
      (fun s ↦ maxItemSide (items s) w h)
      (fun s ↦ maxItemArea (items s) w h)
      ΔA ΔS ΔM ψ :=
  mem_retrievedCandidates_of_le hr hΔA hΔS hΔM
    (totalItemArea_le_of_binFit hf_mem hf_area)
    (maxItemSide_le_of_binFit hf_mem (fun i hi ↦ le_max_of_le_left (hwr i hi))
      fun j hj ↦ (hf_rot j hj).2)
    (maxItemArea_le_of_binFit hf_mem hwψ hhψ hwr hhr hf_rot)

/-- Baseline bucket width rule for the total-area descriptor: `max 100 (0.2 * (W * L))`. -/
noncomputable def baselineAreaBucketWidth (W L : ℝ) : ℝ := max 100 (0.2 * (W * L))

/-- Function-level unfolding of `PackingPDP.baselineAreaBucketWidth`. -/
theorem baselineAreaBucketWidth_def (W : ℝ) :
    baselineAreaBucketWidth W = fun L ↦ max 100 (0.2 * (W * L)) := rfl

/-- Pointwise evaluation of `PackingPDP.baselineAreaBucketWidth`. -/
@[simp, grind =] theorem baselineAreaBucketWidth_apply (W L : ℝ) :
    baselineAreaBucketWidth W L = max 100 (0.2 * (W * L)) := rfl

/-- The baseline total-area bucket width is always strictly positive. -/
theorem baselineAreaBucketWidth_pos (W L : ℝ) : 0 < baselineAreaBucketWidth W L := by
  simp only [baselineAreaBucketWidth_apply, lt_sup_iff]
  left
  norm_num

/-- Concrete baseline check from EC.1: for vehicle dimensions `W = 40`, `L = 20`,
`baselineAreaBucketWidth 40 20 = 160`. -/
theorem baselineAreaBucketWidth_baseline : baselineAreaBucketWidth 40 20 = 160 := by
  norm_num [baselineAreaBucketWidth]

/-- Range-based 20-bucket discretization width `(maxVal - minVal) / 20` used for `Δ_S` and
`Δ_M` in EC.1. -/
noncomputable def rangeBucketWidth (minVal maxVal : ℝ) : ℝ := (maxVal - minVal) / 20

/-- Function-level unfolding of `PackingPDP.rangeBucketWidth`. -/
theorem rangeBucketWidth_def (minVal : ℝ) :
    rangeBucketWidth minVal = fun maxVal ↦ (maxVal - minVal) / 20 := rfl

/-- Pointwise evaluation of `PackingPDP.rangeBucketWidth`. -/
@[simp, grind =] theorem rangeBucketWidth_apply (minVal maxVal : ℝ) :
    rangeBucketWidth minVal maxVal = (maxVal - minVal) / 20 := rfl

/-- Positivity of `PackingPDP.rangeBucketWidth` when `minVal < maxVal`. -/
theorem rangeBucketWidth_pos {minVal maxVal : ℝ} (h : minVal < maxVal) :
    0 < rangeBucketWidth minVal maxVal := by
  rw [rangeBucketWidth_apply]
  linarith

end Descriptors

section Thresholds

/-! ### Storage and Candidate Retrieval Thresholds (§5.2) -/

/-- Number of retrieved candidates examined under candidate cap `cap` (`μ^candi`). -/
def cappedCandidateCount (poolSize cap : ℕ) : ℕ := min poolSize cap

/-- Function-level unfolding of `PackingPDP.cappedCandidateCount`. -/
theorem cappedCandidateCount_def (poolSize : ℕ) :
    cappedCandidateCount poolSize = fun cap ↦ min poolSize cap := rfl

/-- Pointwise evaluation of `PackingPDP.cappedCandidateCount`. -/
@[simp, grind =] theorem cappedCandidateCount_apply (poolSize cap : ℕ) :
    cappedCandidateCount poolSize cap = min poolSize cap := rfl

/-- The capped candidate count never exceeds the retrieved pool size. -/
theorem cappedCandidateCount_le_poolSize (poolSize cap : ℕ) :
    cappedCandidateCount poolSize cap ≤ poolSize :=
  min_le_left poolSize cap

/-- The capped candidate count never exceeds the candidate cap parameter. -/
theorem cappedCandidateCount_le_cap (poolSize cap : ℕ) :
    cappedCandidateCount poolSize cap ≤ cap :=
  min_le_right poolSize cap

/-- When `poolSize ≤ cap`, all retrieved candidates are examined. -/
theorem cappedCandidateCount_eq_self_of_le {poolSize cap : ℕ} (h : poolSize ≤ cap) :
    cappedCandidateCount poolSize cap = poolSize :=
  min_eq_left h

/-- When `cap ≤ poolSize`, exactly `cap` retrieved candidates are examined. -/
theorem cappedCandidateCount_eq_cap_of_le {poolSize cap : ℕ} (h : cap ≤ poolSize) :
    cappedCandidateCount poolSize cap = cap :=
  min_eq_right h

/-- Repository entry admission criterion: an exact-verified SOPP enters the repository when its
explored branch count strictly exceeds the entry threshold `entryThresh` (`μ^entry`). -/
def admittedToRepo (branchCount entryThresh : ℕ) : Prop := entryThresh < branchCount

/-- Function-level unfolding of `PackingPDP.admittedToRepo`. -/
theorem admittedToRepo_def (branchCount : ℕ) :
    admittedToRepo branchCount = fun entryThresh ↦ entryThresh < branchCount := rfl

/-- Characterization of `PackingPDP.admittedToRepo`. -/
@[simp, grind =] theorem admittedToRepo_iff (branchCount entryThresh : ℕ) :
    admittedToRepo branchCount entryThresh ↔ entryThresh < branchCount := Iff.rfl

/-- Increasing the repository entry threshold yields a more selective repository. -/
theorem admittedToRepo_anti_thresh {branchCount t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : admittedToRepo branchCount t₂) : admittedToRepo branchCount t₁ :=
  lt_of_le_of_lt ht h

/-- Increasing the explored branch count preserves repository admission. -/
theorem admittedToRepo_mono_branch {b₁ b₂ entryThresh : ℕ} (hb : b₁ ≤ b₂)
    (h : admittedToRepo b₁ entryThresh) : admittedToRepo b₂ entryThresh :=
  lt_of_lt_of_le h hb

end Thresholds

section HotStore

/-! ### Hot-Store-Biased Candidate Ordering (§5.3) -/

/-- Selected 1-based pool index `q = ⌊u ^ α * P⌋ + 1` under hot-store-biased sampling. -/
noncomputable def hotStoreIndex (α : ℝ) (P : ℕ) (u : ℝ) : ℕ :=
  Nat.floor (u ^ α * (P : ℝ)) + 1

/-- Function-level unfolding of `PackingPDP.hotStoreIndex`. -/
theorem hotStoreIndex_def (α : ℝ) (P : ℕ) :
    hotStoreIndex α P = fun u ↦ Nat.floor (u ^ α * (P : ℝ)) + 1 := rfl

/-- Pointwise evaluation of `PackingPDP.hotStoreIndex`. -/
@[simp, grind =] theorem hotStoreIndex_apply (α : ℝ) (P : ℕ) (u : ℝ) :
    hotStoreIndex α P u = Nat.floor (u ^ α * (P : ℝ)) + 1 := rfl

/-- The hot-store index is always at least `1`. -/
theorem one_le_hotStoreIndex (α : ℝ) (P : ℕ) (u : ℝ) : 1 ≤ hotStoreIndex α P u :=
  Nat.le_add_left 1 _

/-- For `0 < α`, `0 < P`, and `u ∈ [0, 1)`, the sampled index lies in `{1, ..., P}`. -/
theorem hotStoreIndex_mem_Icc {α : ℝ} {P : ℕ} {u : ℝ} (hα : 0 < α) (hP : 0 < P)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 ≤ hotStoreIndex α P u ∧ hotStoreIndex α P u ≤ P := by
  refine ⟨one_le_hotStoreIndex α P u, ?_⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hurpow_lt : u ^ α < 1 := Real.rpow_lt_one hu0 hu1 hα
  have hmul_nonneg : 0 ≤ u ^ α * (P : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hu0 α) hP_pos.le
  have hmul_lt : u ^ α * (P : ℝ) < (P : ℝ) := by
    calc
      u ^ α * (P : ℝ) < 1 * (P : ℝ) := mul_lt_mul_of_pos_right hurpow_lt hP_pos
      _ = (P : ℝ) := one_mul _
  exact Nat.lt_iff_add_one_le.mp ((Nat.floor_lt hmul_nonneg).mpr hmul_lt)

/-- Exact inverse-CDF interval characterization of the event `hotStoreIndex α P u = q` for
`0 < α`, `0 < P`, `1 ≤ q`, and `0 ≤ u`. -/
theorem hotStoreIndex_eq_iff {α : ℝ} {P q : ℕ} {u : ℝ} (hα : 0 < α) (hP : 0 < P)
    (hq1 : 1 ≤ q) (hu0 : 0 ≤ u) :
    hotStoreIndex α P u = q ↔
      (((q - 1 : ℕ) : ℝ) / (P : ℝ)) ^ (1 / α) ≤ u ∧
      u < ((q : ℝ) / (P : ℝ)) ^ (1 / α) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hmul_nonneg : 0 ≤ u ^ α * (P : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hu0 α) hP_pos.le
  have hq_succ : q - 1 + 1 = q := Nat.sub_add_cancel hq1
  have ha_nonneg : 0 ≤ ((q - 1 : ℕ) : ℝ) / (P : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hP_pos.le
  have hb_nonneg : 0 ≤ (q : ℝ) / (P : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hP_pos.le
  rw [hotStoreIndex_apply, ← hq_succ, Nat.add_right_cancel_iff, Nat.floor_eq_iff hmul_nonneg]
  rw [← Nat.cast_add_one, hq_succ, ← div_le_iff₀ hP_pos, ← lt_div_iff₀ hP_pos,
    one_div, Real.rpow_inv_le_iff_of_pos ha_nonneg hu0 hα,
    Real.lt_rpow_inv_iff_of_pos hu0 hb_nonneg hα]

/-- Exact inverse-CDF characterization of the cumulative event `hotStoreIndex α P u ≤ k` for
`0 < α`, `0 < P`, and `0 ≤ u`. -/
theorem hotStoreIndex_le_iff {α : ℝ} {P k : ℕ} {u : ℝ} (hα : 0 < α) (hP : 0 < P)
    (hu0 : 0 ≤ u) :
    hotStoreIndex α P u ≤ k ↔ u < ((k : ℝ) / (P : ℝ)) ^ (1 / α) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hmul_nonneg : 0 ≤ u ^ α * (P : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hu0 α) hP_pos.le
  have hk_nonneg : 0 ≤ (k : ℝ) / (P : ℝ) := div_nonneg (Nat.cast_nonneg k) hP_pos.le
  rw [hotStoreIndex_apply, Nat.add_one_le_iff, Nat.floor_lt hmul_nonneg, ← lt_div_iff₀ hP_pos,
    one_div, ← Real.lt_rpow_inv_iff_of_pos hu0 hk_nonneg hα]

/-- Implied selection probability `p(ψ_q) = (q / P) ^ (1 / α) - ((q - 1) / P) ^ (1 / α)` of
position `q` in a pool of size `P` under recency bias `α`. Using `((q - 1 : ℕ) : ℝ)` keeps the
base nonnegative at `q = 0`. -/
noncomputable def hotStoreProb (α : ℝ) (P q : ℕ) : ℝ :=
  ((q : ℝ) / (P : ℝ)) ^ (1 / α) - (((q - 1 : ℕ) : ℝ) / (P : ℝ)) ^ (1 / α)

/-- Function-level unfolding of `PackingPDP.hotStoreProb`. -/
theorem hotStoreProb_def (α : ℝ) (P : ℕ) :
    hotStoreProb α P =
      fun (q : ℕ) ↦ ((q : ℝ) / (P : ℝ)) ^ (1 / α) - (((q - 1 : ℕ) : ℝ) / (P : ℝ)) ^ (1 / α) := rfl

/-- Pointwise evaluation of `PackingPDP.hotStoreProb`. -/
@[simp, grind =] theorem hotStoreProb_apply (α : ℝ) (P q : ℕ) :
    hotStoreProb α P q =
      ((q : ℝ) / (P : ℝ)) ^ (1 / α) - (((q - 1 : ℕ) : ℝ) / (P : ℝ)) ^ (1 / α) := rfl

/-- At `q = 0`, `PackingPDP.hotStoreProb` evaluates to `0`. -/
theorem hotStoreProb_zero (α : ℝ) (P : ℕ) : hotStoreProb α P 0 = 0 := by
  simp [hotStoreProb]

/-- Real-subtraction form of `PackingPDP.hotStoreProb` for `1 ≤ q`. -/
theorem hotStoreProb_eq_sub_one (α : ℝ) (P : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    hotStoreProb α P q =
      ((q : ℝ) / (P : ℝ)) ^ (1 / α) - (((q : ℝ) - 1) / (P : ℝ)) ^ (1 / α) := by
  rw [hotStoreProb_apply, Nat.cast_sub hq, Nat.cast_one]

/-- Exact Lebesgue measure identity on `[0, 1)`: the probability under `MeasureTheory.volume` that
`u ∈ [0, 1)` selects index `q ∈ {1, ..., P}` equals `ENNReal.ofReal (hotStoreProb α P q)`. -/
theorem volume_hotStoreIndex_eq {α : ℝ} {P q : ℕ} (hα : 0 < α) (hP : 0 < P)
    (hq1 : 1 ≤ q) (hqP : q ≤ P) :
    MeasureTheory.volume {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ hotStoreIndex α P u = q} =
      ENNReal.ofReal (hotStoreProb α P q) := by
  let a : ℝ := (((q - 1 : ℕ) : ℝ) / (P : ℝ)) ^ (1 / α)
  let b : ℝ := ((q : ℝ) / (P : ℝ)) ^ (1 / α)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hP_pos.le) _
  have hb_le_one : b ≤ 1 := by
    have hq_le : (q : ℝ) / (P : ℝ) ≤ 1 :=
      (div_le_one hP_pos).mpr (Nat.cast_le.mpr hqP)
    exact Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) hP_pos.le) hq_le
      (one_div_nonneg.mpr hα.le)
  have hset :
      {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ hotStoreIndex α P u = q} = Set.Ico a b := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hu0, _⟩, hidx⟩
      exact (hotStoreIndex_eq_iff hα hP hq1 hu0).mp hidx
    · rintro ⟨hau, hub⟩
      have hu0 : 0 ≤ u := le_trans ha_nonneg hau
      have hu1 : u < 1 := lt_of_lt_of_le hub hb_le_one
      exact ⟨⟨hu0, hu1⟩, (hotStoreIndex_eq_iff hα hP hq1 hu0).mpr ⟨hau, hub⟩⟩
  rw [hset, Real.volume_Ico, hotStoreProb_apply]

/-- Exact Lebesgue measure identity for the cumulative event `hotStoreIndex α P u ≤ k` when
`k ≤ P`. -/
theorem volume_hotStoreIndex_le {α : ℝ} {P k : ℕ} (hα : 0 < α) (hP : 0 < P) (hk : k ≤ P) :
    MeasureTheory.volume {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ hotStoreIndex α P u ≤ k} =
      ENNReal.ofReal (((k : ℝ) / (P : ℝ)) ^ (1 / α)) := by
  let b : ℝ := ((k : ℝ) / (P : ℝ)) ^ (1 / α)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hb_le_one : b ≤ 1 := by
    have hk_le : (k : ℝ) / (P : ℝ) ≤ 1 := (div_le_one hP_pos).mpr (Nat.cast_le.mpr hk)
    exact Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) hP_pos.le) hk_le
      (one_div_nonneg.mpr hα.le)
  have hset :
      {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧ hotStoreIndex α P u ≤ k} = Set.Ico 0 b := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hu0, _⟩, hidx⟩
      exact ⟨hu0, (hotStoreIndex_le_iff hα hP hu0).mp hidx⟩
    · rintro ⟨hu0, hub⟩
      exact ⟨⟨hu0, lt_of_lt_of_le hub hb_le_one⟩, (hotStoreIndex_le_iff hα hP hu0).mpr hub⟩
  rw [hset, Real.volume_Ico, sub_zero]

/-- Nonnegativity of `PackingPDP.hotStoreProb` for all `0 < α` and `P, q : ℕ`. -/
theorem hotStoreProb_nonneg {α : ℝ} (hα : 0 < α) (P q : ℕ) :
    0 ≤ hotStoreProb α P q := by
  rw [hotStoreProb_apply, sub_nonneg]
  by_cases hP : P = 0
  · subst hP
    simp
  · have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
    exact Real.rpow_le_rpow
      (div_nonneg (Nat.cast_nonneg _) hP_pos.le)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le q 1)) hP_pos.le)
      (one_div_nonneg.mpr hα.le)

/-- Strict positivity of `PackingPDP.hotStoreProb` for all `0 < α`, `0 < P`, and `1 ≤ q`. -/
theorem hotStoreProb_pos {α : ℝ} {P q : ℕ} (hα : 0 < α) (hP : 0 < P) (hq : 1 ≤ q) :
    0 < hotStoreProb α P q := by
  rw [hotStoreProb_apply, sub_pos]
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hlt : ((q - 1 : ℕ) : ℝ) / (P : ℝ) < (q : ℝ) / (P : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.sub_lt hq Nat.one_pos)) hP_pos
  exact Real.rpow_lt_rpow (div_nonneg (Nat.cast_nonneg _) hP_pos.le) hlt (one_div_pos.mpr hα)

/-- Closed-form telescoping cumulative distribution identity for `PackingPDP.hotStoreProb`:
`∑ i ∈ Finset.range k, hotStoreProb α P (i + 1) = (k / P) ^ (1 / α)`. -/
theorem hotStoreCDF_eq {α : ℝ} (hα : 0 < α) (P k : ℕ) :
    ∑ i ∈ Finset.range k, hotStoreProb α P (i + 1) = ((k : ℝ) / (P : ℝ)) ^ (1 / α) := by
  have hsum :
      ∑ i ∈ Finset.range k, hotStoreProb α P (i + 1) =
        ∑ i ∈ Finset.range k,
          ((((i + 1 : ℕ) : ℝ) / (P : ℝ)) ^ (1 / α) - ((i : ℝ) / (P : ℝ)) ^ (1 / α)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hotStoreProb_apply]
  rw [hsum, Finset.sum_range_sub (fun i : ℕ ↦ ((i : ℝ) / (P : ℝ)) ^ (1 / α)) k]
  have hzero : ((0 : ℝ) / (P : ℝ)) ^ (1 / α) = 0 := by
    rw [zero_div, Real.zero_rpow (one_div_ne_zero hα.ne')]
  rw [Nat.cast_zero, hzero, sub_zero]

/-- Total probability mass of `PackingPDP.hotStoreProb` over `{1, ..., P}` equals `1`. -/
theorem sum_hotStoreProb {α : ℝ} {P : ℕ} (hα : 0 < α) (hP : 0 < P) :
    ∑ i : Fin P, hotStoreProb α P (i.1 + 1) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ hotStoreProb α P (i + 1)), hotStoreCDF_eq hα P P]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [div_self hP_ne, Real.one_rpow]

/-- At `α = 1`, `PackingPDP.hotStoreProb` reduces to the uniform distribution `1 / P` on
`1 ≤ q`. -/
theorem hotStoreProb_one (P : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    hotStoreProb 1 P q = 1 / (P : ℝ) := by
  rw [hotStoreProb_eq_sub_one 1 P hq, div_one, Real.rpow_one, Real.rpow_one]
  ring

/-- Helper lemma via strict concavity of `t ↦ t ^ p` on `[0, ∞)` for `0 < p < 1`: increments of
length `h > 0` are strictly decreasing. -/
private lemma rpow_increment_strictAnti {p h x y : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hh : 0 < h) (hx : 0 ≤ x) (hxy : x < y) :
    (y + h) ^ p - y ^ p < (x + h) ^ p - x ^ p := by
  have hsc := Real.strictConcaveOn_rpow hp0 hp1
  let d : ℝ := y + h - x
  have hd : 0 < d := by dsimp [d]; linarith
  let t : ℝ := h / d
  have ht0 : 0 < t := div_pos hh hd
  have h1t : 0 < 1 - t := by
    rw [sub_pos, div_lt_one hd]
    dsimp [d]
    linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hxh_mem : x ∈ Set.Ici (0 : ℝ) := hx
  have hyh_mem : y + h ∈ Set.Ici (0 : ℝ) := by change 0 ≤ y + h; linarith
  have hne : x ≠ y + h := by linarith
  have h1 :
      (1 - t) * x ^ p + t * (y + h) ^ p < ((1 - t) * x + t * (y + h)) ^ p :=
    hsc.2 hxh_mem hyh_mem hne h1t ht0 hsum
  have h2 :
      t * x ^ p + (1 - t) * (y + h) ^ p < (t * x + (1 - t) * (y + h)) ^ p :=
    hsc.2 hxh_mem hyh_mem hne ht0 h1t (by ring)
  have hcomb1 : (1 - t) * x + t * (y + h) = x + h := by
    dsimp [t, d]
    field_simp [hd.ne']
    ring
  have hcomb2 : t * x + (1 - t) * (y + h) = y := by
    dsimp [t, d]
    field_simp [hd.ne']
    ring
  rw [hcomb1] at h1
  rw [hcomb2] at h2
  linarith

/-- Strict monotonicity toward recent positions: for `1 < α`, `0 < P`, and `1 ≤ q₁ < q₂`,
more recently stored positions receive strictly larger probability mass. -/
theorem hotStoreProb_strictAnti {α : ℝ} {P q₁ q₂ : ℕ} (hα : 1 < α) (hP : 0 < P)
    (hq1 : 1 ≤ q₁) (hq : q₁ < q₂) :
    hotStoreProb α P q₂ < hotStoreProb α P q₁ := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hp0 : 0 < 1 / α := one_div_pos.mpr (lt_trans zero_lt_one hα)
  have hp1 : 1 / α < 1 := (div_lt_one (lt_trans zero_lt_one hα)).mpr hα
  have hh : 0 < 1 / (P : ℝ) := one_div_pos.mpr hP_pos
  have hx : 0 ≤ ((q₁ - 1 : ℕ) : ℝ) / (P : ℝ) := div_nonneg (Nat.cast_nonneg _) hP_pos.le
  have hxy : ((q₁ - 1 : ℕ) : ℝ) / (P : ℝ) < ((q₂ - 1 : ℕ) : ℝ) / (P : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.sub_lt_sub_right hq1 hq)) hP_pos
  have h1 :
      ((q₁ - 1 : ℕ) : ℝ) / (P : ℝ) + 1 / (P : ℝ) = (q₁ : ℝ) / (P : ℝ) := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
    ring
  have h2 :
      ((q₂ - 1 : ℕ) : ℝ) / (P : ℝ) + 1 / (P : ℝ) = (q₂ : ℝ) / (P : ℝ) := by
    rw [Nat.cast_sub (le_trans hq1 hq.le), Nat.cast_one]
    ring
  simpa only [hotStoreProb_apply, h1, h2] using rpow_increment_strictAnti hp0 hp1 hh hx hxy

/-- Closed-form concentration comparison for `((k : ℝ) / P) ^ (1 / α)` as the bias `α`
increases (`1 ≤ k < P`, `0 < α₁ < α₂`). -/
theorem hotStoreCDF_rpow_strictMono_alpha {P k : ℕ} {α₁ α₂ : ℝ} (hk1 : 1 ≤ k) (hkP : k < P)
    (hα1 : 0 < α₁) (hα : α₁ < α₂) :
    ((k : ℝ) / (P : ℝ)) ^ (1 / α₁) < ((k : ℝ) / (P : ℝ)) ^ (1 / α₂) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkP.le))
  have hk_pos : 0 < (k : ℝ) / (P : ℝ) := div_pos (Nat.cast_pos.mpr hk1) hP_pos
  have hk_lt_one : (k : ℝ) / (P : ℝ) < 1 := (div_lt_one hP_pos).mpr (Nat.cast_lt.mpr hkP)
  have hexp : 1 / α₂ < 1 / α₁ := one_div_lt_one_div_of_lt hα1 hα
  exact Real.rpow_lt_rpow_of_exponent_gt hk_pos hk_lt_one hexp

/-- Larger hot-store bias `α` strictly concentrates cumulative selection mass onto the `k` most
recently stored candidates (`1 ≤ k < P`, `0 < α₁ < α₂`). -/
theorem hotStoreCDF_strictMono_alpha {P k : ℕ} {α₁ α₂ : ℝ} (hk1 : 1 ≤ k) (hkP : k < P)
    (hα1 : 0 < α₁) (hα : α₁ < α₂) :
    ∑ i ∈ Finset.range k, hotStoreProb α₁ P (i + 1) <
      ∑ i ∈ Finset.range k, hotStoreProb α₂ P (i + 1) := by
  have hα2 : 0 < α₂ := lt_trans hα1 hα
  rw [hotStoreCDF_eq hα1 P k, hotStoreCDF_eq hα2 P k]
  exact hotStoreCDF_rpow_strictMono_alpha hk1 hkP hα1 hα

/-- Concrete baseline check from §5.3 & §6: for `α = 2` and pool size `P = 4`, the most recent
position `q = 1` receives probability `1 / 2` (twice the uniform probability `1 / 4`). -/
theorem hotStoreProb_two_four_one : hotStoreProb 2 4 1 = 1 / 2 := by
  rw [hotStoreProb_apply]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h14 : ((1 : ℝ) / 4) ^ (1 / (2 : ℝ)) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, hsqrt4]
  have h04 : (((1 - 1 : ℕ) : ℝ) / 4) ^ (1 / (2 : ℝ)) = 0 := by
    norm_num [Real.zero_rpow]
  rw [Nat.cast_one, Nat.cast_ofNat, h14, h04, sub_zero]

/-- Uniform baseline check at `α = 1` and pool size `P = 4`: position `q = 1` receives
probability `1 / 4`. -/
theorem hotStoreProb_one_four_one : hotStoreProb 1 4 1 = 1 / 4 := by
  rw [hotStoreProb_one 4 le_rfl]
  norm_num

end HotStore

section ItemScaling

/-! ### Item-Size Scaling Conservation (§6.1.1, Eq. `eq:item_scale_factor`) -/

/-- Enlarging factor `α_e = √((1 - ς * α_s²) / (1 - ς))` balancing shrinking factor `α_s` under
shrinking proportion `ς`. -/
noncomputable def enlargeScaleFactor (ς αs : ℝ) : ℝ :=
  Real.sqrt ((1 - ς * αs ^ 2) / (1 - ς))

/-- Function-level unfolding of `PackingPDP.enlargeScaleFactor`. -/
theorem enlargeScaleFactor_def (ς : ℝ) :
    enlargeScaleFactor ς = fun αs ↦ Real.sqrt ((1 - ς * αs ^ 2) / (1 - ς)) := rfl

/-- Pointwise evaluation of `PackingPDP.enlargeScaleFactor`. -/
@[simp, grind =] theorem enlargeScaleFactor_apply (ς αs : ℝ) :
    enlargeScaleFactor ς αs = Real.sqrt ((1 - ς * αs ^ 2) / (1 - ς)) := rfl

/-- Nonnegativity of `PackingPDP.enlargeScaleFactor`. -/
theorem enlargeScaleFactor_nonneg (ς αs : ℝ) : 0 ≤ enlargeScaleFactor ς αs :=
  Real.sqrt_nonneg _

private lemma enlargeScaleFactor_radicand_nonneg {ς αs : ℝ} (hς1 : ς < 1)
    (hα0 : 0 ≤ αs) (hα1 : αs ≤ 1) :
    0 ≤ (1 - ς * αs ^ 2) / (1 - ς) := by
  have hα_sq : αs ^ 2 ≤ 1 := by nlinarith
  have hprod : ς * αs ^ 2 ≤ 1 := by nlinarith
  exact div_nonneg (sub_nonneg.mpr hprod) (sub_pos.mpr hς1).le

/-- Item-size scaling conservation (`eq:item_scale_factor`): for `ς < 1` and `0 ≤ αs ≤ 1`,
`ς * αs² + (1 - ς) * (enlargeScaleFactor ς αs)² = 1` (valid in particular for `0 < ς < 1`). -/
theorem item_scale_conservation {ς αs : ℝ} (hς1 : ς < 1)
    (hα0 : 0 ≤ αs) (hα1 : αs ≤ 1) :
    ς * αs ^ 2 + (1 - ς) * (enlargeScaleFactor ς αs) ^ 2 = 1 := by
  have hnonneg : 0 ≤ (1 - ς * αs ^ 2) / (1 - ς) :=
    enlargeScaleFactor_radicand_nonneg hς1 hα0 hα1
  have h1ς : 1 - ς ≠ 0 := (sub_pos.mpr hς1).ne'
  rw [enlargeScaleFactor_apply, Real.sq_sqrt hnonneg]
  field_simp [h1ς]
  ring

/-- The enlarging factor satisfies `1 ≤ enlargeScaleFactor ς αs` for `0 < ς < 1` and
`0 ≤ αs ≤ 1`. -/
theorem one_le_enlargeScaleFactor {ς αs : ℝ} (hς0 : 0 < ς) (hς1 : ς < 1)
    (hα0 : 0 ≤ αs) (hα1 : αs ≤ 1) :
    1 ≤ enlargeScaleFactor ς αs := by
  rw [enlargeScaleFactor_apply]
  conv_lhs => rw [← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  have h1ς : 0 < 1 - ς := sub_pos.mpr hς1
  rw [le_div_iff₀ h1ς, one_mul]
  have hα_sq : αs ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Characterization of when no enlargement occurs: `enlargeScaleFactor ς αs = 1 ↔ αs = 1` for
`0 < ς < 1` and `0 ≤ αs ≤ 1`. -/
theorem enlargeScaleFactor_eq_one_iff {ς αs : ℝ} (hς0 : 0 < ς) (hς1 : ς < 1)
    (hα0 : 0 ≤ αs) (hα1 : αs ≤ 1) :
    enlargeScaleFactor ς αs = 1 ↔ αs = 1 := by
  have hcons := item_scale_conservation hς1 hα0 hα1
  constructor
  · intro heq
    rw [heq, one_pow, mul_one] at hcons
    have hsq : αs ^ 2 = 1 := by nlinarith
    have hmul : (αs - 1) * (αs + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith
  · rintro rfl
    have h1ς : 1 - ς ≠ 0 := (sub_pos.mpr hς1).ne'
    rw [enlargeScaleFactor_apply, one_pow, mul_one, div_self h1ς, Real.sqrt_one]

/-- Strict antitonicity of `enlargeScaleFactor ς` on `[0, 1]` for `0 < ς < 1`: a smaller
shrinking factor implies a strictly larger enlarging factor. -/
theorem enlargeScaleFactor_strictAntiOn {ς : ℝ} (hς0 : 0 < ς) (hς1 : ς < 1) :
    StrictAntiOn (enlargeScaleFactor ς) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have h1ς : 0 < 1 - ς := sub_pos.mpr hς1
  have hsq : a ^ 2 < b ^ 2 := by nlinarith [ha.1, hb.1]
  have hrad : (1 - ς * b ^ 2) / (1 - ς) < (1 - ς * a ^ 2) / (1 - ς) := by
    refine div_lt_div_of_pos_right ?_ h1ς
    nlinarith
  exact Real.sqrt_lt_sqrt (enlargeScaleFactor_radicand_nonneg hς1 hb.1 hb.2) hrad

/-- Expected area conservation: scaling a fraction `ς` of items by `αs` and `1 - ς` by
`enlargeScaleFactor ς αs` preserves any reference area `A`. -/
theorem weighted_area_conservation {ς αs : ℝ} (hς1 : ς < 1)
    (hα0 : 0 ≤ αs) (hα1 : αs ≤ 1) (A : ℝ) :
    ς * (αs ^ 2 * A) + (1 - ς) * ((enlargeScaleFactor ς αs) ^ 2 * A) = A := by
  calc
    ς * (αs ^ 2 * A) + (1 - ς) * ((enlargeScaleFactor ς αs) ^ 2 * A)
        = (ς * αs ^ 2 + (1 - ς) * (enlargeScaleFactor ς αs) ^ 2) * A := by ring
    _ = 1 * A := by rw [item_scale_conservation hς1 hα0 hα1]
    _ = A := one_mul A

end ItemScaling

section ShapeRegularization

/-! ### Item-Shape Regularization (§6.1.2) -/

/-- Original aspect ratio `δ = max(w, h) / min(w, h)` of an item with dimensions `(w, h)`. -/
noncomputable def aspectRatio (w h : ℝ) : ℝ := max w h / min w h

/-- Function-level unfolding of `PackingPDP.aspectRatio`. -/
theorem aspectRatio_def (w : ℝ) : aspectRatio w = fun h ↦ max w h / min w h := rfl

/-- Pointwise evaluation of `PackingPDP.aspectRatio`. -/
@[simp, grind =] theorem aspectRatio_apply (w h : ℝ) :
    aspectRatio w h = max w h / min w h := rfl

/-- For positive item dimensions `0 < w, h`, `1 ≤ aspectRatio w h`. -/
theorem one_le_aspectRatio {w h : ℝ} (hw : 0 < w) (hh : 0 < h) : 1 ≤ aspectRatio w h := by
  rw [aspectRatio_apply, one_le_div (lt_min hw hh)]
  exact min_le_max

/-- An item with positive dimensions has unit aspect ratio if and only if it is square (`w = h`). -/
theorem aspectRatio_eq_one_iff {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    aspectRatio w h = 1 ↔ w = h := by
  have hmin_pos : 0 < min w h := lt_min hw hh
  rw [aspectRatio_apply, div_eq_one_iff_eq hmin_pos.ne']
  constructor
  · intro heq
    have hle : max w h ≤ min w h := heq.le
    exact le_antisymm (le_trans (le_max_left w h) (le_trans hle (min_le_right w h)))
      (le_trans (le_max_right w h) (le_trans hle (min_le_left w h)))
  · rintro rfl
    simp

/-- Regularized aspect ratio `δ' = 1 + (1 - γ) * (δ - 1)` interpolated by regularization ratio
`γ`. -/
noncomputable def regAspectRatio (γ w h : ℝ) : ℝ :=
  1 + (1 - γ) * (aspectRatio w h - 1)

/-- Function-level unfolding of `PackingPDP.regAspectRatio`. -/
theorem regAspectRatio_def (γ w : ℝ) :
    regAspectRatio γ w = fun h ↦ 1 + (1 - γ) * (aspectRatio w h - 1) := rfl

/-- Pointwise evaluation of `PackingPDP.regAspectRatio`. -/
@[simp, grind =] theorem regAspectRatio_apply (γ w h : ℝ) :
    regAspectRatio γ w h = 1 + (1 - γ) * (aspectRatio w h - 1) := rfl

/-- At `γ = 0`, `PackingPDP.regAspectRatio` preserves the original aspect ratio. -/
theorem regAspectRatio_zero (w h : ℝ) : regAspectRatio 0 w h = aspectRatio w h := by
  simp [regAspectRatio]

/-- At `γ = 1`, `PackingPDP.regAspectRatio` collapses to `1` (square aspect ratio). -/
theorem regAspectRatio_one (w h : ℝ) : regAspectRatio 1 w h = 1 := by
  simp [regAspectRatio]

/-- Lower bound `1 ≤ regAspectRatio γ w h` for `0 < w, h` and `γ ≤ 1`. -/
theorem one_le_regAspectRatio {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hγ1 : γ ≤ 1) :
    1 ≤ regAspectRatio γ w h := by
  rw [regAspectRatio_apply, le_add_iff_nonneg_right]
  exact mul_nonneg (sub_nonneg.mpr hγ1) (sub_nonneg.mpr (one_le_aspectRatio hw hh))

/-- Upper bound `regAspectRatio γ w h ≤ aspectRatio w h` for `0 < w, h` and `0 ≤ γ`. -/
theorem regAspectRatio_le_aspectRatio {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hγ0 : 0 ≤ γ) :
    regAspectRatio γ w h ≤ aspectRatio w h := by
  have hδ : 0 ≤ aspectRatio w h - 1 := sub_nonneg.mpr (one_le_aspectRatio hw hh)
  rw [regAspectRatio_apply]
  nlinarith

/-- Combined bounds `1 ≤ regAspectRatio γ w h ∧ regAspectRatio γ w h ≤ aspectRatio w h` for
`0 < w, h` and `0 ≤ γ ≤ 1`. -/
theorem regAspectRatio_mem_Icc {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    1 ≤ regAspectRatio γ w h ∧ regAspectRatio γ w h ≤ aspectRatio w h :=
  ⟨one_le_regAspectRatio hw hh hγ1, regAspectRatio_le_aspectRatio hw hh hγ0⟩

/-- Antitonicity of `PackingPDP.regAspectRatio` in `γ`: larger regularization ratio brings the
modified aspect ratio closer to `1`. -/
theorem regAspectRatio_anti {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    Antitone (fun γ ↦ regAspectRatio γ w h) := by
  intro γ₁ γ₂ hγ
  have hδ : 0 ≤ aspectRatio w h - 1 := sub_nonneg.mpr (one_le_aspectRatio hw hh)
  simp only [regAspectRatio_apply]
  nlinarith

/-- Continuous regularized width `√(w * h * δ')` prior to ceiling discretization. -/
noncomputable def regWidthCont (γ w h : ℝ) : ℝ :=
  Real.sqrt (w * h * regAspectRatio γ w h)

/-- Function-level unfolding of `PackingPDP.regWidthCont`. -/
theorem regWidthCont_def (γ w : ℝ) :
    regWidthCont γ w = fun h ↦ Real.sqrt (w * h * regAspectRatio γ w h) := rfl

/-- Pointwise evaluation of `PackingPDP.regWidthCont`. -/
@[simp, grind =] theorem regWidthCont_apply (γ w h : ℝ) :
    regWidthCont γ w h = Real.sqrt (w * h * regAspectRatio γ w h) := rfl

/-- Continuous regularized height `√(w * h / δ')` prior to ceiling discretization. -/
noncomputable def regHeightCont (γ w h : ℝ) : ℝ :=
  Real.sqrt (w * h / regAspectRatio γ w h)

/-- Function-level unfolding of `PackingPDP.regHeightCont`. -/
theorem regHeightCont_def (γ w : ℝ) :
    regHeightCont γ w = fun h ↦ Real.sqrt (w * h / regAspectRatio γ w h) := rfl

/-- Pointwise evaluation of `PackingPDP.regHeightCont`. -/
@[simp, grind =] theorem regHeightCont_apply (γ w h : ℝ) :
    regHeightCont γ w h = Real.sqrt (w * h / regAspectRatio γ w h) := rfl

/-- Integer regularized width `w' = ⌈√(w * h * δ')⌉`. -/
noncomputable def regWidth (γ w h : ℝ) : ℕ := Nat.ceil (regWidthCont γ w h)

/-- Function-level unfolding of `PackingPDP.regWidth`. -/
theorem regWidth_def (γ w : ℝ) :
    regWidth γ w = fun h ↦ Nat.ceil (regWidthCont γ w h) := rfl

/-- Pointwise evaluation of `PackingPDP.regWidth`. -/
@[simp, grind =] theorem regWidth_apply (γ w h : ℝ) :
    regWidth γ w h = Nat.ceil (regWidthCont γ w h) := rfl

/-- Integer regularized height `h' = ⌈√(w * h / δ')⌉`. -/
noncomputable def regHeight (γ w h : ℝ) : ℕ := Nat.ceil (regHeightCont γ w h)

/-- Function-level unfolding of `PackingPDP.regHeight`. -/
theorem regHeight_def (γ w : ℝ) :
    regHeight γ w = fun h ↦ Nat.ceil (regHeightCont γ w h) := rfl

/-- Pointwise evaluation of `PackingPDP.regHeight`. -/
@[simp, grind =] theorem regHeight_apply (γ w h : ℝ) :
    regHeight γ w h = Nat.ceil (regHeightCont γ w h) := rfl

/-- At `γ = 0`, `regWidthCont 0 w h` recovers the longer side `max w h` for `0 < w, h`. -/
theorem regWidthCont_zero {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    regWidthCont 0 w h = max w h := by
  have hmin_pos : 0 < min w h := lt_min hw hh
  have hmin_ne : min w h ≠ 0 := hmin_pos.ne'
  have hmax_nonneg : 0 ≤ max w h := le_max_of_le_left hw.le
  rw [regWidthCont_apply, regAspectRatio_zero, aspectRatio_apply, ← min_mul_max w h]
  have hrad : min w h * max w h * (max w h / min w h) = max w h * max w h := by
    field_simp [hmin_ne]
  rw [hrad, Real.sqrt_mul_self hmax_nonneg]

/-- At `γ = 0`, `regHeightCont 0 w h` recovers the shorter side `min w h` for `0 < w, h`. -/
theorem regHeightCont_zero {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    regHeightCont 0 w h = min w h := by
  have hmax_pos : 0 < max w h := lt_max_of_lt_left hw
  have hmax_ne : max w h ≠ 0 := hmax_pos.ne'
  have hmin_pos : 0 < min w h := lt_min hw hh
  have hmin_ne : min w h ≠ 0 := hmin_pos.ne'
  rw [regHeightCont_apply, regAspectRatio_zero, aspectRatio_apply, ← min_mul_max w h]
  have hrad : min w h * max w h / (max w h / min w h) = min w h * min w h := by
    field_simp [hmax_ne, hmin_ne]
  rw [hrad, Real.sqrt_mul_self hmin_pos.le]

/-- For integer dimensions `w, h : ℕ` (`0 < w, h`), `regWidth 0 w h = max w h`. -/
theorem regWidth_zero_of_nat {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    regWidth 0 w h = max w h := by
  rw [regWidth_apply, regWidthCont_zero (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hh),
    ← Nat.cast_max, Nat.ceil_natCast]

/-- For integer dimensions `w, h : ℕ` (`0 < w, h`), `regHeight 0 w h = min w h`. -/
theorem regHeight_zero_of_nat {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    regHeight 0 w h = min w h := by
  rw [regHeight_apply, regHeightCont_zero (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hh),
    ← Nat.cast_min, Nat.ceil_natCast]

/-- At `γ = 1`, `regWidth` and `regHeight` coincide and equal `⌈√(w * h)⌉`. -/
theorem regWidth_one_eq_regHeight_one (w h : ℝ) :
    regWidth 1 w h = regHeight 1 w h := by
  simp [regWidth, regHeight, regWidthCont, regHeightCont]

/-- At `γ = 1`, `regWidth 1 w h = Nat.ceil (Real.sqrt (w * h))`. -/
theorem regWidth_one_eq_ceil_sqrt (w h : ℝ) :
    regWidth 1 w h = Nat.ceil (Real.sqrt (w * h)) := by
  simp [regWidth, regWidthCont]

/-- Exact continuous area preservation: `regWidthCont γ w h * regHeightCont γ w h = w * h` for
`0 < w, h` and `γ ≤ 1`. -/
theorem regWidthCont_mul_regHeightCont {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hγ1 : γ ≤ 1) :
    regWidthCont γ w h * regHeightCont γ w h = w * h := by
  have hδ : 1 ≤ regAspectRatio γ w h := one_le_regAspectRatio hw hh hγ1
  have hδ_pos : 0 < regAspectRatio γ w h := lt_of_lt_of_le zero_lt_one hδ
  have hwh_nonneg : 0 ≤ w * h := (mul_pos hw hh).le
  have harg1 : 0 ≤ w * h * regAspectRatio γ w h := mul_nonneg hwh_nonneg hδ_pos.le
  rw [regWidthCont_apply, regHeightCont_apply, ← Real.sqrt_mul harg1]
  have hrad :
      w * h * regAspectRatio γ w h * (w * h / regAspectRatio γ w h) = (w * h) * (w * h) := by
    field_simp [hδ_pos.ne']
  rw [hrad, Real.sqrt_mul_self hwh_nonneg]

/-- Exact continuous aspect ratio identity: `regWidthCont γ w h / regHeightCont γ w h =
regAspectRatio γ w h` for `0 < w, h` and `γ ≤ 1`. -/
theorem regWidthCont_div_regHeightCont {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hγ1 : γ ≤ 1) :
    regWidthCont γ w h / regHeightCont γ w h = regAspectRatio γ w h := by
  have hδ : 1 ≤ regAspectRatio γ w h := one_le_regAspectRatio hw hh hγ1
  have hδ_pos : 0 < regAspectRatio γ w h := lt_of_lt_of_le zero_lt_one hδ
  have hwh_pos : 0 < w * h := mul_pos hw hh
  have harg1 : 0 ≤ w * h * regAspectRatio γ w h := (mul_pos hwh_pos hδ_pos).le
  rw [regWidthCont_apply, regHeightCont_apply, ← Real.sqrt_div harg1]
  have hrad :
      w * h * regAspectRatio γ w h / (w * h / regAspectRatio γ w h) =
        regAspectRatio γ w h * regAspectRatio γ w h := by
    field_simp [hwh_pos.ne', hδ_pos.ne']
  rw [hrad, Real.sqrt_mul_self hδ_pos.le]

/-- Ordering between continuous regularized dimensions: `regHeightCont γ w h ≤ regWidthCont γ w h`
for `0 < w, h` and `γ ≤ 1`. -/
theorem regHeightCont_le_regWidthCont {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hγ1 : γ ≤ 1) :
    regHeightCont γ w h ≤ regWidthCont γ w h := by
  have hδ : 1 ≤ regAspectRatio γ w h := one_le_regAspectRatio hw hh hγ1
  have hwh_nonneg : 0 ≤ w * h := (mul_pos hw hh).le
  refine Real.sqrt_le_sqrt ?_
  calc
    w * h / regAspectRatio γ w h ≤ w * h / 1 :=
      div_le_div_of_nonneg_left hwh_nonneg zero_lt_one hδ
    _ = w * h * 1 := by ring
    _ ≤ w * h * regAspectRatio γ w h := mul_le_mul_of_nonneg_left hδ hwh_nonneg

/-- Ordering between integer regularized dimensions: `regHeight γ w h ≤ regWidth γ w h` for
`0 < w, h` and `γ ≤ 1`. -/
theorem regHeight_le_regWidth {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hγ1 : γ ≤ 1) :
    regHeight γ w h ≤ regWidth γ w h :=
  Nat.ceil_mono (regHeightCont_le_regWidthCont hw hh hγ1)

/-- Ceiling discretization does not decrease item area:
`w * h ≤ (regWidth γ w h : ℝ) * (regHeight γ w h : ℝ)`. -/
theorem area_le_regWidth_mul_regHeight {γ w h : ℝ} (hw : 0 < w) (hh : 0 < h) (hγ1 : γ ≤ 1) :
    w * h ≤ (regWidth γ w h : ℝ) * (regHeight γ w h : ℝ) := by
  have hmul : regWidthCont γ w h * regHeightCont γ w h = w * h :=
    regWidthCont_mul_regHeightCont hw hh hγ1
  have hw_le : regWidthCont γ w h ≤ (regWidth γ w h : ℝ) := Nat.le_ceil _
  have hh_le : regHeightCont γ w h ≤ (regHeight γ w h : ℝ) := Nat.le_ceil _
  have hw_nonneg : 0 ≤ regWidthCont γ w h := Real.sqrt_nonneg _
  calc
    w * h = regWidthCont γ w h * regHeightCont γ w h := hmul.symm
    _ ≤ (regWidth γ w h : ℝ) * (regHeight γ w h : ℝ) :=
      mul_le_mul hw_le hh_le (Real.sqrt_nonneg _) (le_trans hw_nonneg hw_le)

end ShapeRegularization

section VerificationBurden

/-! ### Time-Weighted Verification Cost (§6.1.3) -/

/-- Run-level time-weighted verification cost `B_u = τ_H * p_H + τ_D * p_D + τ_C * p_C`. -/
noncomputable def verificationBurden (τH τD τC pH pD pC : ℝ) : ℝ :=
  τH * pH + τD * pD + τC * pC

/-- Function-level unfolding of `PackingPDP.verificationBurden`. -/
theorem verificationBurden_def (τH τD τC pH pD : ℝ) :
    verificationBurden τH τD τC pH pD = fun pC ↦ τH * pH + τD * pD + τC * pC := rfl

/-- Pointwise evaluation of `PackingPDP.verificationBurden`. -/
@[simp, grind =] theorem verificationBurden_apply (τH τD τC pH pD pC : ℝ) :
    verificationBurden τH τD τC pH pD pC = τH * pH + τD * pD + τC * pC := rfl

/-- Convex-combination lower bound: `min (min τH τD) τC ≤ verificationBurden τH τD τC pH pD pC`
whenever `pH, pD, pC ≥ 0` and `pH + pD + pC = 1`. -/
theorem min_le_verificationBurden {τH τD τC pH pD pC : ℝ}
    (hpH : 0 ≤ pH) (hpD : 0 ≤ pD) (hpC : 0 ≤ pC) (hsum : pH + pD + pC = 1) :
    min (min τH τD) τC ≤ verificationBurden τH τD τC pH pD pC := by
  let m : ℝ := min (min τH τD) τC
  have hmH : m ≤ τH := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmD : m ≤ τD := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmC : m ≤ τC := min_le_right _ _
  calc
    m = m * (pH + pD + pC) := by rw [hsum, mul_one]
    _ = m * pH + m * pD + m * pC := by ring
    _ ≤ τH * pH + τD * pD + τC * pC :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hmH hpH) (mul_le_mul_of_nonneg_right hmD hpD))
        (mul_le_mul_of_nonneg_right hmC hpC)

/-- Convex-combination upper bound: `verificationBurden τH τD τC pH pD pC ≤ max (max τH τD) τC`
whenever `pH, pD, pC ≥ 0` and `pH + pD + pC = 1`. -/
theorem verificationBurden_le_max {τH τD τC pH pD pC : ℝ}
    (hpH : 0 ≤ pH) (hpD : 0 ≤ pD) (hpC : 0 ≤ pC) (hsum : pH + pD + pC = 1) :
    verificationBurden τH τD τC pH pD pC ≤ max (max τH τD) τC := by
  let M : ℝ := max (max τH τD) τC
  have hHM : τH ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hDM : τD ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCM : τC ≤ M := le_max_right _ _
  calc
    τH * pH + τD * pD + τC * pC
        ≤ M * pH + M * pD + M * pC :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right hHM hpH) (mul_le_mul_of_nonneg_right hDM hpD))
            (mul_le_mul_of_nonneg_right hCM hpC)
    _ = M * (pH + pD + pC) := by ring
    _ = M := by rw [hsum, mul_one]

/-- Interval containment of `PackingPDP.verificationBurden` between the minimum and maximum stage
verification times. -/
theorem verificationBurden_mem_Icc {τH τD τC pH pD pC : ℝ}
    (hpH : 0 ≤ pH) (hpD : 0 ≤ pD) (hpC : 0 ≤ pC) (hsum : pH + pD + pC = 1) :
    verificationBurden τH τD τC pH pD pC ∈ Set.Icc (min (min τH τD) τC) (max (max τH τD) τC) :=
  ⟨min_le_verificationBurden hpH hpD hpC hsum, verificationBurden_le_max hpH hpD hpC hsum⟩

/-- Exact verification-cost reduction relative to the no-dominance benchmark (`pD = 0`,
`pC_bench = pD + pC`): the difference equals `(τC - τD) * pD`. -/
theorem verificationBurden_benchmark_sub (τH τD τC pH pD pC : ℝ) :
    verificationBurden τH τD τC pH 0 (pD + pC) -
      verificationBurden τH τD τC pH pD pC = (τC - τD) * pD := by
  rw [verificationBurden_apply, verificationBurden_apply]
  ring

/-- Dominance screening strictly reduces time-weighted verification cost relative to the
no-dominance benchmark whenever `0 < pD` and `τD < τC`. -/
theorem verificationBurden_lt_benchmark {τH τD τC pH pD pC : ℝ} (hpD : 0 < pD) (hτ : τD < τC) :
    verificationBurden τH τD τC pH pD pC <
      verificationBurden τH τD τC pH 0 (pD + pC) := by
  rw [← sub_pos, verificationBurden_benchmark_sub]
  exact mul_pos (sub_pos.mpr hτ) hpD

/-- Non-strict verification-cost reduction relative to the no-dominance benchmark whenever `0 ≤ pD`
and `τD ≤ τC`. -/
theorem verificationBurden_le_benchmark {τH τD τC pH pD pC : ℝ} (hpD : 0 ≤ pD) (hτ : τD ≤ τC) :
    verificationBurden τH τD τC pH pD pC ≤
      verificationBurden τH τD τC pH 0 (pD + pC) := by
  rw [← sub_nonneg, verificationBurden_benchmark_sub]
  exact mul_nonneg (sub_nonneg.mpr hτ) hpD

/-- Monotonicity of `PackingPDP.verificationBurden` with respect to stage verification times when
proportions are nonnegative. -/
theorem verificationBurden_mono_times {τH₁ τH₂ τD₁ τD₂ τC₁ τC₂ pH pD pC : ℝ}
    (hpH : 0 ≤ pH) (hpD : 0 ≤ pD) (hpC : 0 ≤ pC)
    (hH : τH₁ ≤ τH₂) (hD : τD₁ ≤ τD₂) (hC : τC₁ ≤ τC₂) :
    verificationBurden τH₁ τD₁ τC₁ pH pD pC ≤
      verificationBurden τH₂ τD₂ τC₂ pH pD pC := by
  simp only [verificationBurden_apply]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hH hpH) (mul_le_mul_of_nonneg_right hD hpD))
    (mul_le_mul_of_nonneg_right hC hpC)

end VerificationBurden

end PackingPDP
