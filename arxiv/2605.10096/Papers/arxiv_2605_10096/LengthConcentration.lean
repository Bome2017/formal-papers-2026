module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Randomly Shifted Steinhaus
   Longimeters and Buffon Discrepancy", arXiv:2605.10096, https://arxiv.org/abs/2605.10096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10096.Defs
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Length Concentration for Randomly Shifted Steinhaus Longimeters

Formalization of Section 2 (length additivity across directions) and Section 5 (Length
Concentration, Lemma `lem:length`) of Samuel Korsky's paper
*Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy* (`arXiv:2605.10096`):

1. **Finite segment unions and length additivity**: each slice `Ω ∩ {x | ⟪x, ν⟫ = s}` of a compact
   convex planar set `Ω` is a line segment or empty, only finitely many integers meet `Ω` in each
   direction, distinct directions intersect in finite sets of `μH[1]`-measure zero, and hence
   `steinhausSet Ω n ε u` is a `IsFiniteSegmentUnion` whose `μH[1]`-length equals the sum of
   directional lengths `∑ k : Fin n, μH[1].real (Ω ∩ shiftedLineFamily n ε (u k) k)`.
2. **Slice lengths and Cavalieri expectation**: `sliceLength Ω ν s` matches the 1-dimensional
   Lebesgue volume of the orthogonal hyperplane section via an explicit linear isometry
   `(ℝ ∙ ν)ᗮ ≃ₗᵢ[ℝ] ℝ`, giving `∫ s, sliceLength Ω ν s = volume.real Ω` and
   `E[L_U] = n * volume.real Ω / ε` under `uniformShiftMeasure n`.
3. **Concavity, bounded variation, and quadrature**: `sliceLength Ω ν` is concave on its compact
   support `[a, b]`, any nonnegative concave function on `[a, b]` bounded by `D` and zero outside
   has total variation at most `2 * D` and Riemann-sum error at most `2 * D`, so every directional
   length satisfies `|μH[1].real (Ω ∩ L_k) - volume.real Ω / ε| ≤ 2 * Metric.diam Ω`.
4. **McDiarmid concentration**: using `Int.fract (u k)` periodicity, `u ↦ μH[1].real
   (steinhausSet Ω n ε u)` satisfies global `HasBoundedDifferences` with constant `4 * diam Ω`,
   yielding `length_concentration_event` and `length_concentration` (`lem:length`) under standard
   Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_10096.steinhausSet_isFiniteSegmentUnion`
* `Papers.arxiv_2605_10096.hausdorffMeasure_real_steinhausSet_eq_sum`
* `Papers.arxiv_2605_10096.sliceLength`
* `Papers.arxiv_2605_10096.integral_sliceLength`
* `Papers.arxiv_2605_10096.sliceLength_concaveOn`
* `Papers.arxiv_2605_10096.eVariationOn_le_of_concaveOn_Icc`
* `Papers.arxiv_2605_10096.abs_sum_sub_inv_mul_integral_le_of_concaveOn_Icc`
* `Papers.arxiv_2605_10096.length_concentration_event`
* `Papers.arxiv_2605_10096.length_concentration`

## Source correspondence

* `Buffon_Discrepancy.tex` (`arXiv:2605.10096`):
  - Section 2 (lines 137–143): `steinhausSet_isFiniteSegmentUnion`,
    `hausdorffMeasure_real_steinhausSet_eq_sum`.
  - Section 5 (Length Concentration, lines 576–697, Lemma `\label{lem:length}`): `sliceLength`,
    `integral_sliceLength`, `sliceLength_concaveOn`, `eVariationOn_le_of_concaveOn_Icc`,
    `abs_sum_sub_inv_mul_integral_le_of_concaveOn_Icc`, `length_concentration_event`,
    `length_concentration`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_10096

/-! ### 1. Orthogonal slice geometry and finite-segment additivity -/

private noncomputable def orthVec (ν : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-ν 1, ν 0]

private lemma orthVec_apply_zero (ν : EuclideanSpace ℝ (Fin 2)) : orthVec ν 0 = -ν 1 := rfl
private lemma orthVec_apply_one (ν : EuclideanSpace ℝ (Fin 2)) : orthVec ν 1 = ν 0 := rfl

private lemma inner_eq_sum_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq_sum_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_two]
  ring

private lemma inner_self_orthVec (ν : EuclideanSpace ℝ (Fin 2)) : ⟪ν, orthVec ν⟫ = 0 := by
  rw [inner_eq_sum_two, orthVec_apply_zero, orthVec_apply_one]
  ring

private lemma inner_orthVec_self (ν : EuclideanSpace ℝ (Fin 2)) : ⟪orthVec ν, ν⟫ = 0 := by
  rw [real_inner_comm, inner_self_orthVec]

private lemma norm_orthVec {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) : ‖orthVec ν‖ = 1 := by
  have hsq : ‖orthVec ν‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_two, orthVec_apply_zero, orthVec_apply_one]
    have h1 : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
    rw [norm_sq_eq_sum_two] at h1
    linarith
  nlinarith [norm_nonneg (orthVec ν)]

private lemma orthVec_mem_orthogonal (ν : EuclideanSpace ℝ (Fin 2)) : orthVec ν ∈ (ℝ ∙ ν)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_self_orthVec ν)

private lemma orthogonal_eq_inner_orthVec_smul {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (ℝ ∙ ν)ᗮ) :
    ⟪y, orthVec ν⟫ • orthVec ν = y := by
  have hy0 : ⟪ν, y⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
  rw [inner_eq_sum_two] at hy0
  have hν2 : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_two, hν, one_pow]
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_sum_two]
    change (y 0 * -ν 1 + y 1 * ν 0) * (-ν 1) = y 0
    linear_combination -(ν 0) * hy0 + (y 0) * hν2
  · simp only [PiLp.smul_apply, smul_eq_mul, inner_eq_sum_two]
    change (y 0 * -ν 1 + y 1 * ν 0) * (ν 0) = y 1
    linear_combination -(ν 1) * hy0 + (y 1) * hν2

private noncomputable def orthSubmoduleEquiv (ν : EuclideanSpace ℝ (Fin 2)) (hν : ‖ν‖ = 1) :
    (ℝ ∙ ν)ᗮ ≃ₗᵢ[ℝ] ℝ where
  toFun y := ⟪(y : EuclideanSpace ℝ (Fin 2)), orthVec ν⟫
  invFun t := ⟨t • orthVec ν, Submodule.smul_mem _ t (orthVec_mem_orthogonal ν)⟩
  map_add' y₁ y₂ := inner_add_left _ _ _
  map_smul' r y := by simp [inner_smul_left]
  left_inv y := Subtype.ext (orthogonal_eq_inner_orthVec_smul hν y.2)
  right_inv t := by simp [inner_smul_left, norm_orthVec hν]
  norm_map' y := by
    have hy := orthogonal_eq_inner_orthVec_smul hν y.2
    calc
      ‖⟪(y : EuclideanSpace ℝ (Fin 2)), orthVec ν⟫‖ =
          ‖⟪(y : EuclideanSpace ℝ (Fin 2)), orthVec ν⟫‖ * ‖orthVec ν‖ := by
        rw [norm_orthVec hν, mul_one]
      _ = ‖⟪(y : EuclideanSpace ℝ (Fin 2)), orthVec ν⟫ • orthVec ν‖ := (norm_smul _ _).symm
      _ = ‖(y : EuclideanSpace ℝ (Fin 2))‖ := congrArg norm hy
      _ = ‖y‖ := rfl

private noncomputable def sliceParam (ν : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  t • orthVec ν + s • ν

private lemma isometry_sliceParam {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    Isometry (sliceParam ν s) := by
  refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
  rw [dist_eq_norm, sliceParam, sliceParam, add_sub_add_right_eq_sub, ← sub_smul, norm_smul,
    norm_orthVec hν, mul_one, Real.norm_eq_abs, Real.dist_eq]

private lemma sliceParam_inner {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s t : ℝ) :
    ⟪sliceParam ν s t, ν⟫ = s := by
  rw [sliceParam, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_orthVec_self,
    real_inner_self_eq_norm_sq, hν]
  ring

private lemma mem_hyperplane_iff_exists_sliceParam {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1)
    {s : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    ⟪x, ν⟫ = s ↔ ∃ t : ℝ, sliceParam ν s t = x := by
  constructor
  · intro hx
    have hy : x - s • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hx]
      ring
    refine ⟨⟪x - s • ν, orthVec ν⟫, ?_⟩
    rw [sliceParam, orthogonal_eq_inner_orthVec_smul hν hy, sub_add_cancel]
  · rintro ⟨t, rfl⟩
    exact sliceParam_inner hν s t

private def slicePreimage (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ν : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) : Set ℝ :=
  {t : ℝ | sliceParam ν s t ∈ Ω}

private lemma slice_eq_image_sliceParam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s} = sliceParam ν s '' slicePreimage Ω ν s := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_image, slicePreimage]
  constructor
  · rintro ⟨hxΩ, hxs⟩
    obtain ⟨t, rfl⟩ := (mem_hyperplane_iff_exists_sliceParam hν).mp hxs
    exact ⟨t, hxΩ, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, sliceParam_inner hν s t⟩

private lemma sliceParam_affine_comb (ν : EuclideanSpace ℝ (Fin 2)) (s a b t₁ t₂ : ℝ) :
    a • sliceParam ν s t₁ + b • sliceParam ν s t₂ =
      (a * t₁ + b * t₂) • orthVec ν + ((a + b) * s) • ν := by
  simp only [sliceParam, smul_add, smul_smul]
  module

private lemma convex_slicePreimage {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩconv : Convex ℝ Ω)
    (ν : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Convex ℝ (slicePreimage Ω ν s) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  change sliceParam ν s (a • t₁ + b • t₂) ∈ Ω
  have hcomb : sliceParam ν s (a * t₁ + b * t₂) =
      a • sliceParam ν s t₁ + b • sliceParam ν s t₂ := by
    rw [sliceParam_affine_comb, hab, one_mul, sliceParam]
  rw [smul_eq_mul, smul_eq_mul, hcomb]
  exact hΩconv ht₁ ht₂ ha hb hab

private lemma isCompact_slicePreimage {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    IsCompact (slicePreimage Ω ν s) :=
  (isometry_sliceParam hν s).isClosedEmbedding.isCompact_preimage hΩc

private lemma eq_Icc_sInf_sSup_of_isCompact_convex {S : Set ℝ} (hSc : IsCompact S)
    (hSconv : Convex ℝ S) (hSne : S.Nonempty) :
    S = Set.Icc (sInf S) (sSup S) :=
  eq_Icc_csInf_csSup_of_connected_bdd_closed (hSconv.isConnected hSne) hSc.bddBelow hSc.bddAbove
    hSc.isClosed

private lemma isFiniteSegmentUnion_slice {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    (hΩconv : Convex ℝ Ω) {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    IsFiniteSegmentUnion (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s}) := by
  rw [slice_eq_image_sliceParam Ω hν s]
  rcases (slicePreimage Ω ν s).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hIcc := eq_Icc_sInf_sSup_of_isCompact_convex (isCompact_slicePreimage hΩc hν s)
      (convex_slicePreimage hΩconv ν s) hne
    have hle : sInf (slicePreimage Ω ν s) ≤ sSup (slicePreimage Ω ν s) :=
      csInf_le_csSup hne (isCompact_slicePreimage hΩc hν s).bddBelow
        (isCompact_slicePreimage hΩc hν s).bddAbove
    rw [hIcc, ← segment_eq_Icc hle]
    have himg : sliceParam ν s '' segment ℝ (sInf (slicePreimage Ω ν s))
        (sSup (slicePreimage Ω ν s)) =
        segment ℝ (sliceParam ν s (sInf (slicePreimage Ω ν s)))
          (sliceParam ν s (sSup (slicePreimage Ω ν s))) := by
      ext x
      simp only [mem_image, segment_eq_image']
      constructor
      · rintro ⟨t, ⟨r, hr, rfl⟩, rfl⟩
        refine ⟨r, hr, ?_⟩
        rw [sliceParam, sliceParam, sliceParam]
        simp only [smul_eq_mul]
        module
      · rintro ⟨r, hr, rfl⟩
        refine ⟨(1 - r) * sInf (slicePreimage Ω ν s) + r * sSup (slicePreimage Ω ν s),
          ⟨r, hr, by ring⟩, ?_⟩
        rw [sliceParam, sliceParam, sliceParam]
        module
    rw [himg]
    exact isFiniteSegmentUnion_segment _ _

private lemma shiftedLineFamily_fract (n : ℕ) (ε u : ℝ) (k : Fin n) :
    shiftedLineFamily n ε (Int.fract u) k = shiftedLineFamily n ε u k := by
  ext x
  simp only [mem_shiftedLineFamily_iff]
  have hf : (⌊u⌋ : ℝ) + Int.fract u = u := Int.floor_add_fract u
  have hsub : u - (⌊u⌋ : ℝ) = Int.fract u := sub_eq_iff_eq_add'.mpr hf.symm
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q - ⌊u⌋, ?_⟩
    rw [hq]
    push_cast
    rw [sub_add_eq_add_sub, add_sub_assoc, hsub]
  · rintro ⟨q, hq⟩
    refine ⟨q + ⌊u⌋, ?_⟩
    rw [hq]
    push_cast
    rw [add_assoc, hf]

/-- Deterministic finite integer window covering all lines of spacing `ε` and shift `u ∈ [0, 1]`
meeting a planar set bounded in norm by `M`. -/
noncomputable def lineIndexBound (M ε : ℝ) : Finset ℤ :=
  Finset.Icc ⌊-M / ε - 1⌋ ⌈M / ε⌉

theorem lineIndexBound_def (M ε : ℝ) :
    lineIndexBound M ε = Finset.Icc ⌊-M / ε - 1⌋ ⌈M / ε⌉ := by
  rfl

private lemma mem_lineIndexBound_of_mem {M ε u : ℝ} (hε : 0 < ε) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : |s| ≤ M) {q : ℤ} (hq : s = ε * ((q : ℝ) + u)) :
    q ∈ lineIndexBound M ε := by
  have h1 : -M ≤ ε * ((q : ℝ) + u) := (abs_le.mp hs).1.trans_eq hq
  have h2 : ε * ((q : ℝ) + u) ≤ M := hq.symm.trans_le (abs_le.mp hs).2
  have hq1 : -M / ε - 1 ≤ (q : ℝ) := by
    have hdiv : -M / ε ≤ (q : ℝ) + u := by
      rw [div_le_iff₀ hε]
      linarith
    linarith [hu.2]
  have hq2 : (q : ℝ) ≤ M / ε := by
    have hdiv : (q : ℝ) + u ≤ M / ε := by
      rw [le_div_iff₀ hε]
      linarith
    linarith [hu.1]
  rw [lineIndexBound, Finset.mem_Icc]
  exact ⟨Int.cast_le.mp ((Int.floor_le (-M / ε - 1)).trans hq1),
    Int.cast_le.mp (hq2.trans (Int.le_ceil (M / ε)))⟩

private lemma exists_norm_bound_of_isCompact {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ω, ‖x‖ ≤ M :=
  hΩc.isBounded.exists_pos_norm_le

private lemma inter_shiftedLineFamily_eq_biUnion {Ω : Set (EuclideanSpace ℝ (Fin 2))} {M ε u : ℝ}
    (hε : 0 < ε) (hM : ∀ x ∈ Ω, ‖x‖ ≤ M) (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (k : Fin n) :
    Ω ∩ shiftedLineFamily n ε u k =
      ⋃ q ∈ lineIndexBound M ε,
        Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u)} := by
  ext x
  simp only [mem_inter_iff, mem_shiftedLineFamily_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨hxΩ, q, hq⟩
    have hle : |⟪x, dirVec n k⟫| ≤ M :=
      (abs_real_inner_le_norm x (dirVec n k)).trans (by simpa [norm_dirVec] using hM x hxΩ)
    exact ⟨q, mem_lineIndexBound_of_mem hε hu hle hq, hxΩ, hq⟩
  · rintro ⟨q, -, hxΩ, hq⟩
    exact ⟨hxΩ, q, hq⟩

private lemma fract_mem_Icc (u : ℝ) : Int.fract u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩

/-- For compact convex `Ω`, `n : ℕ`, `ε > 0`, `u : ℝ`, and `k : Fin n`, `Ω ∩ L_k` is a finite
union of closed segments. -/
theorem inter_shiftedLineFamily_isFiniteSegmentUnion {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) (hΩconv : Convex ℝ Ω) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : ℝ)
    (k : Fin n) : IsFiniteSegmentUnion (Ω ∩ shiftedLineFamily n ε u k) := by
  rw [← shiftedLineFamily_fract]
  obtain ⟨M, -, hM⟩ := exists_norm_bound_of_isCompact hΩc
  rw [inter_shiftedLineFamily_eq_biUnion hε hM (fract_mem_Icc u) n k]
  refine IsFiniteSegmentUnion.biUnion (lineIndexBound M ε) _ fun q _ ↦ ?_
  exact isFiniteSegmentUnion_slice hΩc hΩconv (norm_dirVec n k) _

/-- For compact convex `Ω` and `ε > 0`, the randomly shifted Steinhaus set
`steinhausSet Ω n ε u` is a finite union of closed line segments. -/
theorem steinhausSet_isFiniteSegmentUnion {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) (hΩconv : Convex ℝ Ω) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    IsFiniteSegmentUnion (steinhausSet Ω n ε u) := by
  have hunion : steinhausSet Ω n ε u =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), Ω ∩ shiftedLineFamily n ε (u k) k := by
    ext x
    simp [mem_steinhausSet_iff]
  rw [hunion]
  exact IsFiniteSegmentUnion.biUnion Finset.univ _ fun k _ ↦
    inter_shiftedLineFamily_isFiniteSegmentUnion hΩc hΩconv hε (u k) k

private lemma subsingleton_inter_hyperplanes {ν₁ ν₂ : EuclideanSpace ℝ (Fin 2)} (hν₁ : ‖ν₁‖ = 1)
    (hν₂ : ‖ν₂‖ = 1) (hne : ν₁ ≠ ν₂) (hneneg : ν₁ ≠ -ν₂) (c₁ c₂ : ℝ) :
    ({x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν₁⟫ = c₁} ∩
      {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν₂⟫ = c₂}).Subsingleton := by
  have horth_ne : ⟪orthVec ν₁, ν₂⟫ ≠ 0 := by
    intro h0
    have hν₂_perp : ν₂ ∈ (ℝ ∙ orthVec ν₁)ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h0
    have horth_eq : orthVec (orthVec ν₁) = -ν₁ := by
      ext i
      fin_cases i <;> simp [orthVec_apply_zero, orthVec_apply_one]
    have hsmul := orthogonal_eq_inner_orthVec_smul (norm_orthVec hν₁) hν₂_perp
    rw [horth_eq, inner_neg_right, neg_smul, smul_neg, neg_neg] at hsmul
    set α : ℝ := ⟪ν₂, ν₁⟫
    have hα_sq : α ^ 2 = 1 := by
      have hn : ‖α • ν₁‖ = 1 := by rw [hsmul, hν₂]
      rw [norm_smul, hν₁, mul_one, Real.norm_eq_abs] at hn
      have hsq := congrArg (· ^ 2) hn
      rw [sq_abs, one_pow] at hsq
      exact hsq
    rcases sq_eq_one_iff.mp hα_sq with hα1 | hα1
    · exact hne (by simpa [hα1] using hsmul)
    · exact hneneg (neg_eq_iff_eq_neg.mp (by simpa [hα1] using hsmul))
  intro x hx y hy
  have h1 : ⟪x - y, ν₁⟫ = 0 := by rw [inner_sub_left, hx.1, hy.1, sub_self]
  have h2 : ⟪x - y, ν₂⟫ = 0 := by rw [inner_sub_left, hx.2, hy.2, sub_self]
  have hperp : x - y ∈ (ℝ ∙ ν₁)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [real_inner_comm, h1])
  have hrepr := orthogonal_eq_inner_orthVec_smul hν₁ hperp
  have ht0 : ⟪x - y, orthVec ν₁⟫ = 0 := by
    have hmul : ⟪x - y, orthVec ν₁⟫ * ⟪orthVec ν₁, ν₂⟫ = 0 := by
      rw [← real_inner_smul_left, hrepr, h2]
    exact (mul_eq_zero.mp hmul).resolve_right horth_ne
  rw [ht0, zero_smul] at hrepr
  exact sub_eq_zero.mp hrepr.symm

/-- Pairwise intersections of distinct directional slices `(Ω ∩ L_{k₁}) ∩ (Ω ∩ L_{k₂})`
are finite. -/
theorem finite_inter_shiftedLineFamily_of_ne {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u₁ u₂ : ℝ) {k₁ k₂ : Fin n}
    (hk : k₁ ≠ k₂) :
    ((Ω ∩ shiftedLineFamily n ε u₁ k₁) ∩ (Ω ∩ shiftedLineFamily n ε u₂ k₂)).Finite := by
  obtain ⟨M, -, hM⟩ := exists_norm_bound_of_isCompact hΩc
  rw [← shiftedLineFamily_fract n ε u₁ k₁, ← shiftedLineFamily_fract n ε u₂ k₂,
    inter_shiftedLineFamily_eq_biUnion hε hM (fract_mem_Icc u₁) n k₁,
    inter_shiftedLineFamily_eq_biUnion hε hM (fract_mem_Icc u₂) n k₂]
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ q₁ ∈ lineIndexBound M ε, ⋃ q₂ ∈ lineIndexBound M ε,
      {x : EuclideanSpace ℝ (Fin 2) | ⟪x, dirVec n k₁⟫ = ε * ((q₁ : ℝ) + Int.fract u₁)} ∩
        {x : EuclideanSpace ℝ (Fin 2) | ⟪x, dirVec n k₂⟫ = ε * ((q₂ : ℝ) + Int.fract u₂)}
  have hS : S.Finite := (lineIndexBound M ε).finite_toSet.biUnion' fun q₁ _ ↦
    (lineIndexBound M ε).finite_toSet.biUnion' fun q₂ _ ↦ by
      obtain ⟨hne, hneneg⟩ := dirVec_ne_and_ne_neg hk
      exact (subsingleton_inter_hyperplanes (norm_dirVec n k₁) (norm_dirVec n k₂) hne hneneg
        _ _).finite
  refine hS.subset fun x hx ↦ ?_
  rcases hx with ⟨hx₁, hx₂⟩
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop] at hx₁ hx₂
  rcases hx₁ with ⟨q₁, hq₁, -, hx₁'⟩
  rcases hx₂ with ⟨q₂, hq₂, -, hx₂'⟩
  exact mem_iUnion₂.mpr ⟨q₁, hq₁, mem_iUnion₂.mpr ⟨q₂, hq₂, hx₁', hx₂'⟩⟩

private lemma measurableSet_shiftedLineFamily (n : ℕ) (ε u : ℝ) (k : Fin n) :
    MeasurableSet (shiftedLineFamily n ε u k) := by
  have heq : shiftedLineFamily n ε u k =
      ⋃ q : ℤ, {x : EuclideanSpace ℝ (Fin 2) | ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u)} := by
    ext x
    simp [mem_shiftedLineFamily_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun q ↦ ?_
  exact (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet

/-- **Length additivity (Section 2, lines 137–143)**: for compact convex `Ω`, `ε > 0`, and any
shift vector `u : Fin n → ℝ`, the 1-dimensional Hausdorff measure of `steinhausSet Ω n ε u` equals
the sum of its directional lengths. -/
theorem hausdorffMeasure_real_steinhausSet_eq_sum {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) (hΩconv : Convex ℝ Ω) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) =
      ∑ k : Fin n,
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u k) k) := by
  have hunion : steinhausSet Ω n ε u =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), Ω ∩ shiftedLineFamily n ε (u k) k := by
    ext x
    simp [mem_steinhausSet_iff]
  rw [hunion]
  have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) one_pos
  refine MeasureTheory.measureReal_biUnion_finset₀ (s := Finset.univ)
    (f := fun k ↦ Ω ∩ shiftedLineFamily n ε (u k) k) ?_ ?_ ?_
  · intro k₁ _ k₂ _ hk
    change (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
      ((Ω ∩ shiftedLineFamily n ε (u k₁) k₁) ∩ (Ω ∩ shiftedLineFamily n ε (u k₂) k₂)) = 0
    exact (finite_inter_shiftedLineFamily_of_ne hΩc hε (u k₁) (u k₂) hk).measure_zero _
  · intro k _
    exact (hΩc.measurableSet.inter (measurableSet_shiftedLineFamily n ε (u k) k)).nullMeasurableSet
  · intro k _
    exact (inter_shiftedLineFamily_isFiniteSegmentUnion hΩc hΩconv hε (u k) k
      ).hausdorffMeasure_one_ne_top

/-! ### 2. Slice-length function `sliceLength` and Cavalieri expectation -/

/-- Length of the planar slice `Ω ∩ {x | ⟪x, ν⟫ = s}` in 1-dimensional Hausdorff measure. -/
noncomputable def sliceLength (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (ν : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
    (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s})

theorem sliceLength_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ν : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) :
    sliceLength Ω ν s =
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
        (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s}) := by
  rfl

theorem sliceLength_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ν : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) : 0 ≤ sliceLength Ω ν s :=
  MeasureTheory.measureReal_nonneg

theorem sliceLength_eq_zero_of_disjoint {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {ν : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s} = ∅) :
    sliceLength Ω ν s = 0 := by
  simp [sliceLength_def, h]

private lemma sliceParam_preimage_eq_volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s}) =
      volume (slicePreimage Ω ν s) := by
  rw [slice_eq_image_sliceParam Ω hν s,
    (isometry_sliceParam hν s).hausdorffMeasure_image (Or.inl zero_le_one),
    MeasureTheory.hausdorffMeasure_real]

private lemma volume_slicePreimage_eq_hyperplaneSection (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    volume (slicePreimage Ω ν s) =
      volume {y : (ℝ ∙ ν)ᗮ | (y : EuclideanSpace ℝ (Fin 2)) + s • ν ∈ Ω} := by
  let e := (orthSubmoduleEquiv ν hν).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := (orthSubmoduleEquiv ν hν).measurePreserving
  have hpre : e ⁻¹' slicePreimage Ω ν s =
      {y : (ℝ ∙ ν)ᗮ | (y : EuclideanSpace ℝ (Fin 2)) + s • ν ∈ Ω} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, slicePreimage, sliceParam, e]
    change ⟪(y : EuclideanSpace ℝ (Fin 2)), orthVec ν⟫ • orthVec ν + s • ν ∈ Ω ↔
      (y : EuclideanSpace ℝ (Fin 2)) + s • ν ∈ Ω
    rw [orthogonal_eq_inner_orthVec_smul hν y.2]
  rw [← hpre, he.measure_preimage_equiv]

private lemma slicePreimage_subset_Icc_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩb : Bornology.IsBounded Ω) {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ)
    (hne : (slicePreimage Ω ν s).Nonempty) :
    slicePreimage Ω ν s ⊆
        Set.Icc (sInf (slicePreimage Ω ν s)) (sSup (slicePreimage Ω ν s)) ∧
      sSup (slicePreimage Ω ν s) - sInf (slicePreimage Ω ν s) ≤ Metric.diam Ω := by
  let T := slicePreimage Ω ν s
  have hbd : ∀ t₁ ∈ T, ∀ t₂ ∈ T, |t₁ - t₂| ≤ Metric.diam Ω := by
    intro t₁ ht₁ t₂ ht₂
    have hd : dist (sliceParam ν s t₁) (sliceParam ν s t₂) ≤ Metric.diam Ω :=
      Metric.dist_le_diam_of_mem hΩb ht₁ ht₂
    rwa [(isometry_sliceParam hν s).dist_eq, Real.dist_eq] at hd
  obtain ⟨t₀, ht₀⟩ := hne
  have hneT : T.Nonempty := ⟨t₀, ht₀⟩
  have hbddB : BddBelow T := ⟨t₀ - Metric.diam Ω, fun t ht ↦ by
    have := abs_le.mp (hbd t₀ ht₀ t ht)
    linarith⟩
  have hbddA : BddAbove T := ⟨t₀ + Metric.diam Ω, fun t ht ↦ by
    have := abs_le.mp (hbd t ht t₀ ht₀)
    linarith⟩
  refine ⟨subset_Icc_csInf_csSup hbddB hbddA, ?_⟩
  rw [sub_le_iff_le_add]
  refine csSup_le hneT fun t₂ ht₂ ↦ ?_
  rw [add_comm, ← sub_le_iff_le_add]
  refine le_csInf hneT fun t₁ ht₁ ↦ ?_
  exact sub_le_iff_le_add.mpr
    (by linarith [(le_abs_self (t₂ - t₁)).trans (hbd t₂ ht₂ t₁ ht₁)])

theorem sliceLength_le_diam {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩb : Bornology.IsBounded Ω)
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    sliceLength Ω ν s ≤ Metric.diam Ω := by
  rw [sliceLength_def, Measure.real, sliceParam_preimage_eq_volume Ω hν s]
  rcases (slicePreimage Ω ν s).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, Metric.diam_nonneg]
  · obtain ⟨hsub, hdiam⟩ := slicePreimage_subset_Icc_of_isBounded hΩb hν s hne
    have hvol : volume (slicePreimage Ω ν s) ≤ ENNReal.ofReal (Metric.diam Ω) := by
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hdiam
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
      (ENNReal.toReal_ofReal Metric.diam_nonneg)

theorem sliceLength_eq_zero_of_norm_bound {Ω : Set (EuclideanSpace ℝ (Fin 2))} {M : ℝ}
    (hM : ∀ x ∈ Ω, ‖x‖ ≤ M) {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) {s : ℝ}
    (hs : M < |s|) : sliceLength Ω ν s = 0 := by
  refine sliceLength_eq_zero_of_disjoint ?_
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hxΩ hxs
  have hle : |s| ≤ M := by
    rw [← hxs]
    exact (abs_real_inner_le_norm x ν).trans (by simpa [hν] using hM x hxΩ)
  linarith

private lemma hausdorffMeasure_slice_lt_top {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩb : Bornology.IsBounded Ω) {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) (s : ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s}) < ⊤ := by
  rw [sliceParam_preimage_eq_volume Ω hν s, volume_slicePreimage_eq_hyperplaneSection Ω hν s]
  exact hΩb.volume_hyperplaneSection_lt_top ν s

private lemma measurable_sliceLength {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    (ν : EuclideanSpace ℝ (Fin 2)) : Measurable (sliceLength Ω ν) := by
  have hm : Measurable fun s : ℝ ↦
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (Ω ∩ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) ⁻¹' {s}) :=
    hΩc.measurable_hausdorffMeasure_inter_preimage
      (continuous_id.inner continuous_const).continuousOn 1
  have heq : (fun s : ℝ ↦
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (Ω ∩ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) ⁻¹' {s})).toReal) =
      sliceLength Ω ν := by
    ext s
    rw [sliceLength_def, Measure.real]
    rfl
  rw [← heq]
  exact hm.ennreal_toReal

private lemma lintegral_ofReal_sliceLength {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) :
    ∫⁻ s : ℝ, ENNReal.ofReal (sliceLength Ω ν s) = volume Ω := by
  have hvol := TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν
    hΩc.measurableSet.nullMeasurableSet
  rw [hvol]
  refine lintegral_congr fun s ↦ ?_
  rw [← volume_slicePreimage_eq_hyperplaneSection Ω hν s, ← sliceParam_preimage_eq_volume Ω hν s,
    sliceLength_def, Measure.real,
    ENNReal.ofReal_toReal (hausdorffMeasure_slice_lt_top hΩc.isBounded hν s).ne]

private lemma integrable_sliceLength {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) : Integrable (sliceLength Ω ν) := by
  refine ⟨(measurable_sliceLength hΩc ν).aestronglyMeasurable, ?_⟩
  change ∫⁻ s : ℝ, ‖sliceLength Ω ν s‖ₑ < ⊤
  have heq : (fun s : ℝ ↦ ‖sliceLength Ω ν s‖ₑ) = fun s ↦ ENNReal.ofReal (sliceLength Ω ν s) := by
    ext s
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sliceLength_nonneg Ω ν s)]
  rw [heq, lintegral_ofReal_sliceLength hΩc hν]
  exact hΩc.measure_lt_top

/-- **Cavalieri integral of `sliceLength`**: for compact `Ω` and unit `ν`,
`∫ s, sliceLength Ω ν s = volume.real Ω`. -/
theorem integral_sliceLength {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) :
    ∫ s : ℝ, sliceLength Ω ν s = volume.real Ω := by
  have heq : ENNReal.ofReal (∫ s : ℝ, sliceLength Ω ν s) = volume Ω := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_sliceLength hΩc hν)
      (Filter.Eventually.of_forall (sliceLength_nonneg Ω ν)), lintegral_ofReal_sliceLength hΩc hν]
  have hreal := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (integral_nonneg (sliceLength_nonneg Ω ν))] at hreal

theorem hausdorffMeasure_real_inter_shiftedLineFamily_eq_sum {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) {M ε u : ℝ} (hM : ∀ x ∈ Ω, ‖x‖ ≤ M) (hε : 0 < ε)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (k : Fin n) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k) =
      ∑ q ∈ lineIndexBound M ε, sliceLength Ω (dirVec n k) (ε * ((q : ℝ) + u)) := by
  rw [inter_shiftedLineFamily_eq_biUnion hε hM hu n k]
  refine MeasureTheory.measureReal_biUnion_finset (s := lineIndexBound M ε)
    (f := fun q ↦ Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u)})
    ?_ ?_ ?_
  · intro q₁ _ q₂ _ hq
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    have hmul : ε * ((q₁ : ℝ) + u) = ε * ((q₂ : ℝ) + u) := hx₁.symm.trans hx₂
    have hcast : (q₁ : ℝ) = (q₂ : ℝ) := by
      have hadd := (mul_right_inj' hε.ne').mp hmul
      linarith
    exact hq (Int.cast_injective hcast)
  · intro q _
    exact hΩc.measurableSet.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  · intro q _
    exact (hausdorffMeasure_slice_lt_top hΩc.isBounded (norm_dirVec n k) _).ne

theorem hausdorffMeasure_real_inter_shiftedLineFamily_fract_eq_sum
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω) {M ε : ℝ} (hM : ∀ x ∈ Ω, ‖x‖ ≤ M)
    (hε : 0 < ε) (u : ℝ) (n : ℕ) (k : Fin n) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k) =
      ∑ q ∈ lineIndexBound M ε,
        sliceLength Ω (dirVec n k) (ε * ((q : ℝ) + Int.fract u)) := by
  rw [← shiftedLineFamily_fract]
  exact hausdorffMeasure_real_inter_shiftedLineFamily_eq_sum hΩc hM hε
    (fract_mem_Icc u) n k

private lemma measurable_fract_real : Measurable (Int.fract : ℝ → ℝ) :=
  measurable_id.sub ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
    (Int.floor_mono (R := ℝ)).measurable)

private lemma measurable_dirLength {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n) :
    Measurable fun u : ℝ ↦
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k) := by
  obtain ⟨M, -, hM⟩ := exists_norm_bound_of_isCompact hΩc
  have heq :
      (fun u : ℝ ↦
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k)) =
        fun u ↦ ∑ q ∈ lineIndexBound M ε,
          sliceLength Ω (dirVec n k) (ε * ((q : ℝ) + Int.fract u)) := by
    ext u
    exact hausdorffMeasure_real_inter_shiftedLineFamily_fract_eq_sum hΩc hM hε u n k
  rw [heq]
  refine Finset.measurable_sum _ fun q _ ↦ ?_
  exact (measurable_sliceLength hΩc (dirVec n k)).comp
    ((measurable_const.add measurable_fract_real).const_mul ε)

private lemma integrable_dirLength_uniform {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n) :
    Integrable
      (fun u : ℝ ↦
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k))
      (TauCeti.Probability.uniformMeasure 0 1) := by
  obtain ⟨M, -, hM⟩ := exists_norm_bound_of_isCompact hΩc
  refine Integrable.of_bound (measurable_dirLength hΩc hε k).aestronglyMeasurable
    (((lineIndexBound M ε).card : ℝ) * Metric.diam Ω) ?_
  filter_upwards with u
  rw [hausdorffMeasure_real_inter_shiftedLineFamily_fract_eq_sum hΩc hM hε u n k,
    Real.norm_of_nonneg (Finset.sum_nonneg fun q _ ↦ sliceLength_nonneg _ _ _)]
  calc
    ∑ q ∈ lineIndexBound M ε, sliceLength Ω (dirVec n k) (ε * ((q : ℝ) + Int.fract u))
      ≤ ∑ _q ∈ lineIndexBound M ε, Metric.diam Ω :=
        Finset.sum_le_sum fun q _ ↦ sliceLength_le_diam hΩc.isBounded (norm_dirVec n k) _
    _ = ((lineIndexBound M ε).card : ℝ) * Metric.diam Ω := by simp [nsmul_eq_mul]

private lemma integrable_shifted_scaled {g : ℝ → ℝ} (hg : Integrable g) {ε u : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ g (ε * (x + u))) := by
  have hcomp : Integrable (fun y : ℝ ↦ g (ε * y)) :=
    (integrable_comp_mul_left_iff g hε.ne').mpr hg
  simpa [mul_add] using hcomp.comp_add_right u

private lemma integral_shifted_scaled {g : ℝ → ℝ} {ε u : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, g (ε * (x + u)) = ε⁻¹ * ∫ s : ℝ, g s := by
  have hadd : ∫ x : ℝ, g (ε * (x + u)) = ∫ y : ℝ, g (ε * y) := by
    simpa [mul_add] using
      MeasureTheory.integral_add_right_eq_self (fun x : ℝ ↦ g (ε * x)) u
  rw [hadd, Measure.integral_comp_mul_left g ε, smul_eq_mul, abs_of_pos (inv_pos.mpr hε)]

private lemma intervalIntegral_sum_shifted_scaled {g : ℝ → ℝ} (hg : Integrable g)
    {ε u : ℝ} (hε : 0 < ε) (Q : Finset ℤ)
    (hQ : ∀ q : ℤ, q ∉ Q → ∀ t ∈ Set.Icc (0 : ℝ) 1, g (ε * ((q : ℝ) + u + t)) = 0) :
    ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, g (ε * ((q : ℝ) + u + t)) = ε⁻¹ * ∫ s : ℝ, g s := by
  have hint_h := integrable_shifted_scaled hg (u := u) hε
  have hint_eval : ∫ x : ℝ, g (ε * (x + u)) = ε⁻¹ * ∫ s : ℝ, g s :=
    integral_shifted_scaled hε
  have hsum : HasSum (fun q : ℤ ↦ ∫ t in (0 : ℝ)..1, g (ε * (t + (q : ℝ) + u)))
      (ε⁻¹ * ∫ s : ℝ, g s) := by
    simpa only [hint_eval, add_assoc] using hint_h.hasSum_intervalIntegral_comp_add_int
  have htsum : ∑' q : ℤ, ∫ t in (0 : ℝ)..1, g (ε * ((q : ℝ) + u + t)) = ε⁻¹ * ∫ s : ℝ, g s := by
    rw [← hsum.tsum_eq]
    refine tsum_congr fun q ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    ring_nf
  have hfin : ∑ q ∈ Q, ∫ t in (0 : ℝ)..1, g (ε * ((q : ℝ) + u + t)) = ε⁻¹ * ∫ s : ℝ, g s := by
    rw [← htsum, tsum_eq_sum]
    intro q hq
    rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hQ q hq t (Set.Ioc_subset_Icc_self ht)
  rw [← hfin, intervalIntegral.integral_finsetSum]
  intro q _
  have hqint : Integrable (fun t : ℝ ↦ g (ε * ((q : ℝ) + u + t))) := by
    simpa [add_comm, add_left_comm, add_assoc] using hint_h.comp_add_right (q : ℝ)
  exact hqint.intervalIntegrable

/-- **Directional length expectation**: for compact `Ω`, `ε > 0`, and `k : Fin n`, the expected
length `E[μH[1].real (Ω ∩ L_k)]` under `uniformMeasure 0 1` equals `volume.real Ω / ε`. -/
theorem integral_hausdorffMeasure_real_inter_shiftedLineFamily {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k : Fin n) :
    ∫ u, (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k)
        ∂(TauCeti.Probability.uniformMeasure 0 1) =
      volume.real Ω / ε := by
  obtain ⟨M, -, hM⟩ := exists_norm_bound_of_isCompact hΩc
  rw [TauCeti.Probability.integral_uniformMeasure (zero_le_one' ℝ), sub_zero, inv_one, one_smul]
  have hcongr :
      ∫ u in (0 : ℝ)..1,
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k) =
        ∫ u in (0 : ℝ)..1, ∑ q ∈ lineIndexBound M ε,
          sliceLength Ω (dirVec n k) (ε * ((q : ℝ) + (0 : ℝ) + u)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hu
    simpa only [add_zero] using
      hausdorffMeasure_real_inter_shiftedLineFamily_eq_sum hΩc hM hε hu n k
  rw [hcongr, ← integral_sliceLength hΩc (norm_dirVec n k), div_eq_inv_mul]
  refine intervalIntegral_sum_shifted_scaled
    (integrable_sliceLength hΩc (norm_dirVec n k)) hε (lineIndexBound M ε) fun q hq t ht ↦ ?_
  by_contra hne
  have hne_set : (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) |
      ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + 0 + t)}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (sliceLength_eq_zero_of_disjoint hemp)
  obtain ⟨x, hxΩ, hxs⟩ := hne_set
  have hle : |ε * ((q : ℝ) + 0 + t)| ≤ M := by
    rw [← hxs]
    exact (abs_real_inner_le_norm x (dirVec n k)).trans
      (by simpa [norm_dirVec] using hM x hxΩ)
  exact hq (mem_lineIndexBound_of_mem hε ht hle (by ring))

/-- **Total length expectation (Section 5, lines 618–636)**: for compact convex `Ω` and `ε > 0`,
`∫ u, μH[1].real (steinhausSet Ω n ε u) ∂(uniformShiftMeasure n) = n * volume.real Ω / ε`. -/
theorem integral_hausdorffMeasure_real_steinhausSet {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) (hΩconv : Convex ℝ Ω) {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ u, (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u)
        ∂(uniformShiftMeasure n) =
      (n : ℝ) * volume.real Ω / ε := by
  simp_rw [hausdorffMeasure_real_steinhausSet_eq_sum hΩc hΩconv hε]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)), Integrable
      (fun u : Fin n → ℝ ↦
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u k) k))
      (uniformShiftMeasure n) := by
    intro k _
    have mp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k
    rw [uniformShiftMeasure_def]
    exact mp.integrable_comp_of_integrable (integrable_dirLength_uniform hΩc hε k)
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ k : Fin n,
      ∫ u : Fin n → ℝ,
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u k) k)
          ∂(uniformShiftMeasure n) =
        volume.real Ω / ε := by
    intro k
    have mp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k
    have hm_map : Measure.map (Function.eval k)
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) =
        TauCeti.Probability.uniformMeasure 0 1 := mp.map_eq
    let g : ℝ → ℝ := fun v ↦
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε v k)
    have h_aesm : AEStronglyMeasurable g (Measure.map (Function.eval k)
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
      rw [hm_map]
      exact (integrable_dirLength_uniform hΩc hε k).aestronglyMeasurable
    have hint_map : ∫ v, g v ∂Measure.map (Function.eval k)
          (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) =
        ∫ u : Fin n → ℝ, g (u k)
          ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) :=
      MeasureTheory.integral_map (measurable_pi_apply k).aemeasurable h_aesm
    rw [uniformShiftMeasure_def]
    change (∫ u : Fin n → ℝ, g (u k)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)) = volume.real Ω / ε
    rw [← hint_map, hm_map]
    exact integral_hausdorffMeasure_real_inter_shiftedLineFamily hΩc hε k
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### 3. Concavity, bounded variation, and Riemann-sum error -/

private lemma image_inner_eq_Icc {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    (hΩconv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (ν : EuclideanSpace ℝ (Fin 2)) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) '' Ω =
      Set.Icc (sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) '' Ω))
        (sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) '' Ω)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) = fun x ↦ (innerSL ℝ ν) x := by
    ext x
    exact (real_inner_comm x ν).symm
  rw [heq]
  exact eq_Icc_sInf_sSup_of_isCompact_convex
    (hΩc.image (continuous_const.inner continuous_id))
    (hΩconv.linear_image (innerSL ℝ ν).toLinearMap) (hΩne.image _)

theorem sliceLength_eq_zero_of_notMem_Icc {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    (hΩconv : Convex ℝ Ω) (hΩne : Ω.Nonempty) {ν : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hs : s ∉ Set.Icc (sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) '' Ω))
      (sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) '' Ω))) :
    sliceLength Ω ν s = 0 := by
  rw [← image_inner_eq_Icc hΩc hΩconv hΩne ν] at hs
  refine sliceLength_eq_zero_of_disjoint ?_
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hxΩ hxs
  exact hs ⟨x, hxΩ, hxs⟩

/-- For compact convex nonempty `Ω` and unit direction `ν`, `sliceLength Ω ν` is concave on its
projection interval `[sInf (⟪·, ν⟫ '' Ω), sSup (⟪·, ν⟫ '' Ω)]`. -/
theorem sliceLength_concaveOn {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω)
    (hΩconv : Convex ℝ Ω) (hΩne : Ω.Nonempty) {ν : EuclideanSpace ℝ (Fin 2)} (hν : ‖ν‖ = 1) :
    ConcaveOn ℝ
      (Set.Icc (sInf ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) '' Ω))
        (sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, ν⟫) '' Ω)))
      (sliceLength Ω ν) := by
  have himg := image_inner_eq_Icc hΩc hΩconv hΩne ν
  refine ⟨convex_Icc _ _, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  rw [← himg] at hs₁ hs₂
  have hne₁ : (slicePreimage Ω ν s₁).Nonempty := by
    obtain ⟨x₁, hx₁, hxs₁⟩ := hs₁
    obtain ⟨t₁, rfl⟩ := (mem_hyperplane_iff_exists_sliceParam hν).mp hxs₁
    exact ⟨t₁, hx₁⟩
  have hne₂ : (slicePreimage Ω ν s₂).Nonempty := by
    obtain ⟨x₂, hx₂, hxs₂⟩ := hs₂
    obtain ⟨t₂, rfl⟩ := (mem_hyperplane_iff_exists_sliceParam hν).mp hxs₂
    exact ⟨t₂, hx₂⟩
  have hc₁ := isCompact_slicePreimage hΩc hν s₁
  have hc₂ := isCompact_slicePreimage hΩc hν s₂
  have hIcc₁ := eq_Icc_sInf_sSup_of_isCompact_convex hc₁ (convex_slicePreimage hΩconv ν s₁) hne₁
  have hIcc₂ := eq_Icc_sInf_sSup_of_isCompact_convex hc₂ (convex_slicePreimage hΩconv ν s₂) hne₂
  set c₁ := sInf (slicePreimage Ω ν s₁)
  set d₁ := sSup (slicePreimage Ω ν s₁)
  set c₂ := sInf (slicePreimage Ω ν s₂)
  set d₂ := sSup (slicePreimage Ω ν s₂)
  have hcd₁ : c₁ ≤ d₁ := csInf_le_csSup hne₁ hc₁.bddBelow hc₁.bddAbove
  have hcd₂ : c₂ ≤ d₂ := csInf_le_csSup hne₂ hc₂.bddBelow hc₂.bddAbove
  have hc₁_mem : c₁ ∈ slicePreimage Ω ν s₁ := hc₁.isClosed.csInf_mem hne₁ hc₁.bddBelow
  have hd₁_mem : d₁ ∈ slicePreimage Ω ν s₁ := hc₁.isClosed.csSup_mem hne₁ hc₁.bddAbove
  have hc₂_mem : c₂ ∈ slicePreimage Ω ν s₂ := hc₂.isClosed.csInf_mem hne₂ hc₂.bddBelow
  have hd₂_mem : d₂ ∈ slicePreimage Ω ν s₂ := hc₂.isClosed.csSup_mem hne₂ hc₂.bddAbove
  set s := a • s₁ + b • s₂
  have hc_mem : a * c₁ + b * c₂ ∈ slicePreimage Ω ν s := by
    change sliceParam ν s (a * c₁ + b * c₂) ∈ Ω
    have hcomb : sliceParam ν s (a * c₁ + b * c₂) =
        a • sliceParam ν s₁ c₁ + b • sliceParam ν s₂ c₂ := by
      rw [sliceParam, sliceParam, sliceParam]
      simp only [s, smul_eq_mul]
      module
    rw [hcomb]
    exact hΩconv hc₁_mem hc₂_mem ha hb hab
  have hd_mem : a * d₁ + b * d₂ ∈ slicePreimage Ω ν s := by
    change sliceParam ν s (a * d₁ + b * d₂) ∈ Ω
    have hcomb : sliceParam ν s (a * d₁ + b * d₂) =
        a • sliceParam ν s₁ d₁ + b • sliceParam ν s₂ d₂ := by
      rw [sliceParam, sliceParam, sliceParam]
      simp only [s, smul_eq_mul]
      module
    rw [hcomb]
    exact hΩconv hd₁_mem hd₂_mem ha hb hab
  have hsub : Set.Icc (a * c₁ + b * c₂) (a * d₁ + b * d₂) ⊆ slicePreimage Ω ν s := by
    have hle : a * c₁ + b * c₂ ≤ a * d₁ + b * d₂ := by gcongr
    rw [← segment_eq_Icc hle]
    exact (convex_slicePreimage hΩconv ν s).segment_subset hc_mem hd_mem
  have hlen₁ : sliceLength Ω ν s₁ = d₁ - c₁ := by
    rw [sliceLength_def, Measure.real, sliceParam_preimage_eq_volume Ω hν s₁, hIcc₁,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd₁)]
  have hlen₂ : sliceLength Ω ν s₂ = d₂ - c₂ := by
    rw [sliceLength_def, Measure.real, sliceParam_preimage_eq_volume Ω hν s₂, hIcc₂,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd₂)]
  have hvol_le : ENNReal.ofReal ((a * d₁ + b * d₂) - (a * c₁ + b * c₂)) ≤
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν⟫ = s}) := by
    rw [sliceParam_preimage_eq_volume Ω hν s, ← Real.volume_Icc]
    exact measure_mono hsub
  have hreal_le :=
    ENNReal.toReal_mono (hausdorffMeasure_slice_lt_top hΩc.isBounded hν s).ne hvol_le
  have hdiff_nonneg : 0 ≤ (a * d₁ + b * d₂) - (a * c₁ + b * c₂) := by
    have hle : a * c₁ + b * c₂ ≤ a * d₁ + b * d₂ := by gcongr
    linarith
  rw [ENNReal.toReal_ofReal hdiff_nonneg, ← Measure.real, ← sliceLength_def] at hreal_le
  rw [hlen₁, hlen₂, smul_eq_mul, smul_eq_mul]
  linarith

private lemma concave_step_mono_up {a b : ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g)
    {x y z : ℝ} (hx : x ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (hxy : x ≤ y) (hyz : y ≤ z)
    (hxz : g x ≤ g z) : g x ≤ g y := by
  have hy_mem : y ∈ segment ℝ x z := by
    rw [segment_eq_Icc (hxy.trans hyz)]
    exact ⟨hxy, hyz⟩
  obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hy_mem
  have hconc := hg.2 hx hz hα hβ hαβ
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  calc
    g x = (α + β) * g x := by rw [hαβ, one_mul]
    _ = α * g x + β * g x := add_mul α β (g x)
    _ ≤ α * g x + β * g z := by gcongr
    _ ≤ g y := hconc

private lemma concave_step_mono_down {a b : ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g)
    {x y z : ℝ} (hx : x ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (hxy : x ≤ y) (hyz : y ≤ z)
    (hzx : g z ≤ g x) : g z ≤ g y := by
  have hy_mem : y ∈ segment ℝ x z := by
    rw [segment_eq_Icc (hxy.trans hyz)]
    exact ⟨hxy, hyz⟩
  obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hy_mem
  have hconc := hg.2 hx hz hα hβ hαβ
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  calc
    g z = (α + β) * g z := by rw [hαβ, one_mul]
    _ = α * g z + β * g z := add_mul α β (g z)
    _ ≤ α * g x + β * g z := by gcongr
    _ ≤ g y := hconc

private lemma monotone_sum_abs_sub_le_of_concaveOn_Icc {a b D : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) (hgb : ∀ s ∈ Set.Icc a b, 0 ≤ g s ∧ g s ≤ D)
    (hD : 0 ≤ D) (hg0 : ∀ s ∉ Set.Icc a b, g s = 0) {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u) :
    ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ≤ 2 * D := by
  have hy_bounds : ∀ i, 0 ≤ g (u i) ∧ g (u i) ≤ D := fun i ↦ by
    by_cases hi : u i ∈ Set.Icc a b
    · exact hgb _ hi
    · rw [hg0 _ hi]
      exact ⟨le_rfl, hD⟩
  let S := (Finset.range (n + 1)).filter fun i ↦ u i ∈ Set.Icc a b
  suffices hpeak : ∃ m ≤ n, (∀ i < m, g (u i) ≤ g (u (i + 1))) ∧
      (∀ i, m ≤ i → i < n → g (u (i + 1)) ≤ g (u i)) by
    obtain ⟨m, hmn, hup, hdown⟩ := hpeak
    have hsplit : ∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| =
        (∑ i ∈ Finset.range m, (g (u (i + 1)) - g (u i))) +
          (-∑ i ∈ Finset.Ico m n, (g (u (i + 1)) - g (u i))) := by
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ |g (u (i + 1)) - g (u i)|) hmn]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact abs_of_nonneg (sub_nonneg.mpr (hup i hi))
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hdown i hi.1 hi.2)), neg_sub]
    rw [hsplit, Finset.sum_range_sub (fun i ↦ g (u i)),
      Finset.sum_Ico_sub (fun i ↦ g (u i)) hmn]
    have h0 := (hy_bounds 0).1
    have hm := (hy_bounds m).2
    have hn := (hy_bounds n).1
    linarith
  by_cases hSne : S.Nonempty
  · obtain ⟨m, hmS, hmmax⟩ := S.exists_max_image (fun i ↦ g (u i)) hSne
    have hm_le : m ≤ n := by
      have hmrange := (Finset.mem_filter.mp hmS).1
      rw [Finset.mem_range, Nat.lt_succ_iff] at hmrange
      exact hmrange
    have hm_mem : u m ∈ Set.Icc a b := (Finset.mem_filter.mp hmS).2
    refine ⟨m, hm_le, fun i hi ↦ ?_, fun i hmi hin ↦ ?_⟩
    · by_cases hi_mem : u i ∈ Set.Icc a b
      · have hi1_mem : u (i + 1) ∈ Set.Icc a b :=
          ⟨hi_mem.1.trans (hu i.le_succ), (hu hi).trans hm_mem.2⟩
        have hile : g (u i) ≤ g (u m) := hmmax i (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hi_mem⟩)
        exact concave_step_mono_up hg hi_mem hm_mem (hu i.le_succ) (hu hi) hile
      · rw [hg0 _ hi_mem]
        exact (hy_bounds (i + 1)).1
    · by_cases hi1_mem : u (i + 1) ∈ Set.Icc a b
      · have hi_mem : u i ∈ Set.Icc a b :=
          ⟨hm_mem.1.trans (hu hmi), (hu i.le_succ).trans hi1_mem.2⟩
        have hile : g (u (i + 1)) ≤ g (u m) := hmmax (i + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hi1_mem⟩)
        exact concave_step_mono_down hg hm_mem hi1_mem (hu hmi) (hu i.le_succ) hile
      · rw [hg0 _ hi1_mem]
        exact (hy_bounds i).1
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine ⟨n, le_rfl, fun i hi ↦ ?_, fun i hni hin ↦ by omega⟩
    have hnot : u i ∉ Set.Icc a b := fun hmem ↦ by
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
      rw [hSne] at this
      exact Finset.notMem_empty i this
    rw [hg0 _ hnot]
    exact (hy_bounds (i + 1)).1

/-- Any nonnegative concave function on `[a, b]` bounded by `D` and vanishing outside `[a, b]` has
total variation at most `2 * D`. -/
theorem eVariationOn_le_of_concaveOn_Icc {a b D : ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g)
    (hgb : ∀ s ∈ Set.Icc a b, 0 ≤ g s ∧ g s ≤ D) (hD : 0 ≤ D) (hg0 : ∀ s ∉ Set.Icc a b, g s = 0) :
    eVariationOn g Set.univ ≤ ENNReal.ofReal (2 * D) := by
  rw [eVariationOn]
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  calc
    ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal |g (u (i + 1)) - g (u i)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, Real.dist_eq, abs_sub_comm]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)|) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * D) :=
        ENNReal.ofReal_le_ofReal (monotone_sum_abs_sub_le_of_concaveOn_Icc hg hgb hD hg0 hu)

private lemma integrable_of_concaveOn_Icc {a b D : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) (hgb : ∀ s ∈ Set.Icc a b, 0 ≤ g s ∧ g s ≤ D)
    (hg0 : ∀ s ∉ Set.Icc a b, g s = 0) :
    Integrable g := by
  have hcont : ContinuousOn g (Set.Ioo a b) := by
    simpa [interior_Icc] using hg.continuousOn_interior
  have hae : g =ᵐ[volume] Set.indicator (Set.Ioo a b) g := by
    have hnull : volume ({a, b} : Set ℝ) = 0 :=
      Set.Finite.measure_zero (by simp : ({a, b} : Set ℝ).Finite) volume
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) hnull
    by_contra hnab
    have hs_mem : s ∈ Set.Icc a b := by
      by_contra hnc
      have h1 : g s = 0 := hg0 s hnc
      have h2 : s ∉ Set.Ioo a b := fun h ↦ hnc (Set.Ioo_subset_Icc_self h)
      simp [Set.mem_ofPred_eq, h1, Set.indicator_of_notMem h2] at hs
    have hs_oo : s ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm fun h ↦ hnab (by simp [h])),
        lt_of_le_of_ne hs_mem.2 fun h ↦ hnab (by simp [h])⟩
    simp [Set.mem_ofPred_eq, Set.indicator_of_mem hs_oo] at hs
  have hint_ind : Integrable (Set.indicator (Set.Ioo a b) g) volume := by
    refine IntegrableOn.integrable_indicator ?_ isOpen_Ioo.measurableSet
    have hlt : volume (Set.Ioo a b) < ⊤ :=
      (measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    have hbd : ∀ s ∈ Set.Ioo a b, ‖g s‖ ≤ D := fun s hs ↦ by
      have hb := hgb s (Set.Ioo_subset_Icc_self hs)
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
    exact IntegrableOn.of_bound hlt (hcont.aestronglyMeasurable isOpen_Ioo.measurableSet) D
      (ae_restrict_of_forall_mem isOpen_Ioo.measurableSet hbd)
  exact hint_ind.congr hae.symm

private lemma sum_abs_diff_le_of_concaveOn_Icc {a b D : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) (hgb : ∀ s ∈ Set.Icc a b, 0 ≤ g s ∧ g s ≤ D)
    (hD : 0 ≤ D) (hg0 : ∀ s ∉ Set.Icc a b, g s = 0) {ε u t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (Q : Finset ℤ) :
    ∑ q ∈ Q, |g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t))| ≤ 2 * D := by
  by_cases hQ : Q = ∅
  · simp [hQ, hD]
  have hQne : 0 < Q.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hQ)
  let emb : Fin Q.card ↪o ℤ := Q.orderEmbOfFin rfl
  let qAt : ℕ → ℤ := fun i ↦
    if hi : i < Q.card then emb ⟨i, hi⟩
    else emb ⟨Q.card - 1, Nat.sub_lt hQne one_pos⟩ + ((i - (Q.card - 1) : ℕ) : ℤ)
  have hqAt_lt : ∀ i (hi : i < Q.card), qAt i = emb ⟨i, hi⟩ := fun i hi ↦ by
    dsimp only [qAt]
    split_ifs
    rfl
  have hqAt_succ : ∀ i : ℕ, qAt i + 1 ≤ qAt (i + 1) := by
    intro i
    dsimp only [qAt]
    split_ifs with h1 h2 h3
    · exact Int.add_one_le_iff.mpr (emb.strictMono (by simp [Fin.lt_def]))
    · have hi_eq : i = Q.card - 1 := by omega
      have hle : emb ⟨i, h1⟩ ≤ emb ⟨Q.card - 1, Nat.sub_lt hQne one_pos⟩ :=
        emb.monotone (by simp [hi_eq])
      omega
    · omega
    · omega
  let w : ℕ → ℝ := fun j ↦
    if j % 2 = 0 then ε * ((qAt (j / 2) : ℝ) + u) else ε * ((qAt (j / 2) : ℝ) + u + t)
  have hw_mono : Monotone w := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · have hsucc : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      dsimp only [w]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc), hdiv]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      linarith [ht.1]
    · have hsucc : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      dsimp only [w]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h), hdiv]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have hq : (qAt (j / 2) : ℝ) + 1 ≤ qAt (j / 2 + 1) := by exact_mod_cast hqAt_succ (j / 2)
      linarith [ht.2]
  have hsum_emb : ∑ q ∈ Q, |g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t))| =
      ∑ i ∈ Finset.range Q.card, |g (w (2 * i)) - g (w (2 * i + 1))| := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ Q rfl]
    rw [Finset.sum_image (fun a _ b _ h ↦ emb.injective h),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ |g (w (2 * i)) - g (w (2 * i + 1))|) Q.card]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h2e : (2 * (x : ℕ)) % 2 = 0 := by omega
    have h2o : (2 * (x : ℕ) + 1) % 2 ≠ 0 := by omega
    have hd2e : (2 * (x : ℕ)) / 2 = (x : ℕ) := by omega
    have hd2o : (2 * (x : ℕ) + 1) / 2 = (x : ℕ) := by omega
    have hw2e : w (2 * (x : ℕ)) = ε * ((emb x : ℝ) + u) := by
      dsimp only [w]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2e h), hd2e, hqAt_lt _ x.isLt]
    have hw2o : w (2 * (x : ℕ) + 1) = ε * ((emb x : ℝ) + u + t) := by
      dsimp only [w]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2o), hd2o, hqAt_lt _ x.isLt]
    rw [hw2e, hw2o]
  rw [hsum_emb]
  have himg_sum : ∑ i ∈ Finset.range Q.card, |g (w (2 * i)) - g (w (2 * i + 1))| =
      ∑ j ∈ (Finset.range Q.card).image (2 * ·), |g (w (j + 1)) - g (w j)| := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_sub_comm]
  rw [himg_sum]
  have hsub : (Finset.range Q.card).image (2 * ·) ⊆ Finset.range (2 * Q.card) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans ?_
  exact monotone_sum_abs_sub_le_of_concaveOn_Icc hg hgb hD hg0 hw_mono

/-- **Riemann-sum error bound for concave compactly supported functions (Section 5,
lines 641–668)**: `|∑ q ∈ Q, g (ε * (q + u)) - ε⁻¹ * ∫ s, g s| ≤ 2 * D`. -/
theorem abs_sum_sub_inv_mul_integral_le_of_concaveOn_Icc {a b D : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) (hgb : ∀ s ∈ Set.Icc a b, 0 ≤ g s ∧ g s ≤ D)
    (hD : 0 ≤ D) (hg0 : ∀ s ∉ Set.Icc a b, g s = 0) {ε u : ℝ} (hε : 0 < ε) (Q : Finset ℤ)
    (hQ : ∀ q : ℤ, q ∉ Q → ∀ t ∈ Set.Icc (0 : ℝ) 1, g (ε * ((q : ℝ) + u + t)) = 0) :
    |∑ q ∈ Q, g (ε * ((q : ℝ) + u)) - ε⁻¹ * ∫ s : ℝ, g s| ≤ 2 * D := by
  have hint_g := integrable_of_concaveOn_Icc hg hgb hg0
  have hint_h := integrable_shifted_scaled hint_g (u := u) hε
  have hqint : ∀ q : ℤ, IntervalIntegrable (fun t : ℝ ↦ g (ε * ((q : ℝ) + u + t))) volume 0 1 :=
    fun q ↦ (by simpa [add_comm, add_left_comm, add_assoc] using
      hint_h.comp_add_right (q : ℝ) :
        Integrable fun t : ℝ ↦ g (ε * ((q : ℝ) + u + t))).intervalIntegrable
  have hint_sum : ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, g (ε * ((q : ℝ) + u + t)) = ε⁻¹ * ∫ s : ℝ, g s :=
    intervalIntegral_sum_shifted_scaled hint_g hε Q hQ
  have hconst_int : ∫ _t in (0 : ℝ)..1, ∑ q ∈ Q, g (ε * ((q : ℝ) + u)) =
      ∑ q ∈ Q, g (ε * ((q : ℝ) + u)) := by simp
  have hsum_fn : (∑ q ∈ Q, fun t : ℝ ↦ g (ε * ((q : ℝ) + u + t))) =
      fun t : ℝ ↦ ∑ q ∈ Q, g (ε * ((q : ℝ) + u + t)) := by ext t; simp
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ q ∈ Q, g (ε * ((q : ℝ) + u + t))) volume 0 1 :=
    hsum_fn ▸ IntervalIntegrable.sum Q fun q _ ↦ hqint q
  have hdiff_fn : (∑ q ∈ Q, fun t : ℝ ↦ g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t))) =
      fun t : ℝ ↦ ∑ q ∈ Q, (g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t))) := by
    ext t; simp
  have hdiff_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ q ∈ Q, (g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t)))) volume 0 1 :=
    hdiff_fn ▸ IntervalIntegrable.sum Q fun q _ ↦
      (intervalIntegrable_const (c := g (ε * ((q : ℝ) + u)))).sub (hqint q)
  have hrew : ∑ q ∈ Q, g (ε * ((q : ℝ) + u)) - ε⁻¹ * ∫ s : ℝ, g s =
      ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, (g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t))) := by
    rw [← hconst_int, ← hint_sum,
      ← intervalIntegral.integral_sub intervalIntegrable_const hsum_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Finset.sum_sub_distrib]
  rw [hrew]
  have habs_int :
      |∫ t in (0 : ℝ)..1, ∑ q ∈ Q, (g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t)))| ≤
        ∫ t in (0 : ℝ)..1, |∑ q ∈ Q, (g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t)))| :=
    intervalIntegral.abs_integral_le_integral_abs (zero_le_one' ℝ)
  have hmono :
      ∫ t in (0 : ℝ)..1, |∑ q ∈ Q, (g (ε * ((q : ℝ) + u)) - g (ε * ((q : ℝ) + u + t)))| ≤
        ∫ _t in (0 : ℝ)..1, 2 * D := by
    refine intervalIntegral.integral_mono_on (zero_le_one' ℝ) hdiff_int.abs
      intervalIntegrable_const fun t ht ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact sum_abs_diff_le_of_concaveOn_Icc hg hgb hD hg0 hε ht Q
  have htwoD : ∫ _t in (0 : ℝ)..1, (2 * D) = 2 * D := by simp
  exact habs_int.trans (hmono.trans_eq htwoD)

/-- **Uniform directional length deviation bound (Section 5, lines 672–681)**: for compact convex
`Ω`, `ε > 0`, `k : Fin n`, and every shift `u : ℝ`,
`|μH[1].real (Ω ∩ shiftedLineFamily n ε u k) - volume.real Ω / ε| ≤ 2 * Metric.diam Ω`. -/
theorem abs_hausdorffMeasure_real_inter_shiftedLineFamily_sub_le
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω) (hΩconv : Convex ℝ Ω) {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) (u : ℝ) (k : Fin n) :
    |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k) -
        volume.real Ω / ε| ≤
      2 * Metric.diam Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · simp
  obtain ⟨M, -, hM⟩ := exists_norm_bound_of_isCompact hΩc
  set u₀ := Int.fract u
  have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := fract_mem_Icc u
  set Q := Finset.Icc ⌊-M / ε - 2⌋ ⌈M / ε⌉
  have hQ_all : ∀ q : ℤ, q ∉ Q → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sliceLength Ω (dirVec n k) (ε * ((q : ℝ) + u₀ + t)) = 0 := by
    intro q hq t ht
    by_contra hne
    have hne_set : (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) |
        ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u₀ + t)}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hne (sliceLength_eq_zero_of_disjoint hemp)
    obtain ⟨x, hxΩ, hxs⟩ := hne_set
    have hle : |ε * ((q : ℝ) + u₀ + t)| ≤ M := by
      rw [← hxs]
      exact (abs_real_inner_le_norm x (dirVec n k)).trans
        (by simpa [norm_dirVec] using hM x hxΩ)
    have h1 : -M ≤ ε * ((q : ℝ) + u₀ + t) := (abs_le.mp hle).1
    have h2 : ε * ((q : ℝ) + u₀ + t) ≤ M := (abs_le.mp hle).2
    have hq1 : -M / ε - 2 ≤ (q : ℝ) := by
      have hdiv : -M / ε ≤ (q : ℝ) + u₀ + t := by
        rw [div_le_iff₀ hε]
        linarith
      linarith [hu₀.2, ht.2]
    have hq2 : (q : ℝ) ≤ M / ε := by
      have hdiv : (q : ℝ) + u₀ + t ≤ M / ε := by
        rw [le_div_iff₀ hε]
        linarith
      linarith [hu₀.1, ht.1]
    have hmem : q ∈ Q := Finset.mem_Icc.mpr
      ⟨Int.cast_le.mp ((Int.floor_le (-M / ε - 2)).trans hq1),
        Int.cast_le.mp (hq2.trans (Int.le_ceil (M / ε)))⟩
    exact hq hmem
  have hsum_Q :
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε u k) =
        ∑ q ∈ Q, sliceLength Ω (dirVec n k) (ε * ((q : ℝ) + u₀)) := by
    rw [← shiftedLineFamily_fract,
      hausdorffMeasure_real_inter_shiftedLineFamily_eq_sum hΩc hM hε hu₀ n k]
    refine Finset.sum_subset ?_ fun q _ hq_not ↦ ?_
    · intro q hq
      rw [lineIndexBound, Finset.mem_Icc] at hq
      rw [Finset.mem_Icc]
      refine ⟨?_, hq.2⟩
      have hfl : ⌊-M / ε - 2⌋ ≤ ⌊-M / ε - 1⌋ := Int.floor_mono (by linarith)
      exact hfl.trans hq.1
    · by_contra hne
      have hne_set : (Ω ∩ {x : EuclideanSpace ℝ (Fin 2) |
          ⟪x, dirVec n k⟫ = ε * ((q : ℝ) + u₀)}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hne (sliceLength_eq_zero_of_disjoint hemp)
      obtain ⟨x, hxΩ, hxs⟩ := hne_set
      have hle : |⟪x, dirVec n k⟫| ≤ M :=
        (abs_real_inner_le_norm x (dirVec n k)).trans (by simpa [norm_dirVec] using hM x hxΩ)
      exact hq_not (mem_lineIndexBound_of_mem hε hu₀ hle hxs)
  rw [hsum_Q, ← integral_sliceLength hΩc (norm_dirVec n k), div_eq_inv_mul]
  exact abs_sum_sub_inv_mul_integral_le_of_concaveOn_Icc
    (sliceLength_concaveOn hΩc hΩconv hΩne (norm_dirVec n k))
    (fun s _ ↦ ⟨sliceLength_nonneg Ω _ s, sliceLength_le_diam hΩc.isBounded (norm_dirVec n k) s⟩)
    Metric.diam_nonneg
    (fun s hs ↦ sliceLength_eq_zero_of_notMem_Icc hΩc hΩconv hΩne hs)
    hε Q hQ_all

/-! ### 4. McDiarmid concentration and Lemma `lem:length` -/

theorem measurable_hausdorffMeasure_real_steinhausSet {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩc : IsCompact Ω) (hΩconv : Convex ℝ Ω) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Measurable fun u : Fin n → ℝ ↦
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) := by
  have heq : (fun u : Fin n → ℝ ↦
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u)) =
      fun u ↦ ∑ k : Fin n,
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u k) k) := by
    ext u
    exact hausdorffMeasure_real_steinhausSet_eq_sum hΩc hΩconv hε u
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦
    (measurable_dirLength hΩc hε k).comp (measurable_pi_apply k)

theorem hasBoundedDifferences_hausdorffMeasure_real_steinhausSet
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩc : IsCompact Ω) (hΩconv : Convex ℝ Ω) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ProbabilityTheory.HasBoundedDifferences
      (fun u : Fin n → ℝ ↦
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u))
      (fun _ : Fin n ↦ 4 * Metric.diam Ω) := by
  rw [ProbabilityTheory.hasBoundedDifferences_iff]
  intro i u u' huu'
  rw [hausdorffMeasure_real_steinhausSet_eq_sum hΩc hΩconv hε u,
    hausdorffMeasure_real_steinhausSet_eq_sum hΩc hΩconv hε u', ← Finset.sum_sub_distrib]
  have hsingle :
      (∑ k : Fin n,
        ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u k) k) -
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (Ω ∩ shiftedLineFamily n ε (u' k) k))) =
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u i) i) -
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (Ω ∩ shiftedLineFamily n ε (u' i) i) := by
    refine Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [huu' k hk, sub_self]
  rw [hsingle]
  have h1 := abs_hausdorffMeasure_real_inter_shiftedLineFamily_sub_le hΩc hΩconv hε (u i) i
  have h2 := abs_hausdorffMeasure_real_inter_shiftedLineFamily_sub_le hΩc hΩconv hε (u' i) i
  calc
    |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u i) i) -
        (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
          (Ω ∩ shiftedLineFamily n ε (u' i) i)|
      = |((μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u i) i) -
            volume.real Ω / ε) -
          ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (Ω ∩ shiftedLineFamily n ε (u' i) i) - volume.real Ω / ε)| := by ring_nf
    _ ≤ |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (Ω ∩ shiftedLineFamily n ε (u i) i) -
            volume.real Ω / ε| +
          |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
            (Ω ∩ shiftedLineFamily n ε (u' i) i) - volume.real Ω / ε| := abs_sub _ _
    _ ≤ 2 * Metric.diam Ω + 2 * Metric.diam Ω := add_le_add h1 h2
    _ = 4 * Metric.diam Ω := by ring

private lemma steinhausSet_tail_le (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩc : IsCompact Ω)
    (hΩconv : Convex ℝ Ω) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {C_R : ℝ} (hCR : Real.exp 1 ≤ C_R) :
    let D := Metric.diam Ω
    let C_L := max 1 (4 * D * Real.sqrt 6)
    let R := C_R * (n : ℝ) / ε
    (uniformShiftMeasure n).real
        {u : Fin n → ℝ | C_L * Real.sqrt ((n : ℝ) * Real.log R) ≤
          |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) -
            (n : ℝ) * volume.real Ω / ε|} ≤
      R ^ (-10 : ℝ) := by
  intro D C_L R
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1_le_inv_eps : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hCR_nonneg : 0 ≤ C_R := (Real.exp_pos 1).le.trans hCR
  have hR_exp : Real.exp 1 ≤ R := by
    calc
      Real.exp 1 ≤ C_R := hCR
      _ ≤ C_R * (n : ℝ) := le_mul_of_one_le_right hCR_nonneg h1_le_n
      _ ≤ C_R * (n : ℝ) * ε⁻¹ := le_mul_of_one_le_right (by positivity) h1_le_inv_eps
      _ = R := (div_eq_mul_inv (C_R * (n : ℝ)) ε).symm
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 1) hR_exp
  have hlogR : 1 ≤ Real.log R := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log R := Real.log_le_log (Real.exp_pos 1) hR_exp
  set s := C_L * Real.sqrt ((n : ℝ) * Real.log R)
  have hs_pos : 0 < s := by
    have hCL : 1 ≤ C_L := le_max_left 1 _
    have hsq : 1 ≤ Real.sqrt ((n : ℝ) * Real.log R) :=
      Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h1_le_n hlogR)
    exact lt_of_lt_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hCL hsq)
  have hm := measurable_hausdorffMeasure_real_steinhausSet hΩc hΩconv n hε
  have hbd := hasBoundedDifferences_hausdorffMeasure_real_steinhausSet hΩc hΩconv n hε
  have hint := integral_hausdorffMeasure_real_steinhausSet hΩc hΩconv hε (n := n)
  rw [← hint, uniformShiftMeasure_def]
  rcases (Metric.diam_nonneg (s := Ω)).eq_or_lt with hD0 | hDpos
  · have hsum0 : (∑ _ : Fin n, (4 * Metric.diam Ω) ^ 2) = 0 := by simp [← hD0]
    rw [hbd.measureReal_abs_sub_integral_ge_eq_zero _ hsum0 hs_pos]
    exact Real.rpow_nonneg hR_pos.le _
  · have htail := hbd.measureReal_abs_sub_integral_ge_le
      (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) hm hs_pos.le
    refine htail.trans ?_
    have hsum_eq : (∑ _ : Fin n, (4 * Metric.diam Ω) ^ 2) = (n : ℝ) * (4 * D) ^ 2 := by
      simp [D]
    rw [hsum_eq]
    have hden_pos : 0 < (n : ℝ) * (4 * D) ^ 2 :=
      mul_pos hn_pos (pow_pos (mul_pos (by norm_num) hDpos) 2)
    have hCL_ge : 4 * D * Real.sqrt 6 ≤ C_L := le_max_right 1 _
    have hs_sq : 6 * (4 * D) ^ 2 * ((n : ℝ) * Real.log R) ≤ s ^ 2 := by
      have h4D_nonneg : 0 ≤ 4 * D * Real.sqrt 6 :=
        mul_nonneg (mul_nonneg (by norm_num) hDpos.le) (Real.sqrt_nonneg 6)
      have hsq_CL : (4 * D * Real.sqrt 6) ^ 2 ≤ C_L ^ 2 := by gcongr
      calc
        6 * (4 * D) ^ 2 * ((n : ℝ) * Real.log R)
          = (4 * D * Real.sqrt 6) ^ 2 * ((n : ℝ) * Real.log R) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
              ring
        _ ≤ C_L ^ 2 * ((n : ℝ) * Real.log R) :=
            mul_le_mul_of_nonneg_right hsq_CL (mul_nonneg hn_pos.le (by linarith))
        _ = s ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le (by linarith))]
    have hexp_le : -2 * s ^ 2 / ((n : ℝ) * (4 * D) ^ 2) ≤ -12 * Real.log R := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_lt_exp one_ne_zero
    have hR_gt2 : (2 : ℝ) < R := lt_of_lt_of_le h2_lt_exp hR_exp
    have h2_le_R2 : (2 : ℝ) ≤ R ^ (2 : ℝ) := by
      have hsq : (4 : ℝ) ≤ R ^ 2 := by nlinarith
      simpa [Real.rpow_two] using (by linarith : (2 : ℝ) ≤ R ^ 2)
    calc
      2 * Real.exp (-2 * s ^ 2 / ((n : ℝ) * (4 * D) ^ 2))
        ≤ 2 * Real.exp (-12 * Real.log R) := by gcongr
      _ = 2 * R ^ (-12 : ℝ) := by
          rw [Real.rpow_def_of_pos hR_pos, mul_comm (Real.log R) (-12 : ℝ)]
      _ ≤ R ^ (2 : ℝ) * R ^ (-12 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_le_R2 (Real.rpow_nonneg hR_pos.le _)
      _ = R ^ (-10 : ℝ) := by
          rw [← Real.rpow_add hR_pos]
          norm_num

/-- **High-probability measurable event for length concentration**: provides `C_L > 0` depending
only on `Ω` such that for any `C_R ≥ exp 1`, `n ≥ 1`, and `0 < ε ≤ 1`, the expected length is
`n * volume.real Ω / ε` and there is a measurable event `E` of probability at least `1 - R^(-10)`
on which `|L_U - n * volume.real Ω / ε| ≤ C_L * sqrt (n * log R)`. -/
theorem length_concentration_event (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩc : IsCompact Ω)
    (hΩconv : Convex ℝ Ω) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (C_R : ℝ), Real.exp 1 ≤ C_R →
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        let R : ℝ := C_R * (n : ℝ) / ε
        (∫ u, (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u)
            ∂(uniformShiftMeasure n) = (n : ℝ) * volume.real Ω / ε) ∧
        ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
          1 - R ^ (-10 : ℝ) ≤ (uniformShiftMeasure n).real E ∧
          ∀ u ∈ E,
            |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) -
                (n : ℝ) * volume.real Ω / ε| ≤
              C_L * Real.sqrt ((n : ℝ) * Real.log R) := by
  refine ⟨max 1 (4 * Metric.diam Ω * Real.sqrt 6),
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun C_R hCR n hn ε hε hε1 ↦ ?_⟩
  dsimp only
  refine ⟨integral_hausdorffMeasure_real_steinhausSet hΩc hΩconv hε, ?_⟩
  let R : ℝ := C_R * (n : ℝ) / ε
  let C_L : ℝ := max 1 (4 * Metric.diam Ω * Real.sqrt 6)
  let s : ℝ := C_L * Real.sqrt ((n : ℝ) * Real.log R)
  let E : Set (Fin n → ℝ) :=
    {u : Fin n → ℝ |
      |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) -
        (n : ℝ) * volume.real Ω / ε| ≤ s}
  have hE_meas : MeasurableSet E :=
    measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_hausdorffMeasure_real_steinhausSet hΩc hΩconv n hε).sub measurable_const))
      measurable_const
  have hcompl_sub : Eᶜ ⊆
      {u : Fin n → ℝ | s ≤
        |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) -
          (n : ℝ) * volume.real Ω / ε|} := fun u hu ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, E] at hu ⊢
    exact hu.le
  have htail : (uniformShiftMeasure n).real Eᶜ ≤ R ^ (-10 : ℝ) :=
    (MeasureTheory.measureReal_mono hcompl_sub).trans
      (steinhausSet_tail_le Ω hΩc hΩconv hn hε hε1 hCR)
  have hE_prob : 1 - R ^ (-10 : ℝ) ≤ (uniformShiftMeasure n).real E := by
    have hc := MeasureTheory.probReal_compl_eq_one_sub (μ := uniformShiftMeasure n) hE_meas
    linarith
  exact ⟨E, hE_meas, hE_prob, fun u hu ↦ hu⟩

/-- **Length concentration (Lemma `lem:length`, Section 5, lines 580–601)**: there exists
`C_L = C_L(Ω) > 0` such that `E[L_U] = n * |Ω| / ε` and for `R = C_R * n / ε` (`C_R ≥ exp 1`,
`n ≥ 1`, `0 < ε ≤ 1`),
`P{|L_U - n * |Ω| / ε| > C_L * sqrt (n * log R)} ≤ R^(-10)`. -/
theorem length_concentration (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩc : IsCompact Ω)
    (hΩconv : Convex ℝ Ω) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (C_R : ℝ), Real.exp 1 ≤ C_R →
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        let R : ℝ := C_R * (n : ℝ) / ε
        (∫ u, (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u)
            ∂(uniformShiftMeasure n) = (n : ℝ) * volume.real Ω / ε) ∧
        (uniformShiftMeasure n).real
            {u : Fin n → ℝ |
              C_L * Real.sqrt ((n : ℝ) * Real.log R) <
                |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) -
                  (n : ℝ) * volume.real Ω / ε|} ≤
          R ^ (-10 : ℝ) := by
  obtain ⟨C_L, hCL, hmain⟩ := length_concentration_event Ω hΩc hΩconv
  refine ⟨C_L, hCL, fun C_R hCR n hn ε hε hε1 ↦ ?_⟩
  obtain ⟨hexp, E, hE_meas, hE_prob, hE_bd⟩ := hmain C_R hCR n hn ε hε hε1
  refine ⟨hexp, ?_⟩
  have hsub :
      {u : Fin n → ℝ |
        C_L * Real.sqrt ((n : ℝ) * Real.log (C_R * (n : ℝ) / ε)) <
          |(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (steinhausSet Ω n ε u) -
            (n : ℝ) * volume.real Ω / ε|} ⊆ Eᶜ := fun u hu ↦ by
    intro huE
    exact not_le_of_gt hu (hE_bd u huE)
  have hc : (uniformShiftMeasure n).real Eᶜ ≤ (C_R * (n : ℝ) / ε) ^ (-10 : ℝ) := by
    rw [MeasureTheory.probReal_compl_eq_one_sub hE_meas]
    linarith
  exact (MeasureTheory.measureReal_mono hsub).trans hc

end Papers.arxiv_2605_10096
