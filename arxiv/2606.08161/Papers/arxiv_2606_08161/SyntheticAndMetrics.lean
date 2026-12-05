module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Huang, Hector R. Rodriguez,
   Dingcheng Yang, Zuochang Ye, Yibo Lin, Wenjian Yu, "AttentionCap: Transformer Based
   Capacitance Matrix Learning Toward Full-Chip Extraction", arXiv:2606.08161 (v1),
   https://arxiv.org/abs/2606.08161v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2606_08161.NormalizedLaplacianLoss

/-!
# Synthetic Cross-Section Generation, Data Augmentation, and Evaluation Metrics

This module formalizes the synthetic cross-section training data generator properties
(Section 3.5, Algorithm 1), the rectangular Manhattan design-rule check (DRC) and horizontal-flip
data augmentation invariance, evaluation metrics and their permutation invariance (Section 4.1),
and the complexity and coverage comparison (Table 1) of *AttentionCap: Transformer Based
Capacitance Matrix Learning Toward Full-Chip Extraction* (`arXiv:2606.08161v1`):

1. **Synthetic Cross-Section Generator Properties (Section 3.5, Algorithm 1)**:
   - Uniform layer-set count $U\{3, 4, 5\}$ on canonical `ProbabilityTheory.uniformOn`
     (Alg. 1 line 1): `layerCountMeasure`, probability measure, singleton probabilities $1/3$,
     support outside $\{3, 4, 5\}$, and expectation $\mathbb{E}[\#\mathrm{LayerSet}] = 4$.
   - Shifted Poisson conductor count $n \sim P(N - 2) + 2$ on canonical
     `ProbabilityTheory.poissonMeasure` (Alg. 1 line 2): `shiftedPoissonMeasure`, almost-sure
     support $n \ge 2$ (`shiftedPoissonMeasure_lt_two_eq_zero`), exact Bochner expectation
     $\mathbb{E}[n] = N$ (`integral_shiftedPoissonMeasure`) and $N = 8$ instantiation
     (`integral_shiftedPoissonMeasure_eight`), variance (`variance_shiftedPoissonMeasure`), and
     PMF series identity (`hasSum_shifted_conductor_count`).
   - Gaussian horizontal placement $x \sim \mathcal{N}(0, (W/6)^2)$ on canonical
     `ProbabilityTheory.gaussianReal` (Alg. 1 line 6): `horizontalCenterMeasure`, zero mean
     (`integral_horizontalCenterMeasure`), variance $(W/6)^2$ (`variance_horizontalCenterMeasure`),
     $3\sigma$ range $= W$ (`three_sigma_window`), and negation symmetry
     (`horizontalCenterMeasure_map_neg`).
   - Window width bound $w_{\max} = W - 2|x|$ (`maxConductorWidth`, Alg. 1 line 7) and horizontal
     interval containment $[x - w/2, x + w/2] \subseteq [-W/2, W/2]$
     (`conductor_mem_window_iff`).
   - Continuous uniform width distribution $U(w_{\min}, w_{\max})$ on canonical
     `TauCeti.Probability.uniformMeasure` (`continuousWidthMeasure`, Alg. 1 line 9) and
     $10\%$/$90\%$ branch probabilities (`continuousWidthBranchProb`, `discreteWidthBranchProb`,
     Alg. 1 line 8).
   - Truncated geometric discrete width distribution $E(w_{\min}, w_{\max})$ on canonical `PMF`
     (`discreteWidthWeight`, `sum_discreteWidthWeight`, `discreteWidthProb`,
     `discreteWidthProb_succ_eq`, `discreteWidthPMF`, `discreteWidthCount`,
     `discreteWidthCount_mul_le_iff`, `discreteWidth_mem_Icc`, Alg. 1 line 11 and line 347) and
     pitch grid rounding (`roundToGrid`, `abs_sub_roundToGrid_le`, `roundToGrid_mem_grid`,
     `roundToGrid_eq_self_of_mem_grid`, Alg. 1 line 12).
2. **Design Rule Check, Horizontal-Flip Invariance, Evaluation Metrics, and Process Coverage**:
   - Rectangular Manhattan cross-section geometry (`MetalLayerSpec`, `conductorHorizInterval`,
     `conductorVertInterval`, `conductorRect`, `IsValidConductorInLayer`,
     `DisjointManhattanRects`, `MinSpacingRule`, `IsValidCrossSection`, Alg. 1 lines 13–14),
     invariance under horizontal-flip augmentation $x_i \mapsto -x_i$ (`horizontalFlip`,
     `horizontalFlip_preserves_validCrossSection`, Section 4.1 line 376), and a 2-conductor
     non-vacuity witness (`sampleTwoConductorLayout_validCrossSection`).
   - Relative capacitance error $e_{ij} = |\hat{C}_{ij} - C_{ij}| / |C_{ij}|$ (`relCapError`),
     single-sample and multi-sample dataset metrics (`errTot`, `ratioTot`, `significantCouplings`,
     `errCp`, `ratioCp`, `datasetErrTot`, `datasetRatioTot`, `datasetErrCp`, `datasetRatioCp`),
     conductor-permutation invariance (`errTot_submatrix`, `errTot_permMatrix_mul`,
     `ratioTot_submatrix`, `ratioTot_permMatrix_mul`, `errCp_submatrix`, `errCp_permMatrix_mul`,
     `ratioCp_submatrix`, `ratioCp_permMatrix_mul`, `datasetMetrics_submatrix`), concrete
     non-vacuity witness (`evaluationMetrics_nonvacuity`), and Table 1 complexity/coverage
     comparison (`table1_extraction_and_coverage_advantage`).

## Main declarations

- `Papers.arxiv_2606_08161.layerCountMeasure`,
  `Papers.arxiv_2606_08161.isProbabilityMeasure_layerCountMeasure`,
  `Papers.arxiv_2606_08161.layerCountMeasure_singleton`,
  `Papers.arxiv_2606_08161.layerCountMeasure_support`,
  `Papers.arxiv_2606_08161.integral_layerCountMeasure`
- `Papers.arxiv_2606_08161.shiftedPoissonMeasure`,
  `Papers.arxiv_2606_08161.shiftedPoissonMeasure_lt_two_eq_zero`,
  `Papers.arxiv_2606_08161.integral_shiftedPoissonMeasure`,
  `Papers.arxiv_2606_08161.integral_shiftedPoissonMeasure_eight`,
  `Papers.arxiv_2606_08161.variance_shiftedPoissonMeasure`,
  `Papers.arxiv_2606_08161.hasSum_shifted_conductor_count`
- `Papers.arxiv_2606_08161.horizontalCenterMeasure`,
  `Papers.arxiv_2606_08161.integral_horizontalCenterMeasure`,
  `Papers.arxiv_2606_08161.variance_horizontalCenterMeasure`,
  `Papers.arxiv_2606_08161.three_sigma_window`,
  `Papers.arxiv_2606_08161.horizontalCenterMeasure_map_neg`
- `Papers.arxiv_2606_08161.maxConductorWidth`,
  `Papers.arxiv_2606_08161.conductor_mem_window_iff`,
  `Papers.arxiv_2606_08161.continuousWidthMeasure`,
  `Papers.arxiv_2606_08161.continuousWidthBranchProb`,
  `Papers.arxiv_2606_08161.discreteWidthBranchProb`,
  `Papers.arxiv_2606_08161.discreteWidthPMF`,
  `Papers.arxiv_2606_08161.discreteWidthProb_succ_eq`,
  `Papers.arxiv_2606_08161.discreteWidthCount_mul_le_iff`,
  `Papers.arxiv_2606_08161.discreteWidth_mem_Icc`,
  `Papers.arxiv_2606_08161.roundToGrid`, `Papers.arxiv_2606_08161.abs_sub_roundToGrid_le`,
  `Papers.arxiv_2606_08161.roundToGrid_mem_grid`,
  `Papers.arxiv_2606_08161.roundToGrid_eq_self_of_mem_grid`
- `Papers.arxiv_2606_08161.MetalLayerSpec`,
  `Papers.arxiv_2606_08161.IsValidConductorInLayer`,
  `Papers.arxiv_2606_08161.DisjointManhattanRects`,
  `Papers.arxiv_2606_08161.MinSpacingRule`,
  `Papers.arxiv_2606_08161.IsValidCrossSection`,
  `Papers.arxiv_2606_08161.horizontalFlip`,
  `Papers.arxiv_2606_08161.horizontalFlip_preserves_validCrossSection`,
  `Papers.arxiv_2606_08161.sampleTwoConductorLayout_validCrossSection`
- `Papers.arxiv_2606_08161.relCapError`, `Papers.arxiv_2606_08161.errTot`,
  `Papers.arxiv_2606_08161.ratioTot`, `Papers.arxiv_2606_08161.errCp`,
  `Papers.arxiv_2606_08161.ratioCp`, `Papers.arxiv_2606_08161.datasetErrTot`,
  `Papers.arxiv_2606_08161.datasetRatioTot`, `Papers.arxiv_2606_08161.datasetErrCp`,
  `Papers.arxiv_2606_08161.datasetRatioCp`,
  `Papers.arxiv_2606_08161.errTot_permMatrix_mul`,
  `Papers.arxiv_2606_08161.ratioTot_permMatrix_mul`,
  `Papers.arxiv_2606_08161.errCp_permMatrix_mul`,
  `Papers.arxiv_2606_08161.ratioCp_permMatrix_mul`,
  `Papers.arxiv_2606_08161.evaluationMetrics_nonvacuity`,
  `Papers.arxiv_2606_08161.table1_extraction_and_coverage_advantage`

## Source correspondence

- Section 3.5, `\label{algo:synthetic}` (`dac26_acm_v2_camera.tex`, lines 312–348):
  `layerCountMeasure`, `shiftedPoissonMeasure`, `shiftedPoissonMeasure_lt_two_eq_zero`,
  `integral_shiftedPoissonMeasure`, `integral_shiftedPoissonMeasure_eight`,
  `variance_shiftedPoissonMeasure`, `hasSum_shifted_conductor_count`,
  `horizontalCenterMeasure`, `integral_horizontalCenterMeasure`,
  `variance_horizontalCenterMeasure`, `three_sigma_window`, `maxConductorWidth`,
  `conductor_mem_window_iff`, `continuousWidthMeasure`, `continuousWidthBranchProb`,
  `discreteWidthBranchProb`, `discreteWidthPMF`, `discreteWidthProb_succ_eq`,
  `discreteWidthCount_mul_le_iff`, `discreteWidth_mem_Icc`, `roundToGrid`,
  `roundToGrid_mem_grid`, `roundToGrid_eq_self_of_mem_grid`, `MetalLayerSpec`,
  `IsValidConductorInLayer`, `DisjointManhattanRects`, `MinSpacingRule`, `IsValidCrossSection`.
- Section 1 & Section 4.1 (`dac26_acm_v2_camera.tex`, lines 97–123, 374–385):
  `horizontalFlip`, `horizontalCenterMeasure_map_neg`,
  `horizontalFlip_preserves_validCrossSection`, `relCapError`, `errTot`, `ratioTot`, `errCp`,
  `ratioCp`, `datasetErrTot`, `datasetRatioTot`, `datasetErrCp`, `datasetRatioCp`,
  `errTot_permMatrix_mul`, `ratioTot_permMatrix_mul`, `errCp_permMatrix_mul`,
  `ratioCp_permMatrix_mul`, `table1_extraction_and_coverage_advantage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08161

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

/-! ### 1. Synthetic Training Data Generation Properties (Section 3.5, Algorithm 1) -/

section SyntheticGeneration

/-- Uniform layer-count distribution $U\{3, 4, 5\}$ on canonical `ProbabilityTheory.uniformOn`
(Algorithm 1, line 1). -/
noncomputable def layerCountMeasure : Measure ℕ :=
  ProbabilityTheory.uniformOn ({3, 4, 5} : Set ℕ)

lemma layerCountMeasure_def :
    layerCountMeasure = ProbabilityTheory.uniformOn ({3, 4, 5} : Set ℕ) := by rfl

/-- `layerCountMeasure` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_layerCountMeasure :
    IsProbabilityMeasure layerCountMeasure := by
  rw [layerCountMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨3, by simp⟩

/-- Each outcome $k \in \{3, 4, 5\}$ has probability $1/3$ under `layerCountMeasure`. -/
theorem layerCountMeasure_singleton (k : ℕ) (hk : k ∈ ({3, 4, 5} : Set ℕ)) :
    layerCountMeasure {k} = 1 / 3 := by
  have hset : ({3, 4, 5} : Set ℕ) = (({3, 4, 5} : Finset ℕ) : Set ℕ) := by
    simp
  have hcard : ({3, 4, 5} : Finset ℕ).card = 3 := by decide
  have hkfin : k ∈ ({3, 4, 5} : Finset ℕ) := by simpa using hk
  rw [layerCountMeasure_def, hset, ← Finset.coe_singleton,
    ProbabilityTheory.uniformOn_apply_finset]
  have hinter : ({3, 4, 5} : Finset ℕ) ∩ {k} = {k} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hkfin)
  rw [hinter, Finset.card_singleton, hcard]
  simp

/-- `layerCountMeasure` assigns probability $0$ to $\{3, 4, 5\}^c$. -/
theorem layerCountMeasure_support :
    layerCountMeasure ({3, 4, 5} : Set ℕ)ᶜ = 0 := by
  rw [layerCountMeasure_def, ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]
  simp

/-- **Algorithm 1 Line 1 Expectation**: sampling the layer count uniformly from $\{3, 4, 5\}$ has
expected number of layers $\mathbb{E}[\#\mathrm{LayerSet}] = 4$. -/
theorem integral_layerCountMeasure :
    ∫ k : ℕ, (k : ℝ) ∂layerCountMeasure = 4 := by
  let s : Finset ℕ := {3, 4, 5}
  have hsum :
      layerCountMeasure =
        ∑ k ∈ s, layerCountMeasure {k} • Measure.dirac k := by
    ext t ht
    conv_lhs => rw [← Measure.sum_smul_dirac layerCountMeasure]
    rw [Measure.sum_apply _ ht]
    have htsum :
        (∑' a : ℕ, (layerCountMeasure {a} • Measure.dirac a) t) =
          ∑ k ∈ s, (layerCountMeasure {k} • Measure.dirac k) t := by
      refine tsum_eq_sum fun a ha ↦ ?_
      have hzero : layerCountMeasure {a} = 0 := by
        rw [layerCountMeasure_def, ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro hx rfl
        exact ha (by simpa [s] using hx)
      simp [hzero]
    rw [htsum]
    change ∑ k ∈ ({3, 4, 5} : Finset ℕ), (layerCountMeasure {k} • Measure.dirac k) t =
      (∑ k ∈ ({3, 4, 5} : Finset ℕ), layerCountMeasure {k} • Measure.dirac k) t
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
  have hfin : ∀ k ∈ s, layerCountMeasure {k} ≠ ⊤ := fun k _ ↦ by
    rw [layerCountMeasure_singleton k (by simpa [s] using ‹k ∈ s›)]
    simp
  calc
    ∫ k : ℕ, (k : ℝ) ∂layerCountMeasure
      = ∫ k : ℕ, (k : ℝ) ∂(∑ k ∈ s, layerCountMeasure {k} • Measure.dirac k) := by
          conv_lhs => rw [hsum]
    _ = ∑ k ∈ s, ∫ x : ℕ, (x : ℝ) ∂(layerCountMeasure {k} • Measure.dirac k) := by
          refine integral_finsetSum_measure fun k hk ↦ ?_
          exact (integrable_dirac (by simp)).smul_measure (hfin k hk)
    _ = ∑ k ∈ s, (layerCountMeasure {k}).toReal * (k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    _ = (1 / 3 : ℝ) * 3 + (1 / 3 : ℝ) * 4 + (1 / 3 : ℝ) * 5 := by
          have h3 : (layerCountMeasure {3}).toReal = 1 / 3 := by
            rw [layerCountMeasure_singleton 3 (by simp)]
            simp
          have h4 : (layerCountMeasure {4}).toReal = 1 / 3 := by
            rw [layerCountMeasure_singleton 4 (by simp)]
            simp
          have h5 : (layerCountMeasure {5}).toReal = 1 / 3 := by
            rw [layerCountMeasure_singleton 5 (by simp)]
            simp
          change ∑ k ∈ ({3, 4, 5} : Finset ℕ), (layerCountMeasure {k}).toReal * (k : ℝ) = _
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
            h3, h4, h5]
          norm_num
    _ = 4 := by ring

/-- Shifted Poisson conductor-count distribution $n \sim P(\lambda) + 2$ built on Mathlib's
canonical `ProbabilityTheory.poissonMeasure` (Algorithm 1, line 2, with $\lambda = N - 2$). -/
noncomputable def shiftedPoissonMeasure (lam : ℝ≥0) : Measure ℕ :=
  (ProbabilityTheory.poissonMeasure lam).map (· + 2)

lemma shiftedPoissonMeasure_def (lam : ℝ≥0) :
    shiftedPoissonMeasure lam = (ProbabilityTheory.poissonMeasure lam).map (· + 2) := by rfl

/-- `shiftedPoissonMeasure lam` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_shiftedPoissonMeasure (lam : ℝ≥0) :
    IsProbabilityMeasure (shiftedPoissonMeasure lam) := by
  rw [shiftedPoissonMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

/-- **Algorithm 1 Line 2 Support Guarantee**: `shiftedPoissonMeasure lam` assigns probability $0$
to $\{n \in \mathbb{N} \mid n < 2\}$, ensuring $n \ge 2$ almost surely. -/
theorem shiftedPoissonMeasure_lt_two_eq_zero (lam : ℝ≥0) :
    shiftedPoissonMeasure lam {k : ℕ | k < 2} = 0 := by
  have hmeas : Measurable (fun k : ℕ ↦ k + 2) := measurable_of_countable _
  rw [shiftedPoissonMeasure_def, Measure.map_apply hmeas (MeasurableSet.of_discrete)]
  have hempty : (fun k : ℕ ↦ k + 2) ⁻¹' {k : ℕ | k < 2} = ∅ := by
    ext k
    simp
  rw [hempty, measure_empty]

/-- **Algorithm 1 Line 2 Expectation Property (Bochner Integral)**: for any target expected
conductor count $N \ge 2$, sampling $n \sim P(N - 2) + 2$ yields exact expectation
$\mathbb{E}[n] = N$. -/
theorem integral_shiftedPoissonMeasure {N : ℝ} (hN : 2 ≤ N) :
    ∫ n : ℕ, (n : ℝ) ∂(shiftedPoissonMeasure (Real.toNNReal (N - 2))) = N := by
  let r : ℝ≥0 := Real.toNNReal (N - 2)
  have hr : (r : ℝ) = N - 2 := Real.coe_toNNReal (N - 2) (sub_nonneg.mpr hN)
  have hmeas : Measurable (fun k : ℕ ↦ k + 2) := measurable_of_countable _
  change ∫ n : ℕ, (n : ℝ) ∂(shiftedPoissonMeasure r) = N
  rw [shiftedPoissonMeasure_def,
    integral_map hmeas.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hint_id : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    have h1 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
    refine h1.summable.congr fun k ↦ ?_
    rw [Nat.descFactorial_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  have hcast : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + (2 : ℝ) := by
    ext k; push_cast; rfl
  rw [hcast, integral_add hint_id (integrable_const (2 : ℝ)),
    TauCeti.Probability.integral_natCast_poissonMeasure r, integral_const, smul_eq_mul,
    Measure.real_def, measure_univ, ENNReal.toReal_one, hr]
  ring

/-- **Algorithm 1 Line 2 Implementation Instantiation ($N = 8$)**: for the paper's implementation
setting $N = 8$ (Section 3.5, line 346), sampling $n \sim P(6) + 2$ yields exact expectation
$\mathbb{E}[n] = 8$. -/
theorem integral_shiftedPoissonMeasure_eight :
    ∫ n : ℕ, (n : ℝ) ∂(shiftedPoissonMeasure (Real.toNNReal (8 - 2))) = 8 :=
  integral_shiftedPoissonMeasure (N := 8) (by norm_num)

/-- **Algorithm 1 Line 2 Variance Property**: shifting by $+2$ preserves the Poisson variance
$\mathrm{Var}(n) = \lambda$ for $n \sim P(\lambda) + 2$. -/
theorem variance_shiftedPoissonMeasure (lam : ℝ≥0) :
    Var[fun n : ℕ ↦ (n : ℝ); shiftedPoissonMeasure lam] = lam := by
  have hmeas : Measurable (fun k : ℕ ↦ k + 2) := measurable_of_countable _
  have hcast :
      (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + (2 : ℝ) := by
    ext k; push_cast; rfl
  rw [shiftedPoissonMeasure_def,
    variance_map (measurable_of_countable _).aemeasurable hmeas.aemeasurable]
  change Var[fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ); poissonMeasure lam] = lam
  rw [hcast, variance_add_const (measurable_of_countable _).aestronglyMeasurable (2 : ℝ),
    TauCeti.Probability.variance_natCast_poissonMeasure lam]

/-- Explicit PMF series form of Algorithm 1 line 2 on Mathlib's `poissonMeasure`:
$\sum_{k=0}^\infty (k + 2)\, P(N - 2)(\{k\}) = N$. -/
theorem hasSum_shifted_conductor_count {N : ℝ} (hN : 2 ≤ N) :
    (∀ k : ℕ, 2 ≤ k + 2) ∧
      HasSum (fun k : ℕ ↦
        ((k + 2 : ℕ) : ℝ) * (poissonMeasure (Real.toNNReal (N - 2))).real {k}) N := by
  let r : ℝ≥0 := Real.toNNReal (N - 2)
  have hr : (r : ℝ) = N - 2 := Real.coe_toNNReal (N - 2) (sub_nonneg.mpr hN)
  refine ⟨fun k ↦ Nat.le_add_left 2 k, ?_⟩
  have h1 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  have h0 := (hasSum_one_poissonMeasure r).mul_right (2 : ℝ)
  have hsum := h1.add h0
  have hval : (r : ℝ) ^ 1 + 1 * 2 = N := by
    rw [pow_one, hr]
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  change ((k + 2 : ℕ) : ℝ) * (poissonMeasure r).real {k} = _
  rw [poissonMeasure_real_singleton, Nat.descFactorial_one]
  push_cast
  ring

/-- Gaussian horizontal conductor-center distribution $\mathcal{N}(0, (W/6)^2)$ built on Mathlib's
canonical `ProbabilityTheory.gaussianReal` (Algorithm 1, line 6). -/
noncomputable def horizontalCenterMeasure (W : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((W / 6) ^ 2))

lemma horizontalCenterMeasure_def (W : ℝ) :
    horizontalCenterMeasure W =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((W / 6) ^ 2)) := by
  rfl

/-- `horizontalCenterMeasure W` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_horizontalCenterMeasure (W : ℝ) :
    IsProbabilityMeasure (horizontalCenterMeasure W) := by
  rw [horizontalCenterMeasure_def]
  infer_instance

/-- **Algorithm 1 Line 6 Mean**: the Gaussian horizontal placement distribution has zero mean
$\mathbb{E}[x] = 0$. -/
theorem integral_horizontalCenterMeasure (W : ℝ) :
    ∫ x : ℝ, x ∂(horizontalCenterMeasure W) = 0 := by
  rw [horizontalCenterMeasure_def, integral_id_gaussianReal]

/-- **Algorithm 1 Line 6 Variance**: the Gaussian horizontal placement distribution has exact
variance $\mathrm{Var}(x) = (W/6)^2$. -/
theorem variance_horizontalCenterMeasure (W : ℝ) :
    Var[id; horizontalCenterMeasure W] = (W / 6) ^ 2 := by
  rw [horizontalCenterMeasure_def, variance_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]

/-- **Algorithm 1 Line 6 ($3\sigma$ Range)**: with standard deviation $\sigma = W / 6$, the
half-width $3\sigma$ equals $W / 2$ and the symmetric $3\sigma$ interval $[-3\sigma, 3\sigma]$
has total width $W$. -/
theorem three_sigma_window (W : ℝ) :
    3 * (W / 6) = W / 2 ∧ 3 * (W / 6) - -(3 * (W / 6)) = W := by
  constructor <;> ring

/-- **Horizontal-Flip Distribution Invariance**: the centered Gaussian placement distribution
$\mathcal{N}(0, (W/6)^2)$ is invariant under horizontal reflection $x \mapsto -x$
(Section 4.1, line 376). -/
theorem horizontalCenterMeasure_map_neg (W : ℝ) :
    (horizontalCenterMeasure W).map (fun x ↦ -x) = horizontalCenterMeasure W := by
  rw [horizontalCenterMeasure_def, gaussianReal_map_neg, neg_zero]

/-- Maximum conductor width $w_{\max} = W - 2|x|$ at horizontal center coordinate $x$ within
extraction window of width $W$ (Algorithm 1, line 7). -/
def maxConductorWidth (W x : ℝ) : ℝ :=
  W - 2 * |x|

lemma maxConductorWidth_def (W x : ℝ) :
    maxConductorWidth W x = W - 2 * |x| := by rfl

/-- A conductor centered at $x$ of width $w$ lies entirely within the extraction window
$[-W/2, W/2]$ if and only if $w \le w_{\max} = W - 2|x|$. -/
theorem conductor_mem_window_iff (W x w : ℝ) :
    (-W / 2 ≤ x - w / 2 ∧ x + w / 2 ≤ W / 2) ↔ w ≤ maxConductorWidth W x := by
  rw [maxConductorWidth_def]
  have habs : |x| ≤ (W - w) / 2 ↔ -(W - w) / 2 ≤ x ∧ x ≤ (W - w) / 2 := by
    rw [neg_div]
    exact abs_le
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : |x| ≤ (W - w) / 2 := habs.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro hw
    have h3 : |x| ≤ (W - w) / 2 := by linarith
    obtain ⟨h1, h2⟩ := habs.mp h3
    exact ⟨by linarith, by linarith⟩

/-- Continuous uniform width distribution $U(w_{\min}, w_{\max})$ on canonical
`TauCeti.Probability.uniformMeasure` (Algorithm 1, line 9). -/
noncomputable def continuousWidthMeasure (wMin wMax : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure wMin wMax

lemma continuousWidthMeasure_def (wMin wMax : ℝ) :
    continuousWidthMeasure wMin wMax = TauCeti.Probability.uniformMeasure wMin wMax := by rfl

/-- When $w_{\min} < w_{\max}$, `continuousWidthMeasure wMin wMax` is a probability measure. -/
theorem isProbabilityMeasure_continuousWidthMeasure {wMin wMax : ℝ} (hw : wMin < wMax) :
    IsProbabilityMeasure (continuousWidthMeasure wMin wMax) := by
  rw [continuousWidthMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure hw

/-- Samples from `continuousWidthMeasure wMin wMax` lie in $[w_{\min}, w_{\max}]$ almost
surely. -/
theorem ae_mem_Icc_continuousWidthMeasure {wMin wMax : ℝ} :
    ∀ᵐ w ∂(continuousWidthMeasure wMin wMax), w ∈ Set.Icc wMin wMax := by
  rw [continuousWidthMeasure_def]
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with w hw
  exact Set.Ioc_subset_Icc_self hw

/-- **Algorithm 1 Line 9 Mean Width**: the continuous uniform width distribution
$U(w_{\min}, w_{\max})$ has expected width $\mathbb{E}[w] = (w_{\min} + w_{\max}) / 2$. -/
theorem integral_continuousWidthMeasure {wMin wMax : ℝ} (hw : wMin < wMax) :
    ∫ w : ℝ, w ∂(continuousWidthMeasure wMin wMax) = (wMin + wMax) / 2 := by
  rw [continuousWidthMeasure_def]
  exact TauCeti.Probability.integral_id_uniformMeasure hw

/-- **Algorithm 1 Line 8 Continuous-Branch Probability**: selecting the continuous width branch
when $U(0, 1) < 0.1$ has probability $0.1 = 10\%$. -/
theorem continuousWidthBranchProb :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iio (0.1 : ℝ)) = ENNReal.ofReal 0.1 := by
  rw [TauCeti.Probability.uniformMeasure_Iio (zero_lt_one) (by norm_num)]
  norm_num

/-- **Algorithm 1 Line 8 Discrete-Branch Probability**: selecting the discrete width branch when
$U(0, 1) \ge 0.1$ has complementary probability $0.9 = 90\%$. -/
theorem discreteWidthBranchProb :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Ici (0.1 : ℝ)) = ENNReal.ofReal 0.9 := by
  rw [TauCeti.Probability.uniformMeasure_Ici (zero_lt_one) (by norm_num)]
  norm_num

/-- Unnormalized weight $(0.75)^{i+1} = (3/4)^{i+1}$ of the discrete width distribution
$E(w_{\min}, w_{\max})$ (Algorithm 1 line 11 and Section 3.5 line 347). -/
noncomputable def discreteWidthWeight (i : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ (i + 1)

lemma discreteWidthWeight_def (i : ℕ) :
    discreteWidthWeight i = (3 / 4 : ℝ) ^ (i + 1) := by rfl

/-- Closed-form geometric sum of the first $K$ discrete width weights:
$\sum_{i=0}^{K-1} (3/4)^{i+1} = 3 (1 - (3/4)^K)$. -/
theorem sum_discreteWidthWeight (K : ℕ) :
    ∑ i ∈ Finset.range K, discreteWidthWeight i = 3 * (1 - (3 / 4 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, discreteWidthWeight_def, pow_succ]
    ring

/-- For $K > 0$, the normalizing sum of discrete width weights is strictly positive. -/
theorem sum_discreteWidthWeight_pos {K : ℕ} (hK : 0 < K) :
    0 < ∑ i ∈ Finset.range K, discreteWidthWeight i := by
  rw [sum_discreteWidthWeight]
  have hpow : (3 / 4 : ℝ) ^ K < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hK.ne'
  linarith

/-- Real-valued probability mass of the truncated exponential-like discrete width distribution
$E(w_{\min}, w_{\max})$ over $K$ grid multiples of $w_{\min}$. -/
noncomputable def discreteWidthProb (K : ℕ) (i : Fin K) : ℝ :=
  discreteWidthWeight i.1 / ∑ j ∈ Finset.range K, discreteWidthWeight j

lemma discreteWidthProb_def (K : ℕ) (i : Fin K) :
    discreteWidthProb K i =
      discreteWidthWeight i.1 / ∑ j ∈ Finset.range K, discreteWidthWeight j := by rfl

/-- Every probability mass of `discreteWidthProb K` is strictly positive. -/
theorem discreteWidthProb_pos {K : ℕ} (i : Fin K) :
    0 < discreteWidthProb K i := by
  have hK : 0 < K := Nat.pos_of_ne_zero (Fin.pos i).ne'
  rw [discreteWidthProb_def]
  exact div_pos (pow_pos (by norm_num) _) (sum_discreteWidthWeight_pos hK)

/-- **Geometric Ratio of Discrete Width Probabilities** (Section 3.5, line 347): consecutive
masses satisfy $P(w = (i + 2)w_{\min}) = 0.75\, P(w = (i + 1)w_{\min})$. -/
theorem discreteWidthProb_succ_eq {K : ℕ} {i : ℕ} (hi : i + 1 < K) :
    discreteWidthProb K ⟨i + 1, hi⟩ =
      (3 / 4 : ℝ) * discreteWidthProb K ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  simp only [discreteWidthProb_def, discreteWidthWeight_def, pow_succ']
  ring

/-- For $K > 0$, `discreteWidthProb K` sums to $1$ over `Fin K`. -/
@[simp, grind =]
theorem sum_discreteWidthProb_eq_one {K : ℕ} (hK : 0 < K) :
    ∑ i : Fin K, discreteWidthProb K i = 1 := by
  simp only [discreteWidthProb_def, ← Finset.sum_div, Fin.sum_univ_eq_sum_range]
  exact div_self (sum_discreteWidthWeight_pos hK).ne'

/-- Canonical Mathlib `PMF` for the truncated discrete width distribution
$E(w_{\min}, w_{\max})$ over $K > 0$ multiples of $w_{\min}$. -/
noncomputable def discreteWidthPMF {K : ℕ} (hK : 0 < K) : PMF (Fin K) :=
  PMF.ofFintype (fun i : Fin K ↦ ENNReal.ofReal (discreteWidthProb K i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (discreteWidthProb_pos i).le),
      sum_discreteWidthProb_eq_one hK, ENNReal.ofReal_one]

@[simp]
lemma discreteWidthPMF_apply {K : ℕ} (hK : 0 < K) (i : Fin K) :
    discreteWidthPMF hK i = ENNReal.ofReal (discreteWidthProb K i) := by
  rw [discreteWidthPMF, PMF.ofFintype_apply]

/-- Number of valid discrete width multiples $K = \lfloor w_{\max} / w_{\min} \rfloor$ in
$[w_{\min}, w_{\max}]$ (Section 3.5, line 347). -/
noncomputable def discreteWidthCount (wMin wMax : ℝ) : ℕ :=
  Nat.floor (wMax / wMin)

/-- **Exact Truncation Equivalence** (Section 3.5, line 347): for $w_{\min} > 0$, a grid width
$(k + 1) w_{\min}$ lies below $w_{\max}$ if and only if
$k < \lfloor w_{\max} / w_{\min} \rfloor$. -/
theorem discreteWidthCount_mul_le_iff {wMin wMax : ℝ} (hwMin : 0 < wMin) {k : ℕ} :
    ((k + 1 : ℕ) : ℝ) * wMin ≤ wMax ↔ k < discreteWidthCount wMin wMax := by
  rw [discreteWidthCount, ← le_div_iff₀ hwMin]
  constructor
  · intro h
    have hnonneg : 0 ≤ wMax / wMin :=
      le_trans (by positivity) h
    exact Nat.lt_of_succ_le ((Nat.le_floor_iff hnonneg).mpr h)
  · intro hk
    have hk' : k + 1 ≤ Nat.floor (wMax / wMin) := Nat.succ_le_of_lt hk
    have hnonneg : 0 ≤ wMax / wMin := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at hk'
      omega
    exact (Nat.le_floor_iff hnonneg).mp hk'

/-- For $0 < w_{\min} \le w_{\max}$, the truncation count $K = \lfloor w_{\max} / w_{\min} \rfloor$
is positive and every grid multiple $w = (i + 1) w_{\min}$ ($i \in \mathrm{Fin}\,K$) lies in
$[w_{\min}, w_{\max}]$. -/
theorem discreteWidth_mem_Icc {wMin wMax : ℝ} (hwMin : 0 < wMin) (hle : wMin ≤ wMax) :
    0 < discreteWidthCount wMin wMax ∧
      ∀ i : Fin (discreteWidthCount wMin wMax),
        wMin ≤ ((i.1 + 1 : ℕ) : ℝ) * wMin ∧ ((i.1 + 1 : ℕ) : ℝ) * wMin ≤ wMax := by
  have h1 : (1 : ℝ) ≤ wMax / wMin := (one_le_div hwMin).mpr hle
  have hK : 0 < discreteWidthCount wMin wMax := Nat.floor_pos.mpr h1
  refine ⟨hK, fun i ↦ ⟨?_, ?_⟩⟩
  · have hi : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.1
    nlinarith
  · exact (discreteWidthCount_mul_le_iff hwMin).mpr i.2

/-- Grid rounding operator $x \mapsto \mathrm{round}(x / g) \cdot g$ onto pitch multiples
$i(w_{\min} + s_{\min})$ (Algorithm 1, line 12). -/
noncomputable def roundToGrid (pitch x : ℝ) : ℝ :=
  (round (x / pitch) : ℝ) * pitch

lemma roundToGrid_def (pitch x : ℝ) :
    roundToGrid pitch x = (round (x / pitch) : ℝ) * pitch := by rfl

/-- `roundToGrid pitch x` always lies on the integer pitch lattice $\mathbb{Z} \cdot g$. -/
theorem roundToGrid_mem_grid (pitch x : ℝ) :
    ∃ i : ℤ, roundToGrid pitch x = (i : ℝ) * pitch :=
  ⟨round (x / pitch), by rw [roundToGrid_def]⟩

/-- Every grid point $i \cdot g$ is fixed by `roundToGrid pitch` whenever $g > 0$. -/
theorem roundToGrid_eq_self_of_mem_grid {pitch : ℝ} (hp : 0 < pitch) (i : ℤ) :
    roundToGrid pitch ((i : ℝ) * pitch) = (i : ℝ) * pitch := by
  rw [roundToGrid_def, mul_div_cancel_right₀ _ hp.ne', round_intCast]

/-- For any positive grid pitch $g > 0$, `roundToGrid g x` lies within distance $g / 2$ of $x$. -/
theorem abs_sub_roundToGrid_le {pitch : ℝ} (hp : 0 < pitch) (x : ℝ) :
    |x - roundToGrid pitch x| ≤ pitch / 2 := by
  rw [roundToGrid_def]
  have hfac :
      x - (round (x / pitch) : ℝ) * pitch = (x / pitch - (round (x / pitch) : ℝ)) * pitch := by
    field_simp [hp.ne']
  rw [hfac, abs_mul, abs_of_pos hp]
  have hbd : |x / pitch - (round (x / pitch) : ℝ)| ≤ 1 / 2 := abs_sub_round (x / pitch)
  nlinarith

end SyntheticGeneration

/-! ### 2. Design Rule Check, Horizontal-Flip Augmentation, Evaluation Metrics, and Coverage -/

section EvaluationAndCoverage

variable {n : Type*}

/-- Metal-layer specification $(y, h, w_{\min}, s_{\min})$ for a process technology layer in a
2D cross-section (Algorithm 1, line 5). -/
@[ext]
structure MetalLayerSpec where
  /-- Vertical center coordinate $y$ of the metal layer. -/
  y : ℝ
  /-- Layer thickness (conductor height) $h$. -/
  height : ℝ
  /-- Minimum conductor width $w_{\min}$. -/
  minWidth : ℝ
  /-- Minimum horizontal spacing $s_{\min}$. -/
  minSpacing : ℝ

/-- Horizontal span $[x - w/2, x + w/2]$ of a rectangular Manhattan conductor row. -/
noncomputable def conductorHorizInterval (x w : ℝ) : Set ℝ :=
  Set.Icc (x - w / 2) (x + w / 2)

/-- Vertical span $[y - h/2, y + h/2]$ of a rectangular Manhattan conductor row. -/
noncomputable def conductorVertInterval (y h : ℝ) : Set ℝ :=
  Set.Icc (y - h / 2) (y + h / 2)

/-- Rectangular Manhattan conductor region $[x - w/2, x + w/2] \times [y - h/2, y + h/2]$
represented by a row $(x, y, w, h) \in \mathbb{R}^4$ (Section 3.1, line 218). -/
noncomputable def conductorRect (x y w h : ℝ) : Set (ℝ × ℝ) :=
  conductorHorizInterval x w ×ˢ conductorVertInterval y h

/-- A single conductor row $(x, y, w, h)$ satisfies the metal-layer geometry and extraction-window
bounds of layer `spec` inside $[-W/2, W/2]$. -/
def IsValidConductorInLayer (W : ℝ) (spec : MetalLayerSpec) (x y w h : ℝ) : Prop :=
  y = spec.y ∧ h = spec.height ∧ spec.minWidth ≤ w ∧
    -W / 2 ≤ x - w / 2 ∧ x + w / 2 ≤ W / 2

/-- Pairwise rectangular Manhattan disjointness (either horizontally disjoint or vertically
disjoint). -/
def DisjointManhattanRects (x₁ y₁ w₁ h₁ x₂ y₂ w₂ h₂ : ℝ) : Prop :=
  Disjoint (conductorRect x₁ y₁ w₁ h₁) (conductorRect x₂ y₂ w₂ h₂)

/-- Minimum horizontal spacing rule between two conductors on vertically overlapping layers:
if their vertical intervals intersect, their horizontal gap must be at least
$\max(s_{\min,1}, s_{\min,2})$. -/
def MinSpacingRule (spec₁ spec₂ : MetalLayerSpec) (x₁ y₁ w₁ h₁ x₂ y₂ w₂ h₂ : ℝ) : Prop :=
  (conductorVertInterval y₁ h₁ ∩ conductorVertInterval y₂ h₂).Nonempty →
    max spec₁.minSpacing spec₂.minSpacing ≤
      max ((x₁ - w₁ / 2) - (x₂ + w₂ / 2)) ((x₂ - w₂ / 2) - (x₁ + w₁ / 2))

/-- **Algorithm 1 Lines 13–14 Design Rule Check (`DesignRuleCheck`)**: every conductor in
$\bm{\mathcal{S}} \in \mathbb{R}^{n \times 4}$ lies on a selected layer of `layers`, satisfies
the minimum width and window containment bounds, and every distinct pair of conductors satisfies
rectangular disjointness and the minimum horizontal spacing rule. -/
def IsValidCrossSection (W : ℝ) (layers : Finset MetalLayerSpec) (S : Matrix n (Fin 4) ℝ) :
    Prop :=
  ∃ layerOf : n → MetalLayerSpec,
    (∀ i : n, layerOf i ∈ layers ∧
      IsValidConductorInLayer W (layerOf i) (S i 0) (S i 1) (S i 2) (S i 3)) ∧
    (∀ i j : n, i ≠ j →
      DisjointManhattanRects (S i 0) (S i 1) (S i 2) (S i 3)
        (S j 0) (S j 1) (S j 2) (S j 3) ∧
      MinSpacingRule (layerOf i) (layerOf j) (S i 0) (S i 1) (S i 2) (S i 3)
        (S j 0) (S j 1) (S j 2) (S j 3))

/-- Horizontal-flip training data augmentation $x_i \mapsto -x_i$ on conductor sequence
$\bm{\mathcal{S}} = [(x_i, y_i, w_i, h_i)]_{i=1}^n \in \mathbb{R}^{n \times 4}$
(Section 4.1, line 376). -/
def horizontalFlip (S : Matrix n (Fin 4) ℝ) : Matrix n (Fin 4) ℝ :=
  Matrix.of fun i c ↦ if c = 0 then -S i 0 else S i c

lemma horizontalFlip_def (S : Matrix n (Fin 4) ℝ) :
    horizontalFlip S = Matrix.of fun i c ↦ if c = 0 then -S i 0 else S i c := by rfl

/-- Horizontal-flip augmentation is an involution. -/
@[simp]
theorem horizontalFlip_involutive (S : Matrix n (Fin 4) ℝ) :
    horizontalFlip (horizontalFlip S) = S := by
  ext i c
  by_cases hc : c = 0
  · subst hc
    simp [horizontalFlip_def]
  · simp [horizontalFlip_def, hc]

/-- Horizontal-flip augmentation commutes with conductor permutations. -/
theorem horizontalFlip_submatrix (π : Equiv.Perm n) (S : Matrix n (Fin 4) ℝ) :
    horizontalFlip (S.submatrix π id) = (horizontalFlip S).submatrix π id := by
  ext i c
  by_cases hc : c = 0 <;> simp [horizontalFlip_def, hc]

/-- Horizontal-flip augmentation preserves pairwise horizontal center distances
$|(-x_i) - (-x_j)| = |x_i - x_j|$ and window width bounds $w_{\max}(-x_i) = w_{\max}(x_i)$. -/
theorem horizontalFlip_preserves_distance_and_window (W : ℝ) (S : Matrix n (Fin 4) ℝ)
    (i j : n) :
    |horizontalFlip S i 0 - horizontalFlip S j 0| = |S i 0 - S j 0| ∧
      maxConductorWidth W (horizontalFlip S i 0) = maxConductorWidth W (S i 0) := by
  simp only [horizontalFlip_def, of_apply, ↓reduceIte, maxConductorWidth_def, abs_neg]
  refine ⟨?_, trivial⟩
  rw [← abs_neg (S i 0 - S j 0)]
  ring_nf

private lemma horizontalFlip_coord (S : Matrix n (Fin 4) ℝ) (i : n) :
    horizontalFlip S i 0 = -S i 0 ∧
      horizontalFlip S i 1 = S i 1 ∧
      horizontalFlip S i 2 = S i 2 ∧
      horizontalFlip S i 3 = S i 3 := by
  simp [horizontalFlip_def]

/-- **Section 4.1 Design-Rule Invariance Under Horizontal Flip**: reflecting every conductor center
$x_i \mapsto -x_i$ preserves `IsValidCrossSection W layers S`. -/
theorem horizontalFlip_preserves_validCrossSection {W : ℝ} {layers : Finset MetalLayerSpec}
    {S : Matrix n (Fin 4) ℝ} (hS : IsValidCrossSection W layers S) :
    IsValidCrossSection W layers (horizontalFlip S) := by
  rcases hS with ⟨layerOf, hlay, hpair⟩
  refine ⟨layerOf, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases hlay i with ⟨hmem, hy, hh, hminW, hwL, hwR⟩
    rcases horizontalFlip_coord S i with ⟨hx, hy', hw', hh'⟩
    refine ⟨hmem, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hy'] using hy
    · simpa [hh'] using hh
    · simpa [hw'] using hminW
    · rw [hx, hw']
      linarith
    · rw [hx, hw']
      linarith
  · rcases hpair i j hij with ⟨hdisj, hspace⟩
    rcases horizontalFlip_coord S i with ⟨hxi, hyi, hwi, hhi⟩
    rcases horizontalFlip_coord S j with ⟨hxj, hyj, hwj, hhj⟩
    refine ⟨?_, ?_⟩
    · rw [DisjointManhattanRects, hxi, hyi, hwi, hhi, hxj, hyj, hwj, hhj]
      rw [Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨hu1, hv1⟩ ⟨hu2, hv2⟩
      have hneg1 : (-u, v) ∈ conductorRect (S i 0) (S i 1) (S i 2) (S i 3) := by
        refine ⟨⟨?_, ?_⟩, hv1⟩
        · exact by linarith [hu1.1, hu1.2]
        · exact by linarith [hu1.1, hu1.2]
      have hneg2 : (-u, v) ∈ conductorRect (S j 0) (S j 1) (S j 2) (S j 3) := by
        refine ⟨⟨?_, ?_⟩, hv2⟩
        · exact by linarith [hu2.1, hu2.2]
        · exact by linarith [hu2.1, hu2.2]
      exact Set.disjoint_left.mp hdisj hneg1 hneg2
    · intro hinter
      rw [hyi, hhi, hyj, hhj] at hinter
      have hgap := hspace hinter
      rw [hxi, hwi, hxj, hwj]
      have heq :
          max ((-S i 0 - S i 2 / 2) - (-S j 0 + S j 2 / 2))
            ((-S j 0 - S j 2 / 2) - (-S i 0 + S i 2 / 2)) =
          max ((S i 0 - S i 2 / 2) - (S j 0 + S j 2 / 2))
            ((S j 0 - S j 2 / 2) - (S i 0 + S i 2 / 2)) := by
        rw [max_comm]
        congr 1 <;> ring
      simpa [heq] using hgap

/-- Sample 65nm-style metal layer specification for non-vacuity verification of
`IsValidCrossSection` ($W = 10.7$, $w_{\min} = 0.1$, $s_{\min} = 0.1$). -/
def sampleMetalLayer : MetalLayerSpec where
  y := 1.0
  height := 0.2
  minWidth := 0.1
  minSpacing := 0.1

/-- Explicit 2-conductor valid cross-section inside the $W = 10.7$ extraction window on
`sampleMetalLayer`: conductor 0 at $(-1.0, 1.0, 0.2, 0.2)$ and conductor 1 at $(1.0, 1.0, 0.4,
  0.2)$. -/
def sampleTwoConductorLayout : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i c ↦
    match i.1, c.1 with
    | 0, 0 => -1.0
    | 0, 1 => 1.0
    | 0, 2 => 0.2
    | 0, 3 => 0.2
    | 1, 0 => 1.0
    | 1, 1 => 1.0
    | 1, 2 => 0.4
    | 1, 3 => 0.2
    | _, _ => 0

/-- **Non-Vacuity Witness for Design Rule Check and Horizontal Flip**: `sampleTwoConductorLayout`
satisfies `IsValidCrossSection` (and thus `horizontalFlip sampleTwoConductorLayout` does as
well). -/
theorem sampleTwoConductorLayout_validCrossSection :
    IsValidCrossSection 10.7 ({sampleMetalLayer} : Finset MetalLayerSpec) sampleTwoConductorLayout ∧
      IsValidCrossSection 10.7 ({sampleMetalLayer} : Finset MetalLayerSpec)
        (horizontalFlip sampleTwoConductorLayout) := by
  have hvalid :
      IsValidCrossSection 10.7 ({sampleMetalLayer} : Finset MetalLayerSpec)
        sampleTwoConductorLayout := by
    refine ⟨fun _ ↦ sampleMetalLayer, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · refine ⟨Finset.mem_singleton_self _, ?_⟩
        simp only [IsValidConductorInLayer, sampleMetalLayer, sampleTwoConductorLayout, of_apply]
        norm_num
      · refine ⟨Finset.mem_singleton_self _, ?_⟩
        simp only [IsValidConductorInLayer, sampleMetalLayer, sampleTwoConductorLayout, of_apply]
        norm_num
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · refine ⟨?_, fun _ ↦ ?_⟩
        · rw [DisjointManhattanRects, Set.disjoint_left]
          rintro ⟨u, v⟩ ⟨⟨_, huR⟩, _⟩ ⟨⟨huL, _⟩, _⟩
          have h1 : sampleTwoConductorLayout 0 0 = -1.0 := rfl
          have h2 : sampleTwoConductorLayout 0 2 = 0.2 := rfl
          have h3 : sampleTwoConductorLayout 1 0 = 1.0 := rfl
          have h4 : sampleTwoConductorLayout 1 2 = 0.4 := rfl
          change u ≤ sampleTwoConductorLayout 0 0 + sampleTwoConductorLayout 0 2 / 2 at huR
          change sampleTwoConductorLayout 1 0 - sampleTwoConductorLayout 1 2 / 2 ≤ u at huL
          linarith
        · simp only [sampleMetalLayer, sampleTwoConductorLayout, of_apply]
          norm_num
      · refine ⟨?_, fun _ ↦ ?_⟩
        · rw [DisjointManhattanRects, Set.disjoint_left]
          rintro ⟨u, v⟩ ⟨⟨huL, _⟩, _⟩ ⟨⟨_, huR⟩, _⟩
          have h1 : sampleTwoConductorLayout 0 0 = -1.0 := rfl
          have h2 : sampleTwoConductorLayout 0 2 = 0.2 := rfl
          have h3 : sampleTwoConductorLayout 1 0 = 1.0 := rfl
          have h4 : sampleTwoConductorLayout 1 2 = 0.4 := rfl
          change u ≤ sampleTwoConductorLayout 0 0 + sampleTwoConductorLayout 0 2 / 2 at huR
          change sampleTwoConductorLayout 1 0 - sampleTwoConductorLayout 1 2 / 2 ≤ u at huL
          linarith
        · simp only [sampleMetalLayer, sampleTwoConductorLayout, of_apply]
          norm_num
      · exact absurd rfl hij
  exact ⟨hvalid, horizontalFlip_preserves_validCrossSection hvalid⟩

/-- Relative capacitance error $e_{ij} = \frac{|\hat{C}_{ij} - C_{ij}|}{|C_{ij}|}$ for ground-truth
matrix $\mathbf{C}$ and predicted matrix $\hat{\mathbf{C}}$ (Section 4.1, line 382). -/
noncomputable def relCapError (C Chat : Matrix n n ℝ) (i j : n) : ℝ :=
  |Chat i j - C i j| / |C i j|

lemma relCapError_def (C Chat : Matrix n n ℝ) (i j : n) :
    relCapError C Chat i j = |Chat i j - C i j| / |C i j| := by rfl

/-- Pointwise relative capacitance error is always non-negative. -/
theorem relCapError_nonneg (C Chat : Matrix n n ℝ) (i j : n) :
    0 ≤ relCapError C Chat i j :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

@[simp]
theorem relCapError_self (C : Matrix n n ℝ) (i j : n) :
    relCapError C C i j = 0 := by
  simp [relCapError_def]

/-- When $C_{ij} \ne 0$, relative error $e_{ij}$ vanishes if and only if $\hat{C}_{ij} = C_{ij}$. -/
theorem relCapError_eq_zero_iff {C Chat : Matrix n n ℝ} {i j : n} (hC : C i j ≠ 0) :
    relCapError C Chat i j = 0 ↔ Chat i j = C i j := by
  rw [relCapError_def, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hC, Or.inl⟩

/-- Mean relative total-capacitance error $\mathrm{Err}_{\text{tot}} =
\frac{1}{n}\sum_{i=1}^n e_{ii}$ on a single cross-section (Section 4.1, line 383). -/
noncomputable def errTot [Fintype n] (C Chat : Matrix n n ℝ) : ℝ :=
  (∑ i : n, relCapError C Chat i i) / (Fintype.card n : ℝ)

/-- High-error rate $\mathrm{Ratio}_{\text{tot}}$ ($> 5\% = 0.05$) of total-capacitance relative
errors $e_{ii}$ on a single cross-section (Section 4.1, line 383). -/
noncomputable def ratioTot [Fintype n] (C Chat : Matrix n n ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : n ↦ (0.05 : ℝ) < relCapError C Chat i i).card : ℝ) /
    (Fintype.card n : ℝ)

/-- Set of significant off-diagonal coupling pairs $(i, j)$ with $i \ne j$ and
$|C_{ij}| \ge 0.01 |C_{ii}|$ (excluding tiny couplings less than $1\%$ of total capacitance,
Section 4.1, line 384). -/
noncomputable def significantCouplings [Fintype n] (C : Matrix n n ℝ) : Finset (n × n) := by
  classical
  exact Finset.univ.filter fun p : n × n ↦ p.1 ≠ p.2 ∧ (0.01 : ℝ) * |C p.1 p.1| ≤ |C p.1 p.2|

/-- Mean relative coupling-capacitance error $\mathrm{Err}_{\text{cp}}$ over significant coupling
pairs on a single cross-section (Section 4.1, line 384). -/
noncomputable def errCp [Fintype n] (C Chat : Matrix n n ℝ) : ℝ :=
  (∑ p ∈ significantCouplings C, relCapError C Chat p.1 p.2) /
    ((significantCouplings C).card : ℝ)

/-- High-error rate $\mathrm{Ratio}_{\text{cp}}$ ($> 10\% = 0.10$) of coupling-capacitance
relative errors over significant coupling pairs on a single cross-section
(Section 4.1, line 384). -/
noncomputable def ratioCp [Fintype n] (C Chat : Matrix n n ℝ) : ℝ := by
  classical
  exact (((significantCouplings C).filter fun p : n × n ↦
    (0.10 : ℝ) < relCapError C Chat p.1 p.2).card : ℝ) /
    ((significantCouplings C).card : ℝ)

/-- Both $\mathrm{Err}_{\text{tot}}$ and $\mathrm{Err}_{\text{cp}}$ are non-negative and vanish on
exact predictions $\hat{\mathbf{C}} = \mathbf{C}$. -/
theorem errTot_and_errCp_properties [Fintype n] (C Chat : Matrix n n ℝ) :
    0 ≤ errTot C Chat ∧ 0 ≤ errCp C Chat ∧ errTot C C = 0 ∧ errCp C C = 0 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ relCapError_nonneg C Chat i i)
    (Nat.cast_nonneg _),
    div_nonneg (Finset.sum_nonneg fun p _ ↦ relCapError_nonneg C Chat p.1 p.2)
    (Nat.cast_nonneg _), ?_, ?_⟩
  · simp [errTot]
  · simp [errCp]

/-- Both outlier ratios $\mathrm{Ratio}_{\text{tot}}$ and $\mathrm{Ratio}_{\text{cp}}$ lie in
$[0, 1]$. -/
theorem ratioTot_and_ratioCp_mem_Icc [Fintype n] (C Chat : Matrix n n ℝ) :
    0 ≤ ratioTot C Chat ∧ ratioTot C Chat ≤ 1 ∧
      0 ≤ ratioCp C Chat ∧ ratioCp C Chat ≤ 1 := by
  classical
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  · by_cases hn : Fintype.card n = 0
    · simp [ratioTot, hn]
    · rw [ratioTot, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  · by_cases hcp : (significantCouplings C).card = 0
    · simp [ratioCp, hcp]
    · rw [ratioCp, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcp))]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Permuting both rows and columns of `C` and `Chat` shifts pointwise relative errors by
`π`. -/
@[simp]
theorem relCapError_submatrix (π : Equiv.Perm n) (C Chat : Matrix n n ℝ) (i j : n) :
    relCapError (C.submatrix π π) (Chat.submatrix π π) i j =
      relCapError C Chat (π i) (π j) := by
  simp [relCapError_def]

private lemma card_filter_relCapError_submatrix [Fintype n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    (Finset.univ.filter fun i : n ↦
        (0.05 : ℝ) < relCapError (C.submatrix π π) (Chat.submatrix π π) i i).card =
      (Finset.univ.filter fun i : n ↦ (0.05 : ℝ) < relCapError C Chat i i).card := by
  classical
  refine Finset.card_bij (fun i _ ↦ π i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, relCapError_submatrix] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact π.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp [hj]

private lemma sum_relCapError_diag_submatrix [Fintype n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    ∑ i : n, relCapError (C.submatrix π π) (Chat.submatrix π π) i i =
      ∑ i : n, relCapError C Chat i i := by
  simp_rw [relCapError_submatrix]
  exact Equiv.sum_comp π fun i ↦ relCapError C Chat i i

private lemma mem_significantCouplings_iff [Fintype n] (C : Matrix n n ℝ) (p : n × n) :
    p ∈ significantCouplings C ↔ p.1 ≠ p.2 ∧ (0.01 : ℝ) * |C p.1 p.1| ≤ |C p.1 p.2| := by
  unfold significantCouplings
  simp

private lemma significantCouplings_mem_submatrix_iff [Fintype n] (π : Equiv.Perm n)
    (C : Matrix n n ℝ) (p : n × n) :
    p ∈ significantCouplings (C.submatrix π π) ↔ (π p.1, π p.2) ∈ significantCouplings C := by
  rw [mem_significantCouplings_iff, mem_significantCouplings_iff]
  simp only [submatrix_apply]
  constructor
  · rintro ⟨hne, hle⟩
    exact ⟨fun h ↦ hne (π.injective h), hle⟩
  · rintro ⟨hne, hle⟩
    exact ⟨fun h ↦ hne (congrArg π h), hle⟩

private lemma card_significantCouplings_submatrix [Fintype n] (π : Equiv.Perm n)
    (C : Matrix n n ℝ) :
    (significantCouplings (C.submatrix π π)).card = (significantCouplings C).card := by
  refine Finset.card_bij (fun p _ ↦ (π p.1, π p.2)) ?_ ?_ ?_
  · intro p hp
    exact (significantCouplings_mem_submatrix_iff π C p).mp hp
  · intro p₁ _ p₂ _ h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (π.injective h1) (π.injective h2)
  · intro q hq
    refine ⟨(π.symm q.1, π.symm q.2), ?_, ?_⟩
    · exact (significantCouplings_mem_submatrix_iff π C _).mpr (by simpa using hq)
    · ext <;> simp

private lemma sum_relCapError_significantCouplings_submatrix [Fintype n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    ∑ p ∈ significantCouplings (C.submatrix π π),
        relCapError (C.submatrix π π) (Chat.submatrix π π) p.1 p.2 =
      ∑ p ∈ significantCouplings C, relCapError C Chat p.1 p.2 := by
  refine Finset.sum_bij (fun p _ ↦ (π p.1, π p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (significantCouplings_mem_submatrix_iff π C p).mp hp
  · intro p₁ _ p₂ _ h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (π.injective h1) (π.injective h2)
  · intro q hq
    refine ⟨(π.symm q.1, π.symm q.2), ?_, ?_⟩
    · exact (significantCouplings_mem_submatrix_iff π C _).mpr (by simpa using hq)
    · ext <;> simp
  · intro p _
    exact relCapError_submatrix π C Chat p.1 p.2

private lemma card_filter_significantCouplings_submatrix [Fintype n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    ((significantCouplings (C.submatrix π π)).filter fun p : n × n ↦
        (0.10 : ℝ) < relCapError (C.submatrix π π) (Chat.submatrix π π) p.1 p.2).card =
      ((significantCouplings C).filter fun p : n × n ↦
        (0.10 : ℝ) < relCapError C Chat p.1 p.2).card := by
  classical
  refine Finset.card_bij (fun p _ ↦ (π p.1, π p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨(significantCouplings_mem_submatrix_iff π C p).mp hp.1,
      by simpa [relCapError_submatrix] using hp.2⟩
  · intro p₁ _ p₂ _ h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (π.injective h1) (π.injective h2)
  · intro q hq
    simp only [Finset.mem_filter] at hq
    refine ⟨(π.symm q.1, π.symm q.2), ?_, by ext <;> simp⟩
    simp only [Finset.mem_filter]
    exact ⟨(significantCouplings_mem_submatrix_iff π C _).mpr (by simpa using hq.1),
      by simpa [relCapError_submatrix] using hq.2⟩

/-- Simultaneous row-and-column permutation leaves `errTot` invariant. -/
theorem errTot_submatrix [Fintype n] (π : Equiv.Perm n) (C Chat : Matrix n n ℝ) :
    errTot (C.submatrix π π) (Chat.submatrix π π) = errTot C Chat := by
  rw [errTot, errTot, sum_relCapError_diag_submatrix]

/-- Conjugating both $\mathbf{C}$ and $\hat{\mathbf{C}}$ by a permutation matrix
$\mathbf{P}_\pi$ leaves `errTot` invariant. -/
theorem errTot_permMatrix_mul [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    errTot (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
        (π.permMatrix ℝ * Chat * (π.permMatrix ℝ)ᵀ) =
      errTot C Chat := by
  rw [conj_permMatrix_eq_submatrix, conj_permMatrix_eq_submatrix, errTot_submatrix]

/-- Simultaneous row-and-column permutation leaves `ratioTot` invariant. -/
theorem ratioTot_submatrix [Fintype n] (π : Equiv.Perm n) (C Chat : Matrix n n ℝ) :
    ratioTot (C.submatrix π π) (Chat.submatrix π π) = ratioTot C Chat := by
  classical
  unfold ratioTot
  congr 1
  exact congrArg (Nat.cast (R := ℝ)) (card_filter_relCapError_submatrix π C Chat)

/-- Conjugating both $\mathbf{C}$ and $\hat{\mathbf{C}}$ by a permutation matrix
$\mathbf{P}_\pi$ leaves `ratioTot` invariant. -/
theorem ratioTot_permMatrix_mul [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    ratioTot (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
        (π.permMatrix ℝ * Chat * (π.permMatrix ℝ)ᵀ) =
      ratioTot C Chat := by
  rw [conj_permMatrix_eq_submatrix, conj_permMatrix_eq_submatrix, ratioTot_submatrix]

/-- Simultaneous row-and-column permutation leaves `errCp` invariant. -/
theorem errCp_submatrix [Fintype n] (π : Equiv.Perm n) (C Chat : Matrix n n ℝ) :
    errCp (C.submatrix π π) (Chat.submatrix π π) = errCp C Chat := by
  rw [errCp, errCp, sum_relCapError_significantCouplings_submatrix,
    card_significantCouplings_submatrix]

/-- Conjugating both $\mathbf{C}$ and $\hat{\mathbf{C}}$ by a permutation matrix
$\mathbf{P}_\pi$ leaves `errCp` invariant. -/
theorem errCp_permMatrix_mul [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    errCp (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
        (π.permMatrix ℝ * Chat * (π.permMatrix ℝ)ᵀ) =
      errCp C Chat := by
  rw [conj_permMatrix_eq_submatrix, conj_permMatrix_eq_submatrix, errCp_submatrix]

/-- Simultaneous row-and-column permutation leaves `ratioCp` invariant. -/
theorem ratioCp_submatrix [Fintype n] (π : Equiv.Perm n) (C Chat : Matrix n n ℝ) :
    ratioCp (C.submatrix π π) (Chat.submatrix π π) = ratioCp C Chat := by
  classical
  unfold ratioCp
  rw [card_filter_significantCouplings_submatrix, card_significantCouplings_submatrix]

/-- Conjugating both $\mathbf{C}$ and $\hat{\mathbf{C}}$ by a permutation matrix
$\mathbf{P}_\pi$ leaves `ratioCp` invariant. -/
theorem ratioCp_permMatrix_mul [Fintype n] [DecidableEq n] (π : Equiv.Perm n)
    (C Chat : Matrix n n ℝ) :
    ratioCp (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
        (π.permMatrix ℝ * Chat * (π.permMatrix ℝ)ᵀ) =
      ratioCp C Chat := by
  rw [conj_permMatrix_eq_submatrix, conj_permMatrix_eq_submatrix, ratioCp_submatrix]

/-- Dataset-wide mean total-capacitance relative error $\mathrm{Err}_{\text{tot}}$ averaged over
all samples $k$ and conductors $i$ (Section 4.1, line 383). -/
noncomputable def datasetErrTot {κ : Type*} [Fintype κ] {ν : κ → Type*} [∀ k, Fintype (ν k)]
    (C Chat : ∀ k : κ, Matrix (ν k) (ν k) ℝ) : ℝ :=
  (∑ k : κ, ∑ i : ν k, relCapError (C k) (Chat k) i i) /
    ((∑ k : κ, Fintype.card (ν k) : ℕ) : ℝ)

/-- Dataset-wide total-capacitance high-error rate $\mathrm{Ratio}_{\text{tot}}$ ($> 5\%$) across
all samples $k$ and conductors $i$ (Section 4.1, line 383). -/
noncomputable def datasetRatioTot {κ : Type*} [Fintype κ] {ν : κ → Type*} [∀ k, Fintype (ν k)]
    (C Chat : ∀ k : κ, Matrix (ν k) (ν k) ℝ) : ℝ := by
  classical
  exact ((∑ k : κ,
      (Finset.univ.filter fun i : ν k ↦ (0.05 : ℝ) < relCapError (C k) (Chat k) i i).card : ℕ) :
      ℝ) /
    ((∑ k : κ, Fintype.card (ν k) : ℕ) : ℝ)

/-- Dataset-wide mean coupling-capacitance relative error $\mathrm{Err}_{\text{cp}}$ averaged over
all significant off-diagonal couplings across all samples $k$ (Section 4.1, line 384). -/
noncomputable def datasetErrCp {κ : Type*} [Fintype κ] {ν : κ → Type*} [∀ k, Fintype (ν k)]
    (C Chat : ∀ k : κ, Matrix (ν k) (ν k) ℝ) : ℝ :=
  (∑ k : κ, ∑ p ∈ significantCouplings (C k), relCapError (C k) (Chat k) p.1 p.2) /
    ((∑ k : κ, (significantCouplings (C k)).card : ℕ) : ℝ)

/-- Dataset-wide coupling-capacitance high-error rate $\mathrm{Ratio}_{\text{cp}}$ ($> 10\%$)
across all significant couplings in all samples $k$ (Section 4.1, line 384). -/
noncomputable def datasetRatioCp {κ : Type*} [Fintype κ] {ν : κ → Type*} [∀ k, Fintype (ν k)]
    (C Chat : ∀ k : κ, Matrix (ν k) (ν k) ℝ) : ℝ := by
  classical
  exact ((∑ k : κ, ((significantCouplings (C k)).filter fun p : ν k × ν k ↦
      (0.10 : ℝ) < relCapError (C k) (Chat k) p.1 p.2).card : ℕ) : ℝ) /
    ((∑ k : κ, (significantCouplings (C k)).card : ℕ) : ℝ)

/-- Dataset-wide `datasetErrTot` and `datasetErrCp` are non-negative and vanish on exact
predictions, while `datasetRatioTot` and `datasetRatioCp` lie in $[0, 1]$. -/
theorem datasetMetrics_properties {κ : Type*} [Fintype κ] {ν : κ → Type*} [∀ k, Fintype (ν k)]
    (C Chat : ∀ k : κ, Matrix (ν k) (ν k) ℝ) :
    0 ≤ datasetErrTot C Chat ∧ 0 ≤ datasetErrCp C Chat ∧
      datasetErrTot C C = 0 ∧ datasetErrCp C C = 0 ∧
      0 ≤ datasetRatioTot C Chat ∧ datasetRatioTot C Chat ≤ 1 ∧
      0 ≤ datasetRatioCp C Chat ∧ datasetRatioCp C Chat ≤ 1 := by
  classical
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun i _ ↦ relCapError_nonneg (C k) (Chat k) i i) (Nat.cast_nonneg _),
    div_nonneg (Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun p _ ↦ relCapError_nonneg (C k) (Chat k) p.1 p.2) (Nat.cast_nonneg _),
    by simp [datasetErrTot], by simp [datasetErrCp],
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  · by_cases hden : (∑ k : κ, Fintype.card (ν k)) = 0
    · simp [datasetRatioTot, hden]
    · rw [datasetRatioTot, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden))]
      exact Nat.cast_le.mpr (Finset.sum_le_sum fun k _ ↦ Finset.card_filter_le _ _)
  · by_cases hden : (∑ k : κ, (significantCouplings (C k)).card) = 0
    · simp [datasetRatioCp, hden]
    · rw [datasetRatioCp, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden))]
      exact Nat.cast_le.mpr (Finset.sum_le_sum fun k _ ↦ Finset.card_filter_le _ _)

/-- On a singleton dataset (`κ = Unit`), the dataset-wide evaluation metrics reduce identically to
the single-sample metrics `errTot`, `ratioTot`, `errCp`, and `ratioCp`. -/
theorem datasetMetrics_singleton [Fintype n] (C Chat : Matrix n n ℝ) :
    datasetErrTot (κ := Unit) (fun _ ↦ C) (fun _ ↦ Chat) = errTot C Chat ∧
      datasetRatioTot (κ := Unit) (fun _ ↦ C) (fun _ ↦ Chat) = ratioTot C Chat ∧
      datasetErrCp (κ := Unit) (fun _ ↦ C) (fun _ ↦ Chat) = errCp C Chat ∧
      datasetRatioCp (κ := Unit) (fun _ ↦ C) (fun _ ↦ Chat) = ratioCp C Chat := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [datasetErrTot, errTot, datasetRatioTot, ratioTot,
    datasetErrCp, errCp, datasetRatioCp, ratioCp]

/-- Simultaneous conductor permutation on every sample $k$ leaves all four dataset-wide
evaluation metrics invariant. -/
theorem datasetMetrics_submatrix {κ : Type*} [Fintype κ] {ν : κ → Type*} [∀ k, Fintype (ν k)]
    (π : ∀ k : κ, Equiv.Perm (ν k)) (C Chat : ∀ k : κ, Matrix (ν k) (ν k) ℝ) :
    datasetErrTot (fun k ↦ (C k).submatrix (π k) (π k))
        (fun k ↦ (Chat k).submatrix (π k) (π k)) = datasetErrTot C Chat ∧
      datasetRatioTot (fun k ↦ (C k).submatrix (π k) (π k))
        (fun k ↦ (Chat k).submatrix (π k) (π k)) = datasetRatioTot C Chat ∧
      datasetErrCp (fun k ↦ (C k).submatrix (π k) (π k))
        (fun k ↦ (Chat k).submatrix (π k) (π k)) = datasetErrCp C Chat ∧
      datasetRatioCp (fun k ↦ (C k).submatrix (π k) (π k))
        (fun k ↦ (Chat k).submatrix (π k) (π k)) = datasetRatioCp C Chat := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold datasetErrTot
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ sum_relCapError_diag_submatrix (π k) (C k) (Chat k)
  · unfold datasetRatioTot
    congr 1
    exact congrArg (Nat.cast (R := ℝ)) (Finset.sum_congr rfl fun k _ ↦
      card_filter_relCapError_submatrix (π k) (C k) (Chat k))
  · unfold datasetErrCp
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦
        sum_relCapError_significantCouplings_submatrix (π k) (C k) (Chat k)
    · exact congrArg (Nat.cast (R := ℝ)) (Finset.sum_congr rfl fun k _ ↦
        card_significantCouplings_submatrix (π k) (C k))
  · unfold datasetRatioCp
    congr 1
    · exact congrArg (Nat.cast (R := ℝ)) (Finset.sum_congr rfl fun k _ ↦
        card_filter_significantCouplings_submatrix (π k) (C k) (Chat k))
    · exact congrArg (Nat.cast (R := ℝ)) (Finset.sum_congr rfl fun k _ ↦
        card_significantCouplings_submatrix (π k) (C k))

/-- Sample ground-truth 3-conductor capacitance matrix whose `(0, 2)` and `(2, 0)` entries are
tiny couplings (`0.5 < 0.01 * 100`) while `(0, 1), (1, 0), (1, 2), (2, 1)` are significant
couplings (`≥ 0.01 * |C_ii|`). -/
def sampleEvalCapGroundTruth : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 100
    | 1, 1 => 100
    | 2, 2 => 100
    | 0, 1 | 1, 0 => 20
    | 1, 2 | 2, 1 => 10
    | 0, 2 | 2, 0 => 0.5
    | _, _ => 0

/-- Sample predicted 3-conductor capacitance matrix used to verify non-vacuity and threshold
filtering of `errTot`, `ratioTot`, `errCp`, `ratioCp`, and `significantCouplings`. -/
def sampleEvalCapPred : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 106
    | 1, 1 => 102
    | 2, 2 => 101
    | 0, 1 | 1, 0 => 23
    | 1, 2 | 2, 1 => 10.5
    | 0, 2 | 2, 0 => 1.0
    | _, _ => 0

/-- **Evaluation Metrics Non-Vacuity & Threshold Witness**: on `sampleEvalCapGroundTruth` and
`sampleEvalCapPred`, tiny couplings (`< 1%` of total capacitance) are excluded from
`significantCouplings` while significant couplings are retained, and all four metrics lie
strictly inside $(0, 1)$. -/
theorem evaluationMetrics_nonvacuity :
    (0, 2) ∉ significantCouplings sampleEvalCapGroundTruth ∧
      (2, 0) ∉ significantCouplings sampleEvalCapGroundTruth ∧
      (0, 1) ∈ significantCouplings sampleEvalCapGroundTruth ∧
      (1, 0) ∈ significantCouplings sampleEvalCapGroundTruth ∧
      (1, 2) ∈ significantCouplings sampleEvalCapGroundTruth ∧
      (2, 1) ∈ significantCouplings sampleEvalCapGroundTruth ∧
      0 < errTot sampleEvalCapGroundTruth sampleEvalCapPred ∧
      0 < ratioTot sampleEvalCapGroundTruth sampleEvalCapPred ∧
      ratioTot sampleEvalCapGroundTruth sampleEvalCapPred < 1 ∧
      0 < errCp sampleEvalCapGroundTruth sampleEvalCapPred ∧
      0 < ratioCp sampleEvalCapGroundTruth sampleEvalCapPred ∧
      ratioCp sampleEvalCapGroundTruth sampleEvalCapPred < 1 := by
  classical
  have hsig :
      significantCouplings sampleEvalCapGroundTruth =
        {(0, 1), (1, 0), (1, 2), (2, 1)} := by
    ext p
    rcases p with ⟨i, j⟩
    rw [mem_significantCouplings_iff]
    fin_cases i <;> fin_cases j <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.isValue, ne_eq,
        sampleEvalCapGroundTruth, of_apply] <;> norm_num
  have h02 : (0, 2) ∉ significantCouplings sampleEvalCapGroundTruth := by rw [hsig]; decide
  have h20 : (2, 0) ∉ significantCouplings sampleEvalCapGroundTruth := by rw [hsig]; decide
  have h01 : (0, 1) ∈ significantCouplings sampleEvalCapGroundTruth := by rw [hsig]; decide
  have h10 : (1, 0) ∈ significantCouplings sampleEvalCapGroundTruth := by rw [hsig]; decide
  have h12 : (1, 2) ∈ significantCouplings sampleEvalCapGroundTruth := by rw [hsig]; decide
  have h21 : (2, 1) ∈ significantCouplings sampleEvalCapGroundTruth := by rw [hsig]; decide
  have herrTot :
      errTot sampleEvalCapGroundTruth sampleEvalCapPred = 0.03 := by
    rw [errTot, Fin.sum_univ_three]
    simp only [relCapError_def, sampleEvalCapGroundTruth, sampleEvalCapPred, of_apply,
      Fintype.card_fin]
    norm_num
  have hfiltTot :
      (Finset.univ.filter fun i : Fin 3 ↦
        (0.05 : ℝ) < relCapError sampleEvalCapGroundTruth sampleEvalCapPred i i) = {0} := by
    ext i
    fin_cases i <;>
      simp [relCapError_def, sampleEvalCapGroundTruth, sampleEvalCapPred] <;> norm_num
  have hratioTot :
      ratioTot sampleEvalCapGroundTruth sampleEvalCapPred = 1 / 3 := by
    unfold ratioTot
    rw [hfiltTot]
    simp
  have herrCp :
      errCp sampleEvalCapGroundTruth sampleEvalCapPred = 0.1 := by
    rw [errCp, hsig]
    have hsum :
        (∑ p ∈ ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)),
          relCapError sampleEvalCapGroundTruth sampleEvalCapPred p.1 p.2) = 0.4 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [relCapError_def, sampleEvalCapGroundTruth, sampleEvalCapPred, of_apply]
      norm_num
    have hcard : ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)).card = 4 := by
      decide
    rw [hsum, hcard]
    norm_num
  have hfiltCp :
      ((significantCouplings sampleEvalCapGroundTruth).filter fun p : Fin 3 × Fin 3 ↦
        (0.10 : ℝ) < relCapError sampleEvalCapGroundTruth sampleEvalCapPred p.1 p.2) =
        {(0, 1), (1, 0)} := by
    rw [hsig]
    ext p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [relCapError_def, sampleEvalCapGroundTruth, sampleEvalCapPred] <;> norm_num
  have hratioCp :
      ratioCp sampleEvalCapGroundTruth sampleEvalCapPred = 1 / 2 := by
    unfold ratioCp
    rw [hfiltCp, hsig]
    have hc1 : ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)).card = 2 := by decide
    have hc2 : ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)).card = 4 := by
      decide
    rw [hc1, hc2]
    norm_num
  refine ⟨h02, h20, h01, h10, h12, h21, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [herrTot, hratioTot, herrCp, hratioCp]

/-- **Table 1 Complexity and Process-Coverage Advantage**:
for $n \ge 2$ conductors and an $m$-layer process node with $m \ge 4$:
1. Single-pass full-matrix extraction ($1$ pass) strictly improves over pairwise scalar inference
   ($n^2$ passes): $1 < n^2$;
2. A single multi-layer model ($1$ dataset/model) strictly improves over training separate 3-layer
   models for all $\binom{m}{3}$ layer combinations: $1 < \binom{m}{3}$. -/
theorem table1_extraction_and_coverage_advantage {n m : ℕ} (hn : 2 ≤ n) (hm : 4 ≤ m) :
    1 < n ^ 2 ∧ 1 < m.choose 3 := by
  refine ⟨?_, ?_⟩
  · nlinarith
  · have h4 : (4 : ℕ).choose 3 ≤ m.choose 3 := Nat.choose_le_choose 3 hm
    have h4val : (4 : ℕ).choose 3 = 4 := by decide
    omega

end EvaluationAndCoverage

end Papers.arxiv_2606_08161
