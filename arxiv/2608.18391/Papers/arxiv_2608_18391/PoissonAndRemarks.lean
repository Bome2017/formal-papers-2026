module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Examples
public import Papers.arxiv_2608_18391.AQuTeBounds

import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Gaussian Remarks and Poisson Discrete-Threshold Stability and Lag Bounds

This module formalizes Remarks 1 and 2 (`ITW_Final_Final.tex:711-727`), the discrete-threshold
Poisson stability discussion (`ITW_Final_Final.tex:599-601`, `sec:Poisson`), and the concrete
joint `(A1)`, `(A3)`–`(A5)` Poisson witness (`fig:poisson`) from Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`).

## Main declarations

- Remark 1 (`N(0, σ²)` at `τ = 0`):
  `Papers.arxiv_2608_18391.P_scale`,
  `Papers.arxiv_2608_18391.constZeroPolicy`,
  `Papers.arxiv_2608_18391.gaussian_scale_cdf_zero`,
  `Papers.arxiv_2608_18391.gaussian_scale_klDistance_zero`,
  `Papers.arxiv_2608_18391.gaussian_scale_not_A4`,
  `Papers.arxiv_2608_18391.gaussian_scale_not_A5`,
  `Papers.arxiv_2608_18391.gaussian_scale_bitPrefix_map_eq`,
  `Papers.arxiv_2608_18391.gaussian_scale_constZeroPolicy_bitPrefix_map_eq`.
- Remark 2 (`N(μ, σ²)` at fixed threshold `τ`):
  `Papers.arxiv_2608_18391.gaussianMeanVar`,
  `Papers.arxiv_2608_18391.gaussian_mean_var_fixed_thresh_unidentifiable`,
  `Papers.arxiv_2608_18391.gaussian_mean_var_const_thresh_bitPrefix_map_eq`,
  `Papers.arxiv_2608_18391.gaussian_mean_var_fixed_thresh_deriv_zero`.
- Poisson discrete-threshold stability, boundedness, and ARL lower bound:
  `Papers.arxiv_2608_18391.poissonCdfPoly`,
  `Papers.arxiv_2608_18391.poissonCdfPoly_contDiff`,
  `Papers.arxiv_2608_18391.poissonCdfPoly_eq_cdf_of_floor`,
  `Papers.arxiv_2608_18391.poissonCdfPoly_eq_cdf`,
  `Papers.arxiv_2608_18391.poissonCdfPoly_mem_Ioo`,
  `Papers.arxiv_2608_18391.poisson_opt_cutoff_stable_near`,
  `Papers.arxiv_2608_18391.poisson_aquteEst_mem`,
  `Papers.arxiv_2608_18391.poisson_aquteStop_arl_gt`,
  `Papers.arxiv_2608_18391.poisson_abs_aquteLLR_le`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Remark 1 (`ITW_Final_Final.tex:711-717`): `P_scale`,
  `gaussian_scale_cdf_zero`, `gaussian_scale_klDistance_zero`, `gaussian_scale_not_A4`,
  `gaussian_scale_not_A5`, `gaussian_scale_bitPrefix_map_eq`.
- Section `sec:MainResult`, Remark 2 (`ITW_Final_Final.tex:719-727`): `gaussianMeanVar`,
  `gaussian_mean_var_fixed_thresh_unidentifiable`.
- Section `sec:MainResult` (`ITW_Final_Final.tex:599-601`) and Section `sec:Poisson`:
  `poisson_opt_cutoff_stable_near`, `poisson_aquteEst_mem`, `poisson_aquteStop_arl_gt`,
  `poisson_abs_aquteLLR_le`.

## Formalization notes

None in this module; all statements hold under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Remark 1: Zero-Mean Gaussian Scale Model at Threshold `τ = 0` -/

/-- Zero-mean Gaussian scale family `σ ↦ N(0, σ²)`. -/
noncomputable def P_scale (σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)

theorem P_scale_def (σ : ℝ) :
    P_scale σ = gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := (rfl)

instance isProbabilityMeasure_P_scale (σ : ℝ) : IsProbabilityMeasure (P_scale σ) := by
  rw [P_scale_def]; exact instIsProbabilityMeasureGaussianReal 0 _

/-- Constant threshold policy outputting `0` at every time step (`τ_t = 0`). -/
noncomputable def constZeroPolicy {τ_min τ_max : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc τ_min τ_max) :
    QuantizationPolicy τ_min τ_max where
  step _ _ := 0
  mem_Icc _ _ := h0

theorem constZeroPolicy_def {τ_min τ_max : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc τ_min τ_max) :
    constZeroPolicy h0 = ⟨fun _ _ ↦ 0, fun _ _ ↦ h0⟩ := (rfl)

@[simp]
theorem constZeroPolicy_step {τ_min τ_max : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc τ_min τ_max)
    (n : ℕ) (hist : Fin n → ℤ) :
    (constZeroPolicy h0).step n hist = 0 := (rfl)

/-- For `N(0, σ²)` with `σ ≠ 0`, `Pr(X ≤ 0) = 1 / 2`. -/
theorem gaussian_scale_cdf_zero {σ : ℝ} (hσ : σ ≠ 0) :
    cdf (P_scale σ) 0 = 1 / 2 := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hcoe : ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = ((0 : ℝ≥0) : ℝ) := congrArg NNReal.toReal h
    simp [hσ] at hcoe
  rw [P_scale_def]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 hv

/-- At threshold `τ = 0`, all nonzero scale parameters `σ, u ≠ 0` have zero 1-bit KL
divergence `D(σ, u; 0) = 0`. -/
theorem gaussian_scale_klDistance_zero {σ u : ℝ} (hσ : σ ≠ 0) (hu : u ≠ 0) :
    klDistance P_scale σ u 0 = 0 := by
  rw [klDistance_def, gaussian_scale_cdf_zero hσ, gaussian_scale_cdf_zero hu, binaryKLDiv_self]

/-- Remark 1: when `0 ∈ [τ_min, τ_max]` and `Θ₁` contains two distinct nonzero scales, `P_scale`
violates uniform identifiability `(A4)`. -/
theorem gaussian_scale_not_A4 {Θ₁ : Set ℝ} {τ_min τ_max σ₁ σ₂ : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Icc τ_min τ_max) (hσ₁ : σ₁ ∈ Θ₁) (hσ₂ : σ₂ ∈ Θ₁)
    (hσ₁_ne : σ₁ ≠ 0) (hσ₂_ne : σ₂ ≠ 0) (hne : σ₁ ≠ σ₂) :
    ¬ AssumptionA4 P_scale Θ₁ τ_min τ_max := by
  intro hA4
  obtain ⟨c, hc_pos, hle⟩ := hA4 |σ₂ - σ₁| (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
  have hc_le := hle σ₁ hσ₁ σ₂ hσ₂ 0 h0 le_rfl
  rw [gaussian_scale_klDistance_zero hσ₁_ne hσ₂_ne] at hc_le
  linarith

/-- Remark 1: when `0 ∈ [τ_min, τ_max]` and `σ₁ ≠ 0`, `P_scale` violates the Fisher information
lower bound `(A5)`. -/
theorem gaussian_scale_not_A5 {τ_min τ_max σ₁ : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Icc τ_min τ_max) (hσ₁ : σ₁ ≠ 0) :
    ¬ AssumptionA5 P_scale σ₁ τ_min τ_max := by
  intro ⟨I₀, hI₀_pos, hI₀_le⟩
  have hev : (fun σ : ℝ ↦ cdf (P_scale σ) 0) =ᶠ[𝓝 σ₁] fun _ ↦ (1 / 2 : ℝ) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hσ₁) fun σ hσ ↦ gaussian_scale_cdf_zero hσ
  have hderiv : deriv (fun σ : ℝ ↦ cdf (P_scale σ) 0) σ₁ = 0 :=
    ((hasDerivAt_const σ₁ (1 / 2 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hle := hI₀_le 0 h0
  rw [hderiv] at hle
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hle
  linarith

private lemma quantize1Bit_map_eq_of_cdf_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) (hc : cdf μ c = cdf ν c) :
    μ.map (fun x ↦ quantize1Bit x c) = ν.map (fun x ↦ quantize1Bit x c) := by
  have hm := measurable_quantize1Bit_const c
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton b),
    Measure.map_apply hm (measurableSet_singleton b)]
  have hIic : μ (Set.Iic c) = ν (Set.Iic c) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic c)),
      ← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Iic c)),
      ← measureReal_def, ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real, hc]
  by_cases hb1 : b = 1
  · subst hb1
    have hpre : (fun x ↦ quantize1Bit x c) ⁻¹' {1} = Set.Iic c := by
      ext x; simp
    rw [hpre, hIic]
  · by_cases hb2 : b = -1
    · subst hb2
      have hpre : (fun x ↦ quantize1Bit x c) ⁻¹' {-1} = Set.Ioi c := by
        ext x; simp
      rw [hpre, ← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _),
        measure_compl measurableSet_Iic (measure_ne_top ν _), measure_univ, measure_univ, hIic]
    · have hpre : (fun x ↦ quantize1Bit x c) ⁻¹' {b} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rcases quantize1Bit_eq_one_or_neg_one x c with h | h
        · rw [h]; exact ne_comm.mp hb1
        · rw [h]; exact ne_comm.mp hb2
      simp [hpre]

private lemma bitPrefix_eq_const_of_step {τ_min τ_max : ℝ} (pol : QuantizationPolicy τ_min τ_max)
    (c : ℝ) {n : ℕ} (hstep : ∀ k < n, ∀ hist, pol.step k hist = c) :
    ∀ m ≤ n, ∀ ω : ℕ → ℝ, bitPrefix pol ω m = fun i : Fin m ↦ quantize1Bit (ω i.1) c
  | 0, _, ω => by ext i; exact Fin.elim0 i
  | m + 1, hm, ω => by
    have ih := bitPrefix_eq_const_of_step pol c hstep m (Nat.le_of_succ_le hm) ω
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [bitPrefix_apply, bitSeq_def, threshSeq_def, Fin.val_last, hstep m hm]
    · rw [bitPrefix_apply, Fin.val_castSucc, ← bitPrefix_apply pol ω m j, ih]

private lemma infinitePi_bitPrefix_map_eq_of_const (μs νs : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μs k)] [∀ k, IsProbabilityMeasure (νs k)]
    {τ_min τ_max : ℝ} (pol : QuantizationPolicy τ_min τ_max) (n : ℕ) (c : ℝ)
    (hstep : ∀ k < n, ∀ hist, pol.step k hist = c)
    (hcdf : ∀ k < n, cdf (μs k) c = cdf (νs k) c) :
    (Measure.infinitePi μs).map (bitPrefix pol · n) =
      (Measure.infinitePi νs).map (bitPrefix pol · n) := by
  have heq : (bitPrefix pol · n) =
      (fun (x : Fin n → ℝ) (i : Fin n) ↦ quantize1Bit (x i) c) ∘
        (fun ω (i : Fin n) ↦ ω i.1) := by
    ext ω i
    exact congrFun (bitPrefix_eq_const_of_step pol c hstep n le_rfl ω) i
  have hm_q : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ quantize1Bit (x i) c) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_quantize1Bit_const c).comp (measurable_pi_apply i)
  have hm_r : Measurable (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.1) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [heq, ← Measure.map_map hm_q hm_r, ← Measure.map_map hm_q hm_r,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_quantize1Bit_const c),
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_quantize1Bit_const c)]
  have hmaps : (fun i : Fin n ↦ (μs i.1).map (fun x ↦ quantize1Bit x c)) =
      fun i : Fin n ↦ (νs i.1).map (fun x ↦ quantize1Bit x c) :=
    funext fun i ↦ quantize1Bit_map_eq_of_cdf_eq (μs i.1) (νs i.1) c (hcdf i.1 i.2)
  rw [hmaps]

/-- General Remark 1 prefix indistinguishability: under any quantization policy that uses
threshold `0` at all steps `k < n`, the distribution of the `n`-bit prefix under `P_scale` is
identical for all nonzero scale parameters `σ₀, σ₁, σ₀', σ₁'`. -/
theorem gaussian_scale_bitPrefix_map_eq_of_zero_steps {τ_min τ_max : ℝ}
    (pol : QuantizationPolicy τ_min τ_max) {n : ℕ} (hstep : ∀ k < n, ∀ hist, pol.step k hist = 0)
    {σ₀ σ₁ σ₀' σ₁' : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hσ₀' : σ₀' ≠ 0) (hσ₁' : σ₁' ≠ 0)
    (κ : ℕ) :
    (changeMeasure P_scale σ₀ σ₁ κ).map (bitPrefix pol · n) =
      (changeMeasure P_scale σ₀' σ₁' κ).map (bitPrefix pol · n) := by
  rw [changeMeasure_def, changeMeasure_def]
  let μs : ℕ → Measure ℝ := fun k ↦ if k < κ then P_scale σ₀ else P_scale σ₁
  let νs : ℕ → Measure ℝ := fun k ↦ if k < κ then P_scale σ₀' else P_scale σ₁'
  let _ : ∀ k, IsProbabilityMeasure (μs k) := fun k ↦ by dsimp [μs]; split_ifs <;> infer_instance
  let _ : ∀ k, IsProbabilityMeasure (νs k) := fun k ↦ by dsimp [νs]; split_ifs <;> infer_instance
  refine infinitePi_bitPrefix_map_eq_of_const μs νs pol n 0 hstep fun k _ ↦ ?_
  dsimp only [μs, νs]
  split_ifs
  · rw [gaussian_scale_cdf_zero hσ₀, gaussian_scale_cdf_zero hσ₀']
  · rw [gaussian_scale_cdf_zero hσ₁, gaussian_scale_cdf_zero hσ₁']

/-- Remark 1 bit-prefix indistinguishability under `constPrefixPolicy w (fun _ ↦ 0)` for any
horizon `n ≤ w` (when all prefix thresholds are `0`). -/
theorem gaussian_scale_bitPrefix_map_eq (w : ℕ) {τ_min τ_max : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Icc τ_min τ_max) (hle : τ_min ≤ τ_max)
    {σ₀ σ₁ σ₀' σ₁' : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hσ₀' : σ₀' ≠ 0) (hσ₁' : σ₁' ≠ 0)
    (κ : ℕ) {n : ℕ} (hn : n ≤ w) :
    let pol := constPrefixPolicy w (fun _ ↦ 0) (fun _ ↦ h0) hle
    (changeMeasure P_scale σ₀ σ₁ κ).map (bitPrefix pol · n) =
      (changeMeasure P_scale σ₀' σ₁' κ).map (bitPrefix pol · n) := by
  intro pol
  refine gaussian_scale_bitPrefix_map_eq_of_zero_steps pol (fun k hk _ ↦ ?_) hσ₀ hσ₁ hσ₀' hσ₁' κ
  dsimp only [pol]
  rw [constPrefixPolicy_step]
  simp [hk.trans_le hn]

/-- Remark 1 bit-prefix indistinguishability under `constZeroPolicy` (`τ_t = 0` for all `t`) across
all time horizons `n : ℕ`. -/
theorem gaussian_scale_constZeroPolicy_bitPrefix_map_eq {τ_min τ_max : ℝ}
    (h0 : (0 : ℝ) ∈ Set.Icc τ_min τ_max)
    {σ₀ σ₁ σ₀' σ₁' : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hσ₀' : σ₀' ≠ 0) (hσ₁' : σ₁' ≠ 0)
    (κ n : ℕ) :
    let pol := constZeroPolicy h0
    (changeMeasure P_scale σ₀ σ₁ κ).map (bitPrefix pol · n) =
      (changeMeasure P_scale σ₀' σ₁' κ).map (bitPrefix pol · n) :=
  gaussian_scale_bitPrefix_map_eq_of_zero_steps (constZeroPolicy h0) (fun _ _ _ ↦ rfl)
    hσ₀ hσ₁ hσ₀' hσ₁' κ

/-! ### 2. Remark 2: Two-Parameter Gaussian `N(μ, σ²)` with a Fixed Threshold `τ` -/

/-- Two-parameter Gaussian family `(μ, σ) ↦ N(μ, σ²)`. -/
noncomputable def gaussianMeanVar (μ σ : ℝ) : Measure ℝ :=
  gaussianReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)

theorem gaussianMeanVar_def (μ σ : ℝ) :
    gaussianMeanVar μ σ = gaussianReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) := (rfl)

instance isProbabilityMeasure_gaussianMeanVar (μ σ : ℝ) :
    IsProbabilityMeasure (gaussianMeanVar μ σ) := by
  rw [gaussianMeanVar_def]; exact instIsProbabilityMeasureGaussianReal μ _

private lemma cdf_gaussianMeanVar_eq {μ σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    cdf (gaussianMeanVar μ σ) τ = cdf (gaussianReal 0 1) ((τ - μ) / σ) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hcoe : ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = ((0 : ℝ≥0) : ℝ) := congrArg NNReal.toReal h
    simp [hσ.ne'] at hcoe
  rw [gaussianMeanVar_def, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv τ]
  change cdf (gaussianReal 0 1) ((τ - μ) / √(σ ^ 2)) = _
  rw [Real.sqrt_sq hσ.le]

/-- Remark 2: for a single fixed threshold `τ`, the two-parameter Gaussian model `N(μ, σ²)` is
not identifiable from 1-bit observations: for every `(μ₁, σ₁)` with `σ₁ > 0`, there exists a
distinct `(μ₂, σ₂) ≠ (μ₁, σ₁)` with `σ₂ > 0` inducing the exact same CDF and 1-bit probabilities
at `τ`. -/
theorem gaussian_mean_var_fixed_thresh_unidentifiable (τ μ₁ σ₁ : ℝ) (hσ₁ : 0 < σ₁) :
    ∃ μ₂ σ₂ : ℝ, 0 < σ₂ ∧ (μ₂, σ₂) ≠ (μ₁, σ₁) ∧
      cdf (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) τ =
        cdf (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) τ ∧
      (∀ b : ℤ,
        bitProb (fun _ : ℝ ↦ gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) b 0 τ =
          bitProb (fun _ : ℝ ↦ gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) b 0 τ) := by
  let μ₂ : ℝ := τ - 2 * (τ - μ₁)
  let σ₂ : ℝ := 2 * σ₁
  have hσ₂ : 0 < σ₂ := by positivity
  have hne : (μ₂, σ₂) ≠ (μ₁, σ₁) := by
    intro h
    have h2 : σ₂ = σ₁ := (Prod.ext_iff.mp h).2
    linarith
  have hcdf : cdf (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) τ =
      cdf (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) τ := by
    change cdf (gaussianMeanVar μ₁ σ₁) τ = cdf (gaussianMeanVar μ₂ σ₂) τ
    rw [cdf_gaussianMeanVar_eq hσ₁ τ, cdf_gaussianMeanVar_eq hσ₂ τ]
    congr 1
    dsimp only [μ₂, σ₂]
    field_simp [hσ₁.ne']
    ring
  refine ⟨μ₂, σ₂, hσ₂, hne, hcdf, fun b ↦ ?_⟩
  rw [bitProb_def, bitProb_def, hcdf]

/-- Remark 2 process-level indistinguishability: under any policy using a constant threshold `τ`,
the two distinct parameter pairs `(μ₁, σ₁)` and `(τ - 2*(τ - μ₁), 2*σ₁)` induce identical bit-prefix
laws at every horizon `n : ℕ`. -/
theorem gaussian_mean_var_const_thresh_bitPrefix_map_eq (P_pre : Measure ℝ)
    [IsProbabilityMeasure P_pre] {τ_min τ_max τ μ₁ σ₁ : ℝ} (hτ : τ ∈ Set.Icc τ_min τ_max)
    (hσ₁ : 0 < σ₁) (κ n : ℕ) :
    let pol : QuantizationPolicy τ_min τ_max := ⟨fun _ _ ↦ τ, fun _ _ ↦ hτ⟩
    let μ₂ : ℝ := τ - 2 * (τ - μ₁)
    let σ₂ : ℝ := 2 * σ₁
    (Measure.infinitePi (fun k ↦ if k < κ then P_pre else gaussianMeanVar μ₁ σ₁)).map
        (bitPrefix pol · n) =
      (Measure.infinitePi (fun k ↦ if k < κ then P_pre else gaussianMeanVar μ₂ σ₂)).map
        (bitPrefix pol · n) := by
  let pol : QuantizationPolicy τ_min τ_max := ⟨fun _ _ ↦ τ, fun _ _ ↦ hτ⟩
  let μ₂ : ℝ := τ - 2 * (τ - μ₁)
  let σ₂ : ℝ := 2 * σ₁
  let μs : ℕ → Measure ℝ := fun k ↦ if k < κ then P_pre else gaussianMeanVar μ₁ σ₁
  let νs : ℕ → Measure ℝ := fun k ↦ if k < κ then P_pre else gaussianMeanVar μ₂ σ₂
  let _ : ∀ k, IsProbabilityMeasure (μs k) := fun k ↦ by dsimp [μs]; split_ifs <;> infer_instance
  let _ : ∀ k, IsProbabilityMeasure (νs k) := fun k ↦ by dsimp [νs]; split_ifs <;> infer_instance
  refine infinitePi_bitPrefix_map_eq_of_const μs νs pol n τ (fun _ _ _ ↦ rfl) fun k _ ↦ ?_
  dsimp only [μs, νs]
  split_ifs
  · rfl
  · rw [cdf_gaussianMeanVar_eq hσ₁ τ, cdf_gaussianMeanVar_eq (by positivity : 0 < σ₂) τ]
    congr 1; dsimp only [μ₂, σ₂]; field_simp [hσ₁.ne']; ring

/-- Remark 2 vanishing directional Fisher score: along the curve `t ↦ (τ - t*(τ - μ₁), t*σ₁)`,
the 1-bit observation probability at threshold `τ` is constant for `t > 0`, so its derivative at
`t = 1` vanishes (the 2D Fisher information matrix at a single `τ` is singular). -/
theorem gaussian_mean_var_fixed_thresh_deriv_zero (τ μ₁ σ₁ : ℝ) (hσ₁ : 0 < σ₁) :
    deriv (fun t : ℝ ↦ cdf (gaussianMeanVar (τ - t * (τ - μ₁)) (t * σ₁)) τ) 1 = 0 := by
  have hev : (fun t : ℝ ↦ cdf (gaussianMeanVar (τ - t * (τ - μ₁)) (t * σ₁)) τ) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ cdf (gaussianReal 0 1) ((τ - μ₁) / σ₁) := by
    refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1)) fun t ht ↦ ?_
    dsimp only
    rw [cdf_gaussianMeanVar_eq (mul_pos ht hσ₁) τ]
    congr 1
    field_simp [ht.ne', hσ₁.ne']
    ring
  exact ((hasDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq hev).deriv

/-! ### 3. Poisson Smooth CDF Polynomials, Discrete Stability, and ARL / LLR Bounds -/

/-- Smooth Poisson CDF polynomial `θ ↦ ∑ j ≤ k, exp(-θ) * θ^j / j!` agreeing with
`cdf (poissonRealFamily θ) k` for `θ ≥ 0`. -/
noncomputable def poissonCdfPoly (k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), Real.exp (-θ) * θ ^ j / (j ! : ℝ)

theorem poissonCdfPoly_def (k : ℕ) (θ : ℝ) :
    poissonCdfPoly k θ =
      ∑ j ∈ Finset.range (k + 1), Real.exp (-θ) * θ ^ j / (j ! : ℝ) := (rfl)

theorem poissonCdfPoly_contDiff (k : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (poissonCdfPoly k) := by
  refine ContDiff.sum fun j _ ↦ ?_
  exact ((Real.contDiff_exp.comp contDiff_neg).mul (contDiff_id.pow j)).div_const _

theorem poissonCdfPoly_eq_cdf_of_floor {τ θ : ℝ} (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) :
    poissonCdfPoly ⌊τ⌋₊ θ = cdf (poissonRealFamily θ) τ := by
  rw [← bitProb_one, poisson_bitProb_one hθ hτ, poissonCdfPoly_def]

theorem poissonCdfPoly_eq_cdf {k : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) :
    poissonCdfPoly k θ = cdf (poissonRealFamily θ) (k : ℝ) := by
  simpa [Nat.floor_natCast] using poissonCdfPoly_eq_cdf_of_floor hθ (Nat.cast_nonneg k)

theorem poissonCdfPoly_mem_Ioo {k : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    poissonCdfPoly k θ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : poissonCdfPoly k θ = 1 - TauCeti.regularizedGamma ((k : ℝ) + 1) (θ.toNNReal : ℝ) := by
    rw [poissonCdfPoly_def,
      ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton θ.toNNReal k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [poissonMeasure_real_singleton, Real.coe_toNNReal θ hθ.le]
  rw [h1, Real.coe_toNNReal θ hθ.le]
  exact ⟨sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _),
    sub_lt_self _ (TauCeti.regularizedGamma_pos (by positivity) hθ)⟩

private lemma poisson_oneBitKL_mem_image (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) {k : ℕ}
    (hk : k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊) :
    oneBitKL poissonRealFamily θ₀ θ (k : ℝ) ∈
      oneBitKL poissonRealFamily θ₀ θ '' Set.Icc τ_min τ_max := by
  simp only [Finset.mem_Icc] at hk
  rcases eq_or_lt_of_le hk.1 with rfl | hlt
  · exact ⟨τ_min, ⟨le_rfl, hle⟩, poisson_oneBitKL_eq_floor θ₀ θ hτ₀⟩
  · refine ⟨(k : ℝ), ⟨?_, ?_⟩, rfl⟩
    · have h1 : τ_min < (⌊τ_min⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one τ_min
      have h2 : (⌊τ_min⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith
    · exact (show (k : ℝ) ≤ (⌊τ_max⌋₊ : ℝ) by exact_mod_cast hk.2).trans
        (Nat.floor_le (hτ₀.trans hle))

private lemma poisson_oneBitKL_bddAbove (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    BddAbove (oneBitKL poissonRealFamily θ₀ θ '' Set.Icc τ_min τ_max) := by
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  refine ⟨S_idx.sup' hS_ne (fun j ↦ oneBitKL poissonRealFamily θ₀ θ (j : ℝ)), ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  rw [poisson_oneBitKL_eq_floor θ₀ θ (hτ₀.trans hτ.1)]
  have hmem : ⌊τ⌋₊ ∈ S_idx :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩
  exact Finset.le_sup' (s := S_idx) (fun j ↦ oneBitKL poissonRealFamily θ₀ θ (j : ℝ)) hmem

private lemma poisson_oneBitKL_le_max (θ₀ θ : ℝ) {τ_min τ_max : ℝ}
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) {k : ℕ}
    (hk : k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊) :
    oneBitKL poissonRealFamily θ₀ θ (k : ℝ) ≤ maxOneBitKL poissonRealFamily θ₀ θ τ_min τ_max := by
  obtain ⟨τ, hτ, hτ_eq⟩ := poisson_oneBitKL_mem_image θ₀ θ hτ₀ hle hk
  rw [← hτ_eq]
  exact oneBitKL_le_maxOneBitKL (poisson_oneBitKL_bddAbove θ₀ θ hτ₀ hle) hτ

/-- Local optimality stability of the Poisson 1-bit KL cutoff (`ITW_Final_Final.tex:599-601`,
`sec:Poisson`): if `k_star` uniquely maximizes `k ↦ oneBitKL poissonRealFamily θ₀ θ₁ k` over
`Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊`, then for all `θ > 0` sufficiently close to `θ₁`,
`⌊aquteOptThresh ... θ⌋₊ = k_star` and `oneBitKL ... θ₁ (aquteOptThresh ... θ) = maxOneBitKL`. -/
theorem poisson_opt_cutoff_stable_near {θ₀ θ₁ τ_min τ_max : ℝ} {k_star : ℕ}
    (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    (hk_mem : k_star ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊)
    (hk_strict : ∀ k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊, k ≠ k_star →
      oneBitKL poissonRealFamily θ₀ θ₁ (k : ℝ) <
        oneBitKL poissonRealFamily θ₀ θ₁ (k_star : ℝ)) :
    ∃ r > 0, ∀ θ ∈ Metric.ball θ₁ r, 0 < θ →
      ⌊aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ⌋₊ = k_star ∧
        oneBitKL poissonRealFamily θ₀ θ₁
            (aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ) =
          maxOneBitKL poissonRealFamily θ₀ θ₁ τ_min τ_max := by
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  let f : ℕ → ℝ → ℝ := fun k θ ↦ oneBitKL poissonRealFamily θ₀ θ (k : ℝ)
  have hf_cont : ∀ k : ℕ, ContinuousAt (f k) θ₁ := fun k ↦ by
    let g : ℝ → ℝ := fun θ ↦ binaryKLDiv (poissonCdfPoly k θ) (poissonCdfPoly k θ₀)
    have hg_cont : Continuous g := continuousOn_binaryKLDiv_prod.comp_continuous
      ((poissonCdfPoly_contDiff k).continuous.prodMk continuous_const)
      fun θ ↦ ⟨trivial, poissonCdfPoly_mem_Ioo hθ₀⟩
    have hev : f k =ᶠ[𝓝 θ₁] g := by
      refine Filter.Eventually.mono (isOpen_Ioi.mem_nhds hθ₁) fun θ ht ↦ ?_
      simp only [f, g, oneBitKL_def, klDistance_def, poissonCdfPoly_eq_cdf ht.le,
        poissonCdfPoly_eq_cdf hθ₀.le]
    exact hg_cont.continuousAt.congr hev.symm
  have hev_all : ∀ᶠ θ in 𝓝 θ₁, ∀ k ∈ S_idx.erase k_star, f k θ < f k_star θ := by
    rw [Finset.eventually_all]
    intro k hk
    have hk_in : k ∈ S_idx := Finset.mem_of_mem_erase hk
    have hne : k ≠ k_star := Finset.ne_of_mem_erase hk
    exact Filter.Tendsto.eventually_lt (hf_cont k) (hf_cont k_star) (hk_strict k hk_in hne)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  refine ⟨r, hr_pos, fun θ hθ_ball _ ↦ ?_⟩
  let τ_opt := aquteOptThresh poissonRealFamily θ₀ τ_min τ_max θ
  have hτ_mem : τ_opt ∈ Set.Icc τ_min τ_max := aquteOptThresh_mem hle
  have hτ_nn : 0 ≤ τ_opt := hτ₀.trans hτ_mem.1
  have hk_opt_mem : ⌊τ_opt⌋₊ ∈ S_idx :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ_mem.1, Nat.floor_mono hτ_mem.2⟩
  have hk_eq : ⌊τ_opt⌋₊ = k_star := by
    by_contra hne
    have hopt_max := poisson_aquteOptThresh_eq_max θ₀ θ hτ₀ hle
    have hk_le : f k_star θ ≤ f ⌊τ_opt⌋₊ θ := by
      have h1 := poisson_oneBitKL_le_max θ₀ θ hτ₀ hle hk_mem
      rw [← hopt_max, poisson_oneBitKL_eq_floor θ₀ θ hτ_nn] at h1
      exact h1
    have hlt := hr_ball θ hθ_ball ⌊τ_opt⌋₊ (Finset.mem_erase.mpr ⟨hne, hk_opt_mem⟩)
    linarith
  refine ⟨hk_eq, ?_⟩
  rw [poisson_oneBitKL_eq_floor θ₀ θ₁ hτ_nn, hk_eq]
  obtain ⟨k_m, hk_m_mem, hk_m_eq⟩ := poisson_exists_int_opt_thresh_general θ₀ θ₁ hτ₀ hle
  rw [← hk_m_eq]
  by_cases hkm : k_m = k_star
  · rw [hkm]
  · exfalso
    have hlt := hk_strict k_m hk_m_mem hkm
    have hle' := poisson_oneBitKL_le_max θ₀ θ₁ hτ₀ hle hk_mem
    rw [← hk_m_eq] at hle'
    linarith

private lemma aquteLLR_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteLLR P_X Θ₁ θ₀ w hle init n ω =
      Real.log (bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)
          (aquteEst P_X Θ₁ θ₀ w hle init n ω)
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) /
        bitProb P_X (bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω) θ₀
          (threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) n ω)) :=
  rfl

/-- Under `Θ₁ ⊆ (0, ∞)` compact nonempty and `0 ≤ τ_min ≤ τ_max`, the sliding-window Poisson
1-bit MLE `aquteEst` belongs to `Θ₁`. -/
theorem poisson_aquteEst_mem {Θ₁ : Set ℝ} (θ₀ : ℝ) (w : ℕ) {τ_min τ_max : ℝ}
    (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω ∈ Θ₁ := by
  refine aquteEst_mem poissonRealFamily θ₀ w hle init hΘ₁ hΘ₁_ne (fun τ hτ ↦ ?_)
    (fun θ hθ τ hτ ↦ ?_) n ω
  · have hτ_nn : 0 ≤ τ := hτ₀.trans hτ.1
    refine (poissonCdfPoly_contDiff ⌊τ⌋₊).continuous.continuousOn.congr fun θ hθ ↦ ?_
    exact (poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ).le hτ_nn).symm
  · have hτ_nn : 0 ≤ τ := hτ₀.trans hτ.1
    rw [← poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ).le hτ_nn]
    exact poissonCdfPoly_mem_Ioo (hΘ₁_pos hθ)

/-- Lemma `lem:arl` for the Poisson family `poissonRealFamily` on compact `Θ₁ ⊆ (0, ∞)` and
`0 ≤ τ_min ≤ τ_max`: `ENNReal.ofReal γ < arl` for all `γ > 1` and `w > 0`. -/
theorem poisson_aquteStop_arl_gt {Θ₁ : Set ℝ} {θ₀ : ℝ} {w : ℕ} (hw : 0 < w)
    {τ_min τ_max : ℝ} (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty)
    (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    (init : QuantizationPolicy τ_min τ_max) {γ : ℝ} (hγ : 1 < γ) :
    ENNReal.ofReal γ < arl poissonRealFamily θ₀
      (aquteStop poissonRealFamily Θ₁ θ₀ w hle init (Real.log γ)) := by
  refine aquteStop_arl_gt poissonRealFamily hw hle init hγ hΘ₁ hΘ₁_ne (fun τ hτ ↦ ?_)
    (fun θ hθ τ hτ ↦ ?_)
  · have hτ_nn : 0 ≤ τ := hτ₀.trans hτ.1
    refine (poissonCdfPoly_contDiff ⌊τ⌋₊).continuous.continuousOn.congr fun θ hθ ↦ ?_
    exact (poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ).le hτ_nn).symm
  · have hτ_nn : 0 ≤ τ := hτ₀.trans hτ.1
    rw [← poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ).le hτ_nn]
    exact poissonCdfPoly_mem_Ioo (hΘ₁_pos hθ)

/-- Uniform bound on `|aquteLLR|` for the Poisson family `poissonRealFamily` on compact nonempty
`Θ₁ ⊆ (0, ∞)`, `0 < θ₀`, and `0 ≤ τ_min ≤ τ_max`. -/
theorem poisson_abs_aquteLLR_le {Θ₁ : Set ℝ} (θ₀ : ℝ) {τ_min τ_max : ℝ}
    (hΘ₁ : IsCompact Θ₁) (hΘ₁_ne : Θ₁.Nonempty) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hθ₀ : 0 < θ₀) (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ (w : ℕ) (hle' : τ_min ≤ τ_max)
      (init : QuantizationPolicy τ_min τ_max) (n : ℕ) (path : ℕ → ℝ),
      |aquteLLR poissonRealFamily Θ₁ θ₀ w hle' init n path| ≤ M₀ := by
  obtain ⟨δ, hδ, hbounds⟩ := poisson_satisfies_A3 hΘ₁ hΘ₁_pos hτ₀ hle
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  let g₀ : ℕ → ℝ := fun k ↦ min (poissonCdfPoly k θ₀) (1 - poissonCdfPoly k θ₀)
  let δ₀ : ℝ := S_idx.inf' hS_ne g₀
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff hS_ne]
    intro k _
    have hk := poissonCdfPoly_mem_Ioo (k := k) hθ₀
    exact lt_min hk.1 (sub_pos.mpr hk.2)
  let M₀ : ℝ := max |Real.log δ| |Real.log δ₀| + 1
  refine ⟨M₀, by positivity, fun w hle' init n path ↦ ?_⟩
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle' init
  let θ_hat := aquteEst poissonRealFamily Θ₁ θ₀ w hle' init n path
  let τ := threshSeq pol n path
  let b := bitSeq pol n path
  have hθ_hat : θ_hat ∈ Θ₁ :=
    poisson_aquteEst_mem θ₀ w hΘ₁ hΘ₁_ne hΘ₁_pos hτ₀ hle' init n path
  have hτ : τ ∈ Set.Icc τ_min τ_max := threshSeq_mem_Icc pol n path
  have hτ_nn : 0 ≤ τ := hτ₀.trans hτ.1
  have hb := bitSeq_eq_one_or_neg_one pol n path
  have hp_lo : δ ≤ bitProb poissonRealFamily b θ_hat τ := by
    rcases hbounds θ_hat hθ_hat τ hτ with ⟨h1, h2⟩
    rcases hb with hb1 | hb2
    · simpa [b, hb1] using h1
    · simpa [b, hb2] using le_sub_comm.mpr h2
  have hfloor_mem : ⌊τ⌋₊ ∈ S_idx :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩
  have hq_eq : cdf (poissonRealFamily θ₀) τ = poissonCdfPoly ⌊τ⌋₊ θ₀ :=
    (poissonCdfPoly_eq_cdf_of_floor hθ₀.le hτ_nn).symm
  have hq_lo : δ₀ ≤ bitProb poissonRealFamily b θ₀ τ := by
    have hinf : δ₀ ≤ g₀ ⌊τ⌋₊ := Finset.inf'_le g₀ hfloor_mem
    rcases hb with hb1 | hb2
    · rw [show b = 1 from hb1, bitProb_one, hq_eq]
      exact hinf.trans (min_le_left _ _)
    · rw [show b = -1 from hb2, bitProb_neg_one, hq_eq]
      exact hinf.trans (min_le_right _ _)
  have hq_pos : 0 < bitProb poissonRealFamily b θ₀ τ := lt_of_lt_of_le hδ₀_pos hq_lo
  have hdiv_lo : δ ≤ bitProb poissonRealFamily b θ_hat τ / bitProb poissonRealFamily b θ₀ τ := by
    rw [le_div_iff₀ hq_pos]
    exact (mul_le_mul_of_nonneg_left (bitProb_le_one poissonRealFamily b θ₀ τ) hδ.1.le).trans
      (by simpa using hp_lo)
  have hdiv_hi : bitProb poissonRealFamily b θ_hat τ / bitProb poissonRealFamily b θ₀ τ ≤ 1 / δ₀ :=
    div_le_div₀ zero_le_one (bitProb_le_one poissonRealFamily b θ_hat τ) hδ₀_pos hq_lo
  have hlog_lo : Real.log δ ≤ aquteLLR poissonRealFamily Θ₁ θ₀ w hle' init n path := by
    rw [aquteLLR_eq]; exact Real.log_le_log hδ.1 hdiv_lo
  have hlog_hi : aquteLLR poissonRealFamily Θ₁ θ₀ w hle' init n path ≤ -Real.log δ₀ := by
    rw [aquteLLR_eq, ← Real.log_inv, ← one_div]
    exact Real.log_le_log (div_pos (lt_of_lt_of_le hδ.1 hp_lo) hq_pos) hdiv_hi
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [le_max_left |Real.log δ| |Real.log δ₀|, neg_abs_le (Real.log δ)]
  · linarith [le_max_right |Real.log δ| |Real.log δ₀|, neg_le_abs (Real.log δ₀)]

end Papers.arxiv_2608_18391
