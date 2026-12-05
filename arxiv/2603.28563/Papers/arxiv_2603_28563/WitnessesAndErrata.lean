module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28563.ConverseLowerBound
public import Papers.arxiv_2603_28563.PAUCBCuSumOptimality
public import Papers.arxiv_2603_28563.UCBCuSumOptimality
public import Papers.arxiv_2603_28563.UnknownDistributions
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Density

/-!
# Intended-Domain Witnesses and Source-Errata Counterexamples

This module constructs concrete unit-variance Gaussian multi-channel bandit quickest change
detection models (`BanditQCDModel ℝ K`) on Lebesgue measure `volume`, proves that they satisfy
`HasSubgaussianLLR` and `HasTwoSidedSubgaussianLLR`, and instantiates the main optimality and
converse theorems (`ucbCuSum_asymptotic_optimality`, `wadd_converse_lower_bound`,
`paUcbCuSum_asymptotic_optimality_of_unique`, `paUcbCuSum_asymptotic_bound_general`, and
`paUcbGlrPolicy`). It also provides compiling counterexamples on these models for the three
technical discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2603_28563.gaussianBanditModel`: $K$-channel unit-variance Gaussian shift
  model with pre-change law $\mathcal{N}(0, 1)$ and post-change law $\mathcal{N}(\mu_a, 1)$ on
  each arm `a : Fin K` (`μ a ≠ 0`).
* `Papers.arxiv_2603_28563.hasSubgaussianLLR_gaussianBanditModel`: proof that
  `gaussianBanditModel μ hμ` satisfies `HasSubgaussianLLR` with variance proxy
  $v = \max_{a \in [K]} \mu_a^2$.
* `Papers.arxiv_2603_28563.gaussianModel2`, `Papers.arxiv_2603_28563.gaussianModel3`:
  concrete two-arm ($\mu = (1, 2)$) and three-arm tied-optimum ($\mu = (1, 2, 2)$) Gaussian
  models instantiating all main optimality, converse, and unknown-distribution declarations.
* `Papers.arxiv_2603_28563.erratum1_unaffected_arm_gap_counterexample`,
  `Papers.arxiv_2603_28563.erratum2_tied_optimal_arms_counterexample`,
  `Papers.arxiv_2603_28563.erratum3_off_diagonal_indicator_counterexample`: compiling
  counterexamples on `gaussianModel2` and `gaussianModel3`.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`):

* Section 2: `gaussianBanditModel`,
  `hasSubgaussianLLR_gaussianBanditModel`, `gaussianModel2`, `gaussianModel3`.
* Sections 3–5: non-vacuity instantiations on
  `gaussianModel2` and `gaussianModel3`.
* Appendix A:
  `erratum1_unaffected_arm_gap_counterexample`, `erratum2_tied_optimal_arms_counterexample`,
  `erratum3_off_diagonal_indicator_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of the three discrepancies
demonstrated by `erratum1_unaffected_arm_gap_counterexample`,
`erratum2_tied_optimal_arms_counterexample`, and `erratum3_off_diagonal_indicator_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_28563

/-! ### Unit-Variance Gaussian Bandit QCD Models -/

/-- Unit-variance $K$-channel Gaussian shift model on `ℝ` with pre-change density
`gaussianPDFReal 0 1` ($\mathcal{N}(0, 1)$) and post-change density `gaussianPDFReal (μ a) 1`
($\mathcal{N}(\mu_a, 1)$) relative to Lebesgue measure `volume`. -/
noncomputable def gaussianBanditModel {K : ℕ} (μ : Fin K → ℝ) (_hμ : ∀ a, μ a ≠ 0) :
    BanditQCDModel ℝ K where
  domMeasure := volume
  sigmaFinite_domMeasure := inferInstance
  preDensity _ := gaussianPDFReal 0 1
  postDensity a := gaussianPDFReal (μ a) 1
  measurable_preDensity _ := measurable_gaussianPDFReal 0 1
  measurable_postDensity a := measurable_gaussianPDFReal (μ a) 1
  nonneg_preDensity _ x := gaussianPDFReal_nonneg 0 1 x
  nonneg_postDensity a x := gaussianPDFReal_nonneg (μ a) 1 x
  integral_preDensity _ := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  integral_postDensity a := integral_gaussianPDFReal_eq_one (μ a) one_ne_zero
  support_equiv a x := by
    have h0 : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    have h1 : gaussianPDFReal (μ a) 1 x ≠ 0 := (gaussianPDFReal_pos (μ a) 1 x one_ne_zero).ne'
    simp [h0, h1]

/-- For `gaussianBanditModel μ hμ`, the pre-change measure of arm `a` is `gaussianReal 0 1`. -/
theorem gaussianBanditModel_preMeasure {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ a, μ a ≠ 0) (a : Fin K) :
    (gaussianBanditModel μ hμ).preMeasure a = gaussianReal 0 1 := by
  rw [BanditQCDModel.preMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rfl

/-- For `gaussianBanditModel μ hμ`, the post-change measure of arm `a` is
`gaussianReal (μ a) 1`. -/
theorem gaussianBanditModel_postMeasure {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ a, μ a ≠ 0) (a : Fin K) :
    (gaussianBanditModel μ hμ).postMeasure a = gaussianReal (μ a) 1 := by
  rw [BanditQCDModel.postMeasure_def, gaussianReal_of_var_ne_zero (μ a) one_ne_zero]
  rfl

/-- Closed-form log-likelihood ratio $\mathrm{LLR}(a, x) = \mu_a x - \mu_a^2 / 2$ for the
unit-variance Gaussian shift model. -/
theorem gaussianBanditModel_llr {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ a, μ a ≠ 0) (a : Fin K) (x : ℝ) :
    (gaussianBanditModel μ hμ).llr a x = μ a * x - (μ a) ^ 2 / 2 := by
  rw [BanditQCDModel.llr_def]
  dsimp only [gaussianBanditModel]
  rw [gaussianPDFReal_def (μ a) 1, gaussianPDFReal_def 0 1]
  have hsqrt : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_div_mul_left _ _ hsqrt, ← Real.exp_sub, Real.log_exp]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring

/-- Forward KL divergence $D(\mathcal{N}(\mu_a, 1) \,\|\, \mathcal{N}(0, 1)) = \mu_a^2 / 2$. -/
theorem gaussianBanditModel_klDiv {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ a, μ a ≠ 0) (a : Fin K) :
    (gaussianBanditModel μ hμ).klDiv a = (μ a) ^ 2 / 2 := by
  rw [BanditQCDModel.klDiv_eq_integral_postMeasure, gaussianBanditModel_postMeasure]
  simp_rw [gaussianBanditModel_llr]
  have hint1 : Integrable (fun x : ℝ ↦ μ a * x) (gaussianReal (μ a) 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul (μ a)
  have hint2 : Integrable (fun _ : ℝ ↦ (μ a) ^ 2 / 2) (gaussianReal (μ a) 1) :=
    integrable_const _
  rw [integral_sub hint1 hint2, integral_const_mul, integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul]
  ring

/-- Reverse KL divergence $D(\mathcal{N}(0, 1) \,\|\, \mathcal{N}(\mu_a, 1)) = \mu_a^2 / 2$. -/
theorem gaussianBanditModel_revKlDiv {K : ℕ} (μ : Fin K → ℝ) (hμ : ∀ a, μ a ≠ 0) (a : Fin K) :
    (gaussianBanditModel μ hμ).revKlDiv a = (μ a) ^ 2 / 2 := by
  rw [BanditQCDModel.revKlDiv_eq_integral_preMeasure, gaussianBanditModel_preMeasure, integral_neg]
  simp_rw [gaussianBanditModel_llr]
  have hint1 : Integrable (fun x : ℝ ↦ μ a * x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul (μ a)
  have hint2 : Integrable (fun _ : ℝ ↦ (μ a) ^ 2 / 2) (gaussianReal 0 1) :=
    integrable_const _
  rw [integral_sub hint1 hint2, integral_const_mul, integral_id_gaussianReal, integral_const,
    probReal_univ, one_smul]
  ring

/-- Every unit-variance Gaussian shift model with nonzero post-change means satisfies
`HasSubgaussianLLR` with variance proxy $v = \max_{a \in [K]} \mu_a^2$. -/
theorem hasSubgaussianLLR_gaussianBanditModel {K : ℕ} [NeZero K] (μ : Fin K → ℝ)
    (hμ : ∀ a, μ a ≠ 0) :
    HasSubgaussianLLR (gaussianBanditModel μ hμ)
      (Finset.univ.sup' Finset.univ_nonempty fun a : Fin K ↦ (μ a) ^ 2) where
  nonneg_v := by
    obtain ⟨a₀, _⟩ := Finset.univ_nonempty (α := Fin K)
    exact (sq_nonneg (μ a₀)).trans
      (Finset.le_sup' (fun a : Fin K ↦ (μ a) ^ 2) (Finset.mem_univ a₀))
  klDiv_pos a := by
    rw [gaussianBanditModel_klDiv]
    exact div_pos (sq_pos_of_ne_zero (hμ a)) two_pos
  integrable_llr_mul_postDensity a := by
    have hint : Integrable (fun x : ℝ ↦ (gaussianBanditModel μ hμ).llr a x)
        (gaussianReal (μ a) 1) := by
      simp_rw [gaussianBanditModel_llr]
      exact ((memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul (μ a)).sub
        (integrable_const _)
    rw [← gaussianBanditModel_postMeasure μ hμ a, BanditQCDModel.postMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        ((gaussianBanditModel μ hμ).measurable_postDensity a).aemeasurable
        (ae_of_all _ ((gaussianBanditModel μ hμ).nonneg_postDensity a))] at hint
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  integrable_exp_mul_postDensity a θ := by
    have hint : Integrable
        (fun x : ℝ ↦ Real.exp (θ * ((gaussianBanditModel μ hμ).llr a x -
          (gaussianBanditModel μ hμ).klDiv a))) (gaussianReal (μ a) 1) := by
      have hbase := (integrable_exp_mul_gaussianReal (μ := μ a) (v := 1) (θ * μ a)).const_mul
        (Real.exp (-θ * (μ a) ^ 2))
      refine hbase.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [gaussianBanditModel_llr, gaussianBanditModel_klDiv, ← Real.exp_add]
      congr 1; ring
    rw [← gaussianBanditModel_postMeasure μ hμ a, BanditQCDModel.postMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        ((gaussianBanditModel μ hμ).measurable_postDensity a).aemeasurable
        (ae_of_all _ ((gaussianBanditModel μ hμ).nonneg_postDensity a))] at hint
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  log_mgf_le a θ := by
    let M := gaussianBanditModel μ hμ
    have hint_eq : ∫ x, Real.exp (θ * (M.llr a x - M.klDiv a)) * M.postDensity a x ∂M.domMeasure =
        Real.exp (((μ a) ^ 2) / 2 * θ ^ 2) := by
      have hdom : M.domMeasure = volume := rfl
      have hpost : M.postDensity a = gaussianPDFReal (μ a) 1 := rfl
      rw [hdom, hpost]
      have hrew : (fun x : ℝ ↦ Real.exp (θ * (M.llr a x - M.klDiv a)) * gaussianPDFReal (μ a) 1 x) =
          fun x : ℝ ↦ gaussianPDFReal (μ a) 1 x •
            (Real.exp (-θ * (μ a) ^ 2) * Real.exp ((θ * μ a) * x)) := by
        ext x
        rw [smul_eq_mul, mul_comm (gaussianPDFReal (μ a) 1 x), ← Real.exp_add,
          gaussianBanditModel_llr, gaussianBanditModel_klDiv]
        congr 2; ring
      rw [hrew, ← integral_gaussianReal_eq_integral_smul one_ne_zero, integral_const_mul]
      have hmgf : ∫ x : ℝ, Real.exp ((θ * μ a) * x) ∂(gaussianReal (μ a) 1) =
          Real.exp (μ a * (θ * μ a) + ((1 : ℝ≥0) : ℝ) * (θ * μ a) ^ 2 / 2) := by
        have h := congrFun (mgf_fun_id_gaussianReal (μ := μ a) (v := 1)) (θ * μ a)
        simpa [mgf] using h
      rw [hmgf, ← Real.exp_add]
      congr 1; simp only [NNReal.coe_one]; ring
    rw [hint_eq, Real.log_exp]
    have hle : (μ a) ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun b : Fin K ↦ (μ b) ^ 2 :=
      Finset.le_sup' (fun b : Fin K ↦ (μ b) ^ 2) (Finset.mem_univ a)
    nlinarith [sq_nonneg θ]

/-! ### Concrete Two-Arm and Three-Arm Non-Vacuity Witnesses -/

/-- Means `(1, 2)` for the two-arm Gaussian witness model. -/
def witnessMeans2 : Fin 2 → ℝ := ![1, 2]

lemma witnessMeans2_ne_zero (a : Fin 2) : witnessMeans2 a ≠ 0 := by
  fin_cases a <;> norm_num [witnessMeans2]

/-- Two-arm unit-variance Gaussian model with pre-change law $\mathcal{N}(0, 1)$ and post-change
laws $\mathcal{N}(1, 1)$ on arm `0` and $\mathcal{N}(2, 1)$ on arm `1`. -/
noncomputable def gaussianModel2 : BanditQCDModel ℝ 2 :=
  gaussianBanditModel witnessMeans2 witnessMeans2_ne_zero

/-- Variance proxy `v = 4` for `gaussianModel2`. -/
theorem hasSubgaussianLLR_gaussianModel2 : HasSubgaussianLLR gaussianModel2 4 := by
  have h := hasSubgaussianLLR_gaussianBanditModel witnessMeans2 witnessMeans2_ne_zero
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun a : Fin 2 ↦ (witnessMeans2 a) ^ 2) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · fin_cases a <;> norm_num [witnessMeans2]
    · have hle := Finset.le_sup' (fun a : Fin 2 ↦ (witnessMeans2 a) ^ 2)
        (Finset.mem_univ (1 : Fin 2))
      norm_num [witnessMeans2] at hle; exact hle
  rwa [hsup] at h

/-- On `gaussianModel2` with affected subset `A_set = {1}`, arm `1` is the unique optimal
affected arm with $D(f_{1,1} \| f_{1,0}) = 2$, and `ucbCuSum_asymptotic_optimality`,
`wadd_converse_lower_bound`, and `paUcbCuSum_asymptotic_optimality_of_unique` apply
non-vacuously. -/
theorem witness_instantiation_gaussianModel2 {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    (gaussianModel2.klDiv 1 = 2 ∧ gaussianModel2.maxKL ({1} : Finset (Fin 2)) = 2) ∧
    (∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ W : ℕ, W₀ ≤ W → ∀ γ : ℝ, 1 < γ → (W : ℝ) ≤ δ * Real.log γ →
        ENNReal.ofReal γ ≤
          gaussianModel2.mtfa (cuSumStoppingTime gaussianModel2 (ucbCuSumPolicy gaussianModel2 4 W)
            (Real.log γ)) ∧
        gaussianModel2.wadd ({1} : Finset (Fin 2)) (ucbCuSumPolicy gaussianModel2 4 W)
          (cuSumStoppingTime gaussianModel2 (ucbCuSumPolicy gaussianModel2 4 W) (Real.log γ)) ≤
          ENNReal.ofReal ((1 + ε) * (Real.log γ / 2))) ∧
    (∃ γ₀ : ℝ, 1 < γ₀ ∧ ∀ γ : ℝ, γ₀ ≤ γ →
      ∀ (A : ControlPolicy ℝ 2) (T : SampleSpace ℝ 2 → WithTop ℕ),
        IsStoppingTime A.filtration T →
        ENNReal.ofReal γ ≤ gaussianModel2.mtfa T →
        ENNReal.ofReal ((1 - ε) * (Real.log γ / 2)) ≤
          gaussianModel2.wadd ({1} : Finset (Fin 2)) A T) ∧
    (∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ W : ℕ, W₀ ≤ W → ∀ γ : ℝ, 1 < γ → (W : ℝ) ≤ δ * Real.log γ →
        let A := paUcbCuSumPolicy gaussianModel2 4 W
        let T := paCuSumStoppingTime gaussianModel2 A (Real.log γ)
        ENNReal.ofReal γ ≤ gaussianModel2.mtfa T ∧
        gaussianModel2.wadd ({1} : Finset (Fin 2)) A T ≤
          ENNReal.ofReal ((1 + ε) * (Real.log γ / 2))) := by
  have hkl1 : gaussianModel2.klDiv 1 = 2 := by
    rw [gaussianModel2, gaussianBanditModel_klDiv]; norm_num [witnessMeans2]
  have hmax : gaussianModel2.maxKL ({1} : Finset (Fin 2)) = 2 := by
    rw [gaussianModel2.maxKL_of_nonempty (Finset.singleton_nonempty 1), Finset.sup'_singleton, hkl1]
  have hsg := hasSubgaussianLLR_gaussianModel2
  have hA : ({1} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 1
  have hunique : ∀ a ∈ ({1} : Finset (Fin 2)), a ≠ 1 →
      gaussianModel2.klDiv a < gaussianModel2.klDiv 1 := by
    intro a ha hne
    have ha1 : a = 1 := Finset.mem_singleton.mp ha
    exact absurd ha1 hne
  refine ⟨⟨hkl1, hmax⟩, ?_, ?_, ?_⟩
  · simpa only [hmax] using ucbCuSum_asymptotic_optimality gaussianModel2 hsg hA hε.1
  · simpa only [hmax] using wadd_converse_lower_bound gaussianModel2 hsg hA hε
  · simpa only [hkl1] using
      paUcbCuSum_asymptotic_optimality_of_unique hsg (Finset.mem_singleton_self 1) hunique hε.1

/-- Means `(1, 2, 2)` for the three-arm tied-optimum Gaussian witness model. -/
def witnessMeans3 : Fin 3 → ℝ := ![1, 2, 2]

lemma witnessMeans3_ne_zero (a : Fin 3) : witnessMeans3 a ≠ 0 := by
  fin_cases a <;> norm_num [witnessMeans3]

/-- Three-arm unit-variance Gaussian model with pre-change law $\mathcal{N}(0, 1)$ and
post-change laws $\mathcal{N}(1, 1)$ on arm `0` and $\mathcal{N}(2, 1)$ on arms `1, 2`. -/
noncomputable def gaussianModel3 : BanditQCDModel ℝ 3 :=
  gaussianBanditModel witnessMeans3 witnessMeans3_ne_zero

/-- Variance proxy `v = 4` for `gaussianModel3`. -/
theorem hasSubgaussianLLR_gaussianModel3 : HasSubgaussianLLR gaussianModel3 4 := by
  have h := hasSubgaussianLLR_gaussianBanditModel witnessMeans3 witnessMeans3_ne_zero
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun a : Fin 3 ↦ (witnessMeans3 a) ^ 2) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · fin_cases a <;> norm_num [witnessMeans3]
    · have hle := Finset.le_sup' (fun a : Fin 3 ↦ (witnessMeans3 a) ^ 2)
        (Finset.mem_univ (1 : Fin 3))
      norm_num [witnessMeans3] at hle; exact hle
  rwa [hsup] at h

/-- Non-vacuity instantiation of `paUcbCuSum_asymptotic_bound_general` on `gaussianModel3` with
affected subset `A_set = {1, 2}` ($m_{\mathrm{opt}} = 2$, $I_{\mathcal{A}} = 2$). -/
theorem witness_instantiation_gaussianModel3 {ε : ℝ} (hε : 0 < ε) :
    ((optimalAffectedArms gaussianModel3 ({1, 2} : Finset (Fin 3))).card = 2 ∧
      gaussianModel3.maxKL ({1, 2} : Finset (Fin 3)) = 2) ∧
    (∃ W₀ : ℕ, 2 ≤ W₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ W : ℕ, W₀ ≤ W → ∀ γ : ℝ, 1 < γ → (W : ℝ) ≤ δ * Real.log γ →
        let A := paUcbCuSumPolicy gaussianModel3 4 W
        let T := paCuSumStoppingTime gaussianModel3 A (Real.log γ)
        ENNReal.ofReal γ ≤ gaussianModel3.mtfa T ∧
        gaussianModel3.wadd ({1, 2} : Finset (Fin 3)) A T ≤
          ENNReal.ofReal ((1 + ε) * (2 * (Real.log γ / 2)))) := by
  have hkl1 : gaussianModel3.klDiv 1 = 2 := by
    rw [gaussianModel3, gaussianBanditModel_klDiv]; norm_num [witnessMeans3]
  have hkl2 : gaussianModel3.klDiv 2 = 2 := by
    rw [gaussianModel3, gaussianBanditModel_klDiv]; norm_num [witnessMeans3]
  have hA : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  have hmax : gaussianModel3.maxKL ({1, 2} : Finset (Fin 3)) = 2 := by
    rw [gaussianModel3.maxKL_of_nonempty hA]
    refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> linarith
    · exact le_of_eq_of_le hkl1.symm
        (Finset.le_sup' (fun a : Fin 3 ↦ gaussianModel3.klDiv a) (by simp))
  have hopt_eq : optimalAffectedArms gaussianModel3 ({1, 2} : Finset (Fin 3)) = {1, 2} := by
    ext a
    rw [optimalAffectedArms_def]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmax]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hkl1⟩
      · exact ⟨Or.inr rfl, hkl2⟩
  have hcard : (optimalAffectedArms gaussianModel3 ({1, 2} : Finset (Fin 3))).card = 2 := by
    rw [hopt_eq]; decide
  refine ⟨⟨hcard, hmax⟩, ?_⟩
  have hbound := paUcbCuSum_asymptotic_bound_general hasSubgaussianLLR_gaussianModel3 hA hε
  obtain ⟨W₀, hW₀, δ, hδ, hmain⟩ := hbound
  refine ⟨W₀, hW₀, δ, hδ, fun W hW γ hγ hw_δ ↦ ?_⟩
  have h1 := hmain W hW γ hγ hw_δ
  dsimp only at h1 ⊢
  rw [hcard, hmax] at h1
  norm_num at h1 ⊢
  exact h1

/-- Non-vacuity instantiation of `paUcbGlrPolicy` and `isStoppingTime_paUcbGlrStoppingTime`
from Section 5 (`UnknownDistributions.lean`) with Bernoulli threshold indicator
`fun x ↦ if 0 ≤ x then 1 else 0` on `SampleSpace ℝ 3`. -/
theorem witness_instantiation_paUcbGlr (W : ℕ) (b : ℝ) :
    IsStoppingTime
      (paUcbGlrPolicy 3 W (fun x : ℝ ↦ if 0 ≤ x then 1 else 0)
        (measurable_const.ite measurableSet_Ici measurable_const)).filtration
      (paUcbGlrStoppingTime 3 W (fun x : ℝ ↦ if 0 ≤ x then 1 else 0) b) :=
  isStoppingTime_paUcbGlrStoppingTime 3 W (fun x : ℝ ↦ if 0 ≤ x then 1 else 0)
    (measurable_const.ite measurableSet_Ici measurable_const) b

/-! ### Compiling Counterexamples for Source Discrepancies (`arXiv:2603.28563v1`) -/

/-- **Erratum 1 counterexample (`lem:E1_upp_UCB_CuSum` Eq. (25) &
`lem:E1_upp_PA_UCB_CuSum` Eq. (34))**: defining $\Delta_a = I_{\mathcal{A}} - D(f_{a,1} \| f_{a,0})$
uniformly across all $a \in [K]$ rather than $I_{\mathcal{A}} - (-D(f_{a,0} \| f_{a,1}))$ for
unaffected arms $a \notin \mathcal{A}$ yields $\Delta_1 = -3/2 < 0$ on `gaussianModel2` with
$\mathcal{A} = \{0\}$ (and $\Delta_1 = 0$ on `gaussianBanditModel ![2, 2]`), whereas the true drift
gap `gaussianModel2.armGap {0} 1` is `5/2 > 0`. -/
theorem erratum1_unaffected_arm_gap_counterexample :
    let A_set : Finset (Fin 2) := {0}
    let I_A := gaussianModel2.maxKL A_set
    let paperGap_arm1 := I_A - gaussianModel2.klDiv 1
    let trueGap_arm1 := gaussianModel2.armGap A_set 1
    paperGap_arm1 = -3 / 2 ∧ paperGap_arm1 < 0 ∧ trueGap_arm1 = 5 / 2 ∧ 0 < trueGap_arm1 := by
  have hkl0 : gaussianModel2.klDiv 0 = 1 / 2 := by
    rw [gaussianModel2, gaussianBanditModel_klDiv]; norm_num [witnessMeans2]
  have hkl1 : gaussianModel2.klDiv 1 = 2 := by
    rw [gaussianModel2, gaussianBanditModel_klDiv]; norm_num [witnessMeans2]
  have hrev1 : gaussianModel2.revKlDiv 1 = 2 := by
    rw [gaussianModel2, gaussianBanditModel_revKlDiv]; norm_num [witnessMeans2]
  have hmax : gaussianModel2.maxKL ({0} : Finset (Fin 2)) = 1 / 2 := by
    rw [gaussianModel2.maxKL_of_nonempty (Finset.singleton_nonempty 0), Finset.sup'_singleton, hkl0]
  have hgap : gaussianModel2.armGap ({0} : Finset (Fin 2)) 1 = 5 / 2 := by
    rw [BanditQCDModel.armGap_def, gaussianModel2.armMean_of_notMem (by simp), hmax, hrev1]
    ring
  dsimp only
  rw [hmax, hkl1, hgap]
  norm_num

/-- **Erratum 2 counterexample (`thm:PA_UCB_CuSum_opt` Eq. (19) &
`lem:E1_upp_PA_UCB_CuSum` Eq. (34)–(38))**: on `gaussianModel3` with affected subset
$\mathcal{A} = \{1, 2\}$, both arms `1` and `2` achieve the maximum KL divergence
$I_{\mathcal{A}} = 2$ ($m_{\mathrm{opt}} = 2$), so both have zero gap
`gaussianModel3.armGap {1, 2} a = 0`. When a causal policy alternates pulls evenly between arms `1`
and `2` across a block of length $2 m$ on a sample path with observations $x = 2$, each single-arm
block LLR equals $2 m = (W / 2) I_{\mathcal{A}} < W I_{\mathcal{A}}$. -/
theorem erratum2_tied_optimal_arms_counterexample (m : ℕ) (hm : 0 < m) :
    let A_set : Finset (Fin 3) := {1, 2}
    let altPolicy : ControlPolicy ℝ 3 :=
      { action := fun t _ ↦ if Even t then (1 : Fin 3) else (2 : Fin 3)
        adapted := fun _ ↦ measurable_const }
    let ω₀ : SampleSpace ℝ 3 := fun _ ↦ (2 : ℝ)
    gaussianModel3.armGap A_set 1 = 0 ∧
    gaussianModel3.armGap A_set 2 = 0 ∧
    (optimalAffectedArms gaussianModel3 A_set).card = 2 ∧
    blockArmLLR gaussianModel3 altPolicy (2 * m) 1 0 ω₀ = (m : ℝ) * 2 ∧
    blockArmLLR gaussianModel3 altPolicy (2 * m) 1 0 ω₀ <
      ((2 * m : ℕ) : ℝ) * gaussianModel3.maxKL A_set := by
  have hkl1 : gaussianModel3.klDiv 1 = 2 := by
    rw [gaussianModel3, gaussianBanditModel_klDiv]; norm_num [witnessMeans3]
  have hkl2 : gaussianModel3.klDiv 2 = 2 := by
    rw [gaussianModel3, gaussianBanditModel_klDiv]; norm_num [witnessMeans3]
  have hmax : gaussianModel3.maxKL ({1, 2} : Finset (Fin 3)) = 2 := by
    have hA : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
    rw [gaussianModel3.maxKL_of_nonempty hA]
    refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> linarith
    · exact le_of_eq_of_le hkl1.symm
        (Finset.le_sup' (fun a : Fin 3 ↦ gaussianModel3.klDiv a) (by simp))
  have hgap1 : gaussianModel3.armGap ({1, 2} : Finset (Fin 3)) 1 = 0 := by
    rw [BanditQCDModel.armGap_def, gaussianModel3.armMean_of_mem (by simp), hmax, hkl1, sub_self]
  have hgap2 : gaussianModel3.armGap ({1, 2} : Finset (Fin 3)) 2 = 0 := by
    rw [BanditQCDModel.armGap_def, gaussianModel3.armMean_of_mem (by simp), hmax, hkl2, sub_self]
  have hcard : (optimalAffectedArms gaussianModel3 ({1, 2} : Finset (Fin 3))).card = 2 := by
    have heq : optimalAffectedArms gaussianModel3 ({1, 2} : Finset (Fin 3)) = {1, 2} := by
      ext a
      rw [optimalAffectedArms_def]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmax]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [heq]; decide
  let altPolicy : ControlPolicy ℝ 3 :=
    { action := fun t _ ↦ if Even t then (1 : Fin 3) else (2 : Fin 3)
      adapted := fun _ ↦ measurable_const }
  let ω₀ : SampleSpace ℝ 3 := fun _ ↦ (2 : ℝ)
  have hllr1 : gaussianModel3.llr 1 2 = 2 := by
    rw [gaussianModel3, gaussianBanditModel_llr]; norm_num [witnessMeans3]
  have hblock : blockArmLLR gaussianModel3 altPolicy (2 * m) 1 0 ω₀ = (m : ℝ) * 2 := by
    rw [blockArmLLR_def, zero_mul, zero_add]
    have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range (2 * k),
        if altPolicy.action j ω₀ = 1 then gaussianModel3.llr 1 (ω₀ (j, 1)) else 0) =
        (k : ℝ) * 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hev : Even (2 * k) := even_two_mul k
        have hodd : ¬ Even (2 * k + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hev
        have hact0 : altPolicy.action (2 * k) ω₀ = 1 := ite_eq_left hev
        have hact1 : altPolicy.action (2 * k + 1) ω₀ = 2 := ite_eq_right hodd
        simp only [hact0, ↓reduceIte, hact1, show (2 : Fin 3) ≠ 1 by decide, ω₀, hllr1]
        push_cast; ring
    rw [← Finset.range_eq_Ico, one_mul]
    exact hsum m
  refine ⟨hgap1, hgap2, hcard, hblock, ?_⟩
  rw [hblock, hmax]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  push_cast; linarith

/-- **Erratum 3 counterexample (`lem:E1_upp_UCB_CuSum` Eq. (26) &
`lem:E1_upp_PA_UCB_CuSum` Eq. (39))**: dropping action indicators
$\mathbb{I}\{A_j = a^*\} \mathbb{I}\{A_k = a^*\} \le 1$ inside the off-diagonal expansion of
$\mathbb{E}[Y_{a^*, i}^2 \mid \mathcal{G}_{i-1}]$ can reverse the inequality when one LLR factor
is positive and the other is negative (for instance on `gaussianModel2` at $a^* = 1$ with
$x_0 = 2, x_1 = 0$ and $A_0 = 0, A_1 = 1$). -/
theorem erratum3_off_diagonal_indicator_counterexample :
    let ind₀ : ℝ := 0
    let ind₁ : ℝ := 1
    let llr₀ := gaussianModel2.llr 1 2
    let llr₁ := gaussianModel2.llr 1 0
    llr₀ = 2 ∧ llr₁ = -2 ∧ llr₀ * llr₁ < (ind₀ * llr₀) * (ind₁ * llr₁) := by
  have h0 : gaussianModel2.llr 1 2 = 2 := by
    rw [gaussianModel2, gaussianBanditModel_llr]; norm_num [witnessMeans2]
  have h1 : gaussianModel2.llr 1 0 = -2 := by
    rw [gaussianModel2, gaussianBanditModel_llr]; norm_num [witnessMeans2]
  dsimp only
  rw [h0, h1]
  norm_num

end Papers.arxiv_2603_28563
