module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04199.GaussianAdvancedCases

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Bayesian Adversarial Privacy: One-Bit Global Optimality and Universal Corner

Formalizes the optimality analysis of the one-bit release mechanism in Section 5 and
Supplementary Material Section S10 ("When does the one-bit release attain the global optimum?")
of `arXiv:2603.04199v2` (`supp_body.tex:1097-1182`,
`sections/gaussian_example_v5.tex:102-111, 144, 168, 199, 242-246`), under standard Lean axioms.

## Main declarations

- Structural bounds: `concaveOn_binaryBayesRiskFun`, `gauss_bobBayesRiskReal_full_le`,
  `gauss_dataPosterior_integral_eq`, `gauss_eveBayesRiskReal_le_null_of_jensen`,
  `gauss_eveIndicatorBayesRiskReal_le_null`, `gauss_eveMeanBayesRiskReal_le_null`,
  `gauss_eveMaxBayesRiskReal_le_null`.
- Universal corner: `gaussCornerRisk`, `gaussNull_bobBayesRiskReal_eq_compl`,
  `gauss_bobFull_lt_bobNull`, `gaussNull_eveMeanBayesRiskReal_pos`,
  `gaussNull_eveMaxBayesRiskReal_pos`, `gaussCornerRisk_le_aliceBayesRiskReal`,
  `gaussCornerRisk_eq_aliceBayesRiskReal_iff`,
  `gaussCornerRisk_le_aliceBayesRiskReal_mean`, `gaussCornerRisk_eq_aliceBayesRiskReal_mean_iff`,
  `gaussCornerRisk_le_aliceBayesRiskReal_max`, `gaussCornerRisk_eq_aliceBayesRiskReal_max_iff`.
- Two-point Jensen and corner band at $\tau = 1 / 2$: `twoPoint_binaryBayesRiskFun_eq_iff`,
  `twoPoint_sameSide_half_iff_not_mem_Ioo`, `gaussOneBit_half_eveIndicator_eq_null_iff`,
  `gaussOneBit_half_aliceIndicator_eq_corner_iff`,
  `gaussOneBit_half_aliceIndicator_eq_corner_band_iff`.
- Mean adversary in closed form and main-text witness: `gaussOneBit_half_marginal_true_eq`,
  `gaussOneBit_eveMean_eq_null_iff`, `gaussOneBit_half_eveMean_eq_null_iff`,
  `gaussOneBit_half_aliceMean_eq_corner_iff`, `gaussOneBitPlateauTauMin`,
  `gaussOneBitPlateauTauMax`, `gaussOneBit_eveMean_plateau_of_gt_half`,
  `gaussOneBit_eveMean_plateau_of_lt_half`, `gaussOneBit_eveMean_lt_of_eq_half`,
  `gaussOneBitPlateauTauMin_eq_half_iff`, `gaussOneBitPlateauTauMax_eq_half_iff`,
  `gaussOneBit_mainText_mean_beta`, `gaussOneBit_mainText_mean_priorProb_mem_Ioo`,
  `gaussOneBit_mainText_mean_corner_strictly_lost`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Function TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2603_04199

/-! ### Internal Helpers -/

section PrivateHelpers

private lemma nnreal_mk_ne_zero {v : ℝ} (hv : 0 < v) : NNReal.mk v hv.le ≠ 0 :=
  fun h ↦ hv.ne' (congrArg NNReal.toReal h)

private lemma continuous_binaryBayesRiskFun : Continuous binaryBayesRiskFun := by
  have h : binaryBayesRiskFun = fun p : ℝ ↦ min p (1 - p) := funext binaryBayesRiskFun_def
  rw [h]; fun_prop

private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma measurable_finMax_lp {n : ℕ} (hn : 0 < n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp) := by
  have h : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ s.sup' hs x.ofLp) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
    | cons i t hi ht ih =>
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (Finset.cons i t hi).sup' _ x.ofLp) =
        fun x ↦ max (x i) (t.sup' ht x.ofLp) from funext fun x ↦ Finset.sup'_cons ..]
      exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i).max ih
  exact h Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma toReal_lintegral_prob_eq_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ a, f a ≤ 1) :
    (∫⁻ a, f a ∂μ).toReal = ∫ a, (f a).toReal ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hf.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal <| lintegral_congr fun a ↦
    (ENNReal.ofReal_toReal ((h1 a).trans_lt ENNReal.one_lt_top).ne).symm

private lemma bayesRisk_le_one_ne_top {Ω H D : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace D] [Nonempty D] (L : Ω → D → ℝ) (κ : Kernel Ω H) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hL_bd : ∀ ω d, L ω d ≤ 1) :
    bayesRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ μ ≠ ⊤ := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hle := bayesRisk_le_avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ
    (Kernel.const H (Measure.dirac d₀)) μ
  have havg : avgRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ
      (Kernel.const H (Measure.dirac d₀)) μ ≤ μ Set.univ := by
    rw [avgRisk]
    calc ∫⁻ ω, ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) ∂μ
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω ↦ by
          calc ∫⁻ d, ENNReal.ofReal (L ω d) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω)
              ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((Kernel.const H (Measure.dirac d₀) ∘ₖ κ) ω) :=
                lintegral_mono fun d ↦ by simpa using ENNReal.ofReal_le_ofReal (hL_bd ω d)
            _ = 1 := by simp
      _ = μ Set.univ := by simp
  exact ((hle.trans havg).trans_lt (measure_lt_top μ Set.univ)).ne

private lemma posterior_real_integral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {A : Set α} (hA : MeasurableSet A) :
    ∫ y, ((κ†μ) y).real A ∂(κ ∘ₘ μ) = μ.real A := by
  have hswap := congrFun (congrArg DFunLike.coe (compProd_posterior_eq_map_swap (μ := μ) (κ := κ)))
    (Set.univ ×ˢ A)
  rw [Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ,
    Measure.map_apply measurable_swap (MeasurableSet.univ.prod hA),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hA MeasurableSet.univ] at hswap
  have hones : ∫⁻ x in A, κ x Set.univ ∂μ = μ A := by simp [measure_univ]
  rw [hones] at hswap
  have hreal := congrArg ENNReal.toReal hswap
  rw [toReal_lintegral_prob_eq_integral _ (Kernel.measurable_coe _ hA) (fun _ ↦ prob_le_one),
    ← measureReal_def] at hreal
  simpa only [measureReal_def] using hreal

private lemma integral_bool_eq_add (ν : Measure Bool) [IsFiniteMeasure ν] (f : Bool → ℝ) :
    ∫ j : Bool, f j ∂ν = ν.real {false} * f false + ν.real {true} * f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]
  simp [smul_eq_mul]

private lemma nullRelease_comp_eq_dirac {n : ℕ} (σ₀ : ℝ) :
    nullRelease (EuclideanSpace ℝ (Fin n)) ∘ₘ (gaussDataKernel n ∘ₘ gaussPrior σ₀) =
      Measure.dirac () := by
  ext t ht
  rw [Measure.bind_apply ht (Kernel.aemeasurable _)]
  simp [nullRelease_apply, measure_univ]

private lemma nullRelease_dataPosterior_eq {n : ℕ} (σ₀ : ℝ) :
    dataPosterior (gaussDataKernel n) (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) () =
      gaussDataKernel n ∘ₘ gaussPrior σ₀ := by
  rw [dataPosterior_apply]
  have h := compProd_posterior_eq_map_swap (μ := gaussDataKernel n ∘ₘ gaussPrior σ₀)
    (κ := nullRelease (EuclideanSpace ℝ (Fin n)))
  ext s hs
  have h1 := congrFun (congrArg DFunLike.coe h) (Set.univ ×ˢ s)
  rw [Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.restrict_univ,
    Measure.map_apply measurable_swap (MeasurableSet.univ.prod hs),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hs MeasurableSet.univ,
    nullRelease_comp_eq_dirac, lintegral_dirac] at h1
  simpa [nullRelease_apply, measure_univ] using h1

private lemma eveIndicator_null_eq {n : ℕ} (σ₀ : ℝ) {S : EuclideanSpace ℝ (Fin n) → Bool}
    (hS : Measurable S) :
    eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S x) d) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      binaryBayesRiskFun ((gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true}) := by
  rw [eveBayesRiskReal_indicator_eq_integral _ _ _ hS, nullRelease_comp_eq_dirac, integral_dirac,
    nullRelease_dataPosterior_eq]

private lemma eveIndicator_full_eq_zero {n : ℕ} (σ₀ : ℝ) {S : EuclideanSpace ℝ (Fin n) → Bool}
    (hS : Measurable S) :
    eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S x) d) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) = 0 := by
  rw [eveBayesRiskReal_def]
  have hle : bayesRisk (fun x d ↦ ENNReal.ofReal (binaryZeroOneLoss (S x) d))
      (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussDataKernel n ∘ₘ gaussPrior σ₀) ≤ 0 := by
    calc bayesRisk (fun x d ↦ ENNReal.ofReal (binaryZeroOneLoss (S x) d))
          (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussDataKernel n ∘ₘ gaussPrior σ₀)
        ≤ avgRisk (fun x d ↦ ENNReal.ofReal (binaryZeroOneLoss (S x) d))
            (fullRelease (EuclideanSpace ℝ (Fin n))) (Kernel.deterministic S hS)
            (gaussDataKernel n ∘ₘ gaussPrior σ₀) :=
          bayesRisk_le_avgRisk _ _ (Kernel.deterministic S hS) _
      _ = 0 := by
          rw [avgRisk, fullRelease_def, Kernel.comp_id]
          have hzero : ∀ x : EuclideanSpace ℝ (Fin n),
              ∫⁻ d, ENNReal.ofReal (binaryZeroOneLoss (S x) d)
                ∂(Kernel.deterministic S hS x) = 0 := fun x ↦ by
            rw [Kernel.deterministic_apply, lintegral_dirac]
            simp [binaryZeroOneLoss_self]
          simp [hzero]
  rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]

private lemma quantile_gaussianReal_zero_one_half : (gaussianReal 0 1).quantile (1 / 2) = 0 :=
  Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    (cdf_gaussianReal_self 0 one_ne_zero) (by norm_num)

private lemma quantile_gaussianReal_zero_one_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [quantile_gaussianReal_zero_one hu', quantile_gaussianReal_zero_one hu,
    show 2 * (1 - u) - 1 = -(2 * u - 1) by ring, Real.erfInv_neg, mul_neg]

private lemma cdf_gaussianReal_zero_one_le_iff_le_quantile {u x : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) x ≤ u ↔ x ≤ (gaussianReal 0 1).quantile u := by
  have hstrict := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hcq := Measure.cdf_quantile (gaussianReal 0 1) continuous_cdf_gaussianReal_zero_one hu.1 hu.2
  conv_lhs => rw [← hcq]
  exact hstrict.le_iff_le

private lemma gaussOneBitThreshold_div_sqrt_predVar {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀) =
      ((gaussianReal 0 1).quantile τ + c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀) /
        (√(n : ℝ) * σ₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (0 : ℝ) < (n : ℝ) * σ₀ ^ 2 + 1 := by positivity
  have hv_eq : gaussPostVarFull n σ₀ = σ₀ ^ 2 / ((n : ℝ) * σ₀ ^ 2 + 1) := by
    rw [gaussPostVarFull_def]; field_simp [hσ₀.ne', h1.ne']; ring
  have hpred_eq : gaussMeanPredVar n σ₀ = ((n : ℝ) * σ₀ ^ 2 + 1) / (n : ℝ) := by
    rw [gaussMeanPredVar_def]; field_simp [hn_pos.ne']
  have hsqv : √(gaussPostVarFull n σ₀) = σ₀ / √((n : ℝ) * σ₀ ^ 2 + 1) := by
    rw [hv_eq, Real.sqrt_div (sq_nonneg σ₀), Real.sqrt_sq hσ₀.le]
  have hsqp : √(gaussMeanPredVar n σ₀) = √((n : ℝ) * σ₀ ^ 2 + 1) / √(n : ℝ) := by
    rw [hpred_eq, Real.sqrt_div h1.le]
  rw [gaussOneBitThreshold_def, quantile_gaussianReal_zero_one_one_sub hτ, hsqv, hv_eq, hsqp]
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq1_ne : √((n : ℝ) * σ₀ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsqn_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsq1_sq : √((n : ℝ) * σ₀ ^ 2 + 1) ^ 2 = (n : ℝ) * σ₀ ^ 2 + 1 := Real.sq_sqrt h1.le
  field_simp [hn_pos.ne', hσ₀.ne', h1.ne', hsqn_ne, hsq1_ne]
  rw [show σ₀ ^ 2 * (n : ℝ) + 1 = (n : ℝ) * σ₀ ^ 2 + 1 by ring, hsqn_sq, hsq1_sq]
  ring

private lemma gaussOneBit_shift_ratio {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀ / (√(n : ℝ) * σ₀) =
      c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (0 : ℝ) < (n : ℝ) * σ₀ ^ 2 + 1 := by positivity
  have hpred_eq : gaussMeanPredVar n σ₀ = ((n : ℝ) * σ₀ ^ 2 + 1) / (n : ℝ) := by
    rw [gaussMeanPredVar_def]; field_simp [hn_pos.ne']
  rw [hpred_eq, Real.sqrt_div h1.le]
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hσ₀.ne', hsqn_ne]

private lemma gaussOneBitThreshold_half_div_sqrt_predVar {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    gaussOneBitThreshold n σ₀ c_B (1 / 2) / √(gaussMeanPredVar n σ₀) =
      c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2 := by
  rw [gaussOneBitThreshold_div_sqrt_predVar hn hσ₀ c_B (by norm_num),
    quantile_gaussianReal_zero_one_half, zero_add, gaussOneBit_shift_ratio hn hσ₀ c_B]

private lemma plateau_cdf_eq_half_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1)
        (√(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile u -
          c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀) = 1 / 2 ↔
      u = cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2) := by
  have hns : 0 < √(n : ℝ) * σ₀ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hσ₀
  rw [← cdf_gaussianReal_self (0 : ℝ) one_ne_zero,
    (strictMono_cdf_gaussianReal 0 one_ne_zero).injective.eq_iff, sub_eq_zero,
    show √(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile u =
        c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀ ↔
      (gaussianReal 0 1).quantile u =
        c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀ / (√(n : ℝ) * σ₀) by
      exact ⟨fun h ↦ eq_div_of_mul_eq hns.ne' (by linarith),
        fun h ↦ by rw [h]; field_simp [hns.ne']⟩,
    gaussOneBit_shift_ratio hn hσ₀ c_B]
  constructor
  · intro hq
    have hcdf := congrArg (cdf (gaussianReal 0 1)) hq
    rwa [Measure.cdf_quantile (gaussianReal 0 1)
      continuous_cdf_gaussianReal_zero_one hu.1 hu.2] at hcdf
  · intro hu_eq
    rw [hu_eq]
    exact Measure.quantile_cdf (gaussianReal 0 1)
      ((strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

end PrivateHelpers

/-! ### 1. Structural Bounds and Concavity (Section S10, `supp_body.tex:1105-1118`) -/

section StructuralBounds

/-- Concavity of the binary $0$--$1$ Bayes risk curve $r(u) = \min(u, 1 - u)$
(`supp_body.tex:1113`). -/
theorem concaveOn_binaryBayesRiskFun : ConcaveOn ℝ Set.univ binaryBayesRiskFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [binaryBayesRiskFun_def, smul_eq_mul]
  refine le_min
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) ?_
  have h1 : a * min x (1 - x) + b * min y (1 - y) ≤ a * (1 - x) + b * (1 - y) :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  linarith

/-- Bob's structural lower bound (`supp_body.tex:1106-1111`): for any Markov release mechanism
$q$, $R_B(\pi, q^{\mathrm{full}}) \le R_B(\pi, q)$. -/
theorem gauss_bobBayesRiskReal_full_le {H : Type*} [MeasurableSpace H] (n : ℕ) (σ₀ c_B : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ≤
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) q (gaussPrior σ₀) := by
  rw [bobBayesRiskReal_def, bobBayesRiskReal_def]
  have hcomp : q ∘ₖ gaussDataKernel n =
      q ∘ₖ (fullRelease (EuclideanSpace ℝ (Fin n)) ∘ₖ gaussDataKernel n) := by
    rw [fullRelease_def, Kernel.id_comp]
  have hle : bayesRisk (fun θ d ↦ ENNReal.ofReal (gaussBobLoss c_B θ d))
      (fullRelease (EuclideanSpace ℝ (Fin n)) ∘ₖ gaussDataKernel n) (gaussPrior σ₀) ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (gaussBobLoss c_B θ d))
        (q ∘ₖ gaussDataKernel n) (gaussPrior σ₀) := by
    rw [hcomp]; exact bayesRisk_le_bayesRisk_comp _ _ _ q
  exact ENNReal.toReal_mono
    (bayesRisk_le_one_ne_top (gaussBobLoss c_B) (q ∘ₖ gaussDataKernel n) (gaussPrior σ₀)
      (fun θ d ↦ by rw [gaussBobLoss_def]; exact binaryZeroOneLoss_le_one _ _))
    hle

/-- Tower rule for Eve's posterior probability (`supp_body.tex:1112-1113`): for any measurable
binary target $S$ and Markov mechanism $q$,
$\mathbb{E}[\mathbb{P}(S(X) = 1 \mid \eta)] = \mathbb{P}(S(X) = 1)$. -/
theorem gauss_dataPosterior_integral_eq {H : Type*} [MeasurableSpace H] (n : ℕ) (σ₀ : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q]
    {S : EuclideanSpace ℝ (Fin n) → Bool} (hS : Measurable S) :
    ∫ η, (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real {x | S x = true}
        ∂(q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) =
      (gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true} := by
  have hA : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | S x = true} :=
    hS (measurableSet_singleton true)
  simpa only [dataPosterior_apply] using
    posterior_real_integral_eq (gaussDataKernel n ∘ₘ gaussPrior σ₀) q hA

/-- Eve's structural upper bound via Jensen's inequality (`supp_body.tex:1112-1118`):
for any measurable binary target $S$ and Markov mechanism $q$,
$\mathbb{E}[r(\kappa(\eta))] \le r(p)$. -/
theorem gauss_eveBayesRiskReal_le_null_of_jensen {H : Type*} [MeasurableSpace H] (n : ℕ) (σ₀ : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q]
    {S : EuclideanSpace ℝ (Fin n) → Bool} (hS : Measurable S) :
    ∫ η, binaryBayesRiskFun
          ((dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real {x | S x = true})
        ∂(q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀) ≤
      binaryBayesRiskFun ((gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true}) := by
  set μ_η := q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀
  set A : Set (EuclideanSpace ℝ (Fin n)) := {x | S x = true}
  have hA : MeasurableSet A := hS (measurableSet_singleton true)
  set κ : H → ℝ := fun η ↦ (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) η).real A
  have hκ_meas : Measurable κ := by
    have h1 : κ = fun η ↦ (((q†(gaussDataKernel n ∘ₘ gaussPrior σ₀)) η) A).toReal := by
      ext η; simp [κ, dataPosterior_apply, measureReal_def]
    rw [h1]; exact (Kernel.measurable_coe _ hA).ennreal_toReal
  have hκ_int : Integrable κ μ_η :=
    Integrable.of_bound hκ_meas.aestronglyMeasurable 1 (ae_of_all _ fun η ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hrκ_int : Integrable (binaryBayesRiskFun ∘ κ) μ_η :=
    Integrable.of_bound (continuous_binaryBayesRiskFun.measurable.comp hκ_meas).aestronglyMeasurable
      (1 / 2) (ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, Function.comp_apply,
          abs_of_nonneg (binaryBayesRiskFun_nonneg measureReal_nonneg measureReal_le_one)]
        exact binaryBayesRiskFun_le_half _)
  have hjensen := concaveOn_binaryBayesRiskFun.le_map_integral
    continuous_binaryBayesRiskFun.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hκ_int hrκ_int
  rwa [gauss_dataPosterior_integral_eq n σ₀ q hS] at hjensen

/-- General indicator-adversary upper bound: $R_E(\pi, q) \le R_E(\pi, q^\dagger)$. -/
theorem gauss_eveIndicatorBayesRiskReal_le_null {H : Type*} [MeasurableSpace H] (n : ℕ) (σ₀ : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q]
    {S : EuclideanSpace ℝ (Fin n) → Bool} (hS : Measurable S) :
    eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S x) d) (gaussDataKernel n) q (gaussPrior σ₀) ≤
      eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S x) d) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  rw [eveBayesRiskReal_indicator_eq_integral _ _ _ hS, eveIndicator_null_eq σ₀ hS]
  exact gauss_eveBayesRiskReal_le_null_of_jensen n σ₀ q hS

/-- Mean-adversary upper bound (`supp_body.tex:1114-1118`):
$R_E(\pi, q) \le R_E(\pi, q^\dagger)$ for any Markov mechanism $q$. -/
theorem gauss_eveMeanBayesRiskReal_le_null {H : Type*} [MeasurableSpace H] (n : ℕ) (σ₀ c_E : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) q (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  have hL : gaussEveMeanLoss (n := n) c_E =
      fun x d ↦ binaryZeroOneLoss (decide (c_E < sampleMean x.ofLp)) d :=
    funext fun x ↦ funext fun d ↦ gaussEveMeanLoss_def c_E x d
  rw [hL]
  exact gauss_eveIndicatorBayesRiskReal_le_null n σ₀ q
    (measurable_decide_lt (measurable_sampleMean_euclidean n) c_E)

/-- Maximum-adversary upper bound (`supp_body.tex:1114-1118`):
$R_E(\pi, q) \le R_E(\pi, q^\dagger)$ for any Markov mechanism $q$. -/
theorem gauss_eveMaxBayesRiskReal_le_null {H : Type*} [MeasurableSpace H] {n : ℕ} (hn : 0 < n)
    (σ₀ c_E : ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n) q (gaussPrior σ₀) ≤
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  have hL : gaussEveMaxLoss hn c_E =
      fun x d ↦ binaryZeroOneLoss
        (decide (c_E < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x.ofLp)) d :=
    funext fun x ↦ funext fun d ↦ gaussEveMaxLoss_def hn c_E x d
  rw [hL]
  exact gauss_eveIndicatorBayesRiskReal_le_null n σ₀ q
    (measurable_decide_lt (measurable_finMax_lp hn) c_E)

end StructuralBounds

/-! ### 2. Universal Corner (Section S10, `supp_body.tex:1120-1129`,
  Section 5, `sections/gaussian_example_v5.tex:102-108`) -/

section UniversalCorner

/-- Universal corner lower bound $R_A^\star = 2 R_B^{\mathrm{full}} - \min(\pi, 1 - \pi)$
where $\pi = \bar\Phi(c_B / \sigma_0)$ (`supp_body.tex:1125`,
`sections/gaussian_example_v5.tex:104`). -/
def gaussCornerRisk (n : ℕ) (σ₀ c_B : ℝ) : ℝ :=
  2 * bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
      (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) -
    binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_B / σ₀))

lemma gaussCornerRisk_def (n : ℕ) (σ₀ c_B : ℝ) :
    gaussCornerRisk n σ₀ c_B =
      2 * bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
          (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) -
        binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_B / σ₀)) := by
  rfl

/-- Complementary-CDF form of Bob's null-release risk (`supp_body.tex:1102, 1122`):
$R_B(\pi, q^\dagger) = r(\bar\Phi(c_B / \sigma_0))$. -/
theorem gaussNull_bobBayesRiskReal_eq_compl (n : ℕ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_B / σ₀)) := by
  rw [gaussNull_bobBayesRiskReal n hσ₀ c_B, neg_div, cdf_gaussianReal_zero_one_neg]

/-- Strict gap between Bob's full-release and null-release risks for $n > 0$ and $\sigma_0 > 0$:
$R_B(\pi, q^{\mathrm{full}}) < R_B(\pi, q^\dagger)$. -/
theorem gauss_bobFull_lt_bobNull {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) <
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv_pos : 0 < gaussPostVarFull n σ₀ := gaussPostVarFull_pos hn hσ₀
  have hsqv : 0 < √(gaussPostVarFull n σ₀) := Real.sqrt_pos.mpr hv_pos
  have hpred_pos : 0 < gaussMeanPredVar n σ₀ := gaussMeanPredVar_pos hn σ₀
  set μ : Measure ℝ := gaussianReal 0 (NNReal.mk (gaussMeanPredVar n σ₀) hpred_pos.le)
  set f : ℝ → ℝ := fun xbar ↦
    cdf (gaussianReal 0 1) ((gaussPostMeanFull n σ₀ xbar - c_B) / √(gaussPostVarFull n σ₀))
  have hf_cont : Continuous f := by
    refine continuous_cdf_gaussianReal_zero_one.comp ?_
    simp only [gaussPostMeanFull_def]; fun_prop
  have hf_mono : Monotone f := fun a b hab ↦
    (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone <|
      div_le_div_of_nonneg_right (by
        rw [gaussPostMeanFull_def, gaussPostMeanFull_def]
        linarith [mul_le_mul_of_nonneg_left hab (mul_nonneg hv_pos.le hn_pos.le)]) hsqv.le
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun xbar ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hrf_int : Integrable (fun xbar ↦ binaryBayesRiskFun (f xbar)) μ :=
    Integrable.of_bound (continuous_binaryBayesRiskFun.comp hf_cont).aestronglyMeasurable (1 / 2)
      (ae_of_all _ fun xbar ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (binaryBayesRiskFun_nonneg (cdf_nonneg _ _)
          (cdf_le_one _ _))]
        exact binaryBayesRiskFun_le_half _)
  have hmean : ∫ xbar, f xbar ∂μ = cdf (gaussianReal 0 1) (-c_B / σ₀) := by
    have hmap : ∫ xbar, f xbar ∂μ =
        ∫ x, f (sampleMean x.ofLp) ∂(gaussDataKernel n ∘ₘ gaussPrior σ₀) := by
      dsimp only [μ]
      rw [← gaussDataKernel_comp_prior_map_sampleMean hn σ₀,
        integral_map (measurable_sampleMean_euclidean n).aemeasurable hf_cont.aestronglyMeasurable]
    rw [hmap]
    have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ f (sampleMean x.ofLp)) =ᵐ[gaussDataKernel n ∘ₘ
        gaussPrior σ₀]
        fun x ↦ (((gaussDataKernel n)†(gaussPrior σ₀)) x).real (Set.Ioi c_B) := by
      filter_upwards [gaussDataKernel_posterior hn hσ₀] with x hx
      rw [hx, measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero hv_pos)]; rfl
    rw [integral_congr_ae hae,
      posterior_real_integral_eq (gaussPrior σ₀) (gaussDataKernel n) measurableSet_Ioi,
      gaussPrior_def,
      measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero (sq_pos_of_pos hσ₀))]
    simp only [zero_sub, NNReal.coe_mk, Real.sqrt_sq hσ₀.le]
  rw [gaussFull_bobBayesRiskReal hn hσ₀ c_B, gaussNull_bobBayesRiskReal n hσ₀ c_B,
    binaryBayesRiskFun_def]
  have hnv_ne : gaussPostVarFull n σ₀ * (n : ℝ) ≠ 0 := (mul_pos hv_pos hn_pos).ne'
  rcases le_or_gt (cdf (gaussianReal 0 1) (-c_B / σ₀)) (1 / 2) with hle | hgt
  · rw [min_eq_left (by linarith)]
    set x₁ : ℝ := (c_B + √(gaussPostVarFull n σ₀)) / (gaussPostVarFull n σ₀ * (n : ℝ))
    have hfx₁ : (1 / 2 : ℝ) < f x₁ := by
      have heq : f x₁ = cdf (gaussianReal 0 1) 1 := by
        dsimp only [f, x₁]; rw [gaussPostMeanFull_def]; congr 1
        field_simp [hnv_ne, hsqv.ne']; ring
      rw [heq, ← cdf_gaussianReal_self (0 : ℝ) one_ne_zero]
      exact strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one
    have hgap_pos : 0 < f x₁ - binaryBayesRiskFun (f x₁) := by
      rw [binaryBayesRiskFun_def, min_eq_right (by linarith)]; linarith
    have hμ_pos : 0 < μ.real (Set.Ioi x₁) := by
      rw [measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero hpred_pos)]
      exact cdf_gaussianReal_pos 0 one_ne_zero _
    have hint_pos : 0 < ∫ xbar, (f xbar - binaryBayesRiskFun (f xbar)) ∂μ :=
      calc 0 < (f x₁ - binaryBayesRiskFun (f x₁)) * μ.real (Set.Ioi x₁) := mul_pos hgap_pos hμ_pos
        _ = ∫ _ in Set.Ioi x₁, (f x₁ - binaryBayesRiskFun (f x₁)) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ xbar in Set.Ioi x₁, (f xbar - binaryBayesRiskFun (f xbar)) ∂μ :=
              setIntegral_mono_on (integrableOn_const (by simp))
                (hf_int.sub hrf_int).integrableOn measurableSet_Ioi fun xbar hx ↦ by
                  have hfb := hf_mono (le_of_lt hx)
                  rw [binaryBayesRiskFun_def, binaryBayesRiskFun_def,
                    min_eq_right (by linarith), min_eq_right (by linarith)]; linarith
        _ ≤ ∫ xbar, (f xbar - binaryBayesRiskFun (f xbar)) ∂μ :=
              setIntegral_le_integral (hf_int.sub hrf_int) (ae_of_all _ fun xbar ↦ by
                change 0 ≤ f xbar - binaryBayesRiskFun (f xbar)
                rw [binaryBayesRiskFun_def]; linarith [min_le_left (f xbar) (1 - f xbar)])
    rw [integral_sub hf_int hrf_int, hmean] at hint_pos; linarith
  · rw [min_eq_right (by linarith)]
    set x₂ : ℝ := (c_B - √(gaussPostVarFull n σ₀)) / (gaussPostVarFull n σ₀ * (n : ℝ))
    have hfx₂ : f x₂ < 1 / 2 := by
      have heq : f x₂ = cdf (gaussianReal 0 1) (-1) := by
        dsimp only [f, x₂]; rw [gaussPostMeanFull_def]; congr 1
        field_simp [hnv_ne, hsqv.ne']; ring
      rw [heq, ← cdf_gaussianReal_self (0 : ℝ) one_ne_zero]
      exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    have hgap_pos : 0 < (1 - f x₂) - binaryBayesRiskFun (f x₂) := by
      rw [binaryBayesRiskFun_def, min_eq_left (by linarith)]; linarith
    have hμ_pos : 0 < μ.real (Set.Iic x₂) := by
      rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one _ (nnreal_mk_ne_zero hpred_pos)]
      exact cdf_gaussianReal_pos 0 one_ne_zero _
    have hint_1f : Integrable (fun xbar ↦ 1 - f xbar) μ := (integrable_const (1 : ℝ)).sub hf_int
    have hint_pos : 0 < ∫ xbar, ((1 - f xbar) - binaryBayesRiskFun (f xbar)) ∂μ :=
      calc 0 < ((1 - f x₂) - binaryBayesRiskFun (f x₂)) * μ.real (Set.Iic x₂) :=
              mul_pos hgap_pos hμ_pos
        _ = ∫ _ in Set.Iic x₂, ((1 - f x₂) - binaryBayesRiskFun (f x₂)) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ xbar in Set.Iic x₂, ((1 - f xbar) - binaryBayesRiskFun (f xbar)) ∂μ :=
              setIntegral_mono_on (integrableOn_const (by simp))
                (hint_1f.sub hrf_int).integrableOn measurableSet_Iic fun xbar hx ↦ by
                  have hfb := hf_mono hx
                  rw [binaryBayesRiskFun_def, binaryBayesRiskFun_def,
                    min_eq_left (by linarith), min_eq_left (by linarith)]; linarith
        _ ≤ ∫ xbar, ((1 - f xbar) - binaryBayesRiskFun (f xbar)) ∂μ :=
              setIntegral_le_integral (hint_1f.sub hrf_int) (ae_of_all _ fun xbar ↦ by
                change 0 ≤ (1 - f xbar) - binaryBayesRiskFun (f xbar)
                rw [binaryBayesRiskFun_def]; linarith [min_le_right (f xbar) (1 - f xbar)])
    rw [integral_sub hint_1f hrf_int, integral_sub (integrable_const (1 : ℝ)) hf_int,
      integral_const, probReal_univ, one_smul, hmean] at hint_pos
    linarith

/-- Eve's null-release risk against the sample mean is strictly positive for $n > 0$. -/
theorem gaussNull_eveMeanBayesRiskReal_pos {n : ℕ} (hn : 0 < n) (σ₀ c_E : ℝ) :
    0 < eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
      (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  rw [gaussNull_eveMeanBayesRiskReal hn σ₀ c_E, binaryBayesRiskFun_def]
  exact lt_min (cdf_gaussianReal_pos 0 one_ne_zero _)
    (sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _))

/-- Eve's null-release risk against the sample maximum is strictly positive for $n > 0$
and $\sigma_0 > 0$. -/
theorem gaussNull_eveMaxBayesRiskReal_pos {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_E : ℝ) :
    0 < eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
      (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  rw [gaussNull_eveMaxBayesRiskReal hn σ₀ c_E, binaryBayesRiskFun_def]
  set g : ℝ → ℝ := fun θ ↦ (cdf (gaussianReal 0 1) (c_E - θ)) ^ n
  have hg_cont : Continuous g :=
    (continuous_cdf_gaussianReal_zero_one.comp (continuous_const.sub continuous_id)).pow n
  have hg_nonneg : ∀ θ, 0 ≤ g θ := fun θ ↦ pow_nonneg (cdf_nonneg _ _) n
  have hg_le_one : ∀ θ, g θ ≤ 1 := fun θ ↦ pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _)
  have hg_int : Integrable g (gaussPrior σ₀) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg θ)]; exact hg_le_one θ)
  have hprior_Iic : (gaussPrior σ₀).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
    rw [← cdf_eq_real, gaussPrior_def,
      cdf_gaussianReal_self 0 (nnreal_mk_ne_zero (sq_pos_of_pos hσ₀))]
  have hprior_Ioi : (gaussPrior σ₀).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
    rw [gaussPrior_def,
      measureReal_Ioi_gaussianReal_eq_cdf _ (nnreal_mk_ne_zero (sq_pos_of_pos hσ₀))]
    simp [cdf_gaussianReal_self 0 one_ne_zero]
  have h0_pos : 0 < g 0 := pow_pos (cdf_gaussianReal_pos 0 one_ne_zero _) n
  have h0_lt : g 0 < 1 :=
    pow_lt_one₀ (cdf_nonneg _ _) (cdf_gaussianReal_lt_one 0 one_ne_zero _) hn.ne'
  have hint_pos : 0 < ∫ θ, g θ ∂(gaussPrior σ₀) :=
    calc 0 < g 0 * (gaussPrior σ₀).real (Set.Iic (0 : ℝ)) := by rw [hprior_Iic]; positivity
      _ = ∫ _ in Set.Iic (0 : ℝ), g 0 ∂(gaussPrior σ₀) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in Set.Iic (0 : ℝ), g θ ∂(gaussPrior σ₀) :=
            setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
              measurableSet_Iic fun θ hθ ↦ pow_le_pow_left₀ (cdf_nonneg _ _)
                ((strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
                  (by linarith [Set.mem_Iic.mp hθ])) n
      _ ≤ ∫ θ, g θ ∂(gaussPrior σ₀) :=
            setIntegral_le_integral hg_int (ae_of_all _ hg_nonneg)
  have hint_lt_one : ∫ θ, g θ ∂(gaussPrior σ₀) < 1 := by
    have h1 : 0 < ∫ θ, (1 - g θ) ∂(gaussPrior σ₀) :=
      calc 0 < (1 - g 0) * (gaussPrior σ₀).real (Set.Ioi (0 : ℝ)) := by
              rw [hprior_Ioi]; linarith
        _ = ∫ _ in Set.Ioi (0 : ℝ), (1 - g 0) ∂(gaussPrior σ₀) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ θ in Set.Ioi (0 : ℝ), (1 - g θ) ∂(gaussPrior σ₀) :=
              setIntegral_mono_on (integrableOn_const (by simp))
                ((integrable_const (1 : ℝ)).sub hg_int).integrableOn measurableSet_Ioi
                fun θ hθ ↦ by
                  have hle : g θ ≤ g 0 := pow_le_pow_left₀ (cdf_nonneg _ _)
                    ((strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
                      (by linarith [Set.mem_Ioi.mp hθ])) n
                  linarith
        _ ≤ ∫ θ, (1 - g θ) ∂(gaussPrior σ₀) :=
              setIntegral_le_integral ((integrable_const (1 : ℝ)).sub hg_int)
                (ae_of_all _ fun θ ↦ show 0 ≤ 1 - g θ by linarith [hg_le_one θ])
    rw [integral_sub (integrable_const (1 : ℝ)) hg_int, integral_const, probReal_univ,
      one_smul] at h1
    linarith
  exact lt_min (by linarith) (by linarith)

private lemma gaussCorner_calib_facts {D_E : Type*} [MeasurableSpace D_E] {n : ℕ} (hn : 0 < n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) (L_E : EuclideanSpace ℝ (Fin n) → D_E → ℝ)
    (hE_full : eveBayesRiskReal L_E (gaussDataKernel n) (fullRelease (EuclideanSpace ℝ (Fin n)))
      (gaussPrior σ₀) = 0)
    (hE_null_pos : 0 < eveBayesRiskReal L_E (gaussDataKernel n)
      (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀)) :
    0 < calibrationLambda (gaussBobLoss c_B) L_E (gaussDataKernel n) (gaussPrior σ₀) ∧
    calibrationLambda (gaussBobLoss c_B) L_E (gaussDataKernel n) (gaussPrior σ₀) *
        eveBayesRiskReal L_E (gaussDataKernel n) (nullRelease (EuclideanSpace ℝ (Fin n)))
          (gaussPrior σ₀) =
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
          (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) -
        bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
          (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
  have hB_lt := gauss_bobFull_lt_bobNull hn hσ₀ c_B
  rw [calibrationLambda_def, hE_full, sub_zero]
  exact ⟨div_pos (sub_pos.mpr hB_lt) hE_null_pos, div_mul_cancel₀ _ hE_null_pos.ne'⟩

/-- Universal corner lower bound (`supp_body.tex:1120-1129`,
`sections/gaussian_example_v5.tex:102-108`): under calibrated $\lambda$, for any loss $L_E$ with
$R_E^{\mathrm{full}} = 0$, $R_E^\dagger > 0$, and $R_E(\pi, q) \le R_E^\dagger$,
$R_A^\star \le R_A(\pi, q, \lambda)$. -/
theorem gaussCornerRisk_le_aliceBayesRiskReal {H D_E : Type*} [MeasurableSpace H]
    [MeasurableSpace D_E] {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ)
    (L_E : EuclideanSpace ℝ (Fin n) → D_E → ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H)
    [IsMarkovKernel q]
    (hE_full : eveBayesRiskReal L_E (gaussDataKernel n) (fullRelease (EuclideanSpace ℝ (Fin n)))
      (gaussPrior σ₀) = 0)
    (hE_null_pos : 0 < eveBayesRiskReal L_E (gaussDataKernel n)
      (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))
    (hE_le : eveBayesRiskReal L_E (gaussDataKernel n) q (gaussPrior σ₀) ≤
      eveBayesRiskReal L_E (gaussDataKernel n) (nullRelease (EuclideanSpace ℝ (Fin n)))
        (gaussPrior σ₀)) :
    gaussCornerRisk n σ₀ c_B ≤
      aliceBayesRiskReal (gaussBobLoss c_B) L_E (gaussDataKernel n) q
        (calibrationLambda (gaussBobLoss c_B) L_E (gaussDataKernel n) (gaussPrior σ₀))
        (gaussPrior σ₀) := by
  have ⟨hlam_pos, hlam_mul⟩ := gaussCorner_calib_facts hn hσ₀ c_B L_E hE_full hE_null_pos
  have hB_le := gauss_bobBayesRiskReal_full_le n σ₀ c_B q
  have hB_null := gaussNull_bobBayesRiskReal_eq_compl n hσ₀ c_B
  rw [gaussCornerRisk_def, ← hB_null, aliceBayesRiskReal_def]
  have h1 := mul_le_mul_of_nonneg_left hE_le hlam_pos.le
  linarith

/-- Necessary and sufficient condition for reaching the universal corner
(`supp_body.tex:1127-1129`): equality $R_A(\pi, q, \lambda) = R_A^\star$ holds iff both
$R_B(\pi, q) = R_B^{\mathrm{full}}$ and $R_E(\pi, q) = R_E^\dagger$. -/
theorem gaussCornerRisk_eq_aliceBayesRiskReal_iff {H D_E : Type*} [MeasurableSpace H]
    [MeasurableSpace D_E] {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ)
    (L_E : EuclideanSpace ℝ (Fin n) → D_E → ℝ) (q : Kernel (EuclideanSpace ℝ (Fin n)) H)
    [IsMarkovKernel q]
    (hE_full : eveBayesRiskReal L_E (gaussDataKernel n) (fullRelease (EuclideanSpace ℝ (Fin n)))
      (gaussPrior σ₀) = 0)
    (hE_null_pos : 0 < eveBayesRiskReal L_E (gaussDataKernel n)
      (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀))
    (hE_le : eveBayesRiskReal L_E (gaussDataKernel n) q (gaussPrior σ₀) ≤
      eveBayesRiskReal L_E (gaussDataKernel n) (nullRelease (EuclideanSpace ℝ (Fin n)))
        (gaussPrior σ₀)) :
    aliceBayesRiskReal (gaussBobLoss c_B) L_E (gaussDataKernel n) q
        (calibrationLambda (gaussBobLoss c_B) L_E (gaussDataKernel n) (gaussPrior σ₀))
        (gaussPrior σ₀) = gaussCornerRisk n σ₀ c_B ↔
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) q (gaussPrior σ₀) =
        bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
          (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
      eveBayesRiskReal L_E (gaussDataKernel n) q (gaussPrior σ₀) =
        eveBayesRiskReal L_E (gaussDataKernel n) (nullRelease (EuclideanSpace ℝ (Fin n)))
          (gaussPrior σ₀) := by
  have ⟨hlam_pos, hlam_mul⟩ := gaussCorner_calib_facts hn hσ₀ c_B L_E hE_full hE_null_pos
  have hB_le := gauss_bobBayesRiskReal_full_le n σ₀ c_B q
  have hB_null := gaussNull_bobBayesRiskReal_eq_compl n hσ₀ c_B
  rw [gaussCornerRisk_def, ← hB_null, aliceBayesRiskReal_def]
  constructor
  · intro heq
    have hmul_le := mul_le_mul_of_nonneg_left hE_le hlam_pos.le
    refine ⟨by linarith, mul_left_cancel₀ hlam_pos.ne' (by linarith)⟩
  · rintro ⟨hB_eq, hE_eq⟩
    rw [hB_eq, hE_eq, hlam_mul]; ring

/-- Universal corner lower bound specialized to the sample-mean adversary. -/
theorem gaussCornerRisk_le_aliceBayesRiskReal_mean {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B c_E : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    gaussCornerRisk n σ₀ c_B ≤
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n) q
        (calibrationLambda (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
          (gaussPrior σ₀))
        (gaussPrior σ₀) :=
  gaussCornerRisk_le_aliceBayesRiskReal hn hσ₀ c_B (gaussEveMeanLoss c_E) q
    (gaussFull_eveMeanBayesRiskReal n σ₀ c_E)
    (gaussNull_eveMeanBayesRiskReal_pos hn σ₀ c_E)
    (gauss_eveMeanBayesRiskReal_le_null n σ₀ c_E q)

/-- Universal corner equality characterization specialized to the sample-mean adversary. -/
theorem gaussCornerRisk_eq_aliceBayesRiskReal_mean_iff {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B c_E : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n) q
        (calibrationLambda (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
          (gaussPrior σ₀))
        (gaussPrior σ₀) = gaussCornerRisk n σ₀ c_B ↔
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) q (gaussPrior σ₀) =
        bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
          (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) q (gaussPrior σ₀) =
        eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
          (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) :=
  gaussCornerRisk_eq_aliceBayesRiskReal_iff hn hσ₀ c_B (gaussEveMeanLoss c_E) q
    (gaussFull_eveMeanBayesRiskReal n σ₀ c_E)
    (gaussNull_eveMeanBayesRiskReal_pos hn σ₀ c_E)
    (gauss_eveMeanBayesRiskReal_le_null n σ₀ c_E q)

/-- Universal corner lower bound specialized to the sample-maximum adversary. -/
theorem gaussCornerRisk_le_aliceBayesRiskReal_max {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B c_E : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    gaussCornerRisk n σ₀ c_B ≤
      aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n) q
        (calibrationLambda (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
          (gaussPrior σ₀))
        (gaussPrior σ₀) :=
  gaussCornerRisk_le_aliceBayesRiskReal hn hσ₀ c_B (gaussEveMaxLoss hn c_E) q
    (gaussFull_eveMaxBayesRiskReal hn σ₀ c_E)
    (gaussNull_eveMaxBayesRiskReal_pos hn hσ₀ c_E)
    (gauss_eveMaxBayesRiskReal_le_null hn σ₀ c_E q)

/-- Universal corner equality characterization specialized to the sample-maximum adversary. -/
theorem gaussCornerRisk_eq_aliceBayesRiskReal_max_iff {H : Type*} [MeasurableSpace H]
    {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B c_E : ℝ)
    (q : Kernel (EuclideanSpace ℝ (Fin n)) H) [IsMarkovKernel q] :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n) q
        (calibrationLambda (gaussBobLoss c_B) (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
          (gaussPrior σ₀))
        (gaussPrior σ₀) = gaussCornerRisk n σ₀ c_B ↔
      bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n) q (gaussPrior σ₀) =
        bobBayesRiskReal (gaussBobLoss c_B) (gaussDataKernel n)
          (fullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ∧
      eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n) q (gaussPrior σ₀) =
        eveBayesRiskReal (gaussEveMaxLoss hn c_E) (gaussDataKernel n)
          (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) :=
  gaussCornerRisk_eq_aliceBayesRiskReal_iff hn hσ₀ c_B (gaussEveMaxLoss hn c_E) q
    (gaussFull_eveMaxBayesRiskReal hn σ₀ c_E)
    (gaussNull_eveMaxBayesRiskReal_pos hn hσ₀ c_E)
    (gauss_eveMaxBayesRiskReal_le_null hn σ₀ c_E q)

end UniversalCorner

/-! ### 3. When One-Bit Release at $\tau = 1/2$ Reaches the Corner
(Section S10, `supp_body.tex:1131-1149`) -/

section TwoPointCorner

/-- Exact two-point Jensen equality characterization for $r(u) = \min(u, 1 - u)$
(`supp_body.tex:1135-1138`): for $\beta \in (0, 1)$, Jensen is tight iff $\kappa_0, \kappa_1$ lie
on the same side of $1/2$. -/
theorem twoPoint_binaryBayesRiskFun_eq_iff {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (κ₀ κ₁ : ℝ) :
    β * binaryBayesRiskFun κ₁ + (1 - β) * binaryBayesRiskFun κ₀ =
        binaryBayesRiskFun (β * κ₁ + (1 - β) * κ₀) ↔
      (κ₀ ≤ 1 / 2 ∧ κ₁ ≤ 1 / 2) ∨ (1 / 2 ≤ κ₀ ∧ 1 / 2 ≤ κ₁) := by
  have hβ0 : 0 < β := hβ.1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  simp only [binaryBayesRiskFun_def]
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    rcases le_or_gt κ₀ (1 / 2) with h0 | h0
    · have h1 : 1 / 2 < κ₁ := hnot.1 h0
      have h0' : κ₀ < 1 / 2 := lt_of_le_of_ne h0 fun h0eq ↦
        not_le.mpr (hnot.2 (le_of_eq h0eq.symm)) h1.le
      rw [min_eq_right (by linarith : 1 - κ₁ ≤ κ₁),
        min_eq_left (by linarith : κ₀ ≤ 1 - κ₀)] at heq
      have hlt : β * (1 - κ₁) + (1 - β) * κ₀ < min (β * κ₁ + (1 - β) * κ₀)
          (1 - (β * κ₁ + (1 - β) * κ₀)) := lt_min (by nlinarith) (by nlinarith)
      linarith
    · have h1 : κ₁ < 1 / 2 := hnot.2 h0.le
      rw [min_eq_left (by linarith : κ₁ ≤ 1 - κ₁),
        min_eq_right (by linarith : 1 - κ₀ ≤ κ₀)] at heq
      have hlt : β * κ₁ + (1 - β) * (1 - κ₀) < min (β * κ₁ + (1 - β) * κ₀)
          (1 - (β * κ₁ + (1 - β) * κ₀)) := lt_min (by nlinarith) (by nlinarith)
      linarith
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · have hp : β * κ₁ + (1 - β) * κ₀ ≤ 1 / 2 := by nlinarith
      rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
    · have hp : 1 / 2 ≤ β * κ₁ + (1 - β) * κ₀ := by nlinarith
      rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
      ring

/-- Closed-form band characterization under positive association $s = \kappa_1 - \kappa_0 > 0$
(`supp_body.tex:1141-1149`): with $p = \beta \kappa_1 + (1 - \beta) \kappa_0$, the two posteriors
lie on the same side of $1/2$ iff $p \notin (\frac12 - (1 - \beta) s, \frac12 + \beta s)$. -/
theorem twoPoint_sameSide_half_iff_not_mem_Ioo (β κ₀ κ₁ : ℝ) (hs : 0 < κ₁ - κ₀) :
    ((κ₀ ≤ 1 / 2 ∧ κ₁ ≤ 1 / 2) ∨ (1 / 2 ≤ κ₀ ∧ 1 / 2 ≤ κ₁)) ↔
      (β * κ₁ + (1 - β) * κ₀) ∉
        Set.Ioo (1 / 2 - (1 - β) * (κ₁ - κ₀)) (1 / 2 + β * (κ₁ - κ₀)) := by
  simp only [Set.mem_Ioo, not_and_or, not_lt]
  constructor
  · rintro (⟨_, h1⟩ | ⟨h0, _⟩)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- General binary-adversary plateau condition for the one-bit release at $\tau = 1/2$
(`supp_body.tex:1131-1139`): $R_E(\pi, q_{1/2}^{1\mathrm{bit}}) = R_E(\pi, q^\dagger)$ iff
$\kappa_0$ and $\kappa_1$ lie on the same side of $1/2$. -/
theorem gaussOneBit_half_eveIndicator_eq_null_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {S : EuclideanSpace ℝ (Fin n) → Bool} (hS : Measurable S) :
    eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S x) d) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) (gaussPrior σ₀) =
      eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S x) d) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ↔
      ((dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) false).real {x | S x = true} ≤ 1 / 2 ∧
        (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) true).real {x | S x = true} ≤ 1 / 2) ∨
      (1 / 2 ≤ (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) false).real {x | S x = true} ∧
        1 / 2 ≤ (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) true).real {x | S x = true}) := by
  set q := gaussOneBitKernel n σ₀ c_B (1 / 2)
  set μ_η := q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀
  set β := μ_η.real {true}
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
    gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B (by norm_num) true
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  have hfalse : μ_η.real {false} = 1 - β := by
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton true)]
  have htower : (gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true} =
      β * (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) true).real {x | S x = true} +
        (1 - β) *
          (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) false).real {x | S x = true} := by
    have h := gauss_dataPosterior_integral_eq n σ₀ q hS
    rw [integral_bool_eq_add, hfalse] at h; linarith
  rw [eveBayesRiskReal_indicator_eq_integral _ _ _ hS, integral_bool_eq_add, hfalse,
    eveIndicator_null_eq σ₀ hS, htower, add_comm]
  exact twoPoint_binaryBayesRiskFun_eq_iff hβ _ _

/-- Universal corner characterization for $q_{1/2}^{1\mathrm{bit}}$ against any measurable binary
adversary $S$ with non-trivial prior risk (`supp_body.tex:1131-1139`). -/
theorem gaussOneBit_half_aliceIndicator_eq_corner_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {S : EuclideanSpace ℝ (Fin n) → Bool} (hS : Measurable S)
    (hp_pos : 0 < binaryBayesRiskFun
      ((gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true})) :
    aliceBayesRiskReal (gaussBobLoss c_B) (fun x d ↦ binaryZeroOneLoss (S x) d)
        (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
        (calibrationLambda (gaussBobLoss c_B) (fun x d ↦ binaryZeroOneLoss (S x) d)
          (gaussDataKernel n) (gaussPrior σ₀))
        (gaussPrior σ₀) = gaussCornerRisk n σ₀ c_B ↔
      ((dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) false).real {x | S x = true} ≤ 1 / 2 ∧
        (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) true).real {x | S x = true} ≤ 1 / 2) ∨
      (1 / 2 ≤ (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) false).real {x | S x = true} ∧
        1 / 2 ≤ (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) true).real {x | S x = true}) := by
  have hE_null_pos : 0 < eveBayesRiskReal (fun x d ↦ binaryZeroOneLoss (S x) d)
      (gaussDataKernel n) (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) := by
    rw [eveIndicator_null_eq σ₀ hS]; exact hp_pos
  rw [gaussCornerRisk_eq_aliceBayesRiskReal_iff hn hσ₀ c_B _ _
    (eveIndicator_full_eq_zero σ₀ hS) hE_null_pos
    (gauss_eveIndicatorBayesRiskReal_le_null n σ₀ _ hS),
    eq_true (gaussOneBit_half_dominates_full_mean hn hσ₀ c_B 0 le_rfl).1, true_and]
  exact gaussOneBit_half_eveIndicator_eq_null_iff hn hσ₀ c_B hS

/-- Closed-form lost-corner band for $q_{1/2}^{1\mathrm{bit}}$ under positive association
$\kappa_0 < \kappa_1$ (`supp_body.tex:1141-1149`). -/
theorem gaussOneBit_half_aliceIndicator_eq_corner_band_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (c_B : ℝ) {S : EuclideanSpace ℝ (Fin n) → Bool} (hS : Measurable S)
    (hp_pos : 0 < binaryBayesRiskFun
      ((gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true}))
    (hassoc :
      (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) false).real {x | S x = true} <
      (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
          (gaussPrior σ₀) true).real {x | S x = true}) :
    aliceBayesRiskReal (gaussBobLoss c_B) (fun x d ↦ binaryZeroOneLoss (S x) d)
        (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
        (calibrationLambda (gaussBobLoss c_B) (fun x d ↦ binaryZeroOneLoss (S x) d)
          (gaussDataKernel n) (gaussPrior σ₀))
        (gaussPrior σ₀) = gaussCornerRisk n σ₀ c_B ↔
      (gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true} ∉
        Set.Ioo
          (1 / 2 - (1 - (gaussOneBitKernel n σ₀ c_B (1 / 2) ∘ₘ gaussDataKernel n ∘ₘ
              gaussPrior σ₀).real {true}) *
            ((dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
                (gaussPrior σ₀) true).real {x | S x = true} -
              (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
                (gaussPrior σ₀) false).real {x | S x = true}))
          (1 / 2 + (gaussOneBitKernel n σ₀ c_B (1 / 2) ∘ₘ gaussDataKernel n ∘ₘ
              gaussPrior σ₀).real {true} *
            ((dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
                (gaussPrior σ₀) true).real {x | S x = true} -
              (dataPosterior (gaussDataKernel n) (gaussOneBitKernel n σ₀ c_B (1 / 2))
                (gaussPrior σ₀) false).real {x | S x = true})) := by
  set q := gaussOneBitKernel n σ₀ c_B (1 / 2)
  set β := (q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true}
  set κ₀ := (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) false).real {x | S x = true}
  set κ₁ := (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) true).real {x | S x = true}
  rw [gaussOneBit_half_aliceIndicator_eq_corner_iff hn hσ₀ c_B hS hp_pos]
  have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
  have hfalse : (q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} = 1 - β := by
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton true)]
  have hp_eq : (gaussDataKernel n ∘ₘ gaussPrior σ₀).real {x | S x = true} =
      β * κ₁ + (1 - β) * κ₀ := by
    have h := gauss_dataPosterior_integral_eq n σ₀ q hS
    rw [integral_bool_eq_add, hfalse] at h; linarith
  rw [hp_eq]
  exact twoPoint_sameSide_half_iff_not_mem_Ioo β κ₀ κ₁ (sub_pos.mpr hassoc)

end TwoPointCorner

/-! ### 4. Mean Adversary in Closed Form (Section S10, `supp_body.tex:1151-1182`) -/

section MeanAdversaryClosedForm

/-- Explicit decision rate at $\tau = 1/2$ (`supp_body.tex:1152`):
$\beta = \mathbb{P}(\delta_B = 1) = \bar\Phi(c_B \sqrt{v_{\bar X}} / \sigma_0^2)$. -/
theorem gaussOneBit_half_marginal_true_eq {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (c_B : ℝ) :
    (gaussOneBitKernel n σ₀ c_B (1 / 2) ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} =
      1 - cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2) := by
  rw [gaussOneBit_marginal_real_true hn hσ₀ c_B (by norm_num), neg_div,
    cdf_gaussianReal_zero_one_neg, gaussOneBitThreshold_half_div_sqrt_predVar hn hσ₀ c_B]

/-- General $\tau \in (0, 1)$ plateau characterization for the sample-mean adversary:
writing $\beta_\tau = \mathbb{P}(\eta = 1)$ and $p = \bar\Phi(c_E / \sqrt{v_{\bar X}})$,
$R_E(\pi, q_\tau^{1\mathrm{bit}}) = r(p) \iff p \le \beta_\tau / 2 \lor (1 + \beta_\tau) / 2 \le p$.
-/
theorem gaussOneBit_eveMean_eq_null_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) ↔
      1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀)) ≤
          (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} / 2 ∨
      (1 + (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true}) / 2 ≤
        1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀)) := by
  set q := gaussOneBitKernel n σ₀ c_B τ
  set β := (q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true}
  set p := 1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))
  set t := gaussOneBitThreshold n σ₀ c_B τ
  set s := √(gaussMeanPredVar n σ₀)
  have hs : 0 < s := Real.sqrt_pos.mpr (gaussMeanPredVar_pos hn σ₀)
  have hβ : β ∈ Set.Ioo (0 : ℝ) 1 := gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ true
  have hβ_eq : β = 1 - cdf (gaussianReal 0 1) (t / s) := by
    dsimp only [β]
    rw [gaussOneBit_marginal_real_true hn hσ₀ c_B hτ, neg_div, cdf_gaussianReal_zero_one_neg]
  have h1β_eq : 1 - β = cdf (gaussianReal 0 1) (t / s) := by linarith
  have hfalse : (q ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {false} = 1 - β := by
    rw [gaussOneBit_marginal_real_false hn hσ₀ c_B hτ, h1β_eq]
  set κ₀ := (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) false).real
      {x | c_E < sampleMean x.ofLp}
  set κ₁ := (dataPosterior (gaussDataKernel n) q (gaussPrior σ₀) true).real
      {x | c_E < sampleMean x.ofLp}
  have hκ₀_eq : κ₀ = max 0 (p - β) / (1 - β) := by
    dsimp only [κ₀]
    rw [gaussOneBit_eveMeanPosterior_false hn hσ₀ c_B c_E hτ, ← h1β_eq]
    congr 1; congr 1; dsimp only [p]; linarith
  have hκ₁_eq : κ₁ = min p β / β := by
    dsimp only [κ₁]
    rw [gaussOneBit_eveMeanPosterior_true hn hσ₀ c_B c_E hτ,
      ← gaussOneBit_marginal_real_true hn hσ₀ c_B hτ]
    congr 1
    rw [neg_div, cdf_gaussianReal_zero_one_neg]
    rcases le_or_gt c_E t with hle | hlt
    · rw [max_eq_right hle, ← hβ_eq]
      have hmono : cdf (gaussianReal 0 1) (c_E / s) ≤ cdf (gaussianReal 0 1) (t / s) :=
        (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (div_le_div_of_nonneg_right hle hs.le)
      exact (min_eq_right (by dsimp only [p]; linarith)).symm
    · rw [max_eq_left hlt.le]
      have hmono : cdf (gaussianReal 0 1) (t / s) ≤ cdf (gaussianReal 0 1) (c_E / s) :=
        (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (div_le_div_of_nonneg_right hlt.le hs.le)
      exact (min_eq_left (by linarith [hβ_eq])).symm
  have hp_eq : p = β * κ₁ + (1 - β) * κ₀ := by
    rw [hκ₁_eq, hκ₀_eq, mul_div_cancel₀ _ hβ.1.ne', mul_div_cancel₀ _ (sub_pos.mpr hβ.2).ne']
    rcases le_or_gt p β with hle | hlt
    · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), add_zero]
    · rw [min_eq_right hlt.le, max_eq_right (sub_nonneg.mpr hlt.le)]; ring
  have hiff : eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n) q (gaussPrior σ₀) =
        binaryBayesRiskFun p ↔
      (κ₀ ≤ 1 / 2 ∧ κ₁ ≤ 1 / 2) ∨ (1 / 2 ≤ κ₀ ∧ 1 / 2 ≤ κ₁) := by
    rw [gaussOneBit_eveMeanBayesRiskReal_decomp, hfalse, hp_eq, add_comm]
    exact twoPoint_binaryBayesRiskFun_eq_iff hβ κ₀ κ₁
  rw [hiff, hκ₀_eq, hκ₁_eq]
  have hβ0 : 0 < β := hβ.1
  have h1β0 : 0 < 1 - β := sub_pos.mpr hβ.2
  rcases le_or_gt p β with hle | hlt
  · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), zero_div]
    constructor
    · rintro (⟨_, h1⟩ | ⟨h0, _⟩)
      · left; rw [div_le_iff₀ hβ0] at h1; linarith
      · linarith
    · rintro (h | h)
      · left; exact ⟨by norm_num, (div_le_iff₀ hβ0).mpr (by linarith)⟩
      · linarith
  · rw [min_eq_right hlt.le, div_self hβ0.ne', max_eq_right (sub_nonneg.mpr hlt.le)]
    constructor
    · rintro (⟨_, h1⟩ | ⟨h0, _⟩)
      · linarith
      · right; rw [le_div_iff₀ h1β0] at h0; linarith
    · rintro (h | h)
      · linarith
      · right; exact ⟨(le_div_iff₀ h1β0).mpr (by linarith), by norm_num⟩

/-- Exact lost-corner band for Eve against the sample mean at $\tau = 1/2$
(`supp_body.tex:1152-1156`): $R_E(\pi, q_{1/2}^{1\mathrm{bit}}) = R_E(\pi, q^\dagger)$ iff
$p \le \beta / 2$ or $(1 + \beta) / 2 \le p$. -/
theorem gaussOneBit_half_eveMean_eq_null_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2)) (gaussPrior σ₀) =
      eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) ↔
      1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀)) ≤
          (1 - cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2)) / 2 ∨
      (1 + (1 - cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2))) / 2 ≤
        1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀)) := by
  have hnull : eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (nullRelease (EuclideanSpace ℝ (Fin n))) (gaussPrior σ₀) =
      binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) := by
    rw [gaussNull_eveMeanBayesRiskReal hn σ₀ c_E, neg_div, cdf_gaussianReal_zero_one_neg]
  rw [hnull, ← gaussOneBit_half_marginal_true_eq hn hσ₀ c_B]
  exact gaussOneBit_eveMean_eq_null_iff hn hσ₀ c_B c_E (by norm_num)

/-- Exact lost-corner band for Alice against the sample mean at $\tau = 1/2$
(`supp_body.tex:1152-1156`): under calibrated $\lambda$,
$R_A(\pi, q_{1/2}^{1\mathrm{bit}}, \lambda) = R_A^\star \iff p \notin (\beta / 2, (1 + \beta) / 2)$.
-/
theorem gaussOneBit_half_aliceMean_eq_corner_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) :
    aliceBayesRiskReal (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B (1 / 2))
        (calibrationLambda (gaussBobLoss c_B) (gaussEveMeanLoss c_E) (gaussDataKernel n)
          (gaussPrior σ₀))
        (gaussPrior σ₀) = gaussCornerRisk n σ₀ c_B ↔
      1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀)) ∉
        Set.Ioo
          ((1 - cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2)) / 2)
          ((1 + (1 - cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2))) / 2) := by
  rw [gaussCornerRisk_eq_aliceBayesRiskReal_mean_iff hn hσ₀ c_B c_E,
    eq_true (gaussOneBit_half_dominates_full_mean hn hσ₀ c_B c_E le_rfl).1, true_and,
    gaussOneBit_half_eveMean_eq_null_iff hn hσ₀ c_B c_E]
  simp only [Set.mem_Ioo, not_and_or, not_lt]

/-- Lower $\tau$-plateau edge for the sample-mean adversary when $p > 1/2$
(`supp_body.tex:1160-1162`):
$\tau_{\min}(p) = \Phi(\sqrt{n}\,\sigma_0\,\Phi^{-1}(2(1 - p)) -
c_B \sqrt{n \sigma_0^2 + 1} / \sigma_0)$. -/
def gaussOneBitPlateauTauMin (n : ℕ) (σ₀ c_B p : ℝ) : ℝ :=
  cdf (gaussianReal 0 1)
    (√(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile (2 * (1 - p)) -
      c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀)

lemma gaussOneBitPlateauTauMin_def (n : ℕ) (σ₀ c_B p : ℝ) :
    gaussOneBitPlateauTauMin n σ₀ c_B p =
      cdf (gaussianReal 0 1)
        (√(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile (2 * (1 - p)) -
          c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀) := by
  rfl

/-- Upper $\tau$-plateau edge for the sample-mean adversary when $p < 1/2$
(`supp_body.tex:1163-1164`):
$\tau_{\max}(p) = \Phi(\sqrt{n}\,\sigma_0\,\Phi^{-1}(1 - 2p) -
c_B \sqrt{n \sigma_0^2 + 1} / \sigma_0)$. -/
def gaussOneBitPlateauTauMax (n : ℕ) (σ₀ c_B p : ℝ) : ℝ :=
  cdf (gaussianReal 0 1)
    (√(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile (1 - 2 * p) -
      c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀)

lemma gaussOneBitPlateauTauMax_def (n : ℕ) (σ₀ c_B p : ℝ) :
    gaussOneBitPlateauTauMax n σ₀ c_B p =
      cdf (gaussianReal 0 1)
        (√(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile (1 - 2 * p) -
          c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀) := by
  rfl

/-- Exact $\tau$-plateau characterization when $p > 1/2$ (`supp_body.tex:1157-1163`):
$R_E(\pi, q_\tau^{1\mathrm{bit}}) = r(p) \iff \tau_{\min}(p) \le \tau$. -/
theorem gaussOneBit_eveMean_plateau_of_gt_half {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 / 2 < 1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) ↔
      gaussOneBitPlateauTauMin n σ₀ c_B
        (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) ≤ τ := by
  set p := 1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))
  have hp1 : p < 1 := sub_lt_self 1 (cdf_gaussianReal_pos 0 one_ne_zero _)
  have hu : 2 * (1 - p) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hβ := gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ true
  rw [gaussOneBit_eveMean_eq_null_iff hn hσ₀ c_B c_E hτ]
  have hno_left : ¬ (p ≤
      (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ gaussPrior σ₀).real {true} / 2) := by
    linarith [hβ.2]
  rw [or_iff_right hno_left, gaussOneBit_marginal_real_true hn hσ₀ c_B hτ, neg_div,
    cdf_gaussianReal_zero_one_neg]
  have hstep1 : (1 + (1 - cdf (gaussianReal 0 1)
        (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)))) / 2 ≤ p ↔
      2 * (1 - p) ≤ cdf (gaussianReal 0 1)
        (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep1, ← Measure.quantile_le_iff (gaussianReal 0 1) hu.1 hu.2,
    gaussOneBitThreshold_div_sqrt_predVar hn hσ₀ c_B hτ]
  have hns : 0 < √(n : ℝ) * σ₀ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hσ₀
  rw [le_div_iff₀ hns]
  have hstep2 : (gaussianReal 0 1).quantile (2 * (1 - p)) * (√(n : ℝ) * σ₀) ≤
        (gaussianReal 0 1).quantile τ + c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀ ↔
      √(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile (2 * (1 - p)) -
          c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀ ≤
        (gaussianReal 0 1).quantile τ :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep2, ← cdf_gaussianReal_zero_one_le_iff_le_quantile hτ, gaussOneBitPlateauTauMin_def]

/-- Exact $\tau$-plateau characterization when $p < 1/2$ (`supp_body.tex:1163-1165`):
$R_E(\pi, q_\tau^{1\mathrm{bit}}) = r(p) \iff \tau \le \tau_{\max}(p)$. -/
theorem gaussOneBit_eveMean_plateau_of_lt_half {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀)) < 1 / 2) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) =
      binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) ↔
      τ ≤ gaussOneBitPlateauTauMax n σ₀ c_B
        (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) := by
  set p := 1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))
  have hp0 : 0 < p := sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero _)
  have hu : 1 - 2 * p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hβ := gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ true
  rw [gaussOneBit_eveMean_eq_null_iff hn hσ₀ c_B c_E hτ]
  have hno_right : ¬ ((1 + (gaussOneBitKernel n σ₀ c_B τ ∘ₘ gaussDataKernel n ∘ₘ
      gaussPrior σ₀).real {true}) / 2 ≤ p) := by
    linarith [hβ.1]
  rw [or_iff_left hno_right, gaussOneBit_marginal_real_true hn hσ₀ c_B hτ, neg_div,
    cdf_gaussianReal_zero_one_neg]
  have hstep1 : p ≤ (1 - cdf (gaussianReal 0 1)
        (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀))) / 2 ↔
      cdf (gaussianReal 0 1)
        (gaussOneBitThreshold n σ₀ c_B τ / √(gaussMeanPredVar n σ₀)) ≤ 1 - 2 * p :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep1, cdf_gaussianReal_zero_one_le_iff_le_quantile hu,
    gaussOneBitThreshold_div_sqrt_predVar hn hσ₀ c_B hτ]
  have hns : 0 < √(n : ℝ) * σ₀ := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hσ₀
  rw [div_le_iff₀ hns]
  have hstep2 : (gaussianReal 0 1).quantile τ + c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀ ≤
        (gaussianReal 0 1).quantile (1 - 2 * p) * (√(n : ℝ) * σ₀) ↔
      (gaussianReal 0 1).quantile τ ≤
        √(n : ℝ) * σ₀ * (gaussianReal 0 1).quantile (1 - 2 * p) -
          c_B * √((n : ℝ) * σ₀ ^ 2 + 1) / σ₀ :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep2, Measure.quantile_le_iff (gaussianReal 0 1) hτ.1 hτ.2, gaussOneBitPlateauTauMax_def]

/-- At the balanced mean-adversary threshold $p = 1/2$, no non-degenerate one-bit release
$\tau \in (0, 1)$ reaches the plateau: $R_E(\pi, q_\tau^{1\mathrm{bit}}) < r(p) = 1/2$. -/
theorem gaussOneBit_eveMean_lt_of_eq_half {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B c_E : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : 1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀)) = 1 / 2) :
    eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) <
      binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) := by
  have hle : eveBayesRiskReal (gaussEveMeanLoss c_E) (gaussDataKernel n)
        (gaussOneBitKernel n σ₀ c_B τ) (gaussPrior σ₀) ≤
      binaryBayesRiskFun (1 - cdf (gaussianReal 0 1) (c_E / √(gaussMeanPredVar n σ₀))) := by
    have hnull := gauss_eveMeanBayesRiskReal_le_null n σ₀ c_E (gaussOneBitKernel n σ₀ c_B τ)
    rwa [gaussNull_eveMeanBayesRiskReal hn σ₀ c_E, neg_div, cdf_gaussianReal_zero_one_neg] at hnull
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hiff := (gaussOneBit_eveMean_eq_null_iff hn hσ₀ c_B c_E hτ).mp heq
  have hβ := gaussOneBit_marginal_real_mem_Ioo hn hσ₀ c_B hτ true
  rcases hiff with h | h <;> linarith [hβ.1, hβ.2]

/-- Band-edge identity for $\tau_{\min}$ (`supp_body.tex:1167`): for $p \in (1/2, 1)$,
$\tau_{\min}(p) = 1/2 \iff p = (1 + \beta) / 2$. -/
theorem gaussOneBitPlateauTauMin_eq_half_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    gaussOneBitPlateauTauMin n σ₀ c_B p = 1 / 2 ↔
      p = (1 + (1 - cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2))) / 2 := by
  rw [gaussOneBitPlateauTauMin_def,
    plateau_cdf_eq_half_iff hn hσ₀ c_B ⟨by linarith [hp.2], by linarith [hp.1]⟩]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Symmetric band-edge identity for $\tau_{\max}$ (`supp_body.tex:1164-1167`): for
$p \in (0, 1/2)$, $\tau_{\max}(p) = 1/2 \iff p = \beta / 2$. -/
theorem gaussOneBitPlateauTauMax_eq_half_iff {n : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (c_B : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    gaussOneBitPlateauTauMax n σ₀ c_B p = 1 / 2 ↔
      p = (1 - cdf (gaussianReal 0 1) (c_B * √(gaussMeanPredVar n σ₀) / σ₀ ^ 2)) / 2 := by
  rw [gaussOneBitPlateauTauMax_def,
    plateau_cdf_eq_half_iff hn hσ₀ c_B ⟨by linarith [hp.2], by linarith [hp.1]⟩]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! #### Main-Text Witness ($n = 5, \sigma_0 = 1, c_B = 0, c_E = 1 / 2$)
(Section S10, `supp_body.tex:1180-1182`; Section 5, `sections/gaussian_example_v5.tex:110, 144,
  168`) -/

/-- In the main-text benchmark ($n = 5, \sigma_0 = 1, c_B = 0$), Bob's full-data decision rate is
balanced: $\beta = 1 / 2$. -/
theorem gaussOneBit_mainText_mean_beta :
    (gaussOneBitKernel 5 1 0 (1 / 2) ∘ₘ gaussDataKernel 5 ∘ₘ gaussPrior 1).real {true} =
      1 / 2 := by
  rw [gaussOneBit_half_marginal_true_eq (by norm_num) (by norm_num) 0, zero_mul, zero_div,
    cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- In the main-text mean-adversary benchmark ($n = 5, \sigma_0 = 1, c_E = 1 / 2$), Eve's prior
probability $p = \bar\Phi((1 / 2) / \sqrt{v_{\bar X}})$ lies strictly inside the lost-corner band
$(1 / 4, 3 / 4)$ (`supp_body.tex:1180-1182`). -/
theorem gaussOneBit_mainText_mean_priorProb_mem_Ioo :
    1 - cdf (gaussianReal 0 1) ((1 / 2 : ℝ) / √(gaussMeanPredVar 5 1)) ∈
      Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
  set u : ℝ := (1 / 2 : ℝ) / √(gaussMeanPredVar 5 1)
  have hv : gaussMeanPredVar 5 1 = 6 / 5 := by rw [gaussMeanPredVar_def]; norm_num
  have hu_pos : 0 < u := by dsimp only [u]; rw [hv]; positivity
  have hcdf_gt : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) u := by
    rw [← cdf_gaussianReal_self (0 : ℝ) one_ne_zero]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero hu_pos
  have hcdf_lt : cdf (gaussianReal 0 1) u < 3 / 4 := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1) hu_pos
      continuous_cdf_gaussianReal_zero_one.continuousOn
      (fun x _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
    rw [sub_zero, cdf_gaussianReal_self 0 one_ne_zero] at hc
    have hpdf_le : gaussianPDFReal 0 1 c ≤ (√(2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp : Real.exp (-(c ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c])
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-(c ^ 2) / 2)
          ≤ (√(2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (√(2 * Real.pi))⁻¹ := mul_one _
    have hprod_lt : (√(2 * Real.pi))⁻¹ * u < 1 / 4 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : ((√(2 * Real.pi))⁻¹ * u) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        have hu_sq : u ^ 2 = 5 / 24 := by
          dsimp only [u]; rw [hv, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [mul_pow, inv_pow, Real.sq_sqrt h2pi_pos.le, hu_sq]
        have hlt : 5 / (2 * Real.pi * 24) < 5 / (2 * 3 * 24) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
        have hdiv : (2 * Real.pi)⁻¹ * (5 / 24) = 5 / (2 * Real.pi * 24) := by ring
        rw [hdiv]; linarith
      nlinarith [mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)))
        hu_pos]
    have hdiff : cdf (gaussianReal 0 1) u - 1 / 2 = gaussianPDFReal 0 1 c * u := by
      rw [hc, div_mul_cancel₀ _ hu_pos.ne']
    have hle := mul_le_mul_of_nonneg_right hpdf_le hu_pos.le
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Main-text witness (Section S10, `supp_body.tex:1180-1182`; Section 5,
`sections/gaussian_example_v5.tex:110, 144, 168`): at $n = 5, \sigma_0 = 1, c_B = 0, c_E = 1 / 2$,
the universal corner is strictly lost by the one-bit release at $\tau = 1 / 2$. -/
theorem gaussOneBit_mainText_mean_corner_strictly_lost :
    gaussCornerRisk 5 1 0 <
      aliceBayesRiskReal (gaussBobLoss 0) (gaussEveMeanLoss (1 / 2)) (gaussDataKernel 5)
        (gaussOneBitKernel 5 1 0 (1 / 2))
        (calibrationLambda (gaussBobLoss 0) (gaussEveMeanLoss (1 / 2)) (gaussDataKernel 5)
          (gaussPrior 1))
        (gaussPrior 1) := by
  have hle := gaussCornerRisk_le_aliceBayesRiskReal_mean (by norm_num : 0 < 5)
    (by norm_num : (0 : ℝ) < 1) 0 (1 / 2) (gaussOneBitKernel 5 1 0 (1 / 2))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnot := (gaussOneBit_half_aliceMean_eq_corner_iff (by norm_num : 0 < 5)
    (by norm_num : (0 : ℝ) < 1) 0 (1 / 2)).mp heq.symm
  have hβ : 1 - cdf (gaussianReal 0 1) ((0 : ℝ) * √(gaussMeanPredVar 5 1) / (1 : ℝ) ^ 2) =
      1 / 2 := by
    rw [zero_mul, zero_div, cdf_gaussianReal_self 0 one_ne_zero]; norm_num
  have hmem := gaussOneBit_mainText_mean_priorProb_mem_Ioo
  rw [hβ] at hnot
  have hband : Set.Ioo ((1 / 2 : ℝ) / 2) ((1 + 1 / 2 : ℝ) / 2) = Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
    norm_num
  rw [hband] at hnot
  exact hnot hmem

end MeanAdversaryClosedForm

end Papers.arxiv_2603_04199
