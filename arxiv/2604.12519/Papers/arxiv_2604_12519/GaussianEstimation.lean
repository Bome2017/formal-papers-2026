module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Instantiating Bayesian CVaR lower bounds in Interactive Decision Making
   Problems", arXiv:2604.12519 (v1), https://arxiv.org/abs/2604.12519v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12519.TwoPointHellinger
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Passive Gaussian Mean Estimation: Hellinger--CVaR Lower Bounds

This module formalizes Theorem 1 (`prop:gaussian-mean-hellinger-cvar`) and the passive-estimation
comparison in Remark 1 (`rem:comparison-with-bayes-risk`) of `arXiv:2604.12519v1` (*Instantiating
Bayesian CVaR lower bounds in Interactive Decision Making Problems*) strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `Papers.arxiv_2604_12519.gaussianRealKernel`,
  `Papers.arxiv_2604_12519.gaussianSampleKernel`: univariate Gaussian Markov kernel
  `θ ↦ N(θ, v)` and i.i.d. `n`-sample product Gaussian Markov kernel `θ ↦ N(θ, 1)^{\otimes n}`.
* `Papers.arxiv_2604_12519.estTranscriptKernel`,
  `Papers.arxiv_2604_12519.detEstimatorKernel`: joint observation--estimator transcript kernel
  for randomized estimators `alg : Kernel (Fin n → ℝ) ℝ` and deterministic measurable estimators
  `θhat : (Fin n → ℝ) → ℝ`.
* `Papers.arxiv_2604_12519.gaussianMeanTruncLoss`,
  `Papers.arxiv_2604_12519.gaussianMeanAbsLoss`: truncated estimation loss
  `min |θhat - θ| (2 * Δ)` and untruncated absolute estimation loss `|θhat - θ|`.
* `Papers.arxiv_2604_12519.gaussianMeanOptDelta`,
  `Papers.arxiv_2604_12519.gaussianMeanVariationalObj`: optimal separation scale
  `Δ*(n, α) = ρ*(α) / (2 * √n)` and the compact-interval variational objective over `[0, 2Δ]`.
* `Papers.arxiv_2604_12519.klDiv_estTranscriptKernel`,
  `Papers.arxiv_2604_12519.toReal_ehellingerSq_estTranscriptKernel_le`: Step 2 Gaussian KL
  identity `2 * n * Δ^2` and squared-Hellinger budget.
* `Papers.arxiv_2604_12519.sInf_gaussianMeanVariationalObj`,
  `Papers.arxiv_2604_12519.gaussian_mean_hellinger_cvar_variational`,
  `Papers.arxiv_2604_12519.gaussian_mean_hellinger_cvar_psiAlpha`,
  `Papers.arxiv_2604_12519.gaussian_mean_hellinger_cvar_optimal`,
* `Papers.arxiv_2604_12519.gaussian_mean_worst_case_cvar_ereal`,
  `Papers.arxiv_2604_12519.gaussian_mean_worst_case_cvar_sSup`,
  `Papers.arxiv_2604_12519.gaussian_mean_worst_case_abs_cvar_ereal`: fixed-`Δ` variational and
  closed-form `2 * Δ * Psi_alpha(2 * √n * Δ)` lower bounds, optimal-`Δ*` `c_α / √n` lower bound,
  and worst-case Bayesian CVaR lower bounds (plus deterministic and untruncated-loss variants).
* `Papers.arxiv_2604_12519.gaussian_mean_bayesRisk_benchmark`,
  `Papers.arxiv_2604_12519.gaussian_mean_cvar_strictly_exceeds_bayes_benchmark`: Remark 1
  calibration at `α = 0` (`2 / (27 * √n)`) and strict tail improvement for `α ∈ (0, 1)`.

## Source correspondence

* Section 4.1 (`bare_jrnl.tex:1216-1248`): `gaussianRealKernel`, `gaussianSampleKernel`,
  `estTranscriptKernel`, `detEstimatorKernel`, `gaussianMeanTruncLoss`, `gaussianMeanAbsLoss`.
* `\label{prop:gaussian-mean-hellinger-cvar}` (`bare_jrnl.tex:1250-1295, 1729-1848`):
  `klDiv_estTranscriptKernel`, `toReal_ehellingerSq_estTranscriptKernel_le`,
  `gaussianMeanVariationalObj`, `sInf_gaussianMeanVariationalObj`,
  `gaussian_mean_hellinger_cvar_variational`, `gaussian_mean_hellinger_cvar_psiAlpha`,
  `gaussian_mean_hellinger_cvar_optimal`, `gaussian_mean_worst_case_cvar_ereal_delta`,
  `gaussian_mean_worst_case_cvar_ereal`, `gaussian_mean_worst_case_cvar_sSup`,
  `gaussian_mean_worst_case_cvar_sSup_delta`, `gaussian_mean_hellinger_cvar_abs_optimal`,
  `gaussian_mean_worst_case_abs_cvar_ereal`, and deterministic estimator specializations.
* `\label{rem:comparison-with-bayes-risk}` (`bare_jrnl.tex:1368-1373`):
  `gaussian_mean_bayesRisk_benchmark`, `gaussian_mean_bayesRisk_at_zero`,
  `gaussian_mean_cvar_strictly_exceeds_bayes_benchmark`.

## Formalization Notes

* In `prop:gaussian-mean-hellinger-cvar` (`bare_jrnl.tex:1263, 1797`), the equivalent variational
  display writes `min_{t ∈ ℝ}` rather than restricting to `t ∈ [0, 2Δ]`; for `t < 0` the
  underlying bounded-hinge transform leaves `[0, 1]` and unconstrained minimization can diverge
  or undercut `2 * Δ * Psi_alpha(2 * √n * Δ)`. Formalized with the repaired compact domain
  `Set.Icc 0 (2 * Δ)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2604_12519

/-! ### 1. Gaussian Sample Kernel, Transcript Kernel, and Estimation Loss -/

section Setup

/-- Univariate real Gaussian Markov kernel sending mean `θ : ℝ` to `gaussianReal θ v` with
variance `v : ℝ≥0`. -/
noncomputable def gaussianRealKernel (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun θ := gaussianReal θ v
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

/-- Unapplied function coercion of `gaussianRealKernel`. -/
lemma gaussianRealKernel_def (v : ℝ≥0) :
    ⇑(gaussianRealKernel v) = fun θ ↦ gaussianReal θ v := by rfl

/-- Pointwise evaluation of `gaussianRealKernel`. -/
@[simp, grind =]
lemma gaussianRealKernel_apply (v : ℝ≥0) (θ : ℝ) :
    gaussianRealKernel v θ = gaussianReal θ v := by rfl

/-- `gaussianRealKernel v` is a Markov kernel for every variance `v : ℝ≥0`. -/
instance instIsMarkovKernelGaussianRealKernel (v : ℝ≥0) :
    IsMarkovKernel (gaussianRealKernel v) :=
  ⟨fun θ ↦ by rw [gaussianRealKernel_apply]; infer_instance⟩

/-- I.i.d. unit-variance `n`-sample Gaussian observation kernel `θ ↦ N(θ, 1)^{\otimes n}` on
`Fin n → ℝ`, built recursively via `Kernel.prod` and `MeasurableEquiv.piFinSuccAbove`. -/
noncomputable def gaussianSampleKernel : ∀ n : ℕ, Kernel ℝ (Fin n → ℝ)
  | 0 => Kernel.const ℝ (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1)
  | n + 1 =>
      ((gaussianRealKernel 1) ×ₖ gaussianSampleKernel n).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm

/-- Base-case unfolding of `gaussianSampleKernel` at `n = 0`. -/
lemma gaussianSampleKernel_zero :
    gaussianSampleKernel 0 = Kernel.const ℝ (Measure.pi fun _ : Fin 0 ↦ gaussianReal 0 1) := by
  rfl

/-- Recursive unfolding of `gaussianSampleKernel` at `n + 1`. -/
lemma gaussianSampleKernel_succ (n : ℕ) :
    gaussianSampleKernel (n + 1) =
      ((gaussianRealKernel 1) ×ₖ gaussianSampleKernel n).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm := by
  rfl

/-- `gaussianSampleKernel n` is a Markov kernel for every sample size `n : ℕ`. -/
instance instIsMarkovKernelGaussianSampleKernel :
    ∀ n : ℕ, IsMarkovKernel (gaussianSampleKernel n)
  | 0 => by
    rw [gaussianSampleKernel_zero]
    infer_instance
  | n + 1 => by
    have _ := instIsMarkovKernelGaussianSampleKernel n
    rw [gaussianSampleKernel_succ]
    exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- Explicit product-measure evaluation of `gaussianSampleKernel n θ` as
`Measure.pi fun _ : Fin n ↦ gaussianReal θ 1`. -/
theorem gaussianSampleKernel_apply (n : ℕ) (θ : ℝ) :
    gaussianSampleKernel n θ = Measure.pi fun _ : Fin n ↦ gaussianReal θ 1 := by
  induction n with
  | zero =>
    rw [gaussianSampleKernel_zero, Kernel.const_apply]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    rw [gaussianSampleKernel_succ, Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Kernel.prod_apply, gaussianRealKernel_apply, ih]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ gaussianReal θ 1) 0).symm.map_eq

/-- Joint observation--estimator transcript kernel `θ ↦ (Y_1, ..., Y_n, \widehat{θ})` for a
(possibly randomized) estimator kernel `alg : Kernel (Fin n → ℝ) ℝ`. -/
noncomputable def estTranscriptKernel (n : ℕ) (alg : Kernel (Fin n → ℝ) ℝ) :
    Kernel ℝ ((Fin n → ℝ) × ℝ) :=
  gaussianSampleKernel n ⊗ₖ alg.prodMkLeft ℝ

/-- Definitional unfolding of `estTranscriptKernel`. -/
lemma estTranscriptKernel_def (n : ℕ) (alg : Kernel (Fin n → ℝ) ℝ) :
    estTranscriptKernel n alg = gaussianSampleKernel n ⊗ₖ alg.prodMkLeft ℝ := by rfl

/-- S-finiteness of `estTranscriptKernel` for any estimator kernel `alg`. -/
instance instIsSFiniteKernelEstTranscriptKernel (n : ℕ) (alg : Kernel (Fin n → ℝ) ℝ) :
    IsSFiniteKernel (estTranscriptKernel n alg) := by
  rw [estTranscriptKernel_def]; infer_instance

/-- Finiteness of `estTranscriptKernel` for any finite estimator kernel `alg`. -/
instance instIsFiniteKernelEstTranscriptKernel (n : ℕ) (alg : Kernel (Fin n → ℝ) ℝ)
    [IsFiniteKernel alg] : IsFiniteKernel (estTranscriptKernel n alg) := by
  rw [estTranscriptKernel_def]; infer_instance

/-- `estTranscriptKernel n alg` is a Markov kernel whenever `alg` is a Markov kernel. -/
instance instIsMarkovKernelEstTranscriptKernel (n : ℕ) (alg : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel alg] : IsMarkovKernel (estTranscriptKernel n alg) := by
  rw [estTranscriptKernel_def]; infer_instance

/-- Pointwise evaluation of `estTranscriptKernel` as the composition-product
`(gaussianSampleKernel n θ) ⊗ₘ alg`. -/
@[simp, grind =]
theorem estTranscriptKernel_apply (n : ℕ) (alg : Kernel (Fin n → ℝ) ℝ)
    [IsSFiniteKernel alg] (θ : ℝ) :
    estTranscriptKernel n alg θ = (gaussianSampleKernel n θ) ⊗ₘ alg := by
  rw [estTranscriptKernel_def, Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft]

/-- Deterministic measurable estimator kernel `y ↦ δ_{θhat y}` for `θhat : (Fin n → ℝ) → ℝ`. -/
noncomputable def detEstimatorKernel {n : ℕ} (θhat : (Fin n → ℝ) → ℝ)
    (hθ : Measurable θhat) : Kernel (Fin n → ℝ) ℝ :=
  Kernel.deterministic θhat hθ

/-- Definitional unfolding of `detEstimatorKernel`. -/
lemma detEstimatorKernel_def {n : ℕ} (θhat : (Fin n → ℝ) → ℝ) (hθ : Measurable θhat) :
    detEstimatorKernel θhat hθ = Kernel.deterministic θhat hθ := by rfl

/-- Pointwise evaluation of `detEstimatorKernel`. -/
@[simp, grind =]
lemma detEstimatorKernel_apply {n : ℕ} (θhat : (Fin n → ℝ) → ℝ) (hθ : Measurable θhat)
    (y : Fin n → ℝ) : detEstimatorKernel θhat hθ y = Measure.dirac (θhat y) := by
  rw [detEstimatorKernel_def, Kernel.deterministic_apply]

/-- Every deterministic measurable estimator defines a Markov kernel. -/
instance instIsMarkovKernelDetEstimatorKernel {n : ℕ} (θhat : (Fin n → ℝ) → ℝ)
    (hθ : Measurable θhat) : IsMarkovKernel (detEstimatorKernel θhat hθ) := by
  rw [detEstimatorKernel_def]; infer_instance

/-- Truncated absolute estimation loss `L_Δ(θ, (Y, θhat)) = min |θhat - θ| (2 * Δ)`. -/
def gaussianMeanTruncLoss {n : ℕ} (Δ : ℝ) (p : ℝ × ((Fin n → ℝ) × ℝ)) : ℝ :=
  min |p.2.2 - p.1| (2 * Δ)

/-- Definitional unfolding of `gaussianMeanTruncLoss`. -/
lemma gaussianMeanTruncLoss_def {n : ℕ} (Δ : ℝ) :
    gaussianMeanTruncLoss (n := n) Δ = fun p ↦ min |p.2.2 - p.1| (2 * Δ) := by rfl

/-- Pointwise evaluation of `gaussianMeanTruncLoss`. -/
@[simp, grind =]
lemma gaussianMeanTruncLoss_apply {n : ℕ} (Δ : ℝ) (p : ℝ × ((Fin n → ℝ) × ℝ)) :
    gaussianMeanTruncLoss Δ p = min |p.2.2 - p.1| (2 * Δ) := by rfl

/-- Untruncated absolute estimation loss `|θhat - θ|` on `ℝ × ((Fin n → ℝ) × ℝ)`. -/
def gaussianMeanAbsLoss {n : ℕ} (p : ℝ × ((Fin n → ℝ) × ℝ)) : ℝ :=
  |p.2.2 - p.1|

/-- Definitional unfolding of `gaussianMeanAbsLoss`. -/
lemma gaussianMeanAbsLoss_def {n : ℕ} :
    gaussianMeanAbsLoss (n := n) = fun p ↦ |p.2.2 - p.1| := by rfl

/-- Pointwise evaluation of `gaussianMeanAbsLoss`. -/
@[simp, grind =]
lemma gaussianMeanAbsLoss_apply {n : ℕ} (p : ℝ × ((Fin n → ℝ) × ℝ)) :
    gaussianMeanAbsLoss p = |p.2.2 - p.1| := by rfl

/-- Measurability of the untruncated absolute estimation loss `gaussianMeanAbsLoss`. -/
@[fun_prop]
lemma measurable_gaussianMeanAbsLoss {n : ℕ} :
    Measurable (gaussianMeanAbsLoss (n := n)) :=
  (continuous_abs.comp ((continuous_snd.comp continuous_snd).sub continuous_fst)).measurable

/-- Measurability of the truncated estimation loss `gaussianMeanTruncLoss Δ`. -/
@[fun_prop]
lemma measurable_gaussianMeanTruncLoss {n : ℕ} (Δ : ℝ) :
    Measurable (gaussianMeanTruncLoss (n := n) Δ) :=
  measurable_gaussianMeanAbsLoss.min measurable_const

/-- Boundedness of `gaussianMeanTruncLoss Δ` in `[0, 2 * Δ]` whenever `0 ≤ Δ`. -/
lemma gaussianMeanTruncLoss_mem_Icc {n : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (p : ℝ × ((Fin n → ℝ) × ℝ)) : gaussianMeanTruncLoss Δ p ∈ Set.Icc 0 (2 * Δ) := by
  rw [gaussianMeanTruncLoss_apply]
  exact ⟨le_min (abs_nonneg _) (by linarith), min_le_right _ _⟩

/-- Balanced-pair condition (`prop:gaussian-mean-hellinger-cvar`, Step 1): for `0 ≤ Δ` and any
realized transcript `x = (Y, θhat)`, `L_Δ(+Δ, x) + L_Δ(-Δ, x) ≥ 2 * Δ`. -/
lemma gaussianMeanTruncLoss_pair_add {n : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (x : (Fin n → ℝ) × ℝ) :
    2 * Δ ≤ gaussianMeanTruncLoss Δ (Δ, x) + gaussianMeanTruncLoss Δ (-Δ, x) := by
  rw [gaussianMeanTruncLoss_apply, gaussianMeanTruncLoss_apply]
  have htri : 2 * Δ ≤ |x.2 - Δ| + |x.2 - (-Δ)| := by
    have h1 : (Δ - x.2) + (x.2 - (-Δ)) = 2 * Δ := by ring
    calc 2 * Δ = |2 * Δ| := (abs_of_nonneg (by linarith)).symm
      _ = |(Δ - x.2) + (x.2 - (-Δ))| := by rw [h1]
      _ ≤ |Δ - x.2| + |x.2 - (-Δ)| := abs_add_le _ _
      _ = |x.2 - Δ| + |x.2 - (-Δ)| := by rw [abs_sub_comm]
  have h2Δ : 0 ≤ 2 * Δ := by linarith
  rcases le_total |x.2 - Δ| (2 * Δ) with h1 | h1
  · rcases le_total |x.2 - (-Δ)| (2 * Δ) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact htri
    · rw [min_eq_right h2]
      linarith [le_min (abs_nonneg (x.2 - Δ)) h2Δ]
  · rw [min_eq_right h1]
    linarith [le_min (abs_nonneg (x.2 - (-Δ))) h2Δ]

/-- Pointwise domination `gaussianMeanTruncLoss Δ p ≤ gaussianMeanAbsLoss p`. -/
lemma gaussianMeanTruncLoss_le_abs {n : ℕ} (Δ : ℝ) (p : ℝ × ((Fin n → ℝ) × ℝ)) :
    gaussianMeanTruncLoss Δ p ≤ gaussianMeanAbsLoss p :=
  min_le_left _ _

/-- Optimal two-point separation scale `Δ*(n, α) = ρ*(α) / (2 * √n)` for passive Gaussian
mean estimation. -/
noncomputable def gaussianMeanOptDelta (n : ℕ) (α : ℝ) : ℝ :=
  optimalRho α / (2 * Real.sqrt n)

/-- Definitional unfolding of `gaussianMeanOptDelta`. -/
lemma gaussianMeanOptDelta_def (n : ℕ) (α : ℝ) :
    gaussianMeanOptDelta n α = optimalRho α / (2 * Real.sqrt n) := by rfl

/-- Pointwise evaluation of `gaussianMeanOptDelta`. -/
@[simp, grind =]
lemma gaussianMeanOptDelta_apply (n : ℕ) (α : ℝ) :
    gaussianMeanOptDelta n α = optimalRho α / (2 * Real.sqrt n) := by rfl

/-- Strict positivity of `gaussianMeanOptDelta n α` whenever `0 < n`. -/
lemma gaussianMeanOptDelta_pos {n : ℕ} (hn : 0 < n) (α : ℝ) :
    0 < gaussianMeanOptDelta n α := by
  rw [gaussianMeanOptDelta_apply]
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  exact div_pos optimalRho_pos (by positivity)

private lemma two_mul_sqrt_mul_optDelta {n : ℕ} (hn : 0 < n) (α : ℝ) :
    2 * Real.sqrt n * gaussianMeanOptDelta n α = optimalRho α := by
  rw [gaussianMeanOptDelta_apply]
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hsq]

private lemma two_mul_optDelta {n : ℕ} (hn : 0 < n) (α : ℝ) :
    2 * gaussianMeanOptDelta n α = optimalRho α / Real.sqrt n := by
  rw [gaussianMeanOptDelta_apply]
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hsq]

end Setup

/-! ### 2. Gaussian KL Identity and Hellinger Budget (Step 2) -/

section DivergenceBudget

/-- **Gaussian transcript KL identity (`prop:gaussian-mean-hellinger-cvar`, Step 2)**:
for every sample size `n : ℕ`, Markov estimator kernel `alg`, and separation `Δ : ℝ`,
`D_{KL}(P^{+Δ, alg} || P^{-Δ, alg}) = 2 * n * Δ^2`. -/
theorem klDiv_estTranscriptKernel {n : ℕ} (alg : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel alg] (Δ : ℝ) :
    klDiv (estTranscriptKernel n alg Δ) (estTranscriptKernel n alg (-Δ)) =
      ENNReal.ofReal (2 * n * Δ ^ 2) := by
  rw [estTranscriptKernel_apply, estTranscriptKernel_apply, klDiv_compProd_left,
    gaussianSampleKernel_apply, gaussianSampleKernel_apply,
    klDiv_pi_gaussianReal _ _ (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
  congr 1
  simp only [NNReal.coe_one, div_one, Real.log_one, zero_add, add_sub_cancel_left,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Finiteness of the transcript KL divergence between `+Δ` and `-Δ`. -/
lemma klDiv_estTranscriptKernel_ne_top {n : ℕ} (alg : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel alg] (Δ : ℝ) :
    klDiv (estTranscriptKernel n alg Δ) (estTranscriptKernel n alg (-Δ)) ≠ ∞ := by
  rw [klDiv_estTranscriptKernel]
  exact ENNReal.ofReal_ne_top

/-- **Squared-Hellinger transcript budget (`prop:gaussian-mean-hellinger-cvar`, Step 2)**:
`D_{H^2}(P^{+Δ, alg} || P^{-Δ, alg}) ≤ 2 * n * Δ^2`. -/
theorem toReal_ehellingerSq_estTranscriptKernel_le {n : ℕ} (alg : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel alg] (Δ : ℝ) :
    (ehellingerSq (estTranscriptKernel n alg Δ)
      (estTranscriptKernel n alg (-Δ))).toReal ≤ 2 * n * Δ ^ 2 := by
  have hle := toReal_ehellingerSq_le_toReal_klDiv (klDiv_estTranscriptKernel_ne_top alg Δ)
  rw [klDiv_estTranscriptKernel, ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

end DivergenceBudget

/-! ### 3. Variational Form and Fixed-`Δ` Closed-Form Lower Bound -/

section FixedDeltaBounds

/-- Variational objective for passive Gaussian mean estimation
(`prop:gaussian-mean-hellinger-cvar`):
`t + (2Δ / (1 - α)) * (sqrt (((Δ - t) / (2Δ))_+) - √(2n) Δ)_+^2`. -/
noncomputable def gaussianMeanVariationalObj (n : ℕ) (Δ α t : ℝ) : ℝ :=
  t + 2 * Δ / (1 - α) *
    (max (Real.sqrt (max ((Δ - t) / (2 * Δ)) 0) - Real.sqrt (2 * n) * Δ) 0) ^ 2

/-- Definitional unfolding of `gaussianMeanVariationalObj`. -/
lemma gaussianMeanVariationalObj_def (n : ℕ) (Δ α t : ℝ) :
    gaussianMeanVariationalObj n Δ α t =
      t + 2 * Δ / (1 - α) *
        (max (Real.sqrt (max ((Δ - t) / (2 * Δ)) 0) - Real.sqrt (2 * n) * Δ) 0) ^ 2 := by
  rfl

/-- Pointwise evaluation of `gaussianMeanVariationalObj`. -/
@[simp, grind =]
lemma gaussianMeanVariationalObj_apply (n : ℕ) (Δ α t : ℝ) :
    gaussianMeanVariationalObj n Δ α t =
      t + 2 * Δ / (1 - α) *
        (max (Real.sqrt (max ((Δ - t) / (2 * Δ)) 0) - Real.sqrt (2 * n) * Δ) 0) ^ 2 := by
  rfl

private lemma gaussianMeanVariationalObj_eq_balanced (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ)
    (α t : ℝ) :
    gaussianMeanVariationalObj n Δ α t =
      balancedHellingerObj (2 * Δ) (2 * n * Δ ^ 2) α t := by
  rw [gaussianMeanVariationalObj_apply, balancedHellingerObj_def]
  have h1 : (Δ - t) / (2 * Δ) = 1 / 2 - t / (2 * Δ) := by
    field_simp [hΔ.ne']
  have h2 : Real.sqrt (2 * (n : ℝ) * Δ ^ 2) = Real.sqrt (2 * n) * Δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ.le]
  rw [h1, h2]

private lemma sqrt_four_mul_n_mul_sq (n : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Real.sqrt (2 * (2 * (n : ℝ) * Δ ^ 2)) = 2 * Real.sqrt n * Δ := by
  have hsq : 2 * (2 * (n : ℝ) * Δ ^ 2) = (2 * Real.sqrt n * Δ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Attainment of the compact-interval minimum of `gaussianMeanVariationalObj n Δ α` over
`t ∈ [0, 2Δ]` with value `2 * Δ * Psi_alpha(2 * √n * Δ)` (Step 4). -/
theorem isLeast_gaussianMeanVariationalObj {n : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ico 0 1) :
    IsLeast ((gaussianMeanVariationalObj n Δ α) '' Set.Icc 0 (2 * Δ))
      (2 * Δ * psiAlpha α (2 * Real.sqrt n * Δ)) := by
  have him : (gaussianMeanVariationalObj n Δ α) '' Set.Icc 0 (2 * Δ) =
      (balancedHellingerObj (2 * Δ) (2 * n * Δ ^ 2) α) '' Set.Icc 0 (2 * Δ) := by
    congr 1
    funext t
    exact gaussianMeanVariationalObj_eq_balanced n hΔ α t
  rw [him, ← sqrt_four_mul_n_mul_sq n hΔ.le]
  exact isLeast_balancedHellingerObj (2 * n * Δ ^ 2) (by linarith) hα

/-- Infimum evaluation (`prop:gaussian-mean-hellinger-cvar`, Step 4):
`inf_{t ∈ [0, 2Δ]} gaussianMeanVariationalObj n Δ α t = 2 * Δ * Psi_alpha(2 * √n * Δ)`. -/
theorem sInf_gaussianMeanVariationalObj {n : ℕ} {Δ α : ℝ} (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ico 0 1) :
    sInf ((gaussianMeanVariationalObj n Δ α) '' Set.Icc 0 (2 * Δ)) =
      2 * Δ * psiAlpha α (2 * Real.sqrt n * Δ) :=
  (isLeast_gaussianMeanVariationalObj hΔ hα).csInf_eq

/-- **Theorem 1, variational form (`prop:gaussian-mean-hellinger-cvar`, Step 3)**:
under the symmetric prior `(1/2) δ_{+Δ} + (1/2) δ_{-Δ}` (`Δ > 0`), for every Markov estimator
kernel `alg` and `α ∈ [0, 1)`, `bayesianCVaR` is at least the minimum over `t ∈ [0, 2Δ]` of
`gaussianMeanVariationalObj n Δ α t` (repairing `t ∈ ℝ` to `t ∈ [0, 2Δ]`). -/
theorem gaussian_mean_hellinger_cvar_variational {n : ℕ} (alg : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel alg] {Δ α : ℝ} (hΔ : 0 < Δ) (hα : α ∈ Set.Ico 0 1) :
    sInf ((gaussianMeanVariationalObj n Δ α) '' Set.Icc 0 (2 * Δ)) ≤
      bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
        (gaussianMeanTruncLoss Δ) := by
  have him : (gaussianMeanVariationalObj n Δ α) '' Set.Icc 0 (2 * Δ) =
      (balancedHellingerObj (2 * Δ) (2 * n * Δ ^ 2) α) '' Set.Icc 0 (2 * Δ) := by
    congr 1
    funext t
    exact gaussianMeanVariationalObj_eq_balanced n hΔ α t
  rw [him]
  exact balanced_two_point_hellinger_cvar_lower_bound Δ (-Δ) (estTranscriptKernel n alg)
    (by linarith) hα (measurable_gaussianMeanTruncLoss Δ)
    (fun x ↦ gaussianMeanTruncLoss_mem_Icc hΔ.le (Δ, x))
    (fun x ↦ gaussianMeanTruncLoss_mem_Icc hΔ.le (-Δ, x))
    (gaussianMeanTruncLoss_pair_add hΔ.le)
    (toReal_ehellingerSq_estTranscriptKernel_le alg Δ)

/-- **Theorem 1, fixed-`Δ` closed form (`prop:gaussian-mean-hellinger-cvar`, Part 1)**:
for all `n : ℕ`, `Δ > 0`, `α ∈ [0, 1)`, and every Markov estimator kernel `alg`,
`2 * Δ * Psi_alpha(2 * √n * Δ) ≤ bayesianCVaR μ_Δ (estTranscriptKernel n alg) α L_Δ`. -/
theorem gaussian_mean_hellinger_cvar_psiAlpha {n : ℕ} (alg : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel alg] {Δ α : ℝ} (hΔ : 0 < Δ) (hα : α ∈ Set.Ico 0 1) :
    2 * Δ * psiAlpha α (2 * Real.sqrt n * Δ) ≤
      bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
        (gaussianMeanTruncLoss Δ) := by
  rw [← sInf_gaussianMeanVariationalObj hΔ hα]
  exact gaussian_mean_hellinger_cvar_variational alg hΔ hα

end FixedDeltaBounds

/-! ### 4. Optimal-`Δ*`, Worst-Case `c_α / √n`, Untruncated, and Deterministic Bounds -/

section WorstCaseBounds

/-- **Theorem 1, optimal-`Δ*` lower bound (`prop:gaussian-mean-hellinger-cvar`)**:
for `n > 0` and `α ∈ [0, 1)`, evaluating the two-point prior at `Δ* = gaussianMeanOptDelta n α`
yields `c_α / √n ≤ bayesianCVaR μ_{Δ*} (estTranscriptKernel n alg) α L_{Δ*}`. -/
theorem gaussian_mean_hellinger_cvar_optimal {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    cAlpha α / Real.sqrt n ≤
      bayesianCVaR (twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α))
        (estTranscriptKernel n alg) α (gaussianMeanTruncLoss (gaussianMeanOptDelta n α)) := by
  have hΔ := gaussianMeanOptDelta_pos hn α
  have hfixed := gaussian_mean_hellinger_cvar_psiAlpha alg hΔ hα
  rw [two_mul_optDelta hn α, two_mul_sqrt_mul_optDelta hn α, div_mul_eq_mul_div,
    optimalRho_mul_psiAlpha hα.1 hα.2] at hfixed
  exact hfixed

/-- **Theorem 1, worst-case `EReal` lower bound over `Δ > 0`**:
for `n > 0`, `α ∈ [0, 1)`, and every Markov estimator kernel `alg`,
`(c_α / √n : EReal) ≤ ⨆ (Δ : ℝ) (_ : 0 < Δ), bayesianCVaR μ_Δ (estTranscriptKernel n alg) α L_Δ`.
-/
theorem gaussian_mean_worst_case_cvar_ereal_delta {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    (cAlpha α / Real.sqrt n : EReal) ≤
      ⨆ (Δ : ℝ) (_ : 0 < Δ),
        (bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
          (gaussianMeanTruncLoss Δ) : EReal) := by
  have hopt := gaussian_mean_hellinger_cvar_optimal hn alg hα
  have hΔ := gaussianMeanOptDelta_pos hn α
  exact (EReal.coe_le_coe_iff.mpr hopt).trans
    (le_iSup₂ (f := fun Δ (_ : 0 < Δ) ↦
      (bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
        (gaussianMeanTruncLoss Δ) : EReal)) (gaussianMeanOptDelta n α) hΔ)

/-- **Theorem 1, worst-case `EReal` lower bound over all probability priors
(`prop:gaussian-mean-hellinger-cvar`, Part 3)**: for `n > 0`, `α ∈ [0, 1)`,
`Δ* = gaussianMeanOptDelta n α`, and every Markov estimator `alg`,
`(c_α / √n : EReal) ≤ ⨆ ν, bayesianCVaR ν (estTranscriptKernel n alg) α L_{Δ*}`. -/
theorem gaussian_mean_worst_case_cvar_ereal {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    (cAlpha α / Real.sqrt n : EReal) ≤
      ⨆ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
        (bayesianCVaR ν (estTranscriptKernel n alg) α
          (gaussianMeanTruncLoss (gaussianMeanOptDelta n α)) : EReal) := by
  have hopt := gaussian_mean_hellinger_cvar_optimal hn alg hα
  exact (EReal.coe_le_coe_iff.mpr hopt).trans
    (le_iSup₂ (f := fun ν (_ : IsProbabilityMeasure ν) ↦
      (bayesianCVaR ν (estTranscriptKernel n alg) α
        (gaussianMeanTruncLoss (gaussianMeanOptDelta n α)) : EReal))
      (twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α)) inferInstance)

/-- For any `Δ ≥ 0` and `α ∈ [0, 1)`, the set of `bayesianCVaR` values of the truncated loss
`gaussianMeanTruncLoss Δ` over all probability priors `ν` on `ℝ` is bounded above by `2 * Δ`. -/
lemma bddAbove_gaussianMeanTruncLoss_bayesianCVaR {n : ℕ}
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {Δ α : ℝ} (hΔ : 0 ≤ Δ)
    (hα : α ∈ Set.Ico 0 1) :
    BddAbove {v : ℝ | ∃ ν : Measure ℝ, ∃ _ : IsProbabilityMeasure ν,
      v = bayesianCVaR ν (estTranscriptKernel n alg) α (gaussianMeanTruncLoss Δ)} := by
  refine ⟨2 * Δ, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  rw [bayesianCVaR_apply]
  exact (rvExpectedShortfall_mem_Icc_of_ae_mem_Icc (by linarith : (0 : ℝ) ≤ 2 * Δ)
    (measurable_gaussianMeanTruncLoss Δ).aemeasurable
    (Filter.Eventually.of_forall (gaussianMeanTruncLoss_mem_Icc hΔ)) hα).2

/-- **Theorem 1, worst-case real `sSup` lower bound over all probability priors
(`prop:gaussian-mean-hellinger-cvar`, Part 3)**: for `n > 0`, `α ∈ [0, 1)`, and
`Δ* = gaussianMeanOptDelta n α`, the real supremum of
`bayesianCVaR ν (estTranscriptKernel n alg) α (gaussianMeanTruncLoss Δ*)` over all probability
priors `ν` on `ℝ` is automatically bounded above (by `2 * Δ*`) and at least `c_α / √n`. -/
theorem gaussian_mean_worst_case_cvar_sSup {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    cAlpha α / Real.sqrt n ≤
      sSup {v : ℝ | ∃ ν : Measure ℝ, ∃ _ : IsProbabilityMeasure ν,
        v = bayesianCVaR ν (estTranscriptKernel n alg) α
          (gaussianMeanTruncLoss (gaussianMeanOptDelta n α))} := by
  have hbdd := bddAbove_gaussianMeanTruncLoss_bayesianCVaR alg
    (gaussianMeanOptDelta_pos hn α).le hα
  exact (gaussian_mean_hellinger_cvar_optimal hn alg hα).trans
    (le_csSup hbdd ⟨twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α),
      inferInstance, rfl⟩)

/-- Real `sSup` lower bound over `Δ ∈ Set.Ioi 0` (guarded by `BddAbove` since the truncation
level `2 * Δ` varies with `Δ`). -/
theorem gaussian_mean_worst_case_cvar_sSup_delta {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hbdd : BddAbove ((fun Δ ↦ bayesianCVaR (twoPointPrior Δ (-Δ))
      (estTranscriptKernel n alg) α (gaussianMeanTruncLoss Δ)) '' Set.Ioi 0)) :
    cAlpha α / Real.sqrt n ≤
      sSup ((fun Δ ↦ bayesianCVaR (twoPointPrior Δ (-Δ))
        (estTranscriptKernel n alg) α (gaussianMeanTruncLoss Δ)) '' Set.Ioi 0) :=
  (gaussian_mean_hellinger_cvar_optimal hn alg hα).trans
    (le_csSup hbdd ⟨gaussianMeanOptDelta n α, gaussianMeanOptDelta_pos hn α, rfl⟩)

/-- Whenever the untruncated absolute loss `gaussianMeanAbsLoss` is integrable under
`μ ⊗ₘ estTranscriptKernel n alg`, its Bayesian CVaR dominates that of `gaussianMeanTruncLoss Δ`
for every `Δ ≥ 0` and `α ∈ [0, 1)`. -/
theorem bayesianCVaR_gaussianMeanTruncLoss_le_abs {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg]
    {Δ α : ℝ} (hΔ : 0 ≤ Δ) (hα : α ∈ Set.Ico 0 1)
    (hint : Integrable gaussianMeanAbsLoss (μ ⊗ₘ estTranscriptKernel n alg)) :
    bayesianCVaR μ (estTranscriptKernel n alg) α (gaussianMeanTruncLoss Δ) ≤
      bayesianCVaR μ (estTranscriptKernel n alg) α gaussianMeanAbsLoss := by
  rw [bayesianCVaR_apply, bayesianCVaR_apply]
  have hint_trunc : Integrable (gaussianMeanTruncLoss Δ) (μ ⊗ₘ estTranscriptKernel n alg) :=
    Integrable.of_mem_Icc 0 (2 * Δ) (measurable_gaussianMeanTruncLoss Δ).aemeasurable
      (Filter.Eventually.of_forall (gaussianMeanTruncLoss_mem_Icc hΔ))
  exact rvExpectedShortfall_mono_ae_Ico hα hint_trunc hint
    (Filter.Eventually.of_forall (gaussianMeanTruncLoss_le_abs Δ))

/-- Fixed-`Δ` closed-form lower bound for the untruncated absolute loss `gaussianMeanAbsLoss`
whenever it is integrable under the prior-predictive law `μ_Δ ⊗ₘ estTranscriptKernel n alg`. -/
theorem gaussian_mean_hellinger_cvar_abs_psiAlpha {n : ℕ} (alg : Kernel (Fin n → ℝ) ℝ)
    [IsMarkovKernel alg] {Δ α : ℝ} (hΔ : 0 < Δ) (hα : α ∈ Set.Ico 0 1)
    (hint : Integrable gaussianMeanAbsLoss
      (twoPointPrior Δ (-Δ) ⊗ₘ estTranscriptKernel n alg)) :
    2 * Δ * psiAlpha α (2 * Real.sqrt n * Δ) ≤
      bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α gaussianMeanAbsLoss :=
  (gaussian_mean_hellinger_cvar_psiAlpha alg hΔ hα).trans
    (bayesianCVaR_gaussianMeanTruncLoss_le_abs (twoPointPrior Δ (-Δ)) alg hΔ.le hα hint)

/-- **Theorem 1, untruncated absolute-loss `c_α / √n` lower bound**:
for `n > 0` and `α ∈ [0, 1)`, whenever `gaussianMeanAbsLoss` is integrable under
`μ_{Δ*} ⊗ₘ estTranscriptKernel n alg` (`Δ* = gaussianMeanOptDelta n α`),
`c_α / √n ≤ bayesianCVaR μ_{Δ*} (estTranscriptKernel n alg) α gaussianMeanAbsLoss`. -/
theorem gaussian_mean_hellinger_cvar_abs_optimal {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hint : Integrable gaussianMeanAbsLoss
      (twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α) ⊗ₘ
        estTranscriptKernel n alg)) :
    cAlpha α / Real.sqrt n ≤
      bayesianCVaR (twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α))
        (estTranscriptKernel n alg) α gaussianMeanAbsLoss :=
  (gaussian_mean_hellinger_cvar_optimal hn alg hα).trans
    (bayesianCVaR_gaussianMeanTruncLoss_le_abs
      (twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α))
      alg (gaussianMeanOptDelta_pos hn α).le hα hint)

/-- **Theorem 1, full `EReal` worst-case chain for untruncated absolute loss**:
for `n > 0` and `α ∈ [0, 1)`, whenever `gaussianMeanAbsLoss` is integrable under each symmetric
two-point prior-predictive law, `c_α / √n ≤ ⨆ Δ > 0, CVaR_α(μ_Δ, L) ≤ ⨆ ν, CVaR_α(ν, L)`. -/
theorem gaussian_mean_worst_case_abs_cvar_ereal {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hint : ∀ Δ : ℝ, 0 < Δ → Integrable gaussianMeanAbsLoss
      (twoPointPrior Δ (-Δ) ⊗ₘ estTranscriptKernel n alg)) :
    (cAlpha α / Real.sqrt n : EReal) ≤
      ⨆ (Δ : ℝ) (_ : 0 < Δ),
        (bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
          gaussianMeanAbsLoss : EReal) ∧
    (⨆ (Δ : ℝ) (_ : 0 < Δ),
        (bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
          gaussianMeanAbsLoss : EReal)) ≤
      ⨆ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
        (bayesianCVaR ν (estTranscriptKernel n alg) α gaussianMeanAbsLoss : EReal) := by
  have h1 : (cAlpha α / Real.sqrt n : EReal) ≤
      ⨆ (Δ : ℝ) (_ : 0 < Δ),
        (bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
          gaussianMeanAbsLoss : EReal) := by
    have hΔ := gaussianMeanOptDelta_pos hn α
    have hopt := gaussian_mean_hellinger_cvar_abs_optimal hn alg hα (hint _ hΔ)
    exact (EReal.coe_le_coe_iff.mpr hopt).trans
      (le_iSup₂ (f := fun Δ (_ : 0 < Δ) ↦
        (bayesianCVaR (twoPointPrior Δ (-Δ)) (estTranscriptKernel n alg) α
          gaussianMeanAbsLoss : EReal)) (gaussianMeanOptDelta n α) hΔ)
  refine ⟨h1, iSup₂_le fun Δ _ ↦ ?_⟩
  exact le_iSup₂ (f := fun ν (_ : IsProbabilityMeasure ν) ↦
    (bayesianCVaR ν (estTranscriptKernel n alg) α gaussianMeanAbsLoss : EReal))
    (twoPointPrior Δ (-Δ)) inferInstance

/-- Deterministic measurable estimator specialization of the variational Theorem 1 bound. -/
theorem gaussian_mean_det_hellinger_cvar_variational {n : ℕ} (θhat : (Fin n → ℝ) → ℝ)
    (hθ : Measurable θhat) {Δ α : ℝ} (hΔ : 0 < Δ) (hα : α ∈ Set.Ico 0 1) :
    sInf ((gaussianMeanVariationalObj n Δ α) '' Set.Icc 0 (2 * Δ)) ≤
      bayesianCVaR (twoPointPrior Δ (-Δ))
        (estTranscriptKernel n (detEstimatorKernel θhat hθ)) α (gaussianMeanTruncLoss Δ) :=
  gaussian_mean_hellinger_cvar_variational (detEstimatorKernel θhat hθ) hΔ hα

/-- Deterministic measurable estimator specialization of the fixed-`Δ` closed-form bound
`2 * Δ * Psi_alpha(2 * √n * Δ)`. -/
theorem gaussian_mean_det_hellinger_cvar_psiAlpha {n : ℕ} (θhat : (Fin n → ℝ) → ℝ)
    (hθ : Measurable θhat) {Δ α : ℝ} (hΔ : 0 < Δ) (hα : α ∈ Set.Ico 0 1) :
    2 * Δ * psiAlpha α (2 * Real.sqrt n * Δ) ≤
      bayesianCVaR (twoPointPrior Δ (-Δ))
        (estTranscriptKernel n (detEstimatorKernel θhat hθ)) α (gaussianMeanTruncLoss Δ) :=
  gaussian_mean_hellinger_cvar_psiAlpha (detEstimatorKernel θhat hθ) hΔ hα

/-- Deterministic measurable estimator specialization of the optimal-`Δ*` `c_α / √n` bound. -/
theorem gaussian_mean_det_hellinger_cvar_optimal {n : ℕ} (hn : 0 < n)
    (θhat : (Fin n → ℝ) → ℝ) (hθ : Measurable θhat) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    cAlpha α / Real.sqrt n ≤
      bayesianCVaR (twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α))
        (estTranscriptKernel n (detEstimatorKernel θhat hθ)) α
        (gaussianMeanTruncLoss (gaussianMeanOptDelta n α)) :=
  gaussian_mean_hellinger_cvar_optimal hn (detEstimatorKernel θhat hθ) hα

/-- Deterministic measurable estimator specialization of the worst-case `EReal` lower bound. -/
theorem gaussian_mean_det_worst_case_cvar_ereal {n : ℕ} (hn : 0 < n)
    (θhat : (Fin n → ℝ) → ℝ) (hθ : Measurable θhat) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    (cAlpha α / Real.sqrt n : EReal) ≤
      ⨆ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
        (bayesianCVaR ν (estTranscriptKernel n (detEstimatorKernel θhat hθ)) α
          (gaussianMeanTruncLoss (gaussianMeanOptDelta n α)) : EReal) :=
  gaussian_mean_worst_case_cvar_ereal hn (detEstimatorKernel θhat hθ) hα

/-- Deterministic measurable estimator specialization of the worst-case real `sSup` lower bound. -/
theorem gaussian_mean_det_worst_case_cvar_sSup {n : ℕ} (hn : 0 < n)
    (θhat : (Fin n → ℝ) → ℝ) (hθ : Measurable θhat) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    cAlpha α / Real.sqrt n ≤
      sSup {v : ℝ | ∃ ν : Measure ℝ, ∃ _ : IsProbabilityMeasure ν,
        v = bayesianCVaR ν (estTranscriptKernel n (detEstimatorKernel θhat hθ)) α
          (gaussianMeanTruncLoss (gaussianMeanOptDelta n α))} :=
  gaussian_mean_worst_case_cvar_sSup hn (detEstimatorKernel θhat hθ) hα

end WorstCaseBounds

/-! ### 5. Remark 1 Comparison with the Bayes-Risk Benchmark (`rem:comparison-with-bayes-risk`) -/

section RemarkComparison

/-- **Remark 1 (`rem:comparison-with-bayes-risk`), `α = 0` Bayes-risk scaling benchmark**:
at risk level `α = 0`, the optimal constant reduces to `c_0 / √n = (2 / 27) / √n`. -/
theorem gaussian_mean_bayesRisk_benchmark (n : ℕ) :
    cAlpha 0 / Real.sqrt n = (2 / 27 : ℝ) / Real.sqrt n := by
  rw [cAlpha_zero]

/-- At `α = 0`, Theorem 1 coincides with the Bayesian expected-risk lower bound
`(2 / 27) / √n ≤ bayesRisk μ_{Δ*(n, 0)} (estTranscriptKernel n alg) L_{Δ*(n, 0)}` (`n > 0`). -/
theorem gaussian_mean_bayesRisk_at_zero {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] :
    (2 / 27 : ℝ) / Real.sqrt n ≤
      bayesRisk (twoPointPrior (gaussianMeanOptDelta n 0) (-gaussianMeanOptDelta n 0))
        (estTranscriptKernel n alg) (gaussianMeanTruncLoss (gaussianMeanOptDelta n 0)) := by
  have h := gaussian_mean_hellinger_cvar_optimal hn alg ⟨le_rfl, zero_lt_one⟩
  rwa [gaussian_mean_bayesRisk_benchmark,
    bayesianCVaR_zero_eq_bayesRisk (measurable_gaussianMeanTruncLoss _)] at h

/-- **Remark 1 (`rem:comparison-with-bayes-risk`), strict `α`-dependent dominance**:
for every `n > 0`, `α ∈ (0, 1)`, and Markov estimator kernel `alg`, the tail-sensitive bound
`c_α / √n` (and hence the Bayesian `CVaR_α` under the optimal two-point prior at `Δ*(n, α)`)
strictly exceeds the `α = 0` expected-risk benchmark `(2 / 27) / √n`, while preserving the
`n^{-1/2}` minimax/Bayesian scaling. -/
theorem gaussian_mean_cvar_strictly_exceeds_bayes_benchmark {n : ℕ} (hn : 0 < n)
    (alg : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel alg] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (2 / 27 : ℝ) / Real.sqrt n < cAlpha α / Real.sqrt n ∧
      (2 / 27 : ℝ) / Real.sqrt n <
        bayesianCVaR (twoPointPrior (gaussianMeanOptDelta n α) (-gaussianMeanOptDelta n α))
          (estTranscriptKernel n alg) α (gaussianMeanTruncLoss (gaussianMeanOptDelta n α)) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlt : (2 / 27 : ℝ) / Real.sqrt n < cAlpha α / Real.sqrt n :=
    div_lt_div_of_pos_right (two_div_twenty_seven_lt_cAlpha hα.1 hα.2) hsq
  exact ⟨hlt, hlt.trans_le (gaussian_mean_hellinger_cvar_optimal hn alg ⟨hα.1.le, hα.2⟩)⟩

end RemarkComparison

end Papers.arxiv_2604_12519
