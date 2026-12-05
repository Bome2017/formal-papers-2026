module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Hu, Feng Bao, Zezhong Zhang, Yanzhao
   Cao, Guannan Zhang, "Data-Assimilation-Assisted Reinforcement Learning for Power Grid Control
   under Load Uncertainty", arXiv:2609.27229 (v1), https://arxiv.org/abs/2609.27229. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   equations, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Load Assimilation, Arctan Score Filtering, and Stressed Load Error Metrics

Formalization of the load normalization, Ensemble Score Filter (EnSF) algebraic forecast-translation
prior, componentwise nonlinear arctangent observation model and exact log-likelihood score,
controller load-information modes, spatio-temporal root-mean-square error (RMSE) aggregation
metrics, and nominal vs. stressed stochastic load multipliers from `arXiv:2609.27229v1`.

## Main declarations

* **Normalized load transform and physical reconstruction**: `PowerGrid.normalizeLoad`,
  `PowerGrid.reconstructLoad`, `PowerGrid.ensfLoadEstimate`, `PowerGrid.normalizeLoad_self`,
  `PowerGrid.reconstructLoad_zero`, `PowerGrid.normalizeLoadEquiv`,
  `PowerGrid.ensfLoadEstimate_eq_ensembleMean`, `PowerGrid.normalizeLoad_ensfLoadEstimate`.
* **Algebraic forecast-translation prior ensemble**: `PowerGrid.ensfInitialPrior`,
  `PowerGrid.ensfAlgebraicPrior`, `PowerGrid.unassimilatedPriorRollout`,
  `PowerGrid.unassimilatedPriorRollout_eq`, `PowerGrid.ensembleMean_unassimilatedPriorRollout`,
  `PowerGrid.ensembleMean_unassimilatedPriorRollout_of_zero_mean`.
* **Arctangent observation model and exact likelihood score**: `PowerGrid.paperLoadDeviceCount`,
  `PowerGrid.paperEnsfEnsembleSize`, `PowerGrid.paperSigmaObs`, `PowerGrid.paperSigmaProc`,
  `PowerGrid.paperMiniBatchSize`, `PowerGrid.arctanObs`, `PowerGrid.arctanLikelihoodScore`,
  `PowerGrid.arctanLogLikelihood`, `PowerGrid.exp_arctanLogLikelihood_eq_gaussianObsLikelihood`,
  `PowerGrid.hasDerivAt_arctanLogLikelihood_coord`, `PowerGrid.hasGradientAt_arctanLogLikelihood`,
  `PowerGrid.gradient_arctanLogLikelihood`, `PowerGrid.abs_arctanLikelihoodScore_le`,
  `PowerGrid.arctanLikelihoodScore_eq_zero_iff`.
* **Controller load-information modes and RMSE metrics**: `PowerGrid.LoadInfoMode`,
  `PowerGrid.visibleLoad`, `PowerGrid.instantaneousLoadRmse`, `PowerGrid.pooledDeviceRmse`,
  `PowerGrid.totalLoadRmse`, `PowerGrid.timeAveragedLoadRmse`,
  `PowerGrid.pooledDeviceRmse_eq_product_rootMeanSquareError`,
  `PowerGrid.timeAveragedLoadRmse_le_pooledDeviceRmse`,
  `PowerGrid.totalLoadRmse_le_card_mul_pooledDeviceRmse`.
* **Stochastic load multipliers and $\gamma$-stress amplification**: `PowerGrid.scaledTrueLoad`,
  `PowerGrid.IsNominalMultiplierBound`, `PowerGrid.paperStressGamma`,
  `PowerGrid.stressedLoadMultiplier`, `PowerGrid.instantaneousLoadRmse_stressed_eq`,
  `PowerGrid.pooledDeviceRmse_stressed_eq`, `PowerGrid.totalLoadRmse_stressed_eq`,
  `PowerGrid.timeAveragedLoadRmse_stressed_eq`, `PowerGrid.fin37_loadAssimilation_stress_witness`.

## Source correspondence

`main.tex` (`arXiv:2609.27229v1`):
* `\label{sec:numerical_ensf}`: module scope for EnSF load assimilation.
* `\label{eq:normalized_load}`: `normalizeLoad`, `reconstructLoad`, `normalizeLoadEquiv`.
* `\label{eq:ensf_initial_prior}`: `ensfInitialPrior`, `ensembleMean_ensfInitialPrior`.
* `\label{eq:ensf_algebraic_prediction}`: `ensfAlgebraicPrior`, `unassimilatedPriorRollout`,
  `unassimilatedPriorRollout_eq`, `ensembleMean_unassimilatedPriorRollout_of_zero_mean`.
* `\label{eq:ensf_arctan_observation}`: `paperLoadDeviceCount`, `paperEnsfEnsembleSize`,
  `paperSigmaObs`, `paperSigmaProc`, `paperMiniBatchSize`, `arctanObs`, `arctanLogLikelihood`,
  `exp_arctanLogLikelihood_eq_gaussianObsLikelihood`.
* `\label{eq:ensf_arctan_score}`: `arctanLikelihoodScore`, `hasDerivAt_arctanLogLikelihood_coord`,
  `hasGradientAt_arctanLogLikelihood`, `gradient_arctanLogLikelihood`,
  `abs_arctanLikelihoodScore_le`, `arctanLikelihoodScore_eq_zero_iff`.
* `\label{eq:ensf_load_reconstruction}`: `ensfLoadEstimate`, `ensfLoadEstimate_eq_ensembleMean`,
  `normalizeLoad_ensfLoadEstimate`.
* `\label{eq:load_information_modes}`: `LoadInfoMode`, `visibleLoad`.
* `\label{sec:numerical_examples}`: `pooledDeviceRmse`, `timeAveragedLoadRmse`,
  `pooledDeviceRmse_eq_product_rootMeanSquareError`,
  `timeAveragedLoadRmse_le_pooledDeviceRmse`, `totalLoadRmse_le_card_mul_pooledDeviceRmse`.
* `\label{eq:instantaneous_load_rmse}`: `instantaneousLoadRmse`,
  `instantaneousLoadRmse_eq_l2GridNorm_div`, `instantaneousLoadRmse_visibleLoad_truth`.
* `\label{eq:total_load_rmse}`: `totalLoadRmse`, `totalLoadRmse_eq_rootMeanSquareError_sum`,
  `totalLoadRmse_visibleLoad_truth`.
* `\label{eq:heuristic_truth_load}`: `scaledTrueLoad`, `IsNominalMultiplierBound`.
* `\label{eq:ppo_load_stress}`: `paperStressGamma`, `stressedLoadMultiplier`,
  `instantaneousLoadRmse_stressed_eq`, `pooledDeviceRmse_stressed_eq`,
  `totalLoadRmse_stressed_eq`, `timeAveragedLoadRmse_stressed_eq`,
  `fin37_loadAssimilation_stress_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2609_27229

namespace PowerGrid

/-! ### 1. Normalized load transform and EnSF physical load reconstruction -/
section NormalizedLoadAndReconstruction

variable {ι : Type*} {M : ℕ}

/-- Componentwise normalized load deviation $x_i = L_i / L_{i,\mathrm{nom}} - 1$ relative to a
nominal load vector `nom`. -/
noncomputable def normalizeLoad (nom load : ι → ℝ) (i : ι) : ℝ := load i / nom i - 1
/-- Definitional unfolding of `PowerGrid.normalizeLoad`. -/
theorem normalizeLoad_def (nom load : ι → ℝ) :
    normalizeLoad nom load = fun i ↦ load i / nom i - 1 := rfl
/-- Pointwise evaluation of `PowerGrid.normalizeLoad`. -/
@[simp, grind =] theorem normalizeLoad_apply (nom load : ι → ℝ) (i : ι) :
    normalizeLoad nom load i = load i / nom i - 1 := rfl

/-- Physical-unit load reconstruction $L_i = L_{i,\mathrm{nom}} (1 + x_i)$ from a normalized
deviation state `normState`. -/
noncomputable def reconstructLoad (nom normState : ι → ℝ) (i : ι) : ℝ :=
  nom i * (1 + normState i)
/-- Definitional unfolding of `PowerGrid.reconstructLoad`. -/
theorem reconstructLoad_def (nom normState : ι → ℝ) :
    reconstructLoad nom normState = fun i ↦ nom i * (1 + normState i) := rfl
/-- Pointwise evaluation of `PowerGrid.reconstructLoad`. -/
@[simp, grind =] theorem reconstructLoad_apply (nom normState : ι → ℝ) (i : ι) :
    reconstructLoad nom normState i = nom i * (1 + normState i) := rfl

/-- EnSF physical load estimate $\widehat{L}_i^{\mathrm{EnSF}} = L_{i,\mathrm{nom}}
\bigl(1 + \frac{1}{M}\sum_{m=1}^M x_i^{(m)}\bigr)$ reconstructed from the posterior ensemble mean.
-/
noncomputable def ensfLoadEstimate (nom : ι → ℝ) (postEns : Fin M → ι → ℝ) : ι → ℝ :=
  reconstructLoad nom (ProbabilityTheory.ensembleMean postEns)
/-- Definitional unfolding of `PowerGrid.ensfLoadEstimate`. -/
theorem ensfLoadEstimate_def (nom : ι → ℝ) (postEns : Fin M → ι → ℝ) :
    ensfLoadEstimate nom postEns =
      reconstructLoad nom (ProbabilityTheory.ensembleMean postEns) := rfl
/-- Pointwise evaluation of `PowerGrid.ensfLoadEstimate`. -/
@[simp, grind =] theorem ensfLoadEstimate_apply (nom : ι → ℝ) (postEns : Fin M → ι → ℝ) (i : ι) :
    ensfLoadEstimate nom postEns i = nom i * (1 + ProbabilityTheory.ensembleMean postEns i) := rfl

/-- Normalizing the nominal load vector against itself produces the zero deviation vector whenever
every nominal component is nonzero. -/
theorem normalizeLoad_self {nom : ι → ℝ} (hnom : ∀ i, nom i ≠ 0) :
    normalizeLoad nom nom = 0 := by
  ext i; simp [div_self (hnom i)]

/-- Reconstructing the zero normalized state recovers the nominal load vector. -/
@[simp, grind =] theorem reconstructLoad_zero (nom : ι → ℝ) : reconstructLoad nom 0 = nom := by
  ext i; simp

/-- Reconstructing after `normalizeLoad` recovers the original load vector when all nominal
components are nonzero. -/
theorem reconstructLoad_normalizeLoad {nom : ι → ℝ} (hnom : ∀ i, nom i ≠ 0) (load : ι → ℝ) :
    reconstructLoad nom (normalizeLoad nom load) = load := by
  ext i; simp [add_sub_cancel, mul_div_cancel₀ _ (hnom i)]

/-- Normalizing after `reconstructLoad` recovers the normalized state when all nominal components
are nonzero. -/
theorem normalizeLoad_reconstructLoad {nom : ι → ℝ} (hnom : ∀ i, nom i ≠ 0) (normState : ι → ℝ) :
    normalizeLoad nom (reconstructLoad nom normState) = normState := by
  ext i; simp [mul_div_cancel_left₀ _ (hnom i)]

/-- Bijection between physical load vectors and normalized load-deviation vectors for any
componentwise nonzero nominal load `nom`. -/
noncomputable def normalizeLoadEquiv (nom : ι → ℝ) (hnom : ∀ i, nom i ≠ 0) :
    (ι → ℝ) ≃ (ι → ℝ) where
  toFun := normalizeLoad nom
  invFun := reconstructLoad nom
  left_inv := reconstructLoad_normalizeLoad hnom
  right_inv := normalizeLoad_reconstructLoad hnom
/-- Forward evaluation of `PowerGrid.normalizeLoadEquiv`. -/
@[simp, grind =] theorem normalizeLoadEquiv_apply (nom : ι → ℝ) (hnom : ∀ i, nom i ≠ 0)
    (load : ι → ℝ) : normalizeLoadEquiv nom hnom load = normalizeLoad nom load := rfl
/-- Inverse evaluation of `PowerGrid.normalizeLoadEquiv`. -/
@[simp, grind =] theorem normalizeLoadEquiv_symm_apply (nom : ι → ℝ) (hnom : ∀ i, nom i ≠ 0)
    (normState : ι → ℝ) :
    (normalizeLoadEquiv nom hnom).symm normState = reconstructLoad nom normState := rfl

/-- Pointwise difference of reconstructed loads scales normalized state differences by `nom i`. -/
theorem reconstructLoad_sub_reconstructLoad (nom x y : ι → ℝ) (i : ι) :
    reconstructLoad nom x i - reconstructLoad nom y i = nom i * (x i - y i) := by
  simp only [reconstructLoad_apply]; ring

/-- Affine commutation with `ProbabilityTheory.ensembleMean`: for any nonempty ensemble (`0 < M`),
reconstructing the posterior ensemble mean equals the ensemble mean of the reconstructed posterior
members. -/
theorem ensfLoadEstimate_eq_ensembleMean (hM : 0 < M) (nom : ι → ℝ) (postEns : Fin M → ι → ℝ) :
    ensfLoadEstimate nom postEns =
      ProbabilityTheory.ensembleMean (fun m ↦ reconstructLoad nom (postEns m)) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [ensfLoadEstimate_apply, ProbabilityTheory.ensembleMean_apply, reconstructLoad_apply]
  have hsum :
      ∑ m : Fin M, nom i * (1 + postEns m i) =
        (M : ℝ) * nom i + nom i * ∑ m : Fin M, postEns m i := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, mul_add (M : ℝ)⁻¹, inv_mul_cancel_left₀ hMne]; ring

/-- Normalizing `ensfLoadEstimate nom postEns` recovers the posterior ensemble mean when all
nominal load components are nonzero. -/
theorem normalizeLoad_ensfLoadEstimate {nom : ι → ℝ} (hnom : ∀ i, nom i ≠ 0)
    (postEns : Fin M → ι → ℝ) :
    normalizeLoad nom (ensfLoadEstimate nom postEns) = ProbabilityTheory.ensembleMean postEns :=
  normalizeLoad_reconstructLoad hnom (ProbabilityTheory.ensembleMean postEns)

end NormalizedLoadAndReconstruction

/-! ### 2. Algebraic forecast-translation prior ensemble -/
section AlgebraicPriorEnsemble

variable {ι : Type*} {M : ℕ}

/-- Initial prior ensemble $x_{0|-1}^{(m)} = x_0^f + \xi_0^{(m)}$ centered on the initial
normalized forward load `xf₀`. -/
noncomputable def ensfInitialPrior (xf₀ : ι → ℝ) (ξ₀ : Fin M → ι → ℝ) (m : Fin M) (i : ι) : ℝ :=
  xf₀ i + ξ₀ m i
/-- Definitional unfolding of `PowerGrid.ensfInitialPrior`. -/
theorem ensfInitialPrior_def (xf₀ : ι → ℝ) (ξ₀ : Fin M → ι → ℝ) :
    ensfInitialPrior xf₀ ξ₀ = fun m i ↦ xf₀ i + ξ₀ m i := rfl
/-- Pointwise evaluation of `PowerGrid.ensfInitialPrior`. -/
@[simp, grind =] theorem ensfInitialPrior_apply (xf₀ : ι → ℝ) (ξ₀ : Fin M → ι → ℝ) (m : Fin M)
    (i : ι) : ensfInitialPrior xf₀ ξ₀ m i = xf₀ i + ξ₀ m i := rfl

/-- Algebraic forecast-translation prediction step
$x_{n|n-1}^{(m)} = x_{n-1|n-1}^{(m)} + (x_n^f - x_{n-1}^f) + \xi_n^{(m)}$. -/
noncomputable def ensfAlgebraicPrior (prevPost : Fin M → ι → ℝ) (xfPrev xfCurr : ι → ℝ)
    (ξ : Fin M → ι → ℝ) (m : Fin M) (i : ι) : ℝ :=
  prevPost m i + (xfCurr i - xfPrev i) + ξ m i
/-- Definitional unfolding of `PowerGrid.ensfAlgebraicPrior`. -/
theorem ensfAlgebraicPrior_def (prevPost : Fin M → ι → ℝ) (xfPrev xfCurr : ι → ℝ)
    (ξ : Fin M → ι → ℝ) :
    ensfAlgebraicPrior prevPost xfPrev xfCurr ξ =
      fun m i ↦ prevPost m i + (xfCurr i - xfPrev i) + ξ m i := rfl
/-- Pointwise evaluation of `PowerGrid.ensfAlgebraicPrior`. -/
@[simp, grind =] theorem ensfAlgebraicPrior_apply (prevPost : Fin M → ι → ℝ) (xfPrev xfCurr : ι → ℝ)
    (ξ : Fin M → ι → ℝ) (m : Fin M) (i : ι) :
    ensfAlgebraicPrior prevPost xfPrev xfCurr ξ m i =
      prevPost m i + (xfCurr i - xfPrev i) + ξ m i := rfl

/-- Multi-step rollout of the algebraic forecast-translation prior without intermediate observation
assimilation updates. -/
noncomputable def unassimilatedPriorRollout (xf : ℕ → ι → ℝ) (ξ : ℕ → Fin M → ι → ℝ) :
    ℕ → Fin M → ι → ℝ
  | 0 => ensfInitialPrior (xf 0) (ξ 0)
  | n + 1 =>
    ensfAlgebraicPrior (unassimilatedPriorRollout xf ξ n) (xf n) (xf (n + 1)) (ξ (n + 1))
/-- Initial step of `PowerGrid.unassimilatedPriorRollout`. -/
@[simp, grind =] theorem unassimilatedPriorRollout_zero (xf : ℕ → ι → ℝ) (ξ : ℕ → Fin M → ι → ℝ) :
    unassimilatedPriorRollout xf ξ 0 = ensfInitialPrior (xf 0) (ξ 0) := rfl
/-- Recursive translation step of `PowerGrid.unassimilatedPriorRollout`. -/
@[simp, grind =] theorem unassimilatedPriorRollout_succ (xf : ℕ → ι → ℝ) (ξ : ℕ → Fin M → ι → ℝ)
    (n : ℕ) :
    unassimilatedPriorRollout xf ξ (n + 1) =
      ensfAlgebraicPrior (unassimilatedPriorRollout xf ξ n) (xf n) (xf (n + 1)) (ξ (n + 1)) := rfl

/-- Telescoping forecast-tracking identity: without observation updates, member `m` at step `n`
equals the current normalized forward load `xf n` plus cumulative process perturbations
$\sum_{k=0}^n \xi_k^{(m)}$. -/
theorem unassimilatedPriorRollout_eq (xf : ℕ → ι → ℝ) (ξ : ℕ → Fin M → ι → ℝ) (n : ℕ)
    (m : Fin M) :
    unassimilatedPriorRollout xf ξ n m = xf n + ∑ k ∈ Finset.range (n + 1), ξ k m := by
  induction n with
  | zero => ext i; simp
  | succ k ih =>
    ext i
    simp only [unassimilatedPriorRollout_succ, ensfAlgebraicPrior_apply, ih,
      Finset.sum_range_succ, Pi.add_apply, Finset.sum_apply]
    ring

/-- Pointwise coordinate form of `PowerGrid.unassimilatedPriorRollout_eq`. -/
theorem unassimilatedPriorRollout_apply_eq (xf : ℕ → ι → ℝ) (ξ : ℕ → Fin M → ι → ℝ) (n : ℕ)
    (m : Fin M) (i : ι) :
    unassimilatedPriorRollout xf ξ n m i = xf n i + ∑ k ∈ Finset.range (n + 1), ξ k m i := by
  simpa [Finset.sum_apply] using congrFun (unassimilatedPriorRollout_eq xf ξ n m) i

/-- Ensemble mean of the initial prior equals `xf₀` plus the perturbation ensemble mean (`0 < M`).
-/
theorem ensembleMean_ensfInitialPrior (hM : 0 < M) (xf₀ : ι → ℝ) (ξ₀ : Fin M → ι → ℝ) :
    ProbabilityTheory.ensembleMean (ensfInitialPrior xf₀ ξ₀) =
      xf₀ + ProbabilityTheory.ensembleMean ξ₀ := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [ProbabilityTheory.ensembleMean_apply, ensfInitialPrior_apply, Pi.add_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, inv_mul_cancel_left₀ hMne]

/-- Ensemble mean of the algebraic prediction step translates the previous posterior mean by
`xfCurr - xfPrev` plus the perturbation ensemble mean (`0 < M`). -/
theorem ensembleMean_ensfAlgebraicPrior (hM : 0 < M) (prevPost : Fin M → ι → ℝ)
    (xfPrev xfCurr : ι → ℝ) (ξ : Fin M → ι → ℝ) :
    ProbabilityTheory.ensembleMean (ensfAlgebraicPrior prevPost xfPrev xfCurr ξ) =
      ProbabilityTheory.ensembleMean prevPost + (xfCurr - xfPrev) +
        ProbabilityTheory.ensembleMean ξ := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [ProbabilityTheory.ensembleMean_apply, ensfAlgebraicPrior_apply, Pi.add_apply,
    Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hMne]

/-- Ensemble mean of the unassimilated prior rollout equals `xf n` plus cumulative perturbation
ensemble means (`0 < M`). -/
theorem ensembleMean_unassimilatedPriorRollout (hM : 0 < M) (xf : ℕ → ι → ℝ)
    (ξ : ℕ → Fin M → ι → ℝ) (n : ℕ) :
    ProbabilityTheory.ensembleMean (unassimilatedPriorRollout xf ξ n) =
      xf n + ∑ k ∈ Finset.range (n + 1), ProbabilityTheory.ensembleMean (ξ k) := by
  induction n with
  | zero => simpa using ensembleMean_ensfInitialPrior hM (xf 0) (ξ 0)
  | succ k ih =>
    rw [unassimilatedPriorRollout_succ,
      ensembleMean_ensfAlgebraicPrior hM _ (xf k) (xf (k + 1)) (ξ (k + 1)), ih,
      Finset.sum_range_succ _ (k + 1)]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Zero-mean ensemble tracking: when every perturbation ensemble up to step `n` is centered
(`ensembleMean (ξ k) = 0`) and `0 < M`, the unassimilated prior ensemble mean tracks `xf n`
identically. -/
theorem ensembleMean_unassimilatedPriorRollout_of_zero_mean (hM : 0 < M) (xf : ℕ → ι → ℝ)
    {ξ : ℕ → Fin M → ι → ℝ} {n : ℕ}
    (hξ : ∀ k ∈ Finset.range (n + 1), ProbabilityTheory.ensembleMean (ξ k) = 0) :
    ProbabilityTheory.ensembleMean (unassimilatedPriorRollout xf ξ n) = xf n := by
  rw [ensembleMean_unassimilatedPriorRollout hM xf ξ n, Finset.sum_eq_zero hξ, add_zero]

end AlgebraicPriorEnsemble

/-! ### 3. Nonlinear arctangent observation model and exact log-likelihood score -/
section ArctanObservationAndScore

/-- Number of load devices $N_d = 37$ in the transmission test network. -/
def paperLoadDeviceCount : ℕ := 37
/-- Ensemble size $M = 50$ used in the numerical EnSF implementation. -/
def paperEnsfEnsembleSize : ℕ := 50
/-- Observation noise standard deviation $\sigma_{\mathrm{obs}} = 0.1$. -/
noncomputable def paperSigmaObs : ℝ := 0.1
/-- Process perturbation standard deviation $\sigma_{\mathrm{proc}} = 0.03$. -/
noncomputable def paperSigmaProc : ℝ := 0.03
/-- Score-approximation mini-batch size $J = 1$. -/
def paperMiniBatchSize : ℕ := 1

/-- Componentwise nonlinear observation operator $h(x)_i = \arctan(x_i)$. -/
noncomputable def arctanObs {ι : Type*} (x : ι → ℝ) (i : ι) : ℝ := Real.arctan (x i)
/-- Definitional unfolding of `PowerGrid.arctanObs`. -/
theorem arctanObs_def {ι : Type*} (x : ι → ℝ) : arctanObs x = fun i ↦ Real.arctan (x i) := rfl
/-- Pointwise evaluation of `PowerGrid.arctanObs`. -/
@[simp, grind =] theorem arctanObs_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    arctanObs x i = Real.arctan (x i) := rfl

/-- Every component of `arctanObs x` lies strictly inside $(-\pi/2, \pi/2)$. -/
theorem arctanObs_mem_Ioo {ι : Type*} (x : ι → ℝ) (i : ι) :
    arctanObs x i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan (x i), Real.arctan_lt_pi_div_two (x i)⟩

/-- Strict uniform bound $|\arctan(x_i)| < \pi / 2$ on `arctanObs`. -/
theorem abs_arctanObs_lt_pi_div_two {ι : Type*} (x : ι → ℝ) (i : ι) :
    |arctanObs x i| < Real.pi / 2 :=
  abs_lt.mpr (arctanObs_mem_Ioo x i)

/-- Componentwise arctangent log-likelihood score
$-(\arctan(x_i) - y_i) / (\sigma_{\mathrm{obs}}^2 (1 + x_i^2))$. -/
noncomputable def arctanLikelihoodScore {ι : Type*} (σObs : ℝ) (y x : ι → ℝ) (i : ι) : ℝ :=
  -(Real.arctan (x i) - y i) / (σObs ^ 2 * (1 + x i ^ 2))
/-- Definitional unfolding of `PowerGrid.arctanLikelihoodScore`. -/
theorem arctanLikelihoodScore_def {ι : Type*} (σObs : ℝ) (y x : ι → ℝ) :
    arctanLikelihoodScore σObs y x =
      fun i ↦ -(Real.arctan (x i) - y i) / (σObs ^ 2 * (1 + x i ^ 2)) := rfl
/-- Pointwise evaluation of `PowerGrid.arctanLikelihoodScore`. -/
@[simp, grind =] theorem arctanLikelihoodScore_apply {ι : Type*} (σObs : ℝ) (y x : ι → ℝ) (i : ι) :
    arctanLikelihoodScore σObs y x i =
      -(Real.arctan (x i) - y i) / (σObs ^ 2 * (1 + x i ^ 2)) := rfl

/-- Unnormalized Gaussian log-likelihood
$-\sum_{i} (\arctan(x_i) - y_i)^2 / (2 \sigma_{\mathrm{obs}}^2)$ for the componentwise arctangent
observation model with isotropic variance $\sigma_{\mathrm{obs}}^2$. -/
noncomputable def arctanLogLikelihood {ι : Type*} [Fintype ι] (σObs : ℝ) (y x : ι → ℝ) : ℝ :=
  -∑ i : ι, (Real.arctan (x i) - y i) ^ 2 / (2 * σObs ^ 2)
/-- Definitional unfolding of `PowerGrid.arctanLogLikelihood`. -/
theorem arctanLogLikelihood_def {ι : Type*} [Fintype ι] (σObs : ℝ) (y x : ι → ℝ) :
    arctanLogLikelihood σObs y x =
      -∑ i : ι, (Real.arctan (x i) - y i) ^ 2 / (2 * σObs ^ 2) := rfl

/-- Nonpositivity of `arctanLogLikelihood σObs y x`. -/
theorem arctanLogLikelihood_nonpos {ι : Type*} [Fintype ι] (σObs : ℝ) (y x : ι → ℝ) :
    arctanLogLikelihood σObs y x ≤ 0 := by
  rw [arctanLogLikelihood_def, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (by positivity)

/-- Identification of `arctanLogLikelihood` with minus the Mahalanobis observation mismatch
`ProbabilityTheory.obsQuadraticForm` under isotropic precision $(\sigma_{\mathrm{obs}}^2)^{-1} I$.
-/
theorem arctanLogLikelihood_eq_neg_obsQuadraticForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σObs : ℝ) (y x : ι → ℝ) :
    arctanLogLikelihood σObs y x =
      -ProbabilityTheory.obsQuadraticForm ((σObs ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)) arctanObs y x := by
  rw [arctanLogLikelihood_def, ProbabilityTheory.obsQuadraticForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Pi.sub_apply, arctanObs_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, mul_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]; ring

/-- Bridge from `arctanLogLikelihood` to `ProbabilityTheory.gaussianObsLikelihood`: exponentiating
`arctanLogLikelihood` yields the canonical unnormalized Gaussian observation likelihood with
precision matrix $(\sigma_{\mathrm{obs}}^2)^{-1} I$ and observation operator `arctanObs`. -/
theorem exp_arctanLogLikelihood_eq_gaussianObsLikelihood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σObs : ℝ) (y x : ι → ℝ) :
    Real.exp (arctanLogLikelihood σObs y x) =
      ProbabilityTheory.gaussianObsLikelihood
        ((σObs ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)) arctanObs y x := by
  rw [arctanLogLikelihood_eq_neg_obsQuadraticForm, ProbabilityTheory.gaussianObsLikelihood_apply]

/-- Exact scalar derivative of a single arctangent log-likelihood summand
$u \mapsto -(\arctan u - y_i)^2 / (2 \sigma_{\mathrm{obs}}^2)$. -/
theorem hasDerivAt_arctanLogLikelihood_coord {ι : Type*} (σObs : ℝ) (y x : ι → ℝ) (i : ι) :
    HasDerivAt (fun u : ℝ ↦ -(Real.arctan u - y i) ^ 2 / (2 * σObs ^ 2))
      (arctanLikelihoodScore σObs y x i) (x i) := by
  have hsub : HasDerivAt (fun u : ℝ ↦ Real.arctan u - y i) (1 / (1 + x i ^ 2)) (x i) :=
    (Real.hasDerivAt_arctan (x i)).sub_const (y i)
  have hpow := (hsub.pow 2).neg.div_const (2 * σObs ^ 2)
  refine hpow.congr_deriv ?_
  rw [arctanLikelihoodScore_apply]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hrew :
      -(2 * (Real.arctan (x i) - y i) * (1 / (1 + x i ^ 2))) / (2 * σObs ^ 2) =
        2 * -(Real.arctan (x i) - y i) / (2 * (σObs ^ 2 * (1 + x i ^ 2))) := by
    rw [mul_one_div, neg_div, div_div]; ring
  rw [hrew, mul_div_mul_left _ _ two_ne_zero]

/-- Exact multivariate Euclidean gradient (`HasGradientAt`) of `arctanLogLikelihood` on
`EuclideanSpace ℝ (Fin d)`, matching `arctanLikelihoodScore` componentwise. -/
theorem hasGradientAt_arctanLogLikelihood {d : ℕ} (σObs : ℝ) (y : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ arctanLogLikelihood σObs y z.ofLp)
      (WithLp.toLp 2 (arctanLikelihoodScore σObs y x.ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i : Fin d,
      HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ -(Real.arctan (z.ofLp i) - y i) ^ 2 / (2 * σObs ^ 2))
        (arctanLikelihoodScore σObs y x.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    have hd :
        HasDerivAt (fun u : ℝ ↦ -(Real.arctan u - y i) ^ 2 / (2 * σObs ^ 2))
          (arctanLikelihoodScore σObs y x.ofLp i) (EuclideanSpace.proj (𝕜 := ℝ) i x) :=
      hasDerivAt_arctanLogLikelihood_coord σObs y x.ofLp i
    exact hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hcoord i
  have hfn :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ arctanLogLikelihood σObs y z.ofLp) =
        ∑ i ∈ (Finset.univ : Finset (Fin d)),
          fun z : EuclideanSpace ℝ (Fin d) ↦
            -(Real.arctan (z.ofLp i) - y i) ^ 2 / (2 * σObs ^ 2) := by
    ext z
    rw [arctanLogLikelihood_def, Finset.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (neg_div _ _).symm
  have hlin :
      (∑ i : Fin d, arctanLikelihoodScore σObs y x.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 (arctanLikelihoodScore σObs y x.ofLp)) := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfn, ← hlin]
  exact hsum

/-- Exact Euclidean `gradient` formula for `arctanLogLikelihood` on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_arctanLogLikelihood {d : ℕ} (σObs : ℝ) (y : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ arctanLogLikelihood σObs y z.ofLp) x =
      WithLp.toLp 2 (arctanLikelihoodScore σObs y x.ofLp) :=
  (hasGradientAt_arctanLogLikelihood σObs y x).gradient

/-- Uniform boundedness of the arctangent likelihood score in $x$: for every state $x$,
$|\nabla_{x_i} \log \ell(x)| \le (\pi / 2 + |y_i|) / \sigma_{\mathrm{obs}}^2$. -/
theorem abs_arctanLikelihoodScore_le {ι : Type*} (σObs : ℝ) (y x : ι → ℝ) (i : ι) :
    |arctanLikelihoodScore σObs y x i| ≤ (Real.pi / 2 + |y i|) / σObs ^ 2 := by
  rw [arctanLikelihoodScore_apply, abs_div, abs_neg]
  have hden_abs : |σObs ^ 2 * (1 + x i ^ 2)| = σObs ^ 2 * (1 + x i ^ 2) :=
    abs_of_nonneg (by positivity)
  rw [hden_abs]
  have hnum : |Real.arctan (x i) - y i| ≤ Real.pi / 2 + |y i| := by
    have htri : |Real.arctan (x i) - y i| ≤ |Real.arctan (x i)| + |y i| := abs_sub _ _
    have harc : |Real.arctan (x i)| < Real.pi / 2 := abs_arctanObs_lt_pi_div_two x i
    linarith
  by_cases hσ : σObs = 0
  · simp [hσ]
  · have hσ2 : 0 < σObs ^ 2 := sq_pos_of_ne_zero hσ
    have hstep1 :
        |Real.arctan (x i) - y i| / (σObs ^ 2 * (1 + x i ^ 2)) ≤
          |Real.arctan (x i) - y i| / σObs ^ 2 := by
      refine div_le_div_of_nonneg_left (abs_nonneg _) hσ2 ?_
      nlinarith [sq_nonneg (x i)]
    exact hstep1.trans (div_le_div_of_nonneg_right hnum hσ2.le)

/-- Unique critical point of component $i$ of the arctangent likelihood score when
$\sigma_{\mathrm{obs}} \ne 0$ and $y_i \in (-\pi/2, \pi/2)$: the score vanishes if and only if
$x_i = \tan(y_i)$. -/
theorem arctanLikelihoodScore_eq_zero_iff {ι : Type*} {σObs : ℝ} (hσ : σObs ≠ 0) {y : ι → ℝ}
    (x : ι → ℝ) {i : ι} (hy : y i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    arctanLikelihoodScore σObs y x i = 0 ↔ x i = Real.tan (y i) := by
  have hden : σObs ^ 2 * (1 + x i ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ) (by positivity)
  rw [arctanLikelihoodScore_apply, div_eq_zero_iff, or_iff_left hden, neg_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.arctan_tan hy.1 hy.2]⟩
  rw [← h, Real.tan_arctan]

/-- Absence of critical points when $y_i \notin (-\pi/2, \pi/2)$ and $\sigma_{\mathrm{obs}} \ne 0$:
the arctangent likelihood score is strictly nonzero for every $x_i \in \mathbb{R}$. -/
theorem arctanLikelihoodScore_ne_zero_of_notMem_Ioo {ι : Type*} {σObs : ℝ} (hσ : σObs ≠ 0)
    {y : ι → ℝ} (x : ι → ℝ) {i : ι} (hy : y i ∉ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    arctanLikelihoodScore σObs y x i ≠ 0 := by
  have hden : σObs ^ 2 * (1 + x i ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ) (by positivity)
  rw [arctanLikelihoodScore_apply, div_ne_zero_iff]
  refine ⟨?_, hden⟩
  rw [neg_ne_zero, sub_ne_zero]
  intro heq
  exact hy (heq ▸ arctanObs_mem_Ioo x i)

end ArctanObservationAndScore

/-! ### 4. Controller load-information modes and spatio-temporal RMSE metrics -/
section LoadInfoModesAndErrorMetrics

/-- Load-information modes supplied to the grid controller while the physical grid evolves under
`L_n^{\mathrm{true}}`. -/
inductive LoadInfoMode : Type
  /-- Unassimilated forward load forecast $L_n^f$. -/
  | forward
  /-- Posterior EnSF-reconstructed load estimate $\widehat{L}_n^{\mathrm{EnSF}}$. -/
  | ensf
  /-- Oracle physical load benchmark $L_n^{\mathrm{true}}$. -/
  | truth
  deriving DecidableEq, Repr

/-- Exhaustive finite enumeration of the three controller load-information modes. -/
instance instFintypeLoadInfoMode : Fintype LoadInfoMode where
  elems := {.forward, .ensf, .truth}
  complete m := by cases m <;> simp

/-- There are exactly three controller load-information modes. -/
@[simp, grind =] theorem card_loadInfoMode : Fintype.card LoadInfoMode = 3 := rfl

/-- Controller-visible load vector $L_n^{\mathrm{vis}}$ selected according to `mode`. -/
def visibleLoad {ι : Type*} (mode : LoadInfoMode) (lFwd lEnsf lTrue : ι → ℝ) : ι → ℝ :=
  match mode with
  | .forward => lFwd
  | .ensf => lEnsf
  | .truth => lTrue
/-- Definitional unfolding of `PowerGrid.visibleLoad`. -/
theorem visibleLoad_def {ι : Type*} (mode : LoadInfoMode) (lFwd lEnsf lTrue : ι → ℝ) :
    visibleLoad mode lFwd lEnsf lTrue =
      match mode with | .forward => lFwd | .ensf => lEnsf | .truth => lTrue := rfl
/-- In `forward` mode, `visibleLoad` selects the forward forecast `lFwd`. -/
@[simp, grind =] theorem visibleLoad_forward {ι : Type*} (lFwd lEnsf lTrue : ι → ℝ) :
    visibleLoad .forward lFwd lEnsf lTrue = lFwd := rfl
/-- In `ensf` mode, `visibleLoad` selects the EnSF load estimate `lEnsf`. -/
@[simp, grind =] theorem visibleLoad_ensf {ι : Type*} (lFwd lEnsf lTrue : ι → ℝ) :
    visibleLoad .ensf lFwd lEnsf lTrue = lEnsf := rfl
/-- In `truth` mode, `visibleLoad` selects the true physical load `lTrue`. -/
@[simp, grind =] theorem visibleLoad_truth {ι : Type*} (lFwd lEnsf lTrue : ι → ℝ) :
    visibleLoad .truth lFwd lEnsf lTrue = lTrue := rfl

variable {τ ι : Type*} [Fintype τ] [Fintype ι]

/-- Instantaneous spatial load RMSE
$e_n = (d_L^{-1} \sum_{i=1}^{d_L} (L_{i,n}^{\mathrm{vis}} - L_{i,n}^{\mathrm{true}})^2)^{1/2}$,
defined directly via `NumericalAnalysis.rootMeanSquareError`. -/
noncomputable def instantaneousLoadRmse (lVis lTrue : ι → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError lVis lTrue
/-- Definitional unfolding of `PowerGrid.instantaneousLoadRmse`. -/
theorem instantaneousLoadRmse_def (lVis lTrue : ι → ℝ) :
    instantaneousLoadRmse lVis lTrue = NumericalAnalysis.rootMeanSquareError lVis lTrue := rfl
/-- Explicit square-root sum expansion of `PowerGrid.instantaneousLoadRmse`. -/
theorem instantaneousLoadRmse_eq_sqrt (lVis lTrue : ι → ℝ) :
    instantaneousLoadRmse lVis lTrue =
      Real.sqrt ((∑ i : ι, (lVis i - lTrue i) ^ 2) / (Fintype.card ι : ℝ)) :=
  NumericalAnalysis.rootMeanSquareError_def lVis lTrue

/-- Bridge from `instantaneousLoadRmse` to `NumericalAnalysis.l2GridNorm`. -/
theorem instantaneousLoadRmse_eq_l2GridNorm_div (lVis lTrue : ι → ℝ) :
    instantaneousLoadRmse lVis lTrue =
      NumericalAnalysis.l2GridNorm (lVis - lTrue) / Real.sqrt (Fintype.card ι : ℝ) := by
  rw [instantaneousLoadRmse_def, NumericalAnalysis.rootMeanSquareError_eq_l2GridNorm_div_sqrt_card,
    NumericalAnalysis.l2GridNorm_sub_comm]

/-- Nonnegativity of `instantaneousLoadRmse`. -/
theorem instantaneousLoadRmse_nonneg (lVis lTrue : ι → ℝ) :
    0 ≤ instantaneousLoadRmse lVis lTrue :=
  NumericalAnalysis.rootMeanSquareError_nonneg lVis lTrue
/-- Reflexivity of `instantaneousLoadRmse`. -/
@[simp, grind =] theorem instantaneousLoadRmse_self (l : ι → ℝ) :
    instantaneousLoadRmse l l = 0 :=
  NumericalAnalysis.rootMeanSquareError_self l

/-- Pooled device-level load RMSE $(T^{-1} \sum_{n=1}^T e_n^2)^{1/2}$ across a finite evaluation
window `τ`. -/
noncomputable def pooledDeviceRmse (lVis lTrue : τ → ι → ℝ) : ℝ :=
  Real.sqrt ((∑ n : τ, instantaneousLoadRmse (lVis n) (lTrue n) ^ 2) / (Fintype.card τ : ℝ))
/-- Definitional unfolding of `PowerGrid.pooledDeviceRmse`. -/
theorem pooledDeviceRmse_def (lVis lTrue : τ → ι → ℝ) :
    pooledDeviceRmse lVis lTrue =
      Real.sqrt
        ((∑ n : τ, instantaneousLoadRmse (lVis n) (lTrue n) ^ 2) / (Fintype.card τ : ℝ)) := rfl
/-- Nonnegativity of `pooledDeviceRmse`. -/
theorem pooledDeviceRmse_nonneg (lVis lTrue : τ → ι → ℝ) : 0 ≤ pooledDeviceRmse lVis lTrue :=
  Real.sqrt_nonneg _
/-- Reflexivity of `pooledDeviceRmse`. -/
@[simp, grind =] theorem pooledDeviceRmse_self (l : τ → ι → ℝ) : pooledDeviceRmse l l = 0 := by
  simp [pooledDeviceRmse_def]

/-- Product-grid bridge: `pooledDeviceRmse` over time `τ` and devices `ι` equals the single
spatio-temporal `NumericalAnalysis.rootMeanSquareError` on `τ × ι`. -/
theorem pooledDeviceRmse_eq_product_rootMeanSquareError (lVis lTrue : τ → ι → ℝ) :
    pooledDeviceRmse lVis lTrue =
      NumericalAnalysis.rootMeanSquareError (Function.uncurry lVis) (Function.uncurry lTrue) := by
  rw [pooledDeviceRmse_def, NumericalAnalysis.rootMeanSquareError_def]
  congr 1
  simp_rw [instantaneousLoadRmse_def, NumericalAnalysis.rootMeanSquareError_sq]
  rw [← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card ι : ℝ),
    Fintype.sum_prod_type]
  rfl

/-- Total-load RMSE across a finite evaluation window `τ` for spatially summed device loads
$\sum_{i=1}^{d_L} (L_{i,n}^{\mathrm{vis}} - L_{i,n}^{\mathrm{true}})$. -/
noncomputable def totalLoadRmse (lVis lTrue : τ → ι → ℝ) : ℝ :=
  Real.sqrt ((∑ n : τ, (∑ i : ι, (lVis n i - lTrue n i)) ^ 2) / (Fintype.card τ : ℝ))
/-- Definitional unfolding of `PowerGrid.totalLoadRmse`. -/
theorem totalLoadRmse_def (lVis lTrue : τ → ι → ℝ) :
    totalLoadRmse lVis lTrue =
      Real.sqrt ((∑ n : τ, (∑ i : ι, (lVis n i - lTrue n i)) ^ 2) / (Fintype.card τ : ℝ)) := rfl
/-- Nonnegativity of `totalLoadRmse`. -/
theorem totalLoadRmse_nonneg (lVis lTrue : τ → ι → ℝ) : 0 ≤ totalLoadRmse lVis lTrue :=
  Real.sqrt_nonneg _
/-- Reflexivity of `totalLoadRmse`. -/
@[simp, grind =] theorem totalLoadRmse_self (l : τ → ι → ℝ) : totalLoadRmse l l = 0 := by
  simp [totalLoadRmse_def]

/-- Bridge identifying `totalLoadRmse` with the temporal `NumericalAnalysis.rootMeanSquareError`
of the spatially summed network loads. -/
theorem totalLoadRmse_eq_rootMeanSquareError_sum (lVis lTrue : τ → ι → ℝ) :
    totalLoadRmse lVis lTrue =
      NumericalAnalysis.rootMeanSquareError (fun n ↦ ∑ i : ι, lVis n i)
        (fun n ↦ ∑ i : ι, lTrue n i) := by
  rw [totalLoadRmse_def, NumericalAnalysis.rootMeanSquareError_def]
  congr 2
  exact Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_sub_distrib]

/-- Time-averaged spatial load RMSE $T^{-1} \sum_{n=1}^T e_n$. -/
noncomputable def timeAveragedLoadRmse (lVis lTrue : τ → ι → ℝ) : ℝ :=
  (∑ n : τ, instantaneousLoadRmse (lVis n) (lTrue n)) / (Fintype.card τ : ℝ)
/-- Definitional unfolding of `PowerGrid.timeAveragedLoadRmse`. -/
theorem timeAveragedLoadRmse_def (lVis lTrue : τ → ι → ℝ) :
    timeAveragedLoadRmse lVis lTrue =
      (∑ n : τ, instantaneousLoadRmse (lVis n) (lTrue n)) / (Fintype.card τ : ℝ) := rfl
/-- Nonnegativity of `timeAveragedLoadRmse`. -/
theorem timeAveragedLoadRmse_nonneg (lVis lTrue : τ → ι → ℝ) :
    0 ≤ timeAveragedLoadRmse lVis lTrue :=
  div_nonneg (Finset.sum_nonneg fun n _ ↦ instantaneousLoadRmse_nonneg (lVis n) (lTrue n))
    (Nat.cast_nonneg _)
/-- Reflexivity of `timeAveragedLoadRmse`. -/
@[simp, grind =] theorem timeAveragedLoadRmse_self (l : τ → ι → ℝ) :
    timeAveragedLoadRmse l l = 0 := by
  simp [timeAveragedLoadRmse_def]
/-- Bridge identifying `timeAveragedLoadRmse` with `NumericalAnalysis.meanGridValue` of the
instantaneous RMSE sequence. -/
theorem timeAveragedLoadRmse_eq_meanGridValue (lVis lTrue : τ → ι → ℝ) :
    timeAveragedLoadRmse lVis lTrue =
      NumericalAnalysis.meanGridValue (fun n ↦ instantaneousLoadRmse (lVis n) (lTrue n)) := rfl

/-- Zero instantaneous load RMSE under `LoadInfoMode.truth`. -/
@[grind =] theorem instantaneousLoadRmse_visibleLoad_truth (lFwd lEnsf lTrue : ι → ℝ) :
    instantaneousLoadRmse (visibleLoad .truth lFwd lEnsf lTrue) lTrue = 0 := by simp
/-- Zero pooled device RMSE under `LoadInfoMode.truth`. -/
theorem pooledDeviceRmse_visibleLoad_truth (lFwd lEnsf lTrue : τ → ι → ℝ) :
    pooledDeviceRmse (fun n ↦ visibleLoad .truth (lFwd n) (lEnsf n) (lTrue n)) lTrue = 0 := by simp
/-- Zero total-load RMSE under `LoadInfoMode.truth`. -/
theorem totalLoadRmse_visibleLoad_truth (lFwd lEnsf lTrue : τ → ι → ℝ) :
    totalLoadRmse (fun n ↦ visibleLoad .truth (lFwd n) (lEnsf n) (lTrue n)) lTrue = 0 := by simp
/-- Zero time-averaged load RMSE under `LoadInfoMode.truth`. -/
theorem timeAveragedLoadRmse_visibleLoad_truth (lFwd lEnsf lTrue : τ → ι → ℝ) :
    timeAveragedLoadRmse (fun n ↦ visibleLoad .truth (lFwd n) (lEnsf n) (lTrue n)) lTrue = 0 := by
  simp

/-- Temporal Jensen / Cauchy–Schwarz inequality: the time-averaged spatial load RMSE never exceeds
the pooled device RMSE across any evaluation window. -/
theorem timeAveragedLoadRmse_le_pooledDeviceRmse (lVis lTrue : τ → ι → ℝ) :
    timeAveragedLoadRmse lVis lTrue ≤ pooledDeviceRmse lVis lTrue := by
  let e : τ → ℝ := fun n ↦ instantaneousLoadRmse (lVis n) (lTrue n)
  have hmean :
      |NumericalAnalysis.meanGridValue e - NumericalAnalysis.meanGridValue (0 : τ → ℝ)| ≤
        NumericalAnalysis.rootMeanSquareError e 0 :=
    NumericalAnalysis.abs_meanGridValue_sub_le_rootMeanSquareError e 0
  have hpool : NumericalAnalysis.rootMeanSquareError e 0 = pooledDeviceRmse lVis lTrue := by
    rw [NumericalAnalysis.rootMeanSquareError_def, pooledDeviceRmse_def]; simp [e]
  rw [NumericalAnalysis.meanGridValue_zero, sub_zero, hpool] at hmean
  exact (le_abs_self _).trans hmean

/-- Spatial Cauchy–Schwarz inequality: the total-load RMSE is bounded above by the number of load
components $|\iota|$ times the pooled device RMSE. -/
theorem totalLoadRmse_le_card_mul_pooledDeviceRmse (lVis lTrue : τ → ι → ℝ) :
    totalLoadRmse lVis lTrue ≤ (Fintype.card ι : ℝ) * pooledDeviceRmse lVis lTrue := by
  have hstep : ∀ n : τ,
      (∑ i : ι, (lVis n i - lTrue n i)) ^ 2 ≤
        (Fintype.card ι : ℝ) ^ 2 * instantaneousLoadRmse (lVis n) (lTrue n) ^ 2 := by
    intro n
    by_cases hne : Nonempty ι
    · have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      have hcs :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
          (fun i : ι ↦ lVis n i - lTrue n i)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs
      rw [instantaneousLoadRmse_def, NumericalAnalysis.rootMeanSquareError_sq,
        sq (Fintype.card ι : ℝ), mul_assoc, mul_div_cancel₀ _ hcard]
      exact hcs
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  rw [totalLoadRmse_def, pooledDeviceRmse_def,
    ← Real.sqrt_sq (Nat.cast_nonneg (Fintype.card ι)), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ hstep n) (Nat.cast_nonneg _)

end LoadInfoModesAndErrorMetrics

/-! ### 5. Stochastic load multipliers and $\gamma$-stress distribution shift -/
section StochasticMultiplierAndStressShift

/-- Physical load trajectory $L_{i,n}^{\mathrm{true}} = S_n L_{i,n}^f$ generated by scaling a
forward load trajectory `lFwd` by a common time-varying stochastic multiplier `s`. -/
noncomputable def scaledTrueLoad {τ ι : Type*} (s : τ → ℝ) (lFwd : τ → ι → ℝ) (n : τ)
    (i : ι) : ℝ := s n * lFwd n i
/-- Definitional unfolding of `PowerGrid.scaledTrueLoad`. -/
theorem scaledTrueLoad_def {τ ι : Type*} (s : τ → ℝ) (lFwd : τ → ι → ℝ) :
    scaledTrueLoad s lFwd = fun n i ↦ s n * lFwd n i := rfl
/-- Pointwise evaluation of `PowerGrid.scaledTrueLoad`. -/
@[simp, grind =] theorem scaledTrueLoad_apply {τ ι : Type*} (s : τ → ℝ) (lFwd : τ → ι → ℝ)
    (n : τ) (i : ι) : scaledTrueLoad s lFwd n i = s n * lFwd n i := rfl

/-- Nominal boundedness predicate $S_n \in (0.05, 2.5)$ for the common stochastic load multiplier.
-/
def IsNominalMultiplierBound {τ : Type*} (s : τ → ℝ) : Prop :=
  ∀ n : τ, s n ∈ Set.Ioo (0.05 : ℝ) (2.5 : ℝ)
/-- Unfolding equivalence for `PowerGrid.IsNominalMultiplierBound`. -/
@[simp, grind =] theorem isNominalMultiplierBound_iff {τ : Type*} (s : τ → ℝ) :
    IsNominalMultiplierBound s ↔ ∀ n : τ, s n ∈ Set.Ioo (0.05 : ℝ) (2.5 : ℝ) := Iff.rfl

/-- Every multiplier satisfying `IsNominalMultiplierBound` is strictly positive. -/
theorem IsNominalMultiplierBound.pos {τ : Type*} {s : τ → ℝ} (hs : IsNominalMultiplierBound s)
    (n : τ) : 0 < s n := by
  have hn := (hs n).1; linarith

/-- Under `IsNominalMultiplierBound`, strictly positive forward loads produce strictly positive
physical loads. -/
theorem scaledTrueLoad_pos_of_isNominalMultiplierBound {τ ι : Type*} {s : τ → ℝ}
    (hs : IsNominalMultiplierBound s) {lFwd : τ → ι → ℝ} {n : τ} {i : ι} (hl : 0 < lFwd n i) :
    0 < scaledTrueLoad s lFwd n i :=
  mul_pos (hs.pos n) hl

/-- Stress calibration factor $\gamma = 1.40$ amplifying departures of $S_n$ from $1$ in the
out-of-distribution PPO evaluation. -/
noncomputable def paperStressGamma : ℝ := 1.40

/-- Stressed common load multiplier $S_n^{\mathrm{stress}} = 1 + \gamma (S_n - 1)$. -/
noncomputable def stressedLoadMultiplier {τ : Type*} (γ : ℝ) (s : τ → ℝ) (n : τ) : ℝ :=
  1 + γ * (s n - 1)
/-- Definitional unfolding of `PowerGrid.stressedLoadMultiplier`. -/
theorem stressedLoadMultiplier_def {τ : Type*} (γ : ℝ) (s : τ → ℝ) :
    stressedLoadMultiplier γ s = fun n ↦ 1 + γ * (s n - 1) := rfl
/-- Pointwise evaluation of `PowerGrid.stressedLoadMultiplier`. -/
@[simp, grind =] theorem stressedLoadMultiplier_apply {τ : Type*} (γ : ℝ) (s : τ → ℝ) (n : τ) :
    stressedLoadMultiplier γ s n = 1 + γ * (s n - 1) := rfl
/-- At $\gamma = 1$, `stressedLoadMultiplier` reproduces the nominal multiplier `s`. -/
@[simp, grind =] theorem stressedLoadMultiplier_one {τ : Type*} (s : τ → ℝ) :
    stressedLoadMultiplier 1 s = s := by ext n; simp
/-- At $\gamma = 0$, `stressedLoadMultiplier` collapses to the deterministic unit multiplier `1`.
-/
@[simp, grind =] theorem stressedLoadMultiplier_zero {τ : Type*} (s : τ → ℝ) :
    stressedLoadMultiplier 0 s = fun _ ↦ 1 := by ext n; simp
/-- Exact departure amplification $S_n^{\mathrm{stress}} - 1 = \gamma (S_n - 1)$. -/
theorem stressedLoadMultiplier_sub_one {τ : Type*} (γ : ℝ) (s : τ → ℝ) (n : τ) :
    stressedLoadMultiplier γ s n - 1 = γ * (s n - 1) := by simp

private lemma forward_sub_stressed_eq {τ ι : Type*} (γ : ℝ) (s : τ → ℝ) (lFwd : τ → ι → ℝ)
    (n : τ) (i : ι) :
    lFwd n i - scaledTrueLoad (stressedLoadMultiplier γ s) lFwd n i =
      γ * (lFwd n i - scaledTrueLoad s lFwd n i) := by
  simp only [scaledTrueLoad_apply, stressedLoadMultiplier_apply]; ring

/-- Exact $\gamma$-amplification of instantaneous Forward load RMSE for `0 ≤ γ`. -/
theorem instantaneousLoadRmse_stressed_eq {τ ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ)
    (s : τ → ℝ) (lFwd : τ → ι → ℝ) (n : τ) :
    instantaneousLoadRmse (lFwd n) (scaledTrueLoad (stressedLoadMultiplier γ s) lFwd n) =
      γ * instantaneousLoadRmse (lFwd n) (scaledTrueLoad s lFwd n) := by
  have hrad :
      (∑ i : ι, (lFwd n i - scaledTrueLoad (stressedLoadMultiplier γ s) lFwd n i) ^ 2) /
          (Fintype.card ι : ℝ) =
        γ ^ 2 * ((∑ i : ι, (lFwd n i - scaledTrueLoad s lFwd n i) ^ 2) / (Fintype.card ι : ℝ)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [forward_sub_stressed_eq]; ring
  rw [instantaneousLoadRmse_eq_sqrt, instantaneousLoadRmse_eq_sqrt, hrad,
    Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ]

/-- Exact $\gamma$-amplification of pooled device Forward load RMSE for `0 ≤ γ`. -/
theorem pooledDeviceRmse_stressed_eq {τ ι : Type*} [Fintype τ] [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ)
    (s : τ → ℝ) (lFwd : τ → ι → ℝ) :
    pooledDeviceRmse lFwd (scaledTrueLoad (stressedLoadMultiplier γ s) lFwd) =
      γ * pooledDeviceRmse lFwd (scaledTrueLoad s lFwd) := by
  have hrad :
      (∑ n : τ,
          instantaneousLoadRmse (lFwd n)
            (scaledTrueLoad (stressedLoadMultiplier γ s) lFwd n) ^ 2) /
          (Fintype.card τ : ℝ) =
        γ ^ 2 *
          ((∑ n : τ, instantaneousLoadRmse (lFwd n) (scaledTrueLoad s lFwd n) ^ 2) /
            (Fintype.card τ : ℝ)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [instantaneousLoadRmse_stressed_eq hγ s lFwd n]; ring
  rw [pooledDeviceRmse_def, pooledDeviceRmse_def, hrad, Real.sqrt_mul (sq_nonneg γ),
    Real.sqrt_sq hγ]

/-- Exact $\gamma$-amplification of total-load Forward RMSE for `0 ≤ γ`. -/
theorem totalLoadRmse_stressed_eq {τ ι : Type*} [Fintype τ] [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ)
    (s : τ → ℝ) (lFwd : τ → ι → ℝ) :
    totalLoadRmse lFwd (scaledTrueLoad (stressedLoadMultiplier γ s) lFwd) =
      γ * totalLoadRmse lFwd (scaledTrueLoad s lFwd) := by
  have hrad :
      (∑ n : τ,
          (∑ i : ι, (lFwd n i - scaledTrueLoad (stressedLoadMultiplier γ s) lFwd n i)) ^ 2) /
          (Fintype.card τ : ℝ) =
        γ ^ 2 *
          ((∑ n : τ, (∑ i : ι, (lFwd n i - scaledTrueLoad s lFwd n i)) ^ 2) /
            (Fintype.card τ : ℝ)) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsum :
        ∑ i : ι, (lFwd n i - scaledTrueLoad (stressedLoadMultiplier γ s) lFwd n i) =
          γ * ∑ i : ι, (lFwd n i - scaledTrueLoad s lFwd n i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ forward_sub_stressed_eq γ s lFwd n i
    rw [hsum]; ring
  rw [totalLoadRmse_def, totalLoadRmse_def, hrad, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ]

/-- Exact $\gamma$-amplification of time-averaged substation Forward RMSE for `0 ≤ γ`. -/
theorem timeAveragedLoadRmse_stressed_eq {τ ι : Type*} [Fintype τ] [Fintype ι] {γ : ℝ}
    (hγ : 0 ≤ γ) (s : τ → ℝ) (lFwd : τ → ι → ℝ) :
    timeAveragedLoadRmse lFwd (scaledTrueLoad (stressedLoadMultiplier γ s) lFwd) =
      γ * timeAveragedLoadRmse lFwd (scaledTrueLoad s lFwd) := by
  rw [timeAveragedLoadRmse_def, timeAveragedLoadRmse_def, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ instantaneousLoadRmse_stressed_eq hγ s lFwd n

/-- Intended-domain witness on the 37-device network (`Fin paperLoadDeviceCount`) with ensemble
size `paperEnsfEnsembleSize = 50`, filter parameters `paperSigmaObs = 0.1`,
`paperSigmaProc = 0.03`, `paperMiniBatchSize = 1`, and stress factor `paperStressGamma = 1.40`:
exhibits a spatially heterogeneous positive nominal load `nom`, a spatio-temporally varying forward
trajectory `lFwd`, a nominal stochastic multiplier `s` whose nominal and `1.40`-stressed profiles
both satisfy `IsNominalMultiplierBound`, and a non-degenerate 50-member posterior ensemble `postEns`
such that `Truth` achieves zero error, `EnSF` strictly halves Forward RMSE (`0 < EnSF < Forward`),
and the `1.40`-stress shift strictly amplifies Forward RMSE by `paperStressGamma`. -/
theorem fin37_loadAssimilation_stress_witness :
    0 < paperLoadDeviceCount ∧
    0 < paperEnsfEnsembleSize ∧
    0 < paperMiniBatchSize ∧
    0 < paperSigmaObs ∧
    0 < paperSigmaProc ∧
    1 < paperStressGamma ∧
    ∃ (nom : Fin paperLoadDeviceCount → ℝ)
      (lFwd : Fin 2 → Fin paperLoadDeviceCount → ℝ)
      (s : Fin 2 → ℝ)
      (postEns : Fin 2 → Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ),
      (∀ i, 0 < nom i) ∧
      Function.Injective nom ∧
      IsNominalMultiplierBound s ∧
      IsNominalMultiplierBound (stressedLoadMultiplier paperStressGamma s) ∧
      (∃ m₀ m₁ : Fin paperEnsfEnsembleSize, postEns 0 m₀ ≠ postEns 0 m₁) ∧
      let lTrue := scaledTrueLoad s lFwd
      let lStress := scaledTrueLoad (stressedLoadMultiplier paperStressGamma s) lFwd
      let lEnsf := fun n ↦ ensfLoadEstimate nom (postEns n)
      pooledDeviceRmse (fun n ↦ visibleLoad .truth (lFwd n) (lEnsf n) (lTrue n)) lTrue = 0 ∧
      0 < pooledDeviceRmse (fun n ↦ visibleLoad .ensf (lFwd n) (lEnsf n) (lTrue n)) lTrue ∧
      pooledDeviceRmse (fun n ↦ visibleLoad .ensf (lFwd n) (lEnsf n) (lTrue n)) lTrue <
        pooledDeviceRmse (fun n ↦ visibleLoad .forward (lFwd n) (lEnsf n) (lTrue n)) lTrue ∧
      pooledDeviceRmse lFwd lStress = paperStressGamma * pooledDeviceRmse lFwd lTrue ∧
      pooledDeviceRmse lFwd lTrue < pooledDeviceRmse lFwd lStress ∧
      timeAveragedLoadRmse lFwd lStress = paperStressGamma * timeAveragedLoadRmse lFwd lTrue := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · norm_num [paperSigmaObs]
  · norm_num [paperSigmaProc]
  · norm_num [paperStressGamma]
  · let nom : Fin paperLoadDeviceCount → ℝ := fun i ↦ 10 + (i.1 : ℝ)
    let lFwd : Fin 2 → Fin paperLoadDeviceCount → ℝ := fun n i ↦ (1 + 0.1 * (n.1 : ℝ)) * nom i
    let s : Fin 2 → ℝ := fun n ↦ if n = 0 then 1.5 else 0.5
    let lMid : Fin 2 → Fin paperLoadDeviceCount → ℝ := fun n i ↦ ((1 + s n) / 2) * lFwd n i
    let rawPert : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
      fun m _ ↦ paperSigmaProc * (m.1 : ℝ)
    let anom : Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
      fun m i ↦ rawPert m i - ProbabilityTheory.ensembleMean rawPert i
    let postEns : Fin 2 → Fin paperEnsfEnsembleSize → Fin paperLoadDeviceCount → ℝ :=
      fun n ↦ ensfInitialPrior (normalizeLoad nom (lMid n)) anom
    have hnom_pos : ∀ i, 0 < nom i := fun i ↦ by dsimp only [nom]; positivity
    have hnom_ne : ∀ i, nom i ≠ 0 := fun i ↦ (hnom_pos i).ne'
    have hnom_inj : Function.Injective nom := fun i j hij ↦ by
      dsimp only [nom] at hij
      exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
    have hs_bound : IsNominalMultiplierBound s := fun n ↦ by
      fin_cases n <;> simp [s, Set.mem_Ioo] <;> norm_num
    have hstress_bound : IsNominalMultiplierBound (stressedLoadMultiplier paperStressGamma s) :=
      fun n ↦ by fin_cases n <;> simp [s, paperStressGamma, Set.mem_Ioo] <;> norm_num
    have hpost_distinct : ∃ m₀ m₁ : Fin paperEnsfEnsembleSize, postEns 0 m₀ ≠ postEns 0 m₁ := by
      refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, fun heq ↦ ?_⟩
      have h0 := congrFun heq ⟨0, by decide⟩
      dsimp only [postEns, ensfInitialPrior, anom, rawPert] at h0
      norm_num [paperSigmaProc] at h0
      linarith
    have hanom_mean : ProbabilityTheory.ensembleMean anom = 0 := by
      ext i
      rw [ProbabilityTheory.ensembleMean_apply, Pi.zero_apply]
      have hsum :=
        ProbabilityTheory.sum_ensembleAnomalyMatrix_eq_zero (by decide : 0 < paperEnsfEnsembleSize)
          rawPert i
      simpa [anom] using mul_eq_zero_of_right (paperEnsfEnsembleSize : ℝ)⁻¹ hsum
    have hensf_eq : ∀ n, ensfLoadEstimate nom (postEns n) = lMid n := fun n ↦ by
      have hmean : ProbabilityTheory.ensembleMean (postEns n) = normalizeLoad nom (lMid n) := by
        dsimp only [postEns]
        rw [ensembleMean_ensfInitialPrior (by decide : 0 < paperEnsfEnsembleSize), hanom_mean,
          add_zero]
      rw [ensfLoadEstimate_def, hmean, reconstructLoad_normalizeLoad hnom_ne]
    let lTrue := scaledTrueLoad s lFwd
    have hdiff_fwd_ne : Function.uncurry lFwd ≠ Function.uncurry lTrue := by
      intro h
      have h00 := congrFun h (0, ⟨0, by decide⟩)
      dsimp only [Function.uncurry, lTrue, scaledTrueLoad, lFwd, nom, s] at h00
      norm_num at h00
    have hpos_fwd : 0 < pooledDeviceRmse lFwd lTrue := by
      rw [pooledDeviceRmse_eq_product_rootMeanSquareError]
      exact (NumericalAnalysis.rootMeanSquareError_pos_iff _ _).mpr hdiff_fwd_ne
    have hhalf :
        pooledDeviceRmse (fun n ↦ ensfLoadEstimate nom (postEns n)) lTrue =
          (1 / 2 : ℝ) * pooledDeviceRmse lFwd lTrue := by
      simp_rw [hensf_eq]
      rw [pooledDeviceRmse_eq_product_rootMeanSquareError,
        pooledDeviceRmse_eq_product_rootMeanSquareError,
        NumericalAnalysis.rootMeanSquareError_def, NumericalAnalysis.rootMeanSquareError_def]
      have hsq :
          ∑ p : Fin 2 × Fin paperLoadDeviceCount,
              (Function.uncurry lMid p - Function.uncurry lTrue p) ^ 2 =
            (1 / 2 : ℝ) ^ 2 *
              ∑ p : Fin 2 × Fin paperLoadDeviceCount,
                (Function.uncurry lFwd p - Function.uncurry lTrue p) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [Function.uncurry, lMid, lTrue, scaledTrueLoad]; ring
      rw [hsq, mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hγ_nonneg : 0 ≤ paperStressGamma := by norm_num [paperStressGamma]
    have hγ_gt_one : 1 < paperStressGamma := by norm_num [paperStressGamma]
    have hpool_stress := pooledDeviceRmse_stressed_eq hγ_nonneg s lFwd
    have htime_stress := timeAveragedLoadRmse_stressed_eq hγ_nonneg s lFwd
    refine ⟨nom, lFwd, s, postEns, hnom_pos, hnom_inj, hs_bound, hstress_bound, hpost_distinct,
      by simp, ?_, ?_, hpool_stress, ?_, htime_stress⟩
    · simp_rw [visibleLoad_ensf]; rw [hhalf]; linarith
    · simp_rw [visibleLoad_ensf, visibleLoad_forward]; rw [hhalf]; linarith
    · rw [hpool_stress]; nlinarith

end StochasticMultiplierAndStressShift

end PowerGrid

end Papers.arxiv_2609_27229
