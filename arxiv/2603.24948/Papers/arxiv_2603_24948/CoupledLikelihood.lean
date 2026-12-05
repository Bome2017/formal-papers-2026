module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, "Latent representation learning based model
correction and uncertainty quantification for PDEs", arXiv:2603.24948 (v1),
https://arxiv.org/abs/2603.24948v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_24948/README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2603_24948.ConfidenceEncoder
public import Papers.arxiv_2603_24948.IntegralOperatorDecoder
public import Papers.arxiv_2603_24948.PINNCorrection

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Coupled Likelihood Learning, Shared-Latent Architecture, and Homoscedastic PINN Bridge

This module formalizes the end-to-end shared-latent LVM-GP model correction architecture, its
conditional Gaussian predictive distributions, the coupled Monte Carlo log-likelihood and KL
regularized training objective, the homoscedastic / small-noise limit reducing the likelihood
objective to the corrected PINN least-squares loss, the first-order gradient ascent guarantee for
Algorithm 1, Monte Carlo predictive statistics, and a concrete non-degenerate 1D instantiation.

## Main declarations

- **Shared-latent LVM-GP correction architecture**:
  - `Papers.arxiv_2603_24948.LVMGPCorrectionModel`: bundles the spatial domain, confidence-aware
    encoder, solution integral operator decoder, latent correction map, misspecified differential
    operator, boundary operator, and aleatoric variance fields `(varU, varF, varB)`.
  - `Papers.arxiv_2603_24948.LVMGPCorrectionModel.latentField`, `solMean`, `bdryMean`, `corrMean`,
    `forceMean`, `forceMean_eq_latentCorrectedForcing`, `forceMean_eq_correctedOperator`.
  - `Papers.arxiv_2603_24948.LVMGPCorrectionModel.condLawU`, `condLawB`, `condLawF`,
    `variance_condLawF_eq`, `variance_condLawF_congr_corrNet`,
    `condLawU_eq_dirac_of_varU_eq_zero`, `condLawB_eq_dirac_of_varB_eq_zero`,
    `condLawF_eq_dirac_of_varF_eq_zero`.
  - `Papers.arxiv_2603_24948.LVMGPCorrectionModel.ofDualDecoders`, `ofPointwiseCorr`,
    `ofDualDecoders_corrMean_eq_of_eq_at`.
- **Gaussian log-likelihood and Monte Carlo training objectives**:
  - `Papers.arxiv_2603_24948.gaussianLogLikelihood`, `gaussianLogLikelihood_eq`,
    `gaussianLogLikelihood_self`, `gaussianLogLikelihood_le_self`,
    `gaussianLogLikelihood_eq_self_iff`, `gaussianLogLikelihood_le_at_obs`,
    `gaussianLogLikelihood_eq_at_obs_iff`.
  - `Papers.arxiv_2603_24948.LVMGPCorrectionModel.mcLogLikU`, `mcLogLikB`, `mcLogLikF`,
    `mcDataObjective`, `totalTrainingObjective`, `totalEmpiricalTrainingObjective`,
    `totalTrainingObjective_le_mcDataObjective`, `mcLogLikU_le_const`, `mcLogLikU_eq_const_iff`,
    `mcLogLikB_le_const`, `mcLogLikB_eq_const_iff`, `mcLogLikF_le_const`,
    `mcLogLikF_eq_const_iff`.
- **Homoscedastic / small-noise limit and PINN bridge**:
  - `Papers.arxiv_2603_24948.LVMGPCorrectionModel.avgCorrectedPinnLoss`,
    `mcLogLikU_const_var`, `mcLogLikB_const_var`, `mcLogLikF_const_var`,
    `mcDataObjective_homoscedastic_eq_const_sub_pinn`, `mcDataObjective_le_iff_avg_pinnLoss_ge`,
    `mcDataObjective_lt_iff_avg_pinnLoss_gt`, `avgCorrectedPinnLoss_full_confidence`,
    `withHomoscedasticVar`, `tendsto_neg_var_mul_mcDataObjective`.
- **Algorithm 1 gradient update**:
  - `Papers.arxiv_2603_24948.gradientAscentStep`, `exists_step_bound_lt_of_hasGradientAt`,
    `lt_gradientAscentStep_of_gradient_ne_zero`.
- **Concrete non-degenerate 1D witness**:
  - `Papers.arxiv_2603_24948.concrete1DEncoder`, `concrete1DEncoder_pointwiseKL_ne_top`,
    `toReal_concrete1DEncoder_pointwiseKL`, `concrete1DEncoder_pointwiseKL_integrableOn`,
    `concrete1DLVMGPModel`, `concrete1DPrior`, `concrete1DObservations`,
    `concrete1DOmegaSamples`, `concrete1DLVMGPModel_solMean_const`,
    `concrete1DLVMGPModel_forceMean_const`, `concrete1DLVMGPModel_variance_condLawF`,
    `concrete1DLVMGPModel_avgCorrectedPinnLoss_eq`, `concrete1DLVMGPModel_avgCorrectedPinnLoss_pos`,
    `concrete1DLVMGPModel_mcDataObjective_eq`, `concrete1DLVMGPModel_totalTrainingObjective_le`.

## Source correspondence

Corresponds to `LVM_GP_CM_modified_version.tex`:

- Section 2.2 (lines 172–194), `\label{eq:total loss}`:
  `condLawU`, `condLawB`, `condLawF`, `mcDataObjective`, `totalTrainingObjective`.
- Section 3.1 (lines 254–299, 312–328):
  `\label{eq:lvm-gp condition distribution u}`,
  and Remark 3.2: `LVMGPCorrectionModel`, `solMean`, `bdryMean`, `corrMean`, `forceMean`,
  `condLawU`, `condLawB`, `condLawF`, `variance_condLawF_eq`, `variance_condLawF_congr_corrNet`,
  `ofDualDecoders`, `ofPointwiseCorr`.
- Section 3.2 (lines 332–409), `\label{subsec:learning-inference}` & Algorithm 1:
  `gaussianLogLikelihood`, `mcLogLikU`, `mcLogLikB`, `mcLogLikF`, `mcDataObjective`,
  `totalTrainingObjective`, `totalEmpiricalTrainingObjective`, `gradientAscentStep`,
  `exists_step_bound_lt_of_hasGradientAt`, `lt_gradientAscentStep_of_gradient_ne_zero`.
- Section 3.2, Remark 3.3 (lines 438–446):
  `condLawU_eq_dirac_of_varU_eq_zero`, `condLawB_eq_dirac_of_varB_eq_zero`,
  `condLawF_eq_dirac_of_varF_eq_zero`, `avgCorrectedPinnLoss`,
  `mcDataObjective_homoscedastic_eq_const_sub_pinn`, `mcDataObjective_le_iff_avg_pinnLoss_ge`,
  `tendsto_neg_var_mul_mcDataObjective`.

## Formalization Notes

None. (Formalization note: Algorithm 1 line 403 writes `W ← W + η ∂L/∂W` for maximizing
`L = L_data - β L_reg` from line 388, which is formalized as `gradientAscentStep`.)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_24948

/-! ### 1. Shared-Latent LVM-GP Model Correction Architecture -/

/-- Complete shared-latent LVM-GP model correction architecture coupling a `ConfidenceEncoder`,
a solution `IntegralOperatorDecoder`, a latent correction network `corrNet`, a misspecified
differential operator `misspecOp`, a boundary operator `bdryOp`, and pointwise aleatoric variance
models `varU`, `varF`, and `varB`. -/
@[ext]
structure LVMGPCorrectionModel (d M : ℕ) where
  /-- Spatial PDE domain `Ω ⊆ ℝ^d`. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Shared confidence-aware encoder producing the stochastic latent field `z₁`. -/
  encoder : ConfidenceEncoder d M
  /-- Solution neural operator decoder mapping `z₁` to the solution mean `μ_u`. -/
  solDecoder : IntegralOperatorDecoder d M 1
  /-- Latent-conditioned model-correction map producing the discrepancy mean `S_ψ(z₁)`. -/
  corrNet : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Misspecified differential operator `𝒩_tilde`. -/
  misspecOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Prescribed boundary operator `ℬ`. -/
  bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Pointwise aleatoric variance `σ_u^2(x)` for solution observations. -/
  varU : EuclideanSpace ℝ (Fin d) → NNReal
  /-- Pointwise aleatoric variance `σ_f^2(x)` for forcing observations. -/
  varF : EuclideanSpace ℝ (Fin d) → NNReal
  /-- Pointwise aleatoric variance `σ_b^2(x)` for boundary observations. -/
  varB : EuclideanSpace ℝ (Fin d) → NNReal

namespace LVMGPCorrectionModel

section Architecture

variable {d M : ℕ} {Ω_E : Type*}

/-- Shared stochastic latent field `z₁(x, ω) = encoder.encode z₀ x ω`, viewed as a function of
`x` for each latent realization `ω`. -/
noncomputable def latentField (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ω : Ω_E) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin M) :=
  model.encoder.encode z₀ x ω

/-- Unfolding lemma for `LVMGPCorrectionModel.latentField`. -/
theorem latentField_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ω : Ω_E) (x : EuclideanSpace ℝ (Fin d)) :
    model.latentField z₀ ω x = model.encoder.encode z₀ x ω := rfl

/-- Coordinatewise evaluation of `LVMGPCorrectionModel.latentField`. -/
@[simp]
theorem latentField_apply (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ω : Ω_E) (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    model.latentField z₀ ω x i =
      model.encoder.confidence x i * model.encoder.feature x i +
        (1 - model.encoder.confidence x i) * z₀ x ω i := by
  rw [latentField_def, ConfidenceEncoder.encode_apply]

/-- At full confidence (`∀ i, m(x)_i = 1`), the shared latent field reduces deterministically to
`model.encoder.feature x`. -/
theorem latentField_eq_feature_of_confidence_one (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ω : Ω_E) (x : EuclideanSpace ℝ (Fin d)) (h : ∀ i, model.encoder.confidence x i = 1) :
    model.latentField z₀ ω x = model.encoder.feature x := by
  rw [latentField_def]
  exact model.encoder.encode_eq_feature_of_confidence_one z₀ x ω h

/-- At zero confidence (`∀ i, m(x)_i = 0`), the shared latent field collapses to the prior `z₀`. -/
theorem latentField_eq_prior_of_confidence_zero (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ω : Ω_E) (x : EuclideanSpace ℝ (Fin d)) (h : ∀ i, model.encoder.confidence x i = 0) :
    model.latentField z₀ ω x = z₀ x ω := by
  rw [latentField_def]
  exact model.encoder.encode_eq_prior_of_confidence_zero z₀ x ω h

/-- Solution mean `μ_u(x, ω_E)` decoded from the shared latent field `z₁(·, ω_E)`. -/
noncomputable def solMean (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : ℝ :=
  model.solDecoder.eval model.domain (model.latentField z₀ ω) x 0

/-- Unfolding lemma for `LVMGPCorrectionModel.solMean`. -/
theorem solMean_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.solMean z₀ x ω = model.solDecoder.eval model.domain (model.latentField z₀ ω) x 0 := rfl

/-- At globally full confidence, `solMean` is deterministic and independent of `ω`. -/
theorem solMean_eq_of_confidence_one (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E)
    (h : ∀ y i, model.encoder.confidence y i = 1) :
    model.solMean z₀ x ω = model.solDecoder.eval model.domain model.encoder.feature x 0 := by
  rw [solMean_def]
  have hlat : model.latentField z₀ ω = model.encoder.feature :=
    funext fun y ↦ model.latentField_eq_feature_of_confidence_one z₀ ω y (h y)
  rw [hlat]

/-- Boundary mean `μ_b(x, ω_E) := ℬ_x[μ_u(·, ω_E)](x)` induced from the decoded solution mean. -/
noncomputable def bdryMean (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : ℝ :=
  model.bdryOp (fun y ↦ model.solMean z₀ y ω) x

/-- Unfolding lemma for `LVMGPCorrectionModel.bdryMean`. -/
theorem bdryMean_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.bdryMean z₀ x ω = model.bdryOp (fun y ↦ model.solMean z₀ y ω) x := rfl

/-- Discrepancy correction mean `S_ψ(z₁)(x, ω_E)` evaluated on the shared latent field. -/
noncomputable def corrMean (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : ℝ :=
  model.corrNet (model.latentField z₀ ω) x

/-- Unfolding lemma for `LVMGPCorrectionModel.corrMean`. -/
theorem corrMean_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.corrMean z₀ x ω = model.corrNet (model.latentField z₀ ω) x := rfl

/-- Corrected forcing mean `μ_f(x, ω_E) = 𝒩_tilde[μ_u(·, ω_E)](x) + S_ψ(z₁)(x, ω_E)`. -/
noncomputable def forceMean (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : ℝ :=
  model.misspecOp (fun y ↦ model.solMean z₀ y ω) x + model.corrMean z₀ x ω

/-- Unfolding lemma for `LVMGPCorrectionModel.forceMean`. -/
theorem forceMean_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.forceMean z₀ x ω =
      model.misspecOp (fun y ↦ model.solMean z₀ y ω) x + model.corrMean z₀ x ω := rfl

/-- Identification of `LVMGPCorrectionModel.forceMean` with `latentCorrectedForcing` from
`PINNCorrection`. -/
theorem forceMean_eq_latentCorrectedForcing (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.forceMean z₀ x ω =
      latentCorrectedForcing model.misspecOp (model.solMean z₀)
        (fun z₁ y ω' ↦ model.corrNet (fun p ↦ z₁ p ω') y)
        (fun p ω' ↦ model.latentField z₀ ω' p) x ω := by
  rw [forceMean_def, corrMean_def, latentCorrectedForcing_def]

/-- Identification of `LVMGPCorrectionModel.forceMean` with `correctedOperator` applied to the
decoded solution mean and pointwise correction `fun _ y ↦ model.corrMean z₀ y ω`. -/
theorem forceMean_eq_correctedOperator (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.forceMean z₀ x ω =
      correctedOperator model.misspecOp (fun _ y ↦ model.corrMean z₀ y ω)
        (fun y ↦ model.solMean z₀ y ω) x := by
  rw [forceMean_def, correctedOperator_def]

/-- Conditional Gaussian predictive law `q_D^u(· | x, ω_E) = N(μ_u(x, ω_E), σ_u^2(x))`. -/
noncomputable def condLawU (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : Measure ℝ :=
  gaussianReal (model.solMean z₀ x ω) (model.varU x)

/-- Conditional Gaussian predictive law `q_D^b(· | x, ω_E) = N(μ_b(x, ω_E), σ_b^2(x))`. -/
noncomputable def condLawB (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : Measure ℝ :=
  gaussianReal (model.bdryMean z₀ x ω) (model.varB x)

/-- Conditional Gaussian predictive law `q_D^f(· | x, ω_E) = N(μ_f(x, ω_E), σ_f^2(x))`. -/
noncomputable def condLawF (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) : Measure ℝ :=
  gaussianReal (model.forceMean z₀ x ω) (model.varF x)

/-- Unfolding lemma for `LVMGPCorrectionModel.condLawU`. -/
theorem condLawU_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.condLawU z₀ x ω = gaussianReal (model.solMean z₀ x ω) (model.varU x) := rfl

/-- Unfolding lemma for `LVMGPCorrectionModel.condLawB`. -/
theorem condLawB_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.condLawB z₀ x ω = gaussianReal (model.bdryMean z₀ x ω) (model.varB x) := rfl

/-- Unfolding lemma for `LVMGPCorrectionModel.condLawF`. -/
theorem condLawF_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.condLawF z₀ x ω = gaussianReal (model.forceMean z₀ x ω) (model.varF x) := rfl

/-- Each conditional solution distribution `condLawU` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCondLawU (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    IsProbabilityMeasure (model.condLawU z₀ x ω) := by
  rw [condLawU_def]
  infer_instance

/-- Each conditional boundary distribution `condLawB` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCondLawB (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    IsProbabilityMeasure (model.condLawB z₀ x ω) := by
  rw [condLawB_def]
  infer_instance

/-- Each conditional forcing distribution `condLawF` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCondLawF (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    IsProbabilityMeasure (model.condLawF z₀ x ω) := by
  rw [condLawF_def]
  infer_instance

/-- `condLawU` coincides with `noisyObservationLaw` applied to `solMean`. -/
theorem condLawU_eq_noisyObservationLaw (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.condLawU z₀ x ω =
      noisyObservationLaw (fun y ↦ model.solMean z₀ y ω) x (model.varU x) := by
  rw [condLawU_def, noisyObservationLaw_def]

/-- `condLawB` coincides with `noisyObservationLaw` applied to `bdryMean`. -/
theorem condLawB_eq_noisyObservationLaw (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.condLawB z₀ x ω =
      noisyObservationLaw (fun y ↦ model.bdryMean z₀ y ω) x (model.varB x) := by
  rw [condLawB_def, noisyObservationLaw_def]

/-- `condLawF` coincides with `noisyObservationLaw` applied to `forceMean`. -/
theorem condLawF_eq_noisyObservationLaw (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    model.condLawF z₀ x ω =
      noisyObservationLaw (fun y ↦ model.forceMean z₀ y ω) x (model.varF x) := by
  rw [condLawF_def, noisyObservationLaw_def]

/-- Zero aleatoric solution variance collapses `condLawU` to a Dirac mass at `solMean`. -/
@[simp]
theorem condLawU_eq_dirac_of_varU_eq_zero (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) (hv : model.varU x = 0) :
    model.condLawU z₀ x ω = Measure.dirac (model.solMean z₀ x ω) := by
  rw [condLawU_def, hv, gaussianReal_zero_var]

/-- Zero aleatoric boundary variance collapses `condLawB` to a Dirac mass at `bdryMean`. -/
@[simp]
theorem condLawB_eq_dirac_of_varB_eq_zero (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) (hv : model.varB x = 0) :
    model.condLawB z₀ x ω = Measure.dirac (model.bdryMean z₀ x ω) := by
  rw [condLawB_def, hv, gaussianReal_zero_var]

/-- Zero aleatoric forcing variance collapses `condLawF` to a Dirac mass at `forceMean`. -/
@[simp]
theorem condLawF_eq_dirac_of_varF_eq_zero (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) (hv : model.varF x = 0) :
    model.condLawF z₀ x ω = Measure.dirac (model.forceMean z₀ x ω) := by
  rw [condLawF_def, hv, gaussianReal_zero_var]

/-- The mean of the conditional solution law `condLawU` is `model.solMean z₀ x ω`. -/
@[simp]
theorem integral_id_condLawU (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    ∫ y, y ∂(model.condLawU z₀ x ω) = model.solMean z₀ x ω := by
  rw [condLawU_def, integral_id_gaussianReal]

/-- The mean of the conditional boundary law `condLawB` is `model.bdryMean z₀ x ω`. -/
@[simp]
theorem integral_id_condLawB (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    ∫ y, y ∂(model.condLawB z₀ x ω) = model.bdryMean z₀ x ω := by
  rw [condLawB_def, integral_id_gaussianReal]

/-- The mean of the conditional forcing law `condLawF` is `model.forceMean z₀ x ω`. -/
@[simp]
theorem integral_id_condLawF (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    ∫ y, y ∂(model.condLawF z₀ x ω) = model.forceMean z₀ x ω := by
  rw [condLawF_def, integral_id_gaussianReal]

/-- The variance of the conditional solution law `condLawU` equals `model.varU x`. -/
@[simp]
theorem variance_condLawU_eq (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    Var[id; model.condLawU z₀ x ω] = model.varU x := by
  rw [condLawU_def, variance_id_gaussianReal]

/-- The variance of the conditional boundary law `condLawB` equals `model.varB x`. -/
@[simp]
theorem variance_condLawB_eq (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    Var[id; model.condLawB z₀ x ω] = model.varB x := by
  rw [condLawB_def, variance_id_gaussianReal]

/-- **Aleatoric variance invariance**: the variance of the conditional forcing distribution
`condLawF` is `model.varF x`, independent of the correction network `model.corrNet`. -/
@[simp]
theorem variance_condLawF_eq (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    Var[id; model.condLawF z₀ x ω] = model.varF x := by
  rw [condLawF_def, variance_id_gaussianReal]

/-- Modifying the correction network `corrNet` shifts the mean of `condLawF` while leaving its
aleatoric variance unchanged. -/
theorem variance_condLawF_congr_corrNet (model : LVMGPCorrectionModel d M)
    (corrNet' :
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    Var[id; ({ model with corrNet := corrNet' } : LVMGPCorrectionModel d M).condLawF z₀ x ω] =
      Var[id; model.condLawF z₀ x ω] := by
  rw [variance_condLawF_eq, variance_condLawF_eq]

/-- Construct a shared-latent `LVMGPCorrectionModel` from a pair of integral neural operator
decoders `DualOperatorDecoders d M`, realizing Remark 3.2. -/
noncomputable def ofDualDecoders (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (dual : DualOperatorDecoders d M)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal) : LVMGPCorrectionModel d M where
  domain := domain
  encoder := encoder
  solDecoder := dual.solDecoder
  corrNet := fun z₁ x ↦ dual.corrDecoder.eval domain z₁ x 0
  misspecOp := misspecOp
  bdryOp := bdryOp
  varU := varU
  varF := varF
  varB := varB

/-- Unfolding lemma for `ofDualDecoders`. -/
theorem ofDualDecoders_def (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (dual : DualOperatorDecoders d M)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal) :
    ofDualDecoders domain encoder dual misspecOp bdryOp varU varF varB =
      { domain := domain, encoder := encoder, solDecoder := dual.solDecoder,
        corrNet := fun z₁ x ↦ dual.corrDecoder.eval domain z₁ x 0,
        misspecOp := misspecOp, bdryOp := bdryOp, varU := varU, varF := varF, varB := varB } :=
  rfl

@[simp]
theorem ofDualDecoders_solMean (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (dual : DualOperatorDecoders d M)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    (ofDualDecoders domain encoder dual misspecOp bdryOp varU varF varB).solMean z₀ x ω =
      dual.solDecoder.eval domain (encoder.encode z₀ · ω) x 0 := rfl

@[simp]
theorem ofDualDecoders_corrMean (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (dual : DualOperatorDecoders d M)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    (ofDualDecoders domain encoder dual misspecOp bdryOp varU varF varB).corrMean z₀ x ω =
      dual.corrDecoder.eval domain (encoder.encode z₀ · ω) x 0 := rfl

/-- If `dual.corrDecoder` has zero integral-kernel projections
(`IsPointwiseStack dual.corrDecoder.hidden`), then `corrMean` depends on the shared latent field
solely through its value at `x`. -/
theorem ofDualDecoders_corrMean_eq_of_eq_at (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (dual : DualOperatorDecoders d M)
    (hpw : IsPointwiseStack dual.corrDecoder.hidden)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal)
    (z₀ z₀' : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω ω' : Ω_E)
    (hx : encoder.encode z₀ x ω = encoder.encode z₀' x ω') :
    (ofDualDecoders domain encoder dual misspecOp bdryOp varU varF varB).corrMean z₀ x ω =
      (ofDualDecoders domain encoder dual misspecOp bdryOp varU varF varB).corrMean z₀' x ω' := by
  rw [ofDualDecoders_corrMean, ofDualDecoders_corrMean]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
    (eval_eq_of_eq_at_of_isPointwiseStack dual.corrDecoder hpw domain
      (fun y ↦ encoder.encode z₀ y ω) (fun y ↦ encoder.encode z₀' y ω') x hx)

/-- Construct an `LVMGPCorrectionModel` from a pointwise latent correction map
`s : EuclideanSpace ℝ (Fin M) → ℝ`, realizing `S_ψ(z₁(x, ω_E))`. -/
noncomputable def ofPointwiseCorr (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (solDecoder : IntegralOperatorDecoder d M 1)
    (s : EuclideanSpace ℝ (Fin M) → ℝ)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal) : LVMGPCorrectionModel d M where
  domain := domain
  encoder := encoder
  solDecoder := solDecoder
  corrNet := fun z₁ x ↦ s (z₁ x)
  misspecOp := misspecOp
  bdryOp := bdryOp
  varU := varU
  varF := varF
  varB := varB

/-- Unfolding lemma for `ofPointwiseCorr`. -/
theorem ofPointwiseCorr_def (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (solDecoder : IntegralOperatorDecoder d M 1)
    (s : EuclideanSpace ℝ (Fin M) → ℝ)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal) :
    ofPointwiseCorr domain encoder solDecoder s misspecOp bdryOp varU varF varB =
      { domain := domain, encoder := encoder, solDecoder := solDecoder,
        corrNet := fun z₁ x ↦ s (z₁ x), misspecOp := misspecOp, bdryOp := bdryOp,
        varU := varU, varF := varF, varB := varB } :=
  rfl

@[simp]
theorem ofPointwiseCorr_corrMean (domain : Set (EuclideanSpace ℝ (Fin d)))
    (encoder : ConfidenceEncoder d M) (solDecoder : IntegralOperatorDecoder d M 1)
    (s : EuclideanSpace ℝ (Fin M) → ℝ)
    (misspecOp bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varU varF varB : EuclideanSpace ℝ (Fin d) → NNReal)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_E) :
    (ofPointwiseCorr domain encoder solDecoder s misspecOp bdryOp varU varF varB).corrMean z₀ x ω =
      s (encoder.encode z₀ x ω) := rfl

end Architecture

end LVMGPCorrectionModel

/-! ### 2. Univariate Gaussian Log-Likelihood and Empirical Training Objective -/

section GaussianLogLikelihood

/-- Univariate Gaussian log-density `log p(y | μ, v) = log (gaussianPDFReal μ v y)`. -/
noncomputable def gaussianLogLikelihood (μ : ℝ) (v : NNReal) (y : ℝ) : ℝ :=
  Real.log (ProbabilityTheory.gaussianPDFReal μ v y)

/-- Unfolding lemma for `gaussianLogLikelihood`. -/
theorem gaussianLogLikelihood_def (μ : ℝ) (v : NNReal) (y : ℝ) :
    gaussianLogLikelihood μ v y = Real.log (ProbabilityTheory.gaussianPDFReal μ v y) := rfl

/-- Exact algebraic expansion of `gaussianLogLikelihood` for strictly positive variance `v ≠ 0`:
`log N(y; μ, v) = -(1 / 2) * log (2π v) - (y - μ)^2 / (2 v)`. -/
theorem gaussianLogLikelihood_eq (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    gaussianLogLikelihood μ v y =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) - (y - μ) ^ 2 / (2 * (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < √(2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr hpi_pos
  rw [gaussianLogLikelihood_def, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt hpi_pos.le, Real.log_exp]
  ring

/-- Evaluation of `gaussianLogLikelihood` at the mean `y = μ` for `v ≠ 0`. -/
theorem gaussianLogLikelihood_self (μ : ℝ) {v : NNReal} (hv : v ≠ 0) :
    gaussianLogLikelihood μ v μ = -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) := by
  rw [gaussianLogLikelihood_eq μ hv μ, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]

/-- For nonzero variance `v ≠ 0`, `gaussianLogLikelihood μ v y` is maximized at `y = μ`. -/
theorem gaussianLogLikelihood_le_self (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    gaussianLogLikelihood μ v y ≤ gaussianLogLikelihood μ v μ := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianLogLikelihood_eq μ hv y, gaussianLogLikelihood_self μ hv]
  have hsq : 0 ≤ (y - μ) ^ 2 / (2 * (v : ℝ)) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- For nonzero variance `v ≠ 0`, `gaussianLogLikelihood μ v y` attains its maximum
`gaussianLogLikelihood μ v μ` if and only if `y = μ`. -/
theorem gaussianLogLikelihood_eq_self_iff (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    gaussianLogLikelihood μ v y = gaussianLogLikelihood μ v μ ↔ y = μ := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianLogLikelihood_eq μ hv y, gaussianLogLikelihood_self μ hv]
  constructor
  · intro h
    have hdiv : (y - μ) ^ 2 / (2 * (v : ℝ)) = 0 := by linarith
    have hsq : (y - μ) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    simp

/-- For fixed observation `y` and nonzero variance `v ≠ 0`, `gaussianLogLikelihood μ v y` is
maximized over `μ` at `μ = y`. -/
theorem gaussianLogLikelihood_le_at_obs (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    gaussianLogLikelihood μ v y ≤ gaussianLogLikelihood y v y := by
  rw [gaussianLogLikelihood_self y hv]
  exact (gaussianLogLikelihood_le_self μ hv y).trans_eq (by rw [gaussianLogLikelihood_self μ hv])

/-- For fixed observation `y` and nonzero variance `v ≠ 0`, `gaussianLogLikelihood μ v y` equals
the maximum `gaussianLogLikelihood y v y` if and only if `μ = y`. -/
theorem gaussianLogLikelihood_eq_at_obs_iff (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    gaussianLogLikelihood μ v y = gaussianLogLikelihood y v y ↔ μ = y := by
  rw [gaussianLogLikelihood_self y hv, ← gaussianLogLikelihood_self μ hv,
    gaussianLogLikelihood_eq_self_iff μ hv y, eq_comm]

end GaussianLogLikelihood

namespace LVMGPCorrectionModel

section MonteCarloObjective

variable {d M N_u N_f N_b N_ω N_reg : ℕ} {Ω_E : Type*}

/-- Empirical Monte Carlo log-likelihood term `L_{data,u}` for solution observations `D.uSample`. -/
noncomputable def mcLogLikU (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) : ℝ :=
  (1 / ((N_u : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N_u, ∑ j : Fin N_ω,
    gaussianLogLikelihood (model.solMean z₀ (D.uSample.points i) (ωSamples j))
      (model.varU (D.uSample.points i)) (D.uSample.values i)

/-- Unfolding lemma for `LVMGPCorrectionModel.mcLogLikU`. -/
theorem mcLogLikU_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) :
    model.mcLogLikU z₀ ωSamples D =
      (1 / ((N_u : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N_u, ∑ j : Fin N_ω,
        gaussianLogLikelihood (model.solMean z₀ (D.uSample.points i) (ωSamples j))
          (model.varU (D.uSample.points i)) (D.uSample.values i) := rfl

/-- Empirical Monte Carlo log-likelihood term `L_{data,b}` for boundary observations `D.bSample`. -/
noncomputable def mcLogLikB (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) : ℝ :=
  (1 / ((N_b : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N_b, ∑ j : Fin N_ω,
    gaussianLogLikelihood (model.bdryMean z₀ (D.bSample.points i) (ωSamples j))
      (model.varB (D.bSample.points i)) (D.bSample.values i)

/-- Unfolding lemma for `LVMGPCorrectionModel.mcLogLikB`. -/
theorem mcLogLikB_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) :
    model.mcLogLikB z₀ ωSamples D =
      (1 / ((N_b : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N_b, ∑ j : Fin N_ω,
        gaussianLogLikelihood (model.bdryMean z₀ (D.bSample.points i) (ωSamples j))
          (model.varB (D.bSample.points i)) (D.bSample.values i) := rfl

/-- Empirical Monte Carlo log-likelihood term `L_{data,f}` for forcing observations `D.fSample`. -/
noncomputable def mcLogLikF (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) : ℝ :=
  (1 / ((N_f : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N_f, ∑ j : Fin N_ω,
    gaussianLogLikelihood (model.forceMean z₀ (D.fSample.points i) (ωSamples j))
      (model.varF (D.fSample.points i)) (D.fSample.values i)

/-- Unfolding lemma for `LVMGPCorrectionModel.mcLogLikF`. -/
theorem mcLogLikF_def (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) :
    model.mcLogLikF z₀ ωSamples D =
      (1 / ((N_f : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N_f, ∑ j : Fin N_ω,
        gaussianLogLikelihood (model.forceMean z₀ (D.fSample.points i) (ωSamples j))
          (model.varF (D.fSample.points i)) (D.fSample.values i) := rfl

/-- Weighted empirical Monte Carlo data log-likelihood objective
`L_data = w_u * L_{data,u} + w_f * L_{data,f} + w_b * L_{data,b}`. -/
noncomputable def mcDataObjective (model : LVMGPCorrectionModel d M) (w_u w_f w_b : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) : ℝ :=
  w_u * model.mcLogLikU z₀ ωSamples D + w_f * model.mcLogLikF z₀ ωSamples D +
    w_b * model.mcLogLikB z₀ ωSamples D

/-- Unfolding lemma for `LVMGPCorrectionModel.mcDataObjective`. -/
theorem mcDataObjective_def (model : LVMGPCorrectionModel d M) (w_u w_f w_b : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) :
    model.mcDataObjective w_u w_f w_b z₀ ωSamples D =
      w_u * model.mcLogLikU z₀ ωSamples D + w_f * model.mcLogLikF z₀ ωSamples D +
        w_b * model.mcLogLikB z₀ ωSamples D := rfl

/-- Total regularized LVM-GP training objective `L = L_data - β * L_reg` using the exact
domain-averaged KL divergence `model.encoder.regLoss μ_Ω`. -/
noncomputable def totalTrainingObjective (model : LVMGPCorrectionModel d M) (w_u w_f w_b β : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  model.mcDataObjective w_u w_f w_b z₀ ωSamples D - β * model.encoder.regLoss μ_Ω

/-- Unfolding lemma for `LVMGPCorrectionModel.totalTrainingObjective`. -/
theorem totalTrainingObjective_def (model : LVMGPCorrectionModel d M) (w_u w_f w_b β : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) :
    model.totalTrainingObjective w_u w_f w_b β z₀ ωSamples D μ_Ω =
      model.mcDataObjective w_u w_f w_b z₀ ωSamples D - β * model.encoder.regLoss μ_Ω := rfl

/-- Empirical-KL variant `L_emp = L_data - β * L_{reg,emp}`, replacing `regLoss` by the Monte
Carlo log-density ratio estimator `model.encoder.empiricalRegLoss xSamples zSamples`. -/
noncomputable def totalEmpiricalTrainingObjective (model : LVMGPCorrectionModel d M)
    (w_u w_f w_b β : ℝ) (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (xSamples : Fin N_reg → EuclideanSpace ℝ (Fin d))
    (zSamples : Fin N_reg → EuclideanSpace ℝ (Fin M)) : ℝ :=
  model.mcDataObjective w_u w_f w_b z₀ ωSamples D -
    β * model.encoder.empiricalRegLoss xSamples zSamples

/-- Unfolding lemma for `LVMGPCorrectionModel.totalEmpiricalTrainingObjective`. -/
theorem totalEmpiricalTrainingObjective_def (model : LVMGPCorrectionModel d M)
    (w_u w_f w_b β : ℝ) (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (xSamples : Fin N_reg → EuclideanSpace ℝ (Fin d))
    (zSamples : Fin N_reg → EuclideanSpace ℝ (Fin M)) :
    model.totalEmpiricalTrainingObjective w_u w_f w_b β z₀ ωSamples D xSamples zSamples =
      model.mcDataObjective w_u w_f w_b z₀ ωSamples D -
        β * model.encoder.empiricalRegLoss xSamples zSamples := rfl

/-- For nonnegative regularization parameter `β ≥ 0`, the KL penalty lowers the total training
objective relative to the unregularized data log-likelihood. -/
theorem totalTrainingObjective_le_mcDataObjective (model : LVMGPCorrectionModel d M)
    (w_u w_f w_b : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (μ_Ω : Measure (EuclideanSpace ℝ (Fin d))) :
    model.totalTrainingObjective w_u w_f w_b β z₀ ωSamples D μ_Ω ≤
      model.mcDataObjective w_u w_f w_b z₀ ωSamples D := by
  rw [totalTrainingObjective_def]
  have hreg : 0 ≤ β * model.encoder.regLoss μ_Ω :=
    mul_nonneg hβ (model.encoder.regLoss_nonneg μ_Ω)
  linarith

private lemma mcSampleLogLik_le_const {N N_ω : ℕ} (hN : 0 < N) (hNω : 0 < N_ω)
    (μ : Fin N → Fin N_ω → ℝ) (v : Fin N → NNReal) (hv : ∀ i, v i ≠ 0) (y : Fin N → ℝ) :
    (1 / ((N : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N, ∑ j : Fin N_ω,
        gaussianLogLikelihood (μ i j) (v i) (y i) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNω_ne : (N_ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNω.ne'
  have h_inner : ∀ i : Fin N,
      ∑ j : Fin N_ω, gaussianLogLikelihood (μ i j) (v i) (y i) ≤
        (N_ω : ℝ) * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ))) := by
    intro i
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin N_ω)),
        gaussianLogLikelihood (μ i j) (v i) (y i) ≤
          -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) := fun j _ ↦ by
      rw [← gaussianLogLikelihood_self (μ i j) (hv i)]
      exact gaussianLogLikelihood_le_self (μ i j) (hv i) (y i)
    calc
      ∑ j : Fin N_ω, gaussianLogLikelihood (μ i j) (v i) (y i)
          ≤ ∑ _j : Fin N_ω, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) :=
        Finset.sum_le_sum hle
      _ = (N_ω : ℝ) * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ))) := by
        simp [nsmul_eq_mul]
  have hsum :
      ∑ i : Fin N, ∑ j : Fin N_ω, gaussianLogLikelihood (μ i j) (v i) (y i) ≤
        (N_ω : ℝ) * ∑ i : Fin N, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ h_inner i
  calc
    (1 / ((N : ℝ) * (N_ω : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N_ω, gaussianLogLikelihood (μ i j) (v i) (y i)
        ≤ (1 / ((N : ℝ) * (N_ω : ℝ))) *
          ((N_ω : ℝ) * ∑ i : Fin N, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (N : ℝ)) * ∑ i : Fin N, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) := by
      field_simp [hN_ne, hNω_ne]

private lemma mcSampleLogLik_eq_const_iff {N N_ω : ℕ} (hN : 0 < N) (hNω : 0 < N_ω)
    (μ : Fin N → Fin N_ω → ℝ) (v : Fin N → NNReal) (hv : ∀ i, v i ≠ 0) (y : Fin N → ℝ) :
    (1 / ((N : ℝ) * (N_ω : ℝ))) * ∑ i : Fin N, ∑ j : Fin N_ω,
        gaussianLogLikelihood (μ i j) (v i) (y i) =
      (1 / (N : ℝ)) * ∑ i : Fin N, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) ↔
      ∀ i j, μ i j = y i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNω_ne : (N_ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNω.ne'
  have h_le : ∀ i : Fin N, ∀ j : Fin N_ω,
      gaussianLogLikelihood (μ i j) (v i) (y i) ≤
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) := fun i j ↦ by
    rw [← gaussianLogLikelihood_self (μ i j) (hv i)]
    exact gaussianLogLikelihood_le_self (μ i j) (hv i) (y i)
  have hrhs : (1 / (N : ℝ)) * ∑ i : Fin N, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) =
      (1 / ((N : ℝ) * (N_ω : ℝ))) *
        ∑ i : Fin N, ∑ _j : Fin N_ω, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v i : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hN_ne, hNω_ne]
  rw [hrhs, mul_right_inj' (by positivity), Finset.sum_eq_sum_iff_of_le]
  · simp only [Finset.mem_univ, forall_true_left]
    constructor
    · intro hi i
      have hj := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ h_le i j)).mp (hi i)
      intro j
      have heq := hj j (Finset.mem_univ j)
      rw [← gaussianLogLikelihood_self (μ i j) (hv i),
        gaussianLogLikelihood_eq_self_iff (μ i j) (hv i) (y i)] at heq
      exact heq.symm
    · intro h i
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h i j, gaussianLogLikelihood_self (y i) (hv i)]
  · intro i _
    exact Finset.sum_le_sum fun j _ ↦ h_le i j

/-- Upper bound on `mcLogLikU` when all solution variances on `D.uSample` are nonzero. -/
theorem mcLogLikU_le_const (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (hNu : 0 < N_u) (hNω : 0 < N_ω) (hv : ∀ i, model.varU (D.uSample.points i) ≠ 0) :
    model.mcLogLikU z₀ ωSamples D ≤
      (1 / (N_u : ℝ)) * ∑ i : Fin N_u,
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (model.varU (D.uSample.points i) : ℝ)) := by
  rw [mcLogLikU_def]
  exact mcSampleLogLik_le_const hNu hNω _ _ hv _

/-- `mcLogLikU` attains its upper bound iff `solMean` matches `D.uSample.values` everywhere. -/
theorem mcLogLikU_eq_const_iff (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (hNu : 0 < N_u) (hNω : 0 < N_ω) (hv : ∀ i, model.varU (D.uSample.points i) ≠ 0) :
    model.mcLogLikU z₀ ωSamples D =
      (1 / (N_u : ℝ)) * ∑ i : Fin N_u,
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (model.varU (D.uSample.points i) : ℝ)) ↔
      ∀ i j, model.solMean z₀ (D.uSample.points i) (ωSamples j) = D.uSample.values i := by
  rw [mcLogLikU_def]
  exact mcSampleLogLik_eq_const_iff hNu hNω _ _ hv _

/-- Upper bound on `mcLogLikB` when all boundary variances on `D.bSample` are nonzero. -/
theorem mcLogLikB_le_const (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (hNb : 0 < N_b) (hNω : 0 < N_ω) (hv : ∀ i, model.varB (D.bSample.points i) ≠ 0) :
    model.mcLogLikB z₀ ωSamples D ≤
      (1 / (N_b : ℝ)) * ∑ i : Fin N_b,
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (model.varB (D.bSample.points i) : ℝ)) := by
  rw [mcLogLikB_def]
  exact mcSampleLogLik_le_const hNb hNω _ _ hv _

/-- `mcLogLikB` attains its upper bound iff `bdryMean` matches `D.bSample.values` everywhere. -/
theorem mcLogLikB_eq_const_iff (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (hNb : 0 < N_b) (hNω : 0 < N_ω) (hv : ∀ i, model.varB (D.bSample.points i) ≠ 0) :
    model.mcLogLikB z₀ ωSamples D =
      (1 / (N_b : ℝ)) * ∑ i : Fin N_b,
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (model.varB (D.bSample.points i) : ℝ)) ↔
      ∀ i j, model.bdryMean z₀ (D.bSample.points i) (ωSamples j) = D.bSample.values i := by
  rw [mcLogLikB_def]
  exact mcSampleLogLik_eq_const_iff hNb hNω _ _ hv _

/-- Upper bound on `mcLogLikF` when all forcing variances on `D.fSample` are nonzero. -/
theorem mcLogLikF_le_const (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (hNf : 0 < N_f) (hNω : 0 < N_ω) (hv : ∀ i, model.varF (D.fSample.points i) ≠ 0) :
    model.mcLogLikF z₀ ωSamples D ≤
      (1 / (N_f : ℝ)) * ∑ i : Fin N_f,
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (model.varF (D.fSample.points i) : ℝ)) := by
  rw [mcLogLikF_def]
  exact mcSampleLogLik_le_const hNf hNω _ _ hv _

/-- `mcLogLikF` attains its upper bound iff `forceMean` matches `D.fSample.values` everywhere. -/
theorem mcLogLikF_eq_const_iff (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (hNf : 0 < N_f) (hNω : 0 < N_ω) (hv : ∀ i, model.varF (D.fSample.points i) ≠ 0) :
    model.mcLogLikF z₀ ωSamples D =
      (1 / (N_f : ℝ)) * ∑ i : Fin N_f,
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (model.varF (D.fSample.points i) : ℝ)) ↔
      ∀ i j, model.forceMean z₀ (D.fSample.points i) (ωSamples j) = D.fSample.values i := by
  rw [mcLogLikF_def]
  exact mcSampleLogLik_eq_const_iff hNf hNω _ _ hv _

end MonteCarloObjective

/-! ### 3. Remark 3.3: Homoscedastic / Small-Noise Limit and Exact Bridge to PINN Loss -/

section HomoscedasticBridge

variable {d M N_u N_f N_b N_ω : ℕ} {Ω_E : Type*}

/-- Sample-averaged corrected PINN least-squares loss across the `N_ω` Monte Carlo latent
realizations, with normalized weights `w_f / N_f`, `w_b / N_b`, and `w_u / N_u`. -/
noncomputable def avgCorrectedPinnLoss (model : LVMGPCorrectionModel d M) (w_u w_f w_b : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) : ℝ :=
  (1 / (N_ω : ℝ)) * ∑ j : Fin N_ω,
    pinnTotalLoss (w_f / (N_f : ℝ)) (w_b / (N_b : ℝ)) (w_u / (N_u : ℝ))
      (correctedOperator model.misspecOp (fun _ x ↦ model.corrMean z₀ x (ωSamples j)))
      model.bdryOp D (fun y ↦ model.solMean z₀ y (ωSamples j))

/-- Unfolding lemma for `LVMGPCorrectionModel.avgCorrectedPinnLoss`. -/
theorem avgCorrectedPinnLoss_def (model : LVMGPCorrectionModel d M) (w_u w_f w_b : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) :
    model.avgCorrectedPinnLoss w_u w_f w_b z₀ ωSamples D =
      (1 / (N_ω : ℝ)) * ∑ j : Fin N_ω,
        pinnTotalLoss (w_f / (N_f : ℝ)) (w_b / (N_b : ℝ)) (w_u / (N_u : ℝ))
          (correctedOperator model.misspecOp (fun _ x ↦ model.corrMean z₀ x (ωSamples j)))
          model.bdryOp D (fun y ↦ model.solMean z₀ y (ωSamples j)) := rfl

/-- For nonnegative weights `w_u, w_f, w_b ≥ 0`, `avgCorrectedPinnLoss` is nonnegative. -/
theorem avgCorrectedPinnLoss_nonneg (model : LVMGPCorrectionModel d M)
    {w_u w_f w_b : ℝ} (hwu : 0 ≤ w_u) (hwf : 0 ≤ w_f) (hwb : 0 ≤ w_b)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) :
    0 ≤ model.avgCorrectedPinnLoss w_u w_f w_b z₀ ωSamples D := by
  rw [avgCorrectedPinnLoss_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)
  exact pinnTotalLoss_nonneg (div_nonneg hwf (Nat.cast_nonneg _))
    (div_nonneg hwb (Nat.cast_nonneg _)) (div_nonneg hwu (Nat.cast_nonneg _)) _ _ _ _

private lemma avg_gaussianLogLikelihood_const_var {N N_ω : ℕ} (hN : 0 < N) (hNω : 0 < N_ω)
    {v : NNReal} (hv : v ≠ 0) (μ : Fin N → Fin N_ω → ℝ) (y : Fin N → ℝ) :
    (1 / ((N : ℝ) * (N_ω : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N_ω, gaussianLogLikelihood (μ i j) v (y i) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
        (1 / ((v : ℝ) * (N_ω : ℝ))) * ∑ j : Fin N_ω,
          (1 / (N : ℝ)) * ((1 / 2 : ℝ) * ∑ i : Fin N, (μ i j - y i) ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNω_ne : (N_ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNω.ne'
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hterm : ∀ i j,
      gaussianLogLikelihood (μ i j) v (y i) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (v : ℝ)) -
          (μ i j - y i) ^ 2 / (2 * (v : ℝ)) := fun i j ↦ by
    rw [gaussianLogLikelihood_eq _ hv, sub_sq_comm]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_comm (f := fun i j ↦ (μ i j - y i) ^ 2 / (2 * (v : ℝ)))]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp [hN_ne, hNω_ne, hv_ne]

/-- For spatially constant solution variance `vu ≠ 0`, `mcLogLikU` reduces to an additive
constant minus the Monte Carlo average of `pinnDataLoss`. -/
theorem mcLogLikU_const_var (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    {vu : NNReal} (hvu : vu ≠ 0) (hNu : 0 < N_u) (hNω : 0 < N_ω)
    (hvar : ∀ i, model.varU (D.uSample.points i) = vu) :
    model.mcLogLikU z₀ ωSamples D =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (vu : ℝ)) -
        (1 / ((vu : ℝ) * (N_ω : ℝ))) * ∑ j : Fin N_ω,
          (1 / (N_u : ℝ)) * pinnDataLoss D.uSample (fun y ↦ model.solMean z₀ y (ωSamples j)) := by
  rw [mcLogLikU_def]
  simp_rw [hvar, pinnDataLoss_def]
  exact avg_gaussianLogLikelihood_const_var hNu hNω hvu _ _

/-- For spatially constant boundary variance `vb ≠ 0`, `mcLogLikB` reduces to an additive
constant minus the Monte Carlo average of `pinnBoundaryLoss`. -/
theorem mcLogLikB_const_var (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    {vb : NNReal} (hvb : vb ≠ 0) (hNb : 0 < N_b) (hNω : 0 < N_ω)
    (hvar : ∀ i, model.varB (D.bSample.points i) = vb) :
    model.mcLogLikB z₀ ωSamples D =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (vb : ℝ)) -
        (1 / ((vb : ℝ) * (N_ω : ℝ))) * ∑ j : Fin N_ω, (1 / (N_b : ℝ)) *
          pinnBoundaryLoss model.bdryOp D.bSample (fun y ↦ model.solMean z₀ y (ωSamples j)) := by
  rw [mcLogLikB_def]
  simp_rw [hvar, pinnBoundaryLoss_def, ← bdryMean_def]
  exact avg_gaussianLogLikelihood_const_var hNb hNω hvb _ _

/-- For spatially constant forcing variance `vf ≠ 0`, `mcLogLikF` reduces to an additive
constant minus the Monte Carlo average of the corrected `pinnResidualLoss`. -/
theorem mcLogLikF_const_var (model : LVMGPCorrectionModel d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    {vf : NNReal} (hvf : vf ≠ 0) (hNf : 0 < N_f) (hNω : 0 < N_ω)
    (hvar : ∀ i, model.varF (D.fSample.points i) = vf) :
    model.mcLogLikF z₀ ωSamples D =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * (vf : ℝ)) -
        (1 / ((vf : ℝ) * (N_ω : ℝ))) * ∑ j : Fin N_ω, (1 / (N_f : ℝ)) *
          pinnResidualLoss
            (correctedOperator model.misspecOp (fun _ x ↦ model.corrMean z₀ x (ωSamples j)))
            D.fSample (fun y ↦ model.solMean z₀ y (ωSamples j)) := by
  rw [mcLogLikF_def]
  simp_rw [hvar, pinnResidualLoss_def, correctedOperator_def, ← forceMean_def]
  exact avg_gaussianLogLikelihood_const_var hNf hNω hvf _ _

/-- **Remark 3.3 (Homoscedastic likelihood-to-MSE decomposition)**: when the aleatoric variances are
spatially constant with common nonzero value `v ≠ 0`, `mcDataObjective` equals an explicit
logarithmic constant minus `(1 / v) * avgCorrectedPinnLoss`. -/
theorem mcDataObjective_homoscedastic_eq_const_sub_pinn (model : LVMGPCorrectionModel d M)
    (w_u w_f w_b : ℝ) (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    {v : NNReal} (hv : v ≠ 0) (hNu : 0 < N_u) (hNf : 0 < N_f) (hNb : 0 < N_b)
    (hNω : 0 < N_ω) (hvarU : ∀ x, model.varU x = v) (hvarF : ∀ x, model.varF x = v)
    (hvarB : ∀ x, model.varB x = v) :
    model.mcDataObjective w_u w_f w_b z₀ ωSamples D =
      -((w_u + w_f + w_b) / 2) * Real.log (2 * Real.pi * (v : ℝ)) -
        (1 / (v : ℝ)) * model.avgCorrectedPinnLoss w_u w_f w_b z₀ ωSamples D := by
  have hu := model.mcLogLikU_const_var z₀ ωSamples D hv hNu hNω (fun i ↦ hvarU _)
  have hb := model.mcLogLikB_const_var z₀ ωSamples D hv hNb hNω (fun i ↦ hvarB _)
  have hf := model.mcLogLikF_const_var z₀ ωSamples D hv hNf hNω (fun i ↦ hvarF _)
  rw [mcDataObjective_def, hu, hb, hf, avgCorrectedPinnLoss_def]
  simp_rw [pinnTotalLoss_def, div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- **Order-equivalence between likelihood maximization and corrected PINN minimization**: under a
common nonzero homoscedastic variance `v`, maximizing `mcDataObjective` is equivalent to minimizing
`avgCorrectedPinnLoss`. -/
theorem mcDataObjective_le_iff_avg_pinnLoss_ge (model₁ model₂ : LVMGPCorrectionModel d M)
    (w_u w_f w_b : ℝ) {Ω₁ Ω₂ : Type*}
    (z₀₁ : EuclideanSpace ℝ (Fin d) → Ω₁ → EuclideanSpace ℝ (Fin M))
    (z₀₂ : EuclideanSpace ℝ (Fin d) → Ω₂ → EuclideanSpace ℝ (Fin M))
    (ωSamples₁ : Fin N_ω → Ω₁) (ωSamples₂ : Fin N_ω → Ω₂)
    (D : ObservationSet d N_u N_f N_b) {v : NNReal} (hv : v ≠ 0)
    (hNu : 0 < N_u) (hNf : 0 < N_f) (hNb : 0 < N_b) (hNω : 0 < N_ω)
    (hvarU₁ : ∀ x, model₁.varU x = v) (hvarF₁ : ∀ x, model₁.varF x = v)
    (hvarB₁ : ∀ x, model₁.varB x = v) (hvarU₂ : ∀ x, model₂.varU x = v)
    (hvarF₂ : ∀ x, model₂.varF x = v) (hvarB₂ : ∀ x, model₂.varB x = v) :
    model₁.mcDataObjective w_u w_f w_b z₀₁ ωSamples₁ D ≤
        model₂.mcDataObjective w_u w_f w_b z₀₂ ωSamples₂ D ↔
      model₂.avgCorrectedPinnLoss w_u w_f w_b z₀₂ ωSamples₂ D ≤
        model₁.avgCorrectedPinnLoss w_u w_f w_b z₀₁ ωSamples₁ D := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [model₁.mcDataObjective_homoscedastic_eq_const_sub_pinn w_u w_f w_b z₀₁ ωSamples₁ D hv
      hNu hNf hNb hNω hvarU₁ hvarF₁ hvarB₁,
    model₂.mcDataObjective_homoscedastic_eq_const_sub_pinn w_u w_f w_b z₀₂ ωSamples₂ D hv
      hNu hNf hNb hNω hvarU₂ hvarF₂ hvarB₂]
  constructor
  · intro h
    have hmul : (1 / (v : ℝ)) * model₂.avgCorrectedPinnLoss w_u w_f w_b z₀₂ ωSamples₂ D ≤
        (1 / (v : ℝ)) * model₁.avgCorrectedPinnLoss w_u w_f w_b z₀₁ ωSamples₁ D := by linarith
    exact le_of_mul_le_mul_left hmul (one_div_pos.mpr hv_pos)
  · intro h
    have hmul : (1 / (v : ℝ)) * model₂.avgCorrectedPinnLoss w_u w_f w_b z₀₂ ωSamples₂ D ≤
        (1 / (v : ℝ)) * model₁.avgCorrectedPinnLoss w_u w_f w_b z₀₁ ωSamples₁ D :=
      mul_le_mul_of_nonneg_left h (one_div_pos.mpr hv_pos).le
    linarith

/-- Strict order-equivalence between `mcDataObjective` and `avgCorrectedPinnLoss` under a common
nonzero homoscedastic variance `v`. -/
theorem mcDataObjective_lt_iff_avg_pinnLoss_gt (model₁ model₂ : LVMGPCorrectionModel d M)
    (w_u w_f w_b : ℝ) {Ω₁ Ω₂ : Type*}
    (z₀₁ : EuclideanSpace ℝ (Fin d) → Ω₁ → EuclideanSpace ℝ (Fin M))
    (z₀₂ : EuclideanSpace ℝ (Fin d) → Ω₂ → EuclideanSpace ℝ (Fin M))
    (ωSamples₁ : Fin N_ω → Ω₁) (ωSamples₂ : Fin N_ω → Ω₂)
    (D : ObservationSet d N_u N_f N_b) {v : NNReal} (hv : v ≠ 0)
    (hNu : 0 < N_u) (hNf : 0 < N_f) (hNb : 0 < N_b) (hNω : 0 < N_ω)
    (hvarU₁ : ∀ x, model₁.varU x = v) (hvarF₁ : ∀ x, model₁.varF x = v)
    (hvarB₁ : ∀ x, model₁.varB x = v) (hvarU₂ : ∀ x, model₂.varU x = v)
    (hvarF₂ : ∀ x, model₂.varF x = v) (hvarB₂ : ∀ x, model₂.varB x = v) :
    model₁.mcDataObjective w_u w_f w_b z₀₁ ωSamples₁ D <
        model₂.mcDataObjective w_u w_f w_b z₀₂ ωSamples₂ D ↔
      model₂.avgCorrectedPinnLoss w_u w_f w_b z₀₂ ωSamples₂ D <
        model₁.avgCorrectedPinnLoss w_u w_f w_b z₀₁ ωSamples₁ D := by
  rw [← not_le, ← not_le,
    mcDataObjective_le_iff_avg_pinnLoss_ge model₂ model₁ w_u w_f w_b z₀₂ z₀₁ ωSamples₂ ωSamples₁
      D hv hNu hNf hNb hNω hvarU₂ hvarF₂ hvarB₂ hvarU₁ hvarF₁ hvarB₁]

/-- Deterministic full-confidence specialization: when `m(x)_i = 1` everywhere,
`avgCorrectedPinnLoss` collapses to the deterministic corrected PINN loss at
`solDecoder.eval domain feature · 0`. -/
theorem avgCorrectedPinnLoss_full_confidence (model : LVMGPCorrectionModel d M)
    (w_u w_f w_b : ℝ) (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b) (hNω : 0 < N_ω)
    (hm : ∀ x i, model.encoder.confidence x i = 1) :
    model.avgCorrectedPinnLoss w_u w_f w_b z₀ ωSamples D =
      pinnTotalLoss (w_f / (N_f : ℝ)) (w_b / (N_b : ℝ)) (w_u / (N_u : ℝ))
        (correctedOperator model.misspecOp (fun _ x ↦ model.corrNet model.encoder.feature x))
        model.bdryOp D (fun y ↦ model.solDecoder.eval model.domain model.encoder.feature y 0) := by
  have hNω_ne : (N_ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNω.ne'
  have hlat : ∀ ω, model.latentField z₀ ω = model.encoder.feature :=
    fun ω ↦ funext fun y ↦ model.latentField_eq_feature_of_confidence_one z₀ ω y (hm y)
  have hsol : ∀ ω, (fun y ↦ model.solMean z₀ y ω) =
      fun y ↦ model.solDecoder.eval model.domain model.encoder.feature y 0 :=
    fun ω ↦ funext fun y ↦ model.solMean_eq_of_confidence_one z₀ y ω hm
  have hcorr : ∀ ω x, model.corrMean z₀ x ω = model.corrNet model.encoder.feature x :=
    fun ω x ↦ by rw [corrMean_def, hlat ω]
  rw [avgCorrectedPinnLoss_def]
  simp only [hsol, hcorr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNω_ne]

/-- Replace all three aleatoric variance fields of `model` with a common homoscedastic variance
`v`. -/
def withHomoscedasticVar (model : LVMGPCorrectionModel d M) (v : NNReal) :
    LVMGPCorrectionModel d M :=
  { model with varU := fun _ ↦ v, varF := fun _ ↦ v, varB := fun _ ↦ v }

/-- Unfolding lemma for `LVMGPCorrectionModel.withHomoscedasticVar`. -/
theorem withHomoscedasticVar_def (model : LVMGPCorrectionModel d M) (v : NNReal) :
    model.withHomoscedasticVar v =
      { model with varU := fun _ ↦ v, varF := fun _ ↦ v, varB := fun _ ↦ v } := rfl

@[simp]
theorem withHomoscedasticVar_varU (model : LVMGPCorrectionModel d M) (v : NNReal)
    (x : EuclideanSpace ℝ (Fin d)) : (model.withHomoscedasticVar v).varU x = v := rfl

@[simp]
theorem withHomoscedasticVar_varF (model : LVMGPCorrectionModel d M) (v : NNReal)
    (x : EuclideanSpace ℝ (Fin d)) : (model.withHomoscedasticVar v).varF x = v := rfl

@[simp]
theorem withHomoscedasticVar_varB (model : LVMGPCorrectionModel d M) (v : NNReal)
    (x : EuclideanSpace ℝ (Fin d)) : (model.withHomoscedasticVar v).varB x = v := rfl

/-- **Small-noise limit (`v → 0⁺`)**: multiplying the negated homoscedastic data log-likelihood
by `s = v > 0` converges to `avgCorrectedPinnLoss` as `s → 0⁺`. -/
theorem tendsto_neg_var_mul_mcDataObjective (model : LVMGPCorrectionModel d M)
    (w_u w_f w_b : ℝ) (z₀ : EuclideanSpace ℝ (Fin d) → Ω_E → EuclideanSpace ℝ (Fin M))
    (ωSamples : Fin N_ω → Ω_E) (D : ObservationSet d N_u N_f N_b)
    (hNu : 0 < N_u) (hNf : 0 < N_f) (hNb : 0 < N_b) (hNω : 0 < N_ω) :
    Tendsto
      (fun s : ℝ ↦
        -s * (model.withHomoscedasticVar s.toNNReal).mcDataObjective w_u w_f w_b z₀ ωSamples D)
      (𝓝[>] 0) (𝓝 (model.avgCorrectedPinnLoss w_u w_f w_b z₀ ωSamples D)) := by
  let c : ℝ := (w_u + w_f + w_b) / 2
  let L : ℝ := model.avgCorrectedPinnLoss w_u w_f w_b z₀ ωSamples D
  have hlim_log : Tendsto (fun s : ℝ ↦ s * Real.log s) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun s : ℝ ↦ s * Real.log s) 0 := Real.continuous_mul_log.continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_const : Tendsto (fun s : ℝ ↦ s * Real.log (2 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ s * Real.log (2 * Real.pi)) (𝓝 0)
        (𝓝 (0 * Real.log (2 * Real.pi))) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto
      (fun s : ℝ ↦ c * (s * Real.log (2 * Real.pi) + s * Real.log s) + L) (𝓝[>] 0) (𝓝 L) := by
    have h1 := ((hlim_const.add hlim_log).const_mul c).add_const L
    simpa using h1
  refine hlim_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
  have hσ_ne : s.toNNReal ≠ 0 := by
    intro hzero
    have hcoe : (s.toNNReal : ℝ) = 0 := congrArg NNReal.toReal hzero
    rw [Real.coe_toNNReal s hs.le] at hcoe
    linarith
  have havg : (model.withHomoscedasticVar s.toNNReal).avgCorrectedPinnLoss
      w_u w_f w_b z₀ ωSamples D = L := rfl
  rw [(model.withHomoscedasticVar s.toNNReal).mcDataObjective_homoscedastic_eq_const_sub_pinn
      w_u w_f w_b z₀ ωSamples D hσ_ne hNu hNf hNb hNω
      (model.withHomoscedasticVar_varU s.toNNReal) (model.withHomoscedasticVar_varF s.toNNReal)
      (model.withHomoscedasticVar_varB s.toNNReal),
    havg, Real.coe_toNNReal s hs.le, Real.log_mul (by positivity) hs.ne']
  have hs_ne : s ≠ 0 := hs.ne'
  dsimp only [c]
  field_simp [hs_ne]
  ring

end HomoscedasticBridge

end LVMGPCorrectionModel

/-! ### 4. Algorithm 1 Parameter Update -/

section Algorithm1

variable {P : ℕ}

/-- One parameter update step `W ← W + η • ∇L(W)` from Algorithm 1, performing gradient ascent on
the maximization objective `L = L_data - β * L_reg`. -/
noncomputable def gradientAscentStep (η : ℝ) (L : EuclideanSpace ℝ (Fin P) → ℝ)
    (W : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  W + η • gradient L W

/-- Unfolding lemma for `gradientAscentStep`. -/
theorem gradientAscentStep_def (η : ℝ) (L : EuclideanSpace ℝ (Fin P) → ℝ)
    (W : EuclideanSpace ℝ (Fin P)) :
    gradientAscentStep η L W = W + η • gradient L W := rfl

/-- Zero learning rate leaves parameters unchanged. -/
@[simp]
theorem gradientAscentStep_zero_lr (L : EuclideanSpace ℝ (Fin P) → ℝ)
    (W : EuclideanSpace ℝ (Fin P)) :
    gradientAscentStep 0 L W = W := by
  rw [gradientAscentStep_def, zero_smul, add_zero]

/-- At a stationary point (`gradient L W = 0`), a gradient ascent step leaves `W` unchanged. -/
theorem gradientAscentStep_eq_self_of_gradient_zero {η : ℝ} {L : EuclideanSpace ℝ (Fin P) → ℝ}
    {W : EuclideanSpace ℝ (Fin P)} (h : gradient L W = 0) :
    gradientAscentStep η L W = W := by
  rw [gradientAscentStep_def, h, smul_zero, add_zero]

/-- **First-order Taylor ascent guarantee**: if `L` has nonzero gradient `g` at `W`, then for all
sufficiently small positive learning rates `η ∈ (0, δ)`, taking a step `W + η • g` strictly
increases `L` by at least `(η / 2) * ‖g‖^2`. -/
theorem exists_step_bound_lt_of_hasGradientAt {L : EuclideanSpace ℝ (Fin P) → ℝ}
    {W g : EuclideanSpace ℝ (Fin P)} (hL : HasGradientAt L g W) (hg : g ≠ 0) :
    ∃ δ > 0, ∀ η, 0 < η → η < δ → L W + (η / 2) * ‖g‖ ^ 2 < L (W + η • g) := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have htend := hasGradientAt_iff_tendsto.mp hL
  have hev : ∀ᶠ W' in 𝓝 W, ‖W' - W‖⁻¹ * ‖L W' - L W - ⟪g, W' - W⟫‖ < ‖g‖ / 2 :=
    htend (Iio_mem_nhds (by positivity))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  refine ⟨r / ‖g‖, div_pos hr_pos hg_pos, fun η hη_pos hη_lt ↦ ?_⟩
  have hdist : dist (W + η • g) W < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη_pos.le]
    exact (mul_lt_mul_of_pos_right hη_lt hg_pos).trans_eq (div_mul_cancel₀ r hg_pos.ne')
  have hbound : (η * ‖g‖)⁻¹ * |L (W + η • g) - L W - η * ‖g‖ ^ 2| < ‖g‖ / 2 := by
    have hraw := hr hdist
    have hnorm : ‖(W + η • g) - W‖ = η * ‖g‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hinner : ⟪g, (W + η • g) - W⟫ = η * ‖g‖ ^ 2 := by
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    rwa [hnorm, hinner, Real.norm_eq_abs] at hraw
  have hmul : |L (W + η • g) - L W - η * ‖g‖ ^ 2| < (η / 2) * ‖g‖ ^ 2 := by
    have hscale := mul_lt_mul_of_pos_left hbound (mul_pos hη_pos hg_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hη_pos hg_pos).ne', one_mul] at hscale
    linarith [hscale]
  linarith [(abs_lt.mp hmul).1]

/-- **Algorithm 1 local ascent guarantee**: if `L` is differentiable at `W` with `gradient L W ≠ 0`,
then for all sufficiently small positive learning rates `η ∈ (0, δ)`, one step of
`gradientAscentStep` strictly increases the objective `L`. -/
theorem lt_gradientAscentStep_of_gradient_ne_zero {L : EuclideanSpace ℝ (Fin P) → ℝ}
    {W : EuclideanSpace ℝ (Fin P)} (hdiff : DifferentiableAt ℝ L W) (hg : gradient L W ≠ 0) :
    ∃ δ > 0, ∀ η, 0 < η → η < δ → L W < L (gradientAscentStep η L W) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_step_bound_lt_of_hasGradientAt hdiff.hasGradientAt hg
  refine ⟨δ, hδ_pos, fun η hη_pos hη_lt ↦ ?_⟩
  have hle : 0 ≤ (η / 2) * ‖gradient L W‖ ^ 2 := by positivity
  rw [gradientAscentStep_def]
  linarith [hδ η hη_pos hη_lt]

end Algorithm1

/-! ### 5. Concrete Non-Degenerate End-to-End Instantiation on `unitInterval1D` -/

section ConcreteWitness

/-- Concrete non-degenerate confidence-aware encoder on `d = 1, M = 1` with constant confidence
`m(x) = 1 / 2` and deterministic feature `z̄(x) = 1`. -/
noncomputable def concrete1DEncoder : ConfidenceEncoder 1 1 where
  confidence := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  feature := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  confidence_mem_Icc := fun _ _ ↦ by norm_num

/-- Every confidence coordinate of `concrete1DEncoder` is strictly less than `1`. -/
theorem concrete1DEncoder_confidence_lt_one (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    concrete1DEncoder.confidence x i < 1 := by
  change (1 / 2 : ℝ) < 1
  norm_num

/-- The pointwise KL divergence of `concrete1DEncoder` is finite everywhere on `ℝ¹`. -/
theorem concrete1DEncoder_pointwiseKL_ne_top (x : EuclideanSpace ℝ (Fin 1)) :
    concrete1DEncoder.pointwiseKL x ≠ ⊤ :=
  concrete1DEncoder.pointwiseKL_ne_top x (concrete1DEncoder_confidence_lt_one x)

/-- Exact closed-form evaluation of `(concrete1DEncoder.pointwiseKL x).toReal`. -/
theorem toReal_concrete1DEncoder_pointwiseKL (x : EuclideanSpace ℝ (Fin 1)) :
    (concrete1DEncoder.pointwiseKL x).toReal =
      (1 / 2 : ℝ) * (-1 / 2 - 2 * Real.log (1 / 2)) := by
  rw [concrete1DEncoder.toReal_pointwiseKL_eq x (concrete1DEncoder_confidence_lt_one x),
    Fin.sum_univ_one]
  change (1 / 2 : ℝ) * (((1 / 2 : ℝ) * 1) ^ 2 + (1 - 1 / 2) ^ 2 - 1 - 2 * Real.log (1 - 1 / 2)) =
    (1 / 2 : ℝ) * (-1 / 2 - 2 * Real.log (1 / 2))
  norm_num

/-- The pointwise KL divergence of `concrete1DEncoder` is strictly positive everywhere. -/
theorem concrete1DEncoder_pointwiseKL_pos (x : EuclideanSpace ℝ (Fin 1)) :
    0 < (concrete1DEncoder.pointwiseKL x).toReal := by
  rw [toReal_concrete1DEncoder_pointwiseKL]
  have hlog : Real.log (1 / 2 : ℝ) < -1 / 2 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    linarith
  linarith

private lemma isFiniteMeasure_restrict_unitInterval1D :
    IsFiniteMeasure (volume.restrict unitInterval1D) := by
  have hsub : unitInterval1D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro x hx
    rw [mem_unitInterval1D] at hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_of_nonneg hx.1]
    exact hx.2
  have hbdd : Bornology.IsBounded unitInterval1D := Metric.isBounded_closedBall.subset hsub
  exact ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩

/-- The KL regularizer integrand `(concrete1DEncoder.pointwiseKL ·).toReal` is genuinely
integrable on `unitInterval1D` with respect to Lebesgue measure. -/
theorem concrete1DEncoder_pointwiseKL_integrableOn :
    Integrable (fun x ↦ (concrete1DEncoder.pointwiseKL x).toReal)
      (volume.restrict unitInterval1D) :=
  let _ : IsFiniteMeasure (volume.restrict unitInterval1D) :=
    isFiniteMeasure_restrict_unitInterval1D
  (Integrable.congr (integrable_const ((1 / 2 : ℝ) * (-1 / 2 - 2 * Real.log (1 / 2))))
    (Filter.Eventually.of_forall fun x ↦ (toReal_concrete1DEncoder_pointwiseKL x).symm))

/-- Concrete non-degenerate `LVMGPCorrectionModel 1 1` on `unitInterval1D` coupling
`concrete1DEncoder`, `concrete1DDecoder`, a `Real.tanh` correction network, identity misspecified
and boundary operators, and uniform nonzero aleatoric variance `v = 1 / 4`. -/
noncomputable def concrete1DLVMGPModel : LVMGPCorrectionModel 1 1 where
  domain := unitInterval1D
  encoder := concrete1DEncoder
  solDecoder := concrete1DDecoder
  corrNet := fun z₁ x ↦ Real.tanh (z₁ x 0)
  misspecOp := fun u x ↦ u x
  bdryOp := fun u x ↦ u x
  varU := fun _ ↦ 1 / 4
  varF := fun _ ↦ 1 / 4
  varB := fun _ ↦ 1 / 4

/-- Constant 1D latent prior `z₀(x, ω) = ω` indexed by `ω : ℝ`. -/
noncomputable def concrete1DPrior (_x : EuclideanSpace ℝ (Fin 1)) (ω : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ ω)

/-- Concrete 1-point observation dataset on `unitInterval1D` at `x = 0`. -/
def concrete1DObservations : ObservationSet 1 1 1 1 where
  uSample := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  fSample := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
  bSample := ⟨fun _ ↦ 0, fun _ ↦ 0⟩

/-- Concrete 1-sample Monte Carlo latent realization `ω₀ = 0`. -/
def concrete1DOmegaSamples : Fin 1 → ℝ := fun _ ↦ 0

/-- Exact evaluation of `concrete1DLVMGPModel.solMean` on `concrete1DPrior`. -/
theorem concrete1DLVMGPModel_solMean_const (x : EuclideanSpace ℝ (Fin 1)) (ω : ℝ) :
    concrete1DLVMGPModel.solMean concrete1DPrior x ω = mish (1 + ω) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 + ω) / 2)
  have hlat : concrete1DLVMGPModel.latentField concrete1DPrior ω = fun _ ↦ c := by
    ext y i
    rw [concrete1DLVMGPModel.latentField_apply]
    change (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * ω = (1 + ω) / 2
    ring
  rw [LVMGPCorrectionModel.solMean_def]
  change concrete1DDecoder.eval unitInterval1D
      (concrete1DLVMGPModel.latentField concrete1DPrior ω) x 0 = mish (1 + ω)
  rw [hlat, eval_concrete1DDecoder_const]
  congr 1
  change 2 * ((1 + ω) / 2) = 1 + ω
  ring

/-- Exact evaluation of `concrete1DLVMGPModel.forceMean` on `concrete1DPrior`. -/
theorem concrete1DLVMGPModel_forceMean_const (x : EuclideanSpace ℝ (Fin 1)) (ω : ℝ) :
    concrete1DLVMGPModel.forceMean concrete1DPrior x ω =
      mish (1 + ω) + Real.tanh ((1 + ω) / 2) := by
  rw [LVMGPCorrectionModel.forceMean_def, LVMGPCorrectionModel.corrMean_def]
  change concrete1DLVMGPModel.solMean concrete1DPrior x ω +
      Real.tanh (concrete1DLVMGPModel.latentField concrete1DPrior ω x 0) =
    mish (1 + ω) + Real.tanh ((1 + ω) / 2)
  rw [concrete1DLVMGPModel_solMean_const, concrete1DLVMGPModel.latentField_apply]
  congr 2
  change (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * ω = (1 + ω) / 2
  ring

/-- The aleatoric forcing variance of `concrete1DLVMGPModel` equals `1 / 4` everywhere. -/
theorem concrete1DLVMGPModel_variance_condLawF (x : EuclideanSpace ℝ (Fin 1)) (ω : ℝ) :
    Var[id; concrete1DLVMGPModel.condLawF concrete1DPrior x ω] = (1 / 4 : ℝ) := by
  rw [concrete1DLVMGPModel.variance_condLawF_eq]
  change ((1 / 4 : NNReal) : ℝ) = 1 / 4
  norm_num

/-- Exact closed-form evaluation of `avgCorrectedPinnLoss` on `concrete1DLVMGPModel`. -/
theorem concrete1DLVMGPModel_avgCorrectedPinnLoss_eq :
    concrete1DLVMGPModel.avgCorrectedPinnLoss 1 1 1 concrete1DPrior concrete1DOmegaSamples
        concrete1DObservations =
      (1 / 2 : ℝ) * ((mish 1 + Real.tanh (1 / 2)) ^ 2 + 2 * mish 1 ^ 2) := by
  rw [LVMGPCorrectionModel.avgCorrectedPinnLoss_def, Fin.sum_univ_one,
    pinnTotalLoss_def, pinnResidualLoss_def, pinnBoundaryLoss_def, pinnDataLoss_def]
  simp_rw [correctedOperator_def, ← LVMGPCorrectionModel.forceMean_def]
  simp only [Fin.sum_univ_one, concrete1DOmegaSamples, concrete1DObservations,
    Nat.cast_one, div_one, one_mul]
  have h1 := concrete1DLVMGPModel_solMean_const (0 : EuclideanSpace ℝ (Fin 1)) 0
  have h2 := concrete1DLVMGPModel_forceMean_const (0 : EuclideanSpace ℝ (Fin 1)) 0
  change (1 / 2 : ℝ) * (concrete1DLVMGPModel.forceMean concrete1DPrior 0 0 - 0) ^ 2 +
    (1 / 2 : ℝ) * (concrete1DLVMGPModel.solMean concrete1DPrior 0 0 - 0) ^ 2 +
    (1 / 2 : ℝ) * (concrete1DLVMGPModel.solMean concrete1DPrior 0 0 - 0) ^ 2 = _
  rw [h1, h2]
  norm_num
  ring

/-- The sample-averaged corrected PINN loss of `concrete1DLVMGPModel` is strictly positive,
confirming non-degeneracy of the concrete instantiation. -/
theorem concrete1DLVMGPModel_avgCorrectedPinnLoss_pos :
    0 < concrete1DLVMGPModel.avgCorrectedPinnLoss 1 1 1 concrete1DPrior concrete1DOmegaSamples
      concrete1DObservations := by
  rw [concrete1DLVMGPModel_avgCorrectedPinnLoss_eq]
  have hmish : 0 < mish 1 := mish_pos_of_pos zero_lt_one
  positivity

/-- Exact closed-form evaluation of `mcDataObjective` on `concrete1DLVMGPModel`, showing the
homoscedastic log-variance offset and the squared PINN residuals at `ω₀ = 0`. -/
theorem concrete1DLVMGPModel_mcDataObjective_eq :
    concrete1DLVMGPModel.mcDataObjective 1 1 1 concrete1DPrior concrete1DOmegaSamples
        concrete1DObservations =
      -(3 / 2 : ℝ) * Real.log (Real.pi / 2) -
        4 * concrete1DLVMGPModel.avgCorrectedPinnLoss 1 1 1 concrete1DPrior concrete1DOmegaSamples
          concrete1DObservations := by
  have hv : (1 / 4 : NNReal) ≠ 0 := by norm_num
  have h := concrete1DLVMGPModel.mcDataObjective_homoscedastic_eq_const_sub_pinn 1 1 1
    concrete1DPrior concrete1DOmegaSamples concrete1DObservations hv
    Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [h]
  norm_num
  ring_nf

/-- Finite well-defined total training objective on `concrete1DLVMGPModel`: for `0 ≤ β`, the
regularized objective is finite (`pointwiseKL ≠ ⊤` everywhere and integrable on `unitInterval1D`)
and bounded above by `mcDataObjective`. -/
theorem concrete1DLVMGPModel_totalTrainingObjective_le {β : ℝ} (hβ : 0 ≤ β) :
    concrete1DLVMGPModel.totalTrainingObjective 1 1 1 β concrete1DPrior concrete1DOmegaSamples
        concrete1DObservations (volume.restrict unitInterval1D) ≤
      -(3 / 2 : ℝ) * Real.log (Real.pi / 2) := by
  have hle := concrete1DLVMGPModel.totalTrainingObjective_le_mcDataObjective 1 1 1 hβ
    concrete1DPrior concrete1DOmegaSamples concrete1DObservations
    (volume.restrict unitInterval1D)
  rw [concrete1DLVMGPModel_mcDataObjective_eq] at hle
  have hpinn : 0 ≤ concrete1DLVMGPModel.avgCorrectedPinnLoss 1 1 1 concrete1DPrior
      concrete1DOmegaSamples concrete1DObservations :=
    concrete1DLVMGPModel.avgCorrectedPinnLoss_nonneg zero_le_one zero_le_one zero_le_one _ _ _
  linarith

end ConcreteWitness

end Papers.arxiv_2603_24948
