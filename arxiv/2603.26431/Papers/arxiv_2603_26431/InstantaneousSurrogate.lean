module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26431.ChainRuleEIG

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Instantaneous Mutual Information Surrogate, Redundancy Identity, and Budget Bounds

This module formalizes the myopic instantaneous mutual information surrogate for multi-stage
Bayesian optimal experimental design, its exact observation-history redundancy error decomposition,
systematic overestimation of the expected information gain, active-stage and measurement-budget
lower and upper sandwich bounds, and sharpness witnesses (`arXiv:2603.26431v3`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.26431».instStageMI`, `Papers.«arxiv-2603.26431».instStageMIReal`:
  stage-$i$ instantaneous mutual information $I_{\mathrm{inst}}(\Theta; Y_i) = I(\pi_0, \kappa_i)$,
  predictive and posterior KL divergence representations, data-processing bound against trajectory
  EIG, and vanishing at zero stage sensor weights.
* `Papers.«arxiv-2603.26431».instSurrogateObjective`,
  `Papers.«arxiv-2603.26431».instSurrogateObjectiveReal`: additive $M$-stage instantaneous
  surrogate objective $J_{\mathrm{inst}} = \sum_{i = 1}^M I_{\mathrm{inst}}(\Theta; Y_i)$.
* `Papers.«arxiv-2603.26431».obsRedundancyMI`, `Papers.«arxiv-2603.26431».obsRedundancyMIReal`,
  `Papers.«arxiv-2603.26431».stageCondMI_add_obsRedundancyMI`,
  `Papers.«arxiv-2603.26431».instStageMIReal_sub_stageCondMIReal`,
  `Papers.«arxiv-2603.26431».eigObjective_trajObsKernel_le_instSurrogateObjective`,
  `Papers.«arxiv-2603.26431».instSurrogateObjectiveReal_sub_eigObjectiveReal_trajObsKernel`:
  observation-history redundancy mutual information $I(Y_i; Y_{1:i-1})$, exact extended-real and
  real stagewise and cumulative error identities, and stagewise and total EIG upper bounds.
* `Papers.«arxiv-2603.26431».activeStageCount`,
  `Papers.«arxiv-2603.26431».instSurrogateObjectiveReal_div_activeStageCount_le_and_le`,
  `Papers.«arxiv-2603.26431».activeStageCount_le_of_binary_budget`,
  `Papers.«arxiv-2603.26431».instSurrogateObjectiveReal_div_budget_le_and_le`: active sampling
  stage count $K_{\mathrm{time}}(w)$, $1 / K_{\mathrm{time}}(w)$ lower and upper bounds for relaxed
  weights in $[0, 1]$, and $1 / K$ budget bounds for discrete binary designs in $\{0, 1\}$.
* `Papers.«arxiv-2603.26431».twoStage_noiselessBool_lowerBound_tight_witness`,
  `Papers.«arxiv-2603.26431».twoStage_indepBool_upperBound_tight_witness`: sharpness witnesses
  attaining the $1 / K$ lower bound with strict overestimation and the upper bound with zero
  redundancy.

## Source correspondence

* Section 3.2 (`sections/eig_approximations.tex`, `eq:I_inst_def` and `J_inst`): instantaneous
  stage mutual information $I_{\mathrm{inst}}(\theta; y_i \mid w, u)$ and additive surrogate
  objective $J_{\mathrm{inst}}(w, u)$.
* Section 4.1 (`sections/theoretical_results.tex`, Lemma 1 `lmm:redundancy` and Proposition 1):
  two-order chain-rule redundancy identity, systematic overestimation of incremental and total EIG,
  $1 / K_{\mathrm{time}}(w)$ sandwich bounds, and $1 / K$ budget sandwich bounds under binary
  sampling designs (`sections/general_settings.tex`, Section 2.1).
-/

public section

open Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_26431

/-! ### Section 1: Instantaneous stage mutual information and additive surrogate objective -/

section InstantaneousObjective

/-- Extended-real stage-$i$ **instantaneous mutual information**
$I_{\mathrm{inst}}(\Theta; Y_i) = I(\pi_0, \kappa_i)$, replacing conditioning on past observations
by direct integration under the prior $\pi_0$. -/
noncomputable def instStageMI {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) : ℝ≥0∞ :=
  channelMutualInfo π₀ (κ i)

/-- Definitional unfolding of `instStageMI` as `channelMutualInfo π₀ (κ i)`. -/
theorem instStageMI_def {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) :
    instStageMI π₀ κ i = channelMutualInfo π₀ (κ i) := by rfl

/-- Identification of `instStageMI` with single-stage `eigObjective π₀ (κ i)`. -/
theorem instStageMI_eq_eigObjective {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) :
    instStageMI π₀ κ i = eigObjective π₀ (κ i) := by
  rw [instStageMI_def, eigObjective_def]

/-- Identification of `instStageMI` with `mutualInfo (π₀ ⊗ₘ κ i)`. -/
theorem instStageMI_eq_mutualInfo {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) :
    instStageMI π₀ κ i = mutualInfo (π₀ ⊗ₘ κ i) := by
  rw [instStageMI_def, channelMutualInfo_def]

/-- Forward predictive KL expectation representation of `instStageMI`:
$I_{\mathrm{inst}}(\Theta; Y_i) = \int_\Theta D(\kappa_i(\theta) \Vert \kappa_i \circ_m \pi_0)\,
\mathrm{d}\pi_0(\theta)$. -/
theorem instStageMI_eq_lintegral_klDiv_predictive {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] [MeasurableSpace.CountableOrCountablyGenerated Θ Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) [IsMarkovKernel (κ i)] :
    instStageMI π₀ κ i = ∫⁻ θ, klDiv (κ i θ) (κ i ∘ₘ π₀) ∂π₀ :=
  channelMutualInfo_eq_lintegral_klDiv π₀ (κ i)

/-- Posterior-to-prior KL expectation representation of `instStageMI` on standard Borel $\Theta$:
$I_{\mathrm{inst}}(\Theta; Y_i) = \int_{\Omega_{\mathrm{obs}}}
D((\kappa_i^\dagger \pi_0)(y_i) \Vert \pi_0)\,\mathrm{d}(\kappa_i \circ_m \pi_0)(y_i)$. -/
theorem instStageMI_eq_lintegral_klDiv_posterior {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) [IsMarkovKernel (κ i)] :
    instStageMI π₀ κ i = ∫⁻ y, klDiv (((κ i)†π₀) y) π₀ ∂(κ i ∘ₘ π₀) := by
  rw [instStageMI_eq_eigObjective, eigObjective_eq_lintegral_klDiv_posterior]

/-- **Data-processing monotonicity of trajectory EIG over each instantaneous stage**:
$I_{\mathrm{inst}}(\Theta; Y_i) \le J_{\mathrm{EIG}}(\pi_0, \kappa_{1:M})$ for every stage $i$. -/
theorem instStageMI_le_eigObjective_trajObsKernel {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    instStageMI π₀ κ i ≤ eigObjective π₀ (trajObsKernel M κ) := by
  rw [instStageMI_eq_eigObjective, ← trajObsKernel_map_eval κ i]
  exact eigObjective_map_le π₀ (trajObsKernel M κ) (measurable_pi_apply i)

/-- Finiteness of total trajectory EIG implies finiteness of every stage's `instStageMI`. -/
theorem instStageMI_ne_top_of_eigObjective_ne_top {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {κ : Fin M → Kernel Θ Ω_obs} [∀ j, IsMarkovKernel (κ j)]
    (hfin : eigObjective π₀ (trajObsKernel M κ) ≠ ∞) (i : Fin M) :
    instStageMI π₀ κ i ≠ ∞ :=
  ne_top_of_le_ne_top hfin (instStageMI_le_eigObjective_trajObsKernel π₀ κ i)

/-- Instantaneous stage mutual information vanishes whenever all sensor weights at stage $i$ are
zero ($w_i = 0$). -/
theorem instStageMI_eq_zero_of_stageObsKernel_zero {Θ d Y : Type*}
    [MeasurableSpace Θ] [Fintype d] [DecidableEq d] [MeasurableSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1)
    {i : Fin M} (hw_zero : w i = 0) :
    instStageMI π₀ (fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)) i = 0 := by
  have hzero : stageObsKernel (κ_act i) (w i) (hw i) =
      Kernel.const Θ (Measure.dirac (fun _ ↦ (Sum.inr () : SensorObs Y))) := by
    refine Kernel.ext fun θ ↦ ?_
    rw [stageObsKernel_apply, hw_zero, Finset.sum_eq_single (fun _ : d ↦ false)]
    · simp [configWeight_zero]
    · intro η _ hη; simp [configWeight_zero, hη]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [instStageMI_def, hzero, channelMutualInfo_const]

/-- Real-valued stage-$i$ **instantaneous mutual information** `(instStageMI π₀ κ i).toReal`. -/
noncomputable def instStageMIReal {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) : ℝ :=
  (instStageMI π₀ κ i).toReal

/-- Definitional unfolding of `instStageMIReal` as `(instStageMI π₀ κ i).toReal`. -/
theorem instStageMIReal_def {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) :
    instStageMIReal π₀ κ i = (instStageMI π₀ κ i).toReal := by rfl

/-- Identification of `instStageMIReal` with single-stage `eigObjectiveReal π₀ (κ i)`. -/
theorem instStageMIReal_eq_eigObjectiveReal {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) :
    instStageMIReal π₀ κ i = eigObjectiveReal π₀ (κ i) := by
  rw [instStageMIReal_def, eigObjectiveReal_def, instStageMI_eq_eigObjective]

/-- Nonnegativity of `instStageMIReal`. -/
theorem instStageMIReal_nonneg {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) :
    0 ≤ instStageMIReal π₀ κ i := ENNReal.toReal_nonneg

/-- Real-valued forward predictive KL expectation formula for `instStageMIReal` when finite. -/
theorem instStageMIReal_eq_integral_toReal_klDiv_predictive {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] [MeasurableSpace.CountableOrCountablyGenerated Θ Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) [IsMarkovKernel (κ i)]
    (hfin : instStageMI π₀ κ i ≠ ∞) :
    instStageMIReal π₀ κ i = ∫ θ, (klDiv (κ i θ) (κ i ∘ₘ π₀)).toReal ∂π₀ := by
  have hmeas : Measurable fun θ ↦ klDiv (κ i θ) (κ i ∘ₘ π₀) := by
    simpa only [Kernel.const_apply] using
      Kernel.measurable_klDiv (κ i) (Kernel.const Θ (κ i ∘ₘ π₀))
  have hlint : (∫⁻ θ, klDiv (κ i θ) (κ i ∘ₘ π₀) ∂π₀) ≠ ∞ := by
    rwa [← instStageMI_eq_lintegral_klDiv_predictive]
  rw [instStageMIReal_def, instStageMI_eq_lintegral_klDiv_predictive,
    integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hlint)]

/-- Real-valued posterior-to-prior KL expectation formula for `instStageMIReal` when finite. -/
theorem instStageMIReal_eq_integral_toReal_klDiv_posterior {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) (i : Fin M) [IsMarkovKernel (κ i)]
    (hfin : instStageMI π₀ κ i ≠ ∞) :
    instStageMIReal π₀ κ i = ∫ y, (klDiv (((κ i)†π₀) y) π₀).toReal ∂(κ i ∘ₘ π₀) := by
  rw [instStageMIReal_eq_eigObjectiveReal,
    eigObjectiveReal_eq_integral_toReal_klDiv_posterior π₀ (κ i)
      (instStageMI_eq_eigObjective π₀ κ i ▸ hfin)]

/-- Real-valued monotonicity of trajectory EIG over each stage's `instStageMIReal` when trajectory
EIG is finite. -/
theorem instStageMIReal_le_eigObjectiveReal_trajObsKernel {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M)
    (hfin : eigObjective π₀ (trajObsKernel M κ) ≠ ∞) :
    instStageMIReal π₀ κ i ≤ eigObjectiveReal π₀ (trajObsKernel M κ) := by
  rw [instStageMIReal_def, eigObjectiveReal_def]
  exact ENNReal.toReal_mono hfin (instStageMI_le_eigObjective_trajObsKernel π₀ κ i)

/-- Real-valued instantaneous stage mutual information vanishes when $w_i = 0$. -/
theorem instStageMIReal_eq_zero_of_stageObsKernel_zero {Θ d Y : Type*}
    [MeasurableSpace Θ] [Fintype d] [DecidableEq d] [MeasurableSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1)
    {i : Fin M} (hw_zero : w i = 0) :
    instStageMIReal π₀ (fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)) i = 0 := by
  rw [instStageMIReal_def, instStageMI_eq_zero_of_stageObsKernel_zero π₀ κ_act w hw hw_zero,
    ENNReal.toReal_zero]

/-- Extended-real **instantaneous surrogate objective**
$J_{\mathrm{inst}}(\pi_0, \kappa) = \sum_{i = 1}^M I_{\mathrm{inst}}(\Theta; Y_i)$. -/
noncomputable def instSurrogateObjective {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) : ℝ≥0∞ :=
  ∑ i : Fin M, instStageMI π₀ κ i

/-- Definitional unfolding of `instSurrogateObjective` as `∑ i : Fin M, instStageMI π₀ κ i`. -/
theorem instSurrogateObjective_def {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) :
    instSurrogateObjective π₀ κ = ∑ i : Fin M, instStageMI π₀ κ i := by rfl

/-- The extended-real `instSurrogateObjective` is finite if and only if every stage's
`instStageMI` is finite. -/
theorem instSurrogateObjective_ne_top_iff {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} {π₀ : Measure Θ} {κ : Fin M → Kernel Θ Ω_obs} :
    instSurrogateObjective π₀ κ ≠ ∞ ↔ ∀ i : Fin M, instStageMI π₀ κ i ≠ ∞ := by
  rw [instSurrogateObjective_def, ne_eq, ENNReal.sum_eq_top]
  push Not
  simp

/-- Real-valued **instantaneous surrogate objective**
$J_{\mathrm{inst}}(\pi_0, \kappa) = \sum_{i = 1}^M I_{\mathrm{inst}}(\Theta; Y_i)$. -/
noncomputable def instSurrogateObjectiveReal {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) : ℝ :=
  ∑ i : Fin M, instStageMIReal π₀ κ i

/-- Definitional unfolding of `instSurrogateObjectiveReal` as
`∑ i : Fin M, instStageMIReal π₀ κ i`. -/
theorem instSurrogateObjectiveReal_def {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) :
    instSurrogateObjectiveReal π₀ κ = ∑ i : Fin M, instStageMIReal π₀ κ i := by rfl

/-- Nonnegativity of `instSurrogateObjectiveReal`. -/
theorem instSurrogateObjectiveReal_nonneg {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) :
    0 ≤ instSurrogateObjectiveReal π₀ κ :=
  Finset.sum_nonneg fun i _ ↦ instStageMIReal_nonneg π₀ κ i

/-- Compatibility of `(instSurrogateObjective π₀ κ).toReal` with `instSurrogateObjectiveReal π₀ κ`
when every stage has finite instantaneous mutual information. -/
theorem toReal_instSurrogateObjective {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} {π₀ : Measure Θ} {κ : Fin M → Kernel Θ Ω_obs}
    (hfin : ∀ i : Fin M, instStageMI π₀ κ i ≠ ∞) :
    (instSurrogateObjective π₀ κ).toReal = instSurrogateObjectiveReal π₀ κ := by
  rw [instSurrogateObjective_def, instSurrogateObjectiveReal_def,
    ENNReal.toReal_sum fun i _ ↦ hfin i]
  rfl

/-- Compatibility of `(instSurrogateObjective π₀ κ).toReal` with `instSurrogateObjectiveReal π₀ κ`
whenever total trajectory EIG is finite. -/
theorem toReal_instSurrogateObjective_of_eigObjective_ne_top {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω_obs] {M : ℕ} {π₀ : Measure Θ}
    [IsProbabilityMeasure π₀] {κ : Fin M → Kernel Θ Ω_obs} [∀ j, IsMarkovKernel (κ j)]
    (hfin : eigObjective π₀ (trajObsKernel M κ) ≠ ∞) :
    (instSurrogateObjective π₀ κ).toReal = instSurrogateObjectiveReal π₀ κ :=
  toReal_instSurrogateObjective (instStageMI_ne_top_of_eigObjective_ne_top hfin)

end InstantaneousObjective

/-! ### Section 2: Observation-history redundancy identity and overestimation bounds -/

section RedundancyIdentity

/-- Extended-real **observation-history redundancy mutual information** $I(Y_i; Y_{1:i-1})$ between
the current observation $Y_i$ and the preceding prefix $Y_{1:i-1}$ under the marginal predictive
trajectory law $(\kappa_{1:M} \circ_m \pi_0)$. -/
noncomputable def obsRedundancyMI {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (i : Fin M) : ℝ≥0∞ :=
  mutualInfo (((trajObsKernel M κ) ∘ₘ π₀).map
    (fun y ↦ (y i, fun j : Fin i.1 ↦ y (Fin.castLE i.isLt.le j))))

/-- Definitional unfolding of `obsRedundancyMI`. -/
theorem obsRedundancyMI_def {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (i : Fin M) :
    obsRedundancyMI π₀ κ i =
      mutualInfo (((trajObsKernel M κ) ∘ₘ π₀).map
        (fun y ↦ (y i, fun j : Fin i.1 ↦ y (Fin.castLE i.isLt.le j)))) := by rfl

/-- Real-valued **observation-history redundancy mutual information**
`(obsRedundancyMI π₀ κ i).toReal`. -/
noncomputable def obsRedundancyMIReal {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (i : Fin M) : ℝ :=
  (obsRedundancyMI π₀ κ i).toReal

/-- Definitional unfolding of `obsRedundancyMIReal` as `(obsRedundancyMI π₀ κ i).toReal`. -/
theorem obsRedundancyMIReal_def {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (i : Fin M) :
    obsRedundancyMIReal π₀ κ i = (obsRedundancyMI π₀ κ i).toReal := by rfl

/-- Nonnegativity of `obsRedundancyMIReal`. -/
theorem obsRedundancyMIReal_nonneg {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (i : Fin M) :
    0 ≤ obsRedundancyMIReal π₀ κ i := ENNReal.toReal_nonneg

/-- Identification of `obsRedundancyMI π₀ κ i` with the mutual information of the marginal joint law
`(prefixObsKernel κ i.1 i.isLt.le ×ₖ κ i) ∘ₘ π₀` of $(Y_{1:i-1}, Y_i)$. -/
theorem obsRedundancyMI_eq_mutualInfo_prefix_prod_curr {Θ Ω_obs : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω_obs] {M : ℕ} (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    obsRedundancyMI π₀ κ i =
      mutualInfo ((prefixObsKernel κ i.1 i.isLt.le ×ₖ κ i) ∘ₘ π₀) := by
  let proj : (Fin M → Ω_obs) → (Fin i.1 → Ω_obs) × Ω_obs :=
    fun y ↦ (fun j : Fin i.1 ↦ y (Fin.castLE i.isLt.le j), y i)
  have hproj : Measurable proj :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hlaw : ((prefixObsKernel κ i.1 i.isLt.le ×ₖ κ i) ∘ₘ π₀).map Prod.swap =
      ((trajObsKernel M κ) ∘ₘ π₀).map
        (fun y ↦ (y i, fun j : Fin i.1 ↦ y (Fin.castLE i.isLt.le j))) := by
    rw [← trajObsKernel_map_prefix_prod_eval κ i, ← Measure.map_comp _ _ hproj,
      Measure.map_map measurable_swap hproj]
    rfl
  rw [obsRedundancyMI_def, ← hlaw, mutualInfo_swap]

private lemma mutualInfo_unique_right {α U : Type*} [MeasurableSpace α] [MeasurableSpace U]
    [Unique U] (ρ : Measure (α × U)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ = 0 := by
  rw [mutualInfo_eq_zero_iff]
  refine (Measure.prod_eq fun s t hs _ ↦ ?_).symm
  by_cases ht : (default : U) ∈ t
  · have htu : t = univ := eq_univ_of_forall fun u ↦ by rwa [Unique.eq_default u]
    have hpre : s ×ˢ (univ : Set U) = Prod.fst ⁻¹' s := by ext ⟨a, _⟩; simp
    rw [htu, measure_univ, mul_one, hpre, ← Measure.map_apply measurable_fst hs]
    rfl
  · have hte : t = ∅ := eq_empty_of_forall_notMem fun u hu ↦ ht (Unique.eq_default u ▸ hu)
    simp [hte]

/-- At the initial stage ($i = 0$), the observation-history prefix is empty and `obsRedundancyMI`
vanishes. -/
@[simp, grind =]
theorem obsRedundancyMI_zero {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (hM : 0 < M) :
    obsRedundancyMI π₀ κ ⟨0, hM⟩ = 0 := by
  have hm : Measurable (fun y : Fin M → Ω_obs ↦
      (y ⟨0, hM⟩, fun j : Fin 0 ↦ y (Fin.castLE (Nat.zero_le M) j))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun j ↦ Fin.elim0 j)
  have _ : IsProbabilityMeasure (((trajObsKernel M κ) ∘ₘ π₀).map
      (fun y ↦ (y ⟨0, hM⟩, fun j : Fin 0 ↦ y (Fin.castLE (Nat.zero_le M) j)))) :=
    ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
  exact mutualInfo_unique_right _

/-- Real-valued observation-history redundancy vanishes at the initial stage ($i = 0$). -/
@[simp, grind =]
theorem obsRedundancyMIReal_zero {Θ Ω_obs : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω_obs]
    {M : ℕ} (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (hM : 0 < M) :
    obsRedundancyMIReal π₀ κ ⟨0, hM⟩ = 0 := by
  rw [obsRedundancyMIReal_def, obsRedundancyMI_zero, ENNReal.toReal_zero]

private lemma condMutualInfo_map_swap {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace α] [StandardBorelSpace β] [Nonempty α] [Nonempty β]
    (σ : Measure (γ × (α × β))) [IsProbabilityMeasure σ] :
    condMutualInfo (σ.map (Prod.map id Prod.swap)) = condMutualInfo σ := by
  let τ : Measure (γ × (β × α)) := σ.map (Prod.map id Prod.swap)
  have hfst : τ.fst = σ.fst := by
    rw [Measure.fst, Measure.fst,
      Measure.map_map measurable_fst (measurable_id.prodMap measurable_swap)]
    rfl
  have hcomp : σ.fst ⊗ₘ τ.condKernel = σ.fst ⊗ₘ (σ.condKernel.map Prod.swap) := by
    calc σ.fst ⊗ₘ τ.condKernel
      _ = τ.fst ⊗ₘ τ.condKernel := by rw [hfst]
      _ = τ := τ.disintegrate τ.condKernel
      _ = (σ.fst ⊗ₘ σ.condKernel).map (Prod.map id Prod.swap) := by
        rw [σ.disintegrate σ.condKernel]
      _ = σ.fst ⊗ₘ (σ.condKernel.map Prod.swap) :=
        (Measure.compProd_map measurable_swap).symm
  have hae := Kernel.ae_eq_of_compProd_eq hcomp
  rw [condMutualInfo_def, condMutualInfo_def, hfst]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [hz, Kernel.map_apply _ measurable_swap, mutualInfo_swap]

private lemma condMutualInfo_compProd_prod_eq_zero {Θ Y Z : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Y] [Nonempty Z]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_curr : Kernel Θ Y) [IsMarkovKernel κ_curr]
    (κ_past : Kernel Θ Z) [IsMarkovKernel κ_past] :
    condMutualInfo (π₀ ⊗ₘ (κ_curr ×ₖ κ_past)) = 0 := by
  let σ : Measure (Θ × (Y × Z)) := π₀ ⊗ₘ (κ_curr ×ₖ κ_past)
  have hfst : σ.fst = π₀ := Measure.fst_compProd π₀ (κ_curr ×ₖ κ_past)
  have hcomp : π₀ ⊗ₘ σ.condKernel = π₀ ⊗ₘ (κ_curr ×ₖ κ_past) := by
    calc π₀ ⊗ₘ σ.condKernel
      _ = σ.fst ⊗ₘ σ.condKernel := by rw [hfst]
      _ = σ := σ.disintegrate σ.condKernel
  have hae := Kernel.ae_eq_of_compProd_eq hcomp
  rw [condMutualInfo_def, hfst]
  have hzero : ∀ᵐ θ ∂π₀, mutualInfo (σ.condKernel θ) = 0 := by
    filter_upwards [hae] with θ hθ
    rw [hθ, Kernel.prod_apply, mutualInfo_prod]
  rw [lintegral_congr_ae hzero, lintegral_zero]

/-- **Exact extended-real stagewise redundancy identity**:
$I(\Theta; Y_i \mid Y_{1:i-1}) + I(Y_i; Y_{1:i-1}) = I_{\mathrm{inst}}(\Theta; Y_i)$ for every
stage $i$, proved without finiteness assumptions by expanding $I(Y_i; (\Theta, Y_{1:i-1}))$ via the
chain rule in both conditioning orders and applying conditional independence of $Y_i$ and
$Y_{1:i-1}$ given $\Theta$. -/
theorem stageCondMI_add_obsRedundancyMI {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    stageCondMI π₀ κ i + obsRedundancyMI π₀ κ i = instStageMI π₀ κ i := by
  let κ_past : Kernel Θ (Fin i.1 → Ω_obs) := prefixObsKernel κ i.1 i.isLt.le
  let κ_curr : Kernel Θ Ω_obs := κ i
  let μ₀ : Measure (Θ × ((Fin i.1 → Ω_obs) × Ω_obs)) := π₀ ⊗ₘ (κ_past ×ₖ κ_curr)
  let reord : Θ × ((Fin i.1 → Ω_obs) × Ω_obs) → Ω_obs × (Θ × (Fin i.1 → Ω_obs)) :=
    fun p ↦ (p.2.2, (p.1, p.2.1))
  have hreord : Measurable reord := by fun_prop
  let ρ : Measure (Ω_obs × (Θ × (Fin i.1 → Ω_obs))) := μ₀.map reord
  have _ : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hreord .univ, preimage_univ, measure_univ]⟩
  have hcomm := mutualInfo_chainRule_comm ρ
  have hterm1 : mutualInfo (ρ.map (fun q ↦ (q.1, q.2.1))) = instStageMI π₀ κ i := by
    have hmap : ρ.map (fun q ↦ (q.1, q.2.1)) = (π₀ ⊗ₘ κ_curr).map Prod.swap := by
      rw [Measure.map_map (by fun_prop) hreord]
      have hcomp : ((fun q : Ω_obs × (Θ × (Fin i.1 → Ω_obs)) ↦ (q.1, q.2.1)) ∘ reord) =
          Prod.swap ∘ Prod.map id Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_snd),
        ← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
    rw [hmap, mutualInfo_swap, ← channelMutualInfo_def, ← instStageMI_def]
  have hterm2 : condMutualInfo (ρ.map (fun q ↦ (q.2.1, (q.1, q.2.2)))) = 0 := by
    have hmap : ρ.map (fun q ↦ (q.2.1, (q.1, q.2.2))) = π₀ ⊗ₘ (κ_curr ×ₖ κ_past) := by
      rw [Measure.map_map (by fun_prop) hreord]
      have hcomp : ((fun q : Ω_obs × (Θ × (Fin i.1 → Ω_obs)) ↦ (q.2.1, (q.1, q.2.2))) ∘ reord) =
          Prod.map id Prod.swap := rfl
      have hswap_prod : (κ_past ×ₖ κ_curr).map Prod.swap = κ_curr ×ₖ κ_past := by
        ext θ
        rw [Kernel.map_apply _ measurable_swap, Kernel.prod_apply, Kernel.prod_apply,
          Measure.prod_swap]
      rw [hcomp, ← Measure.compProd_map measurable_swap, hswap_prod]
    have hcond : condMutualInfo (ρ.map (fun q ↦ (q.2.1, (q.1, q.2.2)))) =
        condMutualInfo (π₀ ⊗ₘ (κ_curr ×ₖ κ_past)) := by simp only [hmap]
    rw [hcond, condMutualInfo_compProd_prod_eq_zero]
  have hterm3 : mutualInfo (ρ.map (fun q ↦ (q.1, q.2.2))) = obsRedundancyMI π₀ κ i := by
    have hmap : ρ.map (fun q ↦ (q.1, q.2.2)) = ((κ_past ×ₖ κ_curr) ∘ₘ π₀).map Prod.swap := by
      rw [Measure.map_map (by fun_prop) hreord]
      have hcomp : ((fun q : Ω_obs × (Θ × (Fin i.1 → Ω_obs)) ↦ (q.1, q.2.2)) ∘ reord) =
          Prod.swap ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map measurable_swap measurable_snd, ← Measure.snd,
        Measure.snd_compProd]
    rw [hmap, mutualInfo_swap, ← obsRedundancyMI_eq_mutualInfo_prefix_prod_curr]
  have hterm4 : condMutualInfo (ρ.map (fun q ↦ (q.2.2, (q.1, q.2.1)))) = stageCondMI π₀ κ i := by
    let σ' : Measure ((Fin i.1 → Ω_obs) × (Θ × Ω_obs)) :=
      μ₀.map (fun p ↦ (p.2.1, (p.1, p.2.2)))
    have hσ'_meas : Measurable (fun p : Θ × ((Fin i.1 → Ω_obs) × Ω_obs) ↦
        (p.2.1, (p.1, p.2.2))) := by fun_prop
    have _ : IsProbabilityMeasure σ' :=
      ⟨by rw [Measure.map_apply hσ'_meas .univ, preimage_univ, measure_univ]⟩
    have hmap : ρ.map (fun q ↦ (q.2.2, (q.1, q.2.1))) = σ'.map (Prod.map id Prod.swap) := by
      rw [Measure.map_map (by fun_prop) hreord,
        Measure.map_map (measurable_id.prodMap measurable_swap) hσ'_meas]
      rfl
    have hcond : condMutualInfo (ρ.map (fun q ↦ (q.2.2, (q.1, q.2.1)))) =
        condMutualInfo (σ'.map (Prod.map id Prod.swap)) := by simp only [hmap]
    rw [hcond, condMutualInfo_map_swap, condMutualInfo_compProd_prod, stageCondMI_def]
  rw [hterm1, hterm2, add_zero, hterm3, hterm4, add_comm] at hcomm
  exact hcomm.symm

/-- At the initial stage ($i = 0$), the conditional stage increment coincides with the
instantaneous mutual information. -/
theorem stageCondMI_zero_eq_instStageMI {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (hM : 0 < M) :
    stageCondMI π₀ κ ⟨0, hM⟩ = instStageMI π₀ κ ⟨0, hM⟩ := by
  simpa only [obsRedundancyMI_zero, add_zero] using
    stageCondMI_add_obsRedundancyMI π₀ κ ⟨0, hM⟩

/-- **Stagewise overestimation bound**: each incremental conditional mutual information is bounded
above by the corresponding instantaneous stage mutual information,
$I(\Theta; Y_i \mid Y_{1:i-1}) \le I_{\mathrm{inst}}(\Theta; Y_i)$. -/
theorem stageCondMI_le_instStageMI {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    stageCondMI π₀ κ i ≤ instStageMI π₀ κ i := by
  rw [← stageCondMI_add_obsRedundancyMI π₀ κ i]
  exact le_self_add

/-- Each stage's observation-history redundancy is bounded above by `instStageMI π₀ κ i`. -/
theorem obsRedundancyMI_le_instStageMI {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M) :
    obsRedundancyMI π₀ κ i ≤ instStageMI π₀ κ i := by
  rw [← stageCondMI_add_obsRedundancyMI π₀ κ i]
  exact le_add_self

/-- Observation-history redundancy vanishes when all sensor weights at stage $i$ are zero
($w_i = 0$). -/
theorem obsRedundancyMI_eq_zero_of_stageObsKernel_zero {Θ d Y : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [Fintype d] [DecidableEq d] [MeasurableSpace Y] [StandardBorelSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1)
    {i : Fin M} (hw_zero : w i = 0) :
    obsRedundancyMI π₀ (fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)) i = 0 :=
  nonpos_iff_eq_zero.mp <|
    (obsRedundancyMI_le_instStageMI π₀ _ i).trans_eq
      (instStageMI_eq_zero_of_stageObsKernel_zero π₀ κ_act w hw hw_zero)

/-- Real-valued additive stagewise decomposition
`stageCondMIReal π₀ κ i + obsRedundancyMIReal π₀ κ i = instStageMIReal π₀ κ i` when
`instStageMI π₀ κ i ≠ ∞`. -/
theorem stageCondMIReal_add_obsRedundancyMIReal {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M)
    (hfin : instStageMI π₀ κ i ≠ ∞) :
    stageCondMIReal π₀ κ i + obsRedundancyMIReal π₀ κ i = instStageMIReal π₀ κ i := by
  have hcond_fin : stageCondMI π₀ κ i ≠ ∞ :=
    ne_top_of_le_ne_top hfin (stageCondMI_le_instStageMI π₀ κ i)
  have hred_fin : obsRedundancyMI π₀ κ i ≠ ∞ :=
    ne_top_of_le_ne_top hfin (obsRedundancyMI_le_instStageMI π₀ κ i)
  rw [instStageMIReal_def, ← stageCondMI_add_obsRedundancyMI π₀ κ i,
    ENNReal.toReal_add hcond_fin hred_fin, stageCondMIReal_def, obsRedundancyMIReal_def]

/-- **Real-valued stagewise redundancy identity**: when `instStageMI π₀ κ i ≠ ∞`,
$I_{\mathrm{inst}}(\Theta; Y_i) - I(\Theta; Y_i \mid Y_{1:i-1}) = I(Y_i; Y_{1:i-1})$. -/
theorem instStageMIReal_sub_stageCondMIReal {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M)
    (hfin : instStageMI π₀ κ i ≠ ∞) :
    instStageMIReal π₀ κ i - stageCondMIReal π₀ κ i = obsRedundancyMIReal π₀ κ i := by
  linarith [stageCondMIReal_add_obsRedundancyMIReal π₀ κ i hfin]

/-- Nonnegativity of the stagewise instantaneous approximation error when finite:
$0 \le I_{\mathrm{inst}}(\Theta; Y_i) - I(\Theta; Y_i \mid Y_{1:i-1})$. -/
theorem sub_stageCondMIReal_nonneg {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M)
    (hfin : instStageMI π₀ κ i ≠ ∞) :
    0 ≤ instStageMIReal π₀ κ i - stageCondMIReal π₀ κ i := by
  rw [instStageMIReal_sub_stageCondMIReal π₀ κ i hfin]
  exact obsRedundancyMIReal_nonneg π₀ κ i

/-- Real-valued stagewise upper bound `stageCondMIReal π₀ κ i ≤ instStageMIReal π₀ κ i` when
`instStageMI π₀ κ i ≠ ∞`. -/
theorem stageCondMIReal_le_instStageMIReal {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] (i : Fin M)
    (hfin : instStageMI π₀ κ i ≠ ∞) :
    stageCondMIReal π₀ κ i ≤ instStageMIReal π₀ κ i := by
  rw [stageCondMIReal_def, instStageMIReal_def]
  exact ENNReal.toReal_mono hfin (stageCondMI_le_instStageMI π₀ κ i)

/-- **Exact extended-real cumulative redundancy decomposition**:
$J_{\mathrm{EIG}}(\pi_0, \kappa_{1:M}) + \sum_{i = 1}^M I(Y_i; Y_{1:i-1}) =
J_{\mathrm{inst}}(\pi_0, \kappa)$. -/
theorem eigObjective_trajObsKernel_add_sum_obsRedundancyMI {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] :
    eigObjective π₀ (trajObsKernel M κ) + ∑ i : Fin M, obsRedundancyMI π₀ κ i =
      instSurrogateObjective π₀ κ := by
  rw [eigObjective_trajObsKernel_eq_sum_stageCondMI, ← Finset.sum_add_distrib,
    instSurrogateObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ stageCondMI_add_obsRedundancyMI π₀ κ i

/-- **Total expected information gain upper bound**: the instantaneous surrogate systematically
bounds the exact multi-stage expected information gain from above,
$J_{\mathrm{EIG}}(\pi_0, \kappa_{1:M}) \le J_{\mathrm{inst}}(\pi_0, \kappa)$. -/
theorem eigObjective_trajObsKernel_le_instSurrogateObjective {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)] :
    eigObjective π₀ (trajObsKernel M κ) ≤ instSurrogateObjective π₀ κ := by
  rw [← eigObjective_trajObsKernel_add_sum_obsRedundancyMI π₀ κ]
  exact le_self_add

/-- Total trajectory EIG is finite if and only if every stage's instantaneous mutual information is
finite. -/
theorem eigObjective_trajObsKernel_ne_top_iff {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {κ : Fin M → Kernel Θ Ω_obs} [∀ j, IsMarkovKernel (κ j)] :
    eigObjective π₀ (trajObsKernel M κ) ≠ ∞ ↔ ∀ i : Fin M, instStageMI π₀ κ i ≠ ∞ := by
  refine ⟨instStageMI_ne_top_of_eigObjective_ne_top, fun hfin ↦ ?_⟩
  exact ne_top_of_le_ne_top (instSurrogateObjective_ne_top_iff.mpr hfin)
    (eigObjective_trajObsKernel_le_instSurrogateObjective π₀ κ)

/-- Real-valued total EIG upper bound
$J_{\mathrm{EIG}}(\pi_0, \kappa_{1:M}) \le J_{\mathrm{inst}}(\pi_0, \kappa)$ when all stage
instantaneous mutual informations are finite. -/
theorem eigObjectiveReal_trajObsKernel_le_instSurrogateObjectiveReal {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (hfin : ∀ i : Fin M, instStageMI π₀ κ i ≠ ∞) :
    eigObjectiveReal π₀ (trajObsKernel M κ) ≤ instSurrogateObjectiveReal π₀ κ := by
  rw [eigObjectiveReal_def, ← toReal_instSurrogateObjective hfin]
  exact ENNReal.toReal_mono (instSurrogateObjective_ne_top_iff.mpr hfin)
    (eigObjective_trajObsKernel_le_instSurrogateObjective π₀ κ)

/-- **Cumulative real-valued redundancy error identity**: when all stage instantaneous mutual
informations are finite,
$J_{\mathrm{inst}}(\pi_0, \kappa) - J_{\mathrm{EIG}}(\pi_0, \kappa_{1:M}) =
\sum_{i = 1}^M I(Y_i; Y_{1:i-1})$. -/
theorem instSurrogateObjectiveReal_sub_eigObjectiveReal_trajObsKernel {Θ Ω_obs : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace Ω_obs] [StandardBorelSpace Ω_obs] [Nonempty Ω_obs] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ : Fin M → Kernel Θ Ω_obs) [∀ j, IsMarkovKernel (κ j)]
    (hfin : ∀ i : Fin M, instStageMI π₀ κ i ≠ ∞) :
    instSurrogateObjectiveReal π₀ κ - eigObjectiveReal π₀ (trajObsKernel M κ) =
      ∑ i : Fin M, obsRedundancyMIReal π₀ κ i := by
  have heig_fin : eigObjective π₀ (trajObsKernel M κ) ≠ ∞ :=
    eigObjective_trajObsKernel_ne_top_iff.mpr hfin
  rw [instSurrogateObjectiveReal_def,
    eigObjectiveReal_trajObsKernel_eq_sum_stageCondMIReal π₀ κ heig_fin,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ instStageMIReal_sub_stageCondMIReal π₀ κ i (hfin i)

end RedundancyIdentity

/-! ### Section 3: Active sampling stage count and lower/upper sandwich bounds -/

section SurrogateBounds

/-- Number of **active sampling times**
$K_{\mathrm{time}}(w) = \mathrm{card}\{i \in \{1, \dots, M\} : \sum_{j} w_{i, j} > 0\}$. -/
noncomputable def activeStageCount {M : ℕ} {d : Type*} [Fintype d] (w : Fin M → d → ℝ) : ℕ :=
  Set.ncard {i : Fin M | 0 < ∑ j : d, w i j}

/-- Definitional unfolding of `activeStageCount` via `Set.ncard`. -/
theorem activeStageCount_def {M : ℕ} {d : Type*} [Fintype d] (w : Fin M → d → ℝ) :
    activeStageCount w = Set.ncard {i : Fin M | 0 < ∑ j : d, w i j} := by rfl

/-- Representation of `activeStageCount w` as the cardinality of a filtered `Finset.univ`. -/
theorem activeStageCount_eq_card_filter {M : ℕ} {d : Type*} [Fintype d] (w : Fin M → d → ℝ)
    [DecidablePred fun i : Fin M ↦ 0 < ∑ j : d, w i j] :
    activeStageCount w = (Finset.univ.filter (fun i : Fin M ↦ 0 < ∑ j : d, w i j)).card := by
  have hcoe : ((Finset.univ.filter (fun i : Fin M ↦ 0 < ∑ j : d, w i j) :
      Finset (Fin M)) : Set (Fin M)) = {i : Fin M | 0 < ∑ j : d, w i j} := by
    ext i; simp
  rw [activeStageCount_def, ← hcoe, Set.ncard_coe_finset]

/-- The active stage count never exceeds the total number of stages $M$. -/
theorem activeStageCount_le {M : ℕ} {d : Type*} [Fintype d] (w : Fin M → d → ℝ) :
    activeStageCount w ≤ M := by
  classical
  rw [activeStageCount_eq_card_filter]
  simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin M ↦ 0 < ∑ j : d, w i j)

private lemma eq_zero_of_not_sum_pos {M : ℕ} {d : Type*} [Fintype d] {w : Fin M → d → ℝ}
    (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1) {i : Fin M} (hnot : ¬ 0 < ∑ j : d, w i j) :
    w i = 0 := by
  ext j
  refine le_antisymm ?_ (hw i j).1
  exact (Finset.single_le_sum (fun k _ ↦ (hw i k).1) (Finset.mem_univ j)).trans (not_lt.mp hnot)

/-- For relaxed weights $w_{m, j} \in [0, 1]$, at least one sampling stage is active
($K_{\mathrm{time}}(w) > 0$) if and only if at least one weight $w_{i, j}$ is strictly positive. -/
theorem activeStageCount_pos_iff {M : ℕ} {d : Type*} [Fintype d] {w : Fin M → d → ℝ}
    (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1) :
    0 < activeStageCount w ↔ ∃ i j, 0 < w i j := by
  rw [activeStageCount_def, Set.ncard_pos (Set.toFinite _)]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, j, hij⟩ ↦ ⟨i, ?_⟩⟩
  · rw [Set.mem_ofPred_eq] at hi
    by_contra hall
    push Not at hall
    have hzero : w i = 0 := by
      ext j
      exact le_antisymm (hall i j) (hw i j).1
    simp [hzero] at hi
  · rw [Set.mem_ofPred_eq]
    exact lt_of_lt_of_le hij (Finset.single_le_sum (fun k _ ↦ (hw i k).1) (Finset.mem_univ j))

/-- Extended-real lower bound on trajectory EIG in terms of `activeStageCount` and
`instSurrogateObjective` for arbitrary relaxed weights $w_{m, j} \in [0, 1]$:
$J_{\mathrm{inst}}(\pi_0, \kappa_w) \le K_{\mathrm{time}}(w)\,J_{\mathrm{EIG}}(\pi_0, \kappa_w)$. -/
theorem instSurrogateObjective_le_activeStageCount_mul_eigObjective {Θ d Y : Type*}
    [MeasurableSpace Θ] [Fintype d] [DecidableEq d] [MeasurableSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1) :
    let κ := fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)
    instSurrogateObjective π₀ κ ≤
      (activeStageCount w : ℝ≥0∞) * eigObjective π₀ (trajObsKernel M κ) := by
  classical
  intro κ
  let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ 0 < ∑ j : d, w i j)
  have hcard : activeStageCount w = S.card := activeStageCount_eq_card_filter w
  have hsum_eq : instSurrogateObjective π₀ κ = ∑ i ∈ S, instStageMI π₀ κ i := by
    rw [instSurrogateObjective_def]
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
    rw [Finset.mem_filter] at hi
    have hnot : ¬ 0 < ∑ j : d, w i j := fun hpos ↦ hi ⟨Finset.mem_univ i, hpos⟩
    exact instStageMI_eq_zero_of_stageObsKernel_zero π₀ κ_act w hw
      (eq_zero_of_not_sum_pos hw hnot)
  calc instSurrogateObjective π₀ κ
    _ = ∑ i ∈ S, instStageMI π₀ κ i := hsum_eq
    _ ≤ ∑ _i ∈ S, eigObjective π₀ (trajObsKernel M κ) :=
      Finset.sum_le_sum fun i _ ↦ instStageMI_le_eigObjective_trajObsKernel π₀ κ i
    _ = (activeStageCount w : ℝ≥0∞) * eigObjective π₀ (trajObsKernel M κ) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hcard]

/-- Real-valued $1 / K_{\mathrm{time}}(w)$ lower bound for relaxed weights $w_{m, j} \in [0, 1]$
when $K_{\mathrm{time}}(w) > 0$ and trajectory EIG is finite. -/
theorem instSurrogateObjectiveReal_div_activeStageCount_le_eigObjectiveReal {Θ d Y : Type*}
    [MeasurableSpace Θ] [Fintype d] [DecidableEq d] [MeasurableSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1)
    (hactive : 0 < activeStageCount w)
    (hfin : eigObjective π₀
      (trajObsKernel M (fun m ↦ stageObsKernel (κ_act m) (w m) (hw m))) ≠ ∞) :
    let κ := fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)
    (1 / (activeStageCount w : ℝ)) * instSurrogateObjectiveReal π₀ κ ≤
      eigObjectiveReal π₀ (trajObsKernel M κ) := by
  intro κ
  have hrhs_fin : (activeStageCount w : ℝ≥0∞) * eigObjective π₀ (trajObsKernel M κ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top (activeStageCount w)) hfin
  have hle_real := ENNReal.toReal_mono hrhs_fin
    (instSurrogateObjective_le_activeStageCount_mul_eigObjective π₀ κ_act w hw)
  rw [toReal_instSurrogateObjective_of_eigObjective_ne_top hfin, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ← eigObjectiveReal_def] at hle_real
  have hpos : (0 : ℝ) < (activeStageCount w : ℝ) := Nat.cast_pos.mpr hactive
  rw [one_div, inv_mul_le_iff₀ hpos]
  exact hle_real

/-- **Instantaneous surrogate lower and upper sandwich bounds in terms of $K_{\mathrm{time}}(w)$**:
for any relaxed sampling design $w_{m, j} \in [0, 1]$ with $K_{\mathrm{time}}(w) > 0$ and finite
expected information gain,
$\frac{1}{K_{\mathrm{time}}(w)}\,J_{\mathrm{inst}}(w, u) \le J_{\mathrm{EIG}}(w, u) \le
J_{\mathrm{inst}}(w, u)$. -/
theorem instSurrogateObjectiveReal_div_activeStageCount_le_and_le {Θ d Y : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [Fintype d] [DecidableEq d] [MeasurableSpace Y] [StandardBorelSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    (w : Fin M → d → ℝ) (hw : ∀ m j, w m j ∈ Icc (0 : ℝ) 1)
    (hactive : 0 < activeStageCount w)
    (hfin : eigObjective π₀
      (trajObsKernel M (fun m ↦ stageObsKernel (κ_act m) (w m) (hw m))) ≠ ∞) :
    let κ := fun m ↦ stageObsKernel (κ_act m) (w m) (hw m)
    (1 / (activeStageCount w : ℝ)) * instSurrogateObjectiveReal π₀ κ ≤
        eigObjectiveReal π₀ (trajObsKernel M κ) ∧
      eigObjectiveReal π₀ (trajObsKernel M κ) ≤ instSurrogateObjectiveReal π₀ κ :=
  ⟨instSurrogateObjectiveReal_div_activeStageCount_le_eigObjectiveReal π₀ κ_act w hw hactive hfin,
    eigObjectiveReal_trajObsKernel_le_instSurrogateObjectiveReal π₀ _
      (instStageMI_ne_top_of_eigObjective_ne_top hfin)⟩

/-- Every binary sampling weight $w_{m, j} \in \{0, 1\}$ lies in the unit interval $[0, 1]$. -/
theorem binary_mem_Icc {M : ℕ} {d : Type*} {w : Fin M → d → ℝ}
    (hbin : ∀ i j, w i j = 0 ∨ w i j = 1) (m : Fin M) (j : d) :
    w m j ∈ Icc (0 : ℝ) 1 := by
  rcases hbin m j with h | h <;> simp [h]

/-- For discrete binary designs $w_{i, j} \in \{0, 1\}$, the active stage count
$K_{\mathrm{time}}(w)$ is bounded above by the total number of sensor activations
$\sum_{i, j} w_{i, j}$. -/
theorem activeStageCount_le_sum_of_binary {M : ℕ} {d : Type*} [Fintype d] {w : Fin M → d → ℝ}
    (hbin : ∀ i j, w i j = 0 ∨ w i j = 1) :
    (activeStageCount w : ℝ) ≤ ∑ i : Fin M, ∑ j : d, w i j := by
  classical
  let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ 0 < ∑ j : d, w i j)
  have hw_nonneg : ∀ i j, 0 ≤ w i j := fun i j ↦ (binary_mem_Icc hbin i j).1
  have hone_le : ∀ i ∈ S, (1 : ℝ) ≤ ∑ j : d, w i j := fun i hi ↦ by
    rw [Finset.mem_filter] at hi
    have hex : ∃ j : d, w i j = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ j : d, w i j = 0 := fun j ↦
        (hbin i j).resolve_right (hall j)
      simp [hzero] at hi
    rcases hex with ⟨j₀, hj₀⟩
    exact hj₀ ▸ Finset.single_le_sum (fun j _ ↦ hw_nonneg i j) (Finset.mem_univ j₀)
  calc (activeStageCount w : ℝ)
    _ = (S.card : ℝ) := by rw [activeStageCount_eq_card_filter]
    _ = ∑ _i ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ S, ∑ j : d, w i j := Finset.sum_le_sum hone_le
    _ ≤ ∑ i : Fin M, ∑ j : d, w i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hw_nonneg i j

/-- **Active stage count budget bound**: for discrete binary designs $w_{i, j} \in \{0, 1\}$
satisfying $\sum_{i = 1}^M \sum_{j} w_{i, j} \le K$, one has $K_{\mathrm{time}}(w) \le K$. -/
theorem activeStageCount_le_of_binary_budget {M : ℕ} {d : Type*} [Fintype d]
    {w : Fin M → d → ℝ} {K : ℝ}
    (hbin : ∀ i j, w i j = 0 ∨ w i j = 1)
    (hbud : ∑ i : Fin M, ∑ j : d, w i j ≤ K) :
    (activeStageCount w : ℝ) ≤ K :=
  (activeStageCount_le_sum_of_binary hbin).trans hbud

/-- **Instantaneous surrogate $1 / K$ budget sandwich bounds**: for any discrete binary sampling
design $w_{i, j} \in \{0, 1\}$ satisfying the measurement budget $\sum_{i, j} w_{i, j} \le K$ with
at least one active measurement ($K_{\mathrm{time}}(w) > 0$) and finite expected information gain,
one has $K > 0$ and
$\frac{1}{K}\,J_{\mathrm{inst}}(w, u) \le J_{\mathrm{EIG}}(w, u) \le J_{\mathrm{inst}}(w, u)$. -/
theorem instSurrogateObjectiveReal_div_budget_le_and_le {Θ d Y : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [Fintype d] [DecidableEq d] [MeasurableSpace Y] [StandardBorelSpace Y] {M : ℕ}
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (κ_act : Fin M → d → Kernel Θ Y) [∀ m j, IsMarkovKernel (κ_act m j)]
    {w : Fin M → d → ℝ} (hbin : ∀ i j, w i j = 0 ∨ w i j = 1)
    {K : ℝ} (hbud : ∑ i : Fin M, ∑ j : d, w i j ≤ K)
    (hactive : 0 < activeStageCount w)
    (hfin : eigObjective π₀
      (trajObsKernel M (fun m ↦ stageObsKernel (κ_act m) (w m) (binary_mem_Icc hbin m))) ≠ ∞) :
    let κ := fun m ↦ stageObsKernel (κ_act m) (w m) (binary_mem_Icc hbin m)
    0 < K ∧
      (1 / K) * instSurrogateObjectiveReal π₀ κ ≤ eigObjectiveReal π₀ (trajObsKernel M κ) ∧
      eigObjectiveReal π₀ (trajObsKernel M κ) ≤ instSurrogateObjectiveReal π₀ κ := by
  intro κ
  have hKtime_pos : (0 : ℝ) < (activeStageCount w : ℝ) := Nat.cast_pos.mpr hactive
  have hKtime_le : (activeStageCount w : ℝ) ≤ K := activeStageCount_le_of_binary_budget hbin hbud
  have hK_pos : 0 < K := lt_of_lt_of_le hKtime_pos hKtime_le
  have hsand := instSurrogateObjectiveReal_div_activeStageCount_le_and_le
    π₀ κ_act w (binary_mem_Icc hbin) hactive hfin
  have hdiv_le : (1 / K) * instSurrogateObjectiveReal π₀ κ ≤
      (1 / (activeStageCount w : ℝ)) * instSurrogateObjectiveReal π₀ κ :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hKtime_pos hKtime_le)
      (instSurrogateObjectiveReal_nonneg π₀ κ)
  exact ⟨hK_pos, hdiv_le.trans hsand.1, hsand.2⟩

end SurrogateBounds

/-! ### Section 4: Sharpness and non-vacuity witnesses -/

section SharpnessWitnesses

private def singleSensorInl {Y : Type*} (y : Y) : Fin 1 → SensorObs Y :=
  fun _ ↦ Sum.inl y

private def singleSensorRetBool (z : Fin 1 → SensorObs Bool) : Bool :=
  Sum.elim id (fun _ ↦ false) (z 0)

private lemma measurable_singleSensorInl {Y : Type*} [MeasurableSpace Y] :
    Measurable (singleSensorInl (Y := Y)) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_inl

private lemma measurable_singleSensorRetBool : Measurable singleSensorRetBool :=
  (measurable_id.sumElim measurable_const).comp (measurable_pi_apply 0)

private lemma singleSensorRetBool_comp_inl :
    singleSensorRetBool ∘ singleSensorInl = (id : Bool → Bool) := by
  ext b; rfl

private lemma pi_dirac {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (f : ∀ i, α i) :
    Measure.pi (fun i ↦ Measure.dirac (f i)) = Measure.dirac f := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' f (MeasurableSet.univ_pi hs)]
  by_cases hall : ∀ i : ι, f i ∈ s i
  · have hmem : f ∈ univ.pi s := fun i _ ↦ hall i
    rw [indicator_of_mem hmem, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Measure.dirac_apply' _ (hs i), indicator_of_mem (hall i), Pi.one_apply]).symm
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hnot : f ∉ univ.pi s := fun h ↦ hi₀ (h i₀ (mem_univ i₀))
    rw [indicator_of_notMem hnot]
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      rw [Measure.dirac_apply' _ (hs i₀), indicator_of_notMem hi₀])).symm

private lemma stageObsKernel_unit_one_eq_map {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (κ₀ : Kernel Θ Y) [IsMarkovKernel κ₀]
    (hw : ∀ _ : Fin 1, (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    stageObsKernel (fun _ : Fin 1 ↦ κ₀) (fun _ : Fin 1 ↦ (1 : ℝ)) hw =
      κ₀.map singleSensorInl := by
  have h1 : stageObsKernel (fun _ : Fin 1 ↦ κ₀) (fun _ : Fin 1 ↦ (1 : ℝ)) hw =
      configStageKernel (fun _ : Fin 1 ↦ κ₀) (fun _ : Fin 1 ↦ true) :=
    stageObsKernel_boolIndicator (fun _ : Fin 1 ↦ κ₀) (fun _ : Fin 1 ↦ true) hw
  rw [h1, configStageKernel_def]
  simp only [sensorActivationKernel_true]
  have _ : IsMarkovKernel (κ₀.map (Sum.inl : Y → SensorObs Y)) :=
    Kernel.IsMarkovKernel.map κ₀ measurable_inl
  let e : (Fin 1 → SensorObs Y) ≃ᵐ SensorObs Y :=
    MeasurableEquiv.piUnique fun _ : Fin 1 ↦ SensorObs Y
  have hpi : kernelPi (fun _ : Fin 1 ↦ κ₀.map (Sum.inl : Y → SensorObs Y)) =
      (κ₀.map (Sum.inl : Y → SensorObs Y)).map e.symm := by
    have heval := kernelPi_map_eval (fun _ : Fin 1 ↦ κ₀.map (Sum.inl : Y → SensorObs Y)) 0
    have hcomp : (fun x : Fin 1 → SensorObs Y ↦ x 0) = ⇑e := rfl
    rw [hcomp] at heval
    calc kernelPi (fun _ : Fin 1 ↦ κ₀.map (Sum.inl : Y → SensorObs Y))
      _ = ((kernelPi (fun _ : Fin 1 ↦
            κ₀.map (Sum.inl : Y → SensorObs Y))).map ⇑e).map ⇑e.symm := by
        rw [← Kernel.map_comp_right _ e.measurable e.symm.measurable,
          e.symm_comp_self, Kernel.map_id]
      _ = (κ₀.map (Sum.inl : Y → SensorObs Y)).map ⇑e.symm := by rw [heval]
  rw [hpi, ← Kernel.map_comp_right _ measurable_inl e.symm.measurable]
  rfl

private lemma eigObjective_map_singleSensorInl_bool {Θ : Type*} [MeasurableSpace Θ]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (κ₀ : Kernel Θ Bool) [IsMarkovKernel κ₀] :
    eigObjective π₀ (κ₀.map singleSensorInl) = eigObjective π₀ κ₀ := by
  have _ : IsMarkovKernel (κ₀.map singleSensorInl) :=
    Kernel.IsMarkovKernel.map κ₀ measurable_singleSensorInl
  refine le_antisymm (eigObjective_map_le π₀ κ₀ measurable_singleSensorInl) ?_
  have hret : (κ₀.map singleSensorInl).map singleSensorRetBool = κ₀ := by
    rw [← Kernel.map_comp_right _ measurable_singleSensorInl measurable_singleSensorRetBool,
      singleSensorRetBool_comp_inl, Kernel.map_id]
  simpa only [hret] using
    eigObjective_map_le π₀ (κ₀.map singleSensorInl) measurable_singleSensorRetBool

/-- **Lower-bound tightness and strict overestimation witness**: in a $2$-stage experiment with
budget $K = 2$ where both stages noiselessly observe the same `Bool` parameter under
`uniformBoolMeasure`, `activeStageCount w = 2`, the true expected information gain is
$\log 2 > 0$, the instantaneous surrogate is $2 \log 2$, the second-stage redundancy is
$I(Y_2; Y_1) = \log 2 > 0$, the $1 / K$ lower bound holds with exact equality, and the upper bound
is strict ($J_{\mathrm{EIG}} < J_{\mathrm{inst}}$). -/
theorem twoStage_noiselessBool_lowerBound_tight_witness :
    let π₀ : Measure Bool := uniformBoolMeasure
    let κ_act : Fin 2 → Fin 1 → Kernel Bool Bool := fun _ _ ↦ Kernel.id
    let w : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    have hbin : ∀ i j, w i j = 0 ∨ w i j = 1 := fun _ _ ↦ Or.inr rfl
    let κ : Fin 2 → Kernel Bool (Fin 1 → SensorObs Bool) :=
      fun m ↦ stageObsKernel (κ_act m) (w m) (binary_mem_Icc hbin m)
    (∑ i : Fin 2, ∑ j : Fin 1, w i j ≤ (2 : ℝ)) ∧
      activeStageCount w = 2 ∧
      eigObjectiveReal π₀ (trajObsKernel 2 κ) = Real.log 2 ∧
      0 < eigObjectiveReal π₀ (trajObsKernel 2 κ) ∧
      instSurrogateObjectiveReal π₀ κ = 2 * Real.log 2 ∧
      obsRedundancyMIReal π₀ κ 0 = 0 ∧
      obsRedundancyMIReal π₀ κ 1 = Real.log 2 ∧
      0 < obsRedundancyMIReal π₀ κ 1 ∧
      (1 / (2 : ℝ)) * instSurrogateObjectiveReal π₀ κ =
        eigObjectiveReal π₀ (trajObsKernel 2 κ) ∧
      eigObjectiveReal π₀ (trajObsKernel 2 κ) < instSurrogateObjectiveReal π₀ κ := by
  intro π₀ κ_act w hbin κ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbud : ∑ i : Fin 2, ∑ j : Fin 1, w i j ≤ (2 : ℝ) := by norm_num [w]
  have hact : activeStageCount w = 2 := by
    have hset : {i : Fin 2 | 0 < ∑ j : Fin 1, w i j} = univ :=
      eq_univ_of_forall fun i ↦ by simp [w]
    rw [activeStageCount_def, hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hstage_eq : ∀ m : Fin 2, κ m = (Kernel.id : Kernel Bool Bool).map singleSensorInl :=
    fun m ↦ stageObsKernel_unit_one_eq_map Kernel.id (binary_mem_Icc hbin m)
  have hinst_mi : ∀ m : Fin 2, instStageMI π₀ κ m = ENNReal.ofReal (Real.log 2) := fun m ↦ by
    rw [instStageMI_eq_eigObjective, hstage_eq m, eigObjective_map_singleSensorInl_bool,
      eigObjective_def, channelMutualInfo_uniformBoolMeasure_id]
  have hinst_real : ∀ m : Fin 2, instStageMIReal π₀ κ m = Real.log 2 := fun m ↦ by
    rw [instStageMIReal_def, hinst_mi m, ENNReal.toReal_ofReal hlog2_pos.le]
  have hsurr_real : instSurrogateObjectiveReal π₀ κ = 2 * Real.log 2 := by
    rw [instSurrogateObjectiveReal_def, Fin.sum_univ_two, hinst_real 0, hinst_real 1, two_mul]
  let diagInl : Bool → Fin 2 → Fin 1 → SensorObs Bool := fun b _ ↦ singleSensorInl b
  have hdiag_meas : Measurable diagInl :=
    measurable_pi_iff.mpr fun _ ↦ measurable_singleSensorInl
  have htraj_eq : trajObsKernel 2 κ = (Kernel.id : Kernel Bool Bool).map diagInl := by
    refine Kernel.ext fun b ↦ ?_
    rw [Kernel.map_apply _ hdiag_meas, Kernel.id_apply, Measure.map_dirac' hdiag_meas,
      trajObsKernel_apply]
    have hdirac : ∀ m : Fin 2, κ m b = Measure.dirac (singleSensorInl b) := fun m ↦ by
      rw [hstage_eq m, Kernel.map_apply _ measurable_singleSensorInl, Kernel.id_apply,
        Measure.map_dirac' measurable_singleSensorInl]
    simp_rw [hdirac]
    exact pi_dirac (diagInl b)
  have heig_eq : eigObjective π₀ (trajObsKernel 2 κ) = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ ?_
    · rw [htraj_eq]
      exact (eigObjective_map_le π₀ Kernel.id hdiag_meas).trans_eq
        (by rw [eigObjective_def, channelMutualInfo_uniformBoolMeasure_id])
    · rw [← hinst_mi 0]
      exact instStageMI_le_eigObjective_trajObsKernel π₀ κ 0
  have heig_real : eigObjectiveReal π₀ (trajObsKernel 2 κ) = Real.log 2 := by
    rw [eigObjectiveReal_def, heig_eq, ENNReal.toReal_ofReal hlog2_pos.le]
  have hred0 : obsRedundancyMIReal π₀ κ 0 = 0 := obsRedundancyMIReal_zero π₀ κ (by omega)
  have hfin_inst : ∀ m : Fin 2, instStageMI π₀ κ m ≠ ∞ := fun m ↦ by
    rw [hinst_mi m]; exact ENNReal.ofReal_ne_top
  have hsum_red := instSurrogateObjectiveReal_sub_eigObjectiveReal_trajObsKernel π₀ κ hfin_inst
  rw [Fin.sum_univ_two, hsurr_real, heig_real, hred0, zero_add] at hsum_red
  have hred1 : obsRedundancyMIReal π₀ κ 1 = Real.log 2 := by linarith
  exact ⟨hbud, hact, heig_real, heig_real ▸ hlog2_pos, hsurr_real, hred0, hred1,
    hred1 ▸ hlog2_pos, by linarith, by linarith⟩

/-- **Upper-bound tightness (zero-redundancy) witness**: in a $2$-stage experiment on
`Bool × Bool` under `uniformBoolMeasure.prod uniformBoolMeasure` where stage $0$ noiselessly
observes the first coordinate and stage $1$ noiselessly observes the independent second coordinate,
both observation-history redundancy terms vanish and $0 < J_{\mathrm{EIG}} = J_{\mathrm{inst}} =
2 \log 2$. -/
theorem twoStage_indepBool_upperBound_tight_witness :
    let π₀ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let κ_act : Fin 2 → Fin 1 → Kernel (Bool × Bool) Bool := fun m _ ↦
      Kernel.deterministic (fun p ↦ if m = 0 then p.1 else p.2)
        (by fin_cases m <;> simp [measurable_fst, measurable_snd])
    let w : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    have hbin : ∀ i j, w i j = 0 ∨ w i j = 1 := fun _ _ ↦ Or.inr rfl
    let κ : Fin 2 → Kernel (Bool × Bool) (Fin 1 → SensorObs Bool) :=
      fun m ↦ stageObsKernel (κ_act m) (w m) (binary_mem_Icc hbin m)
    activeStageCount w = 2 ∧
      obsRedundancyMIReal π₀ κ 0 = 0 ∧
      obsRedundancyMIReal π₀ κ 1 = 0 ∧
      eigObjectiveReal π₀ (trajObsKernel 2 κ) = 2 * Real.log 2 ∧
      instSurrogateObjectiveReal π₀ κ = 2 * Real.log 2 ∧
      0 < eigObjectiveReal π₀ (trajObsKernel 2 κ) ∧
      eigObjectiveReal π₀ (trajObsKernel 2 κ) = instSurrogateObjectiveReal π₀ κ := by
  intro π₀ κ_act w hbin κ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hact : activeStageCount w = 2 := by
    have hset : {i : Fin 2 | 0 < ∑ j : Fin 1, w i j} = univ :=
      eq_univ_of_forall fun i ↦ by simp [w]
    rw [activeStageCount_def, hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  let κ_fst : Kernel (Bool × Bool) Bool := κ_act 0 0
  let κ_snd : Kernel (Bool × Bool) Bool := κ_act 1 0
  have hκ0_eq : κ 0 = κ_fst.map singleSensorInl :=
    stageObsKernel_unit_one_eq_map κ_fst (binary_mem_Icc hbin 0)
  have hκ1_eq : κ 1 = κ_snd.map singleSensorInl :=
    stageObsKernel_unit_one_eq_map κ_snd (binary_mem_Icc hbin 1)
  have hfst_apply : ∀ p : Bool × Bool, κ_fst p = Measure.dirac p.1 := fun p ↦ by
    change Kernel.deterministic _ _ p = _
    rw [Kernel.deterministic_apply]; rfl
  have hsnd_apply : ∀ p : Bool × Bool, κ_snd p = Measure.dirac p.2 := fun p ↦ by
    change Kernel.deterministic _ _ p = _
    rw [Kernel.deterministic_apply]; rfl
  have hcomp_fst : κ_fst ∘ₘ π₀ = uniformBoolMeasure := by
    have hmap : κ_fst = (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)).map Prod.fst :=
      Kernel.ext fun p ↦ by
        rw [hfst_apply p, Kernel.map_apply _ measurable_fst, Kernel.id_apply,
          Measure.map_dirac' measurable_fst]
    rw [hmap, ← Measure.map_comp _ _ measurable_fst, Measure.id_comp,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hcomp_snd : κ_snd ∘ₘ π₀ = uniformBoolMeasure := by
    have hmap : κ_snd = (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)).map Prod.snd :=
      Kernel.ext fun p ↦ by
        rw [hsnd_apply p, Kernel.map_apply _ measurable_snd, Kernel.id_apply,
          Measure.map_dirac' measurable_snd]
    rw [hmap, ← Measure.map_comp _ _ measurable_snd, Measure.id_comp,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hmi_fst : eigObjective π₀ κ_fst = ENNReal.ofReal (Real.log 2) := by
    rw [eigObjective_eq_lintegral_klDiv_predictive, hcomp_fst]
    have hpt : ∀ p : Bool × Bool, klDiv (κ_fst p) uniformBoolMeasure =
        ENNReal.ofReal (Real.log 2) := fun p ↦ by
      rw [hfst_apply p, klDiv_dirac_uniformBoolMeasure]
    simp_rw [hpt, lintegral_const, measure_univ, mul_one]
  have hmi_snd : eigObjective π₀ κ_snd = ENNReal.ofReal (Real.log 2) := by
    rw [eigObjective_eq_lintegral_klDiv_predictive, hcomp_snd]
    have hpt : ∀ p : Bool × Bool, klDiv (κ_snd p) uniformBoolMeasure =
        ENNReal.ofReal (Real.log 2) := fun p ↦ by
      rw [hsnd_apply p, klDiv_dirac_uniformBoolMeasure]
    simp_rw [hpt, lintegral_const, measure_univ, mul_one]
  have hinst0 : instStageMI π₀ κ 0 = ENNReal.ofReal (Real.log 2) := by
    rw [instStageMI_eq_eigObjective, hκ0_eq, eigObjective_map_singleSensorInl_bool, hmi_fst]
  have hinst1 : instStageMI π₀ κ 1 = ENNReal.ofReal (Real.log 2) := by
    rw [instStageMI_eq_eigObjective, hκ1_eq, eigObjective_map_singleSensorInl_bool, hmi_snd]
  have hsurr_real : instSurrogateObjectiveReal π₀ κ = 2 * Real.log 2 := by
    rw [instSurrogateObjectiveReal_def, Fin.sum_univ_two, instStageMIReal_def,
      instStageMIReal_def, hinst0, hinst1, ENNReal.toReal_ofReal hlog2_pos.le, two_mul]
  let pairRet : (Fin 2 → Fin 1 → SensorObs Bool) → Bool × Bool :=
    fun y ↦ (singleSensorRetBool (y 0), singleSensorRetBool (y 1))
  have hpairRet_meas : Measurable pairRet :=
    (measurable_singleSensorRetBool.comp (measurable_pi_apply 0)).prodMk
      (measurable_singleSensorRetBool.comp (measurable_pi_apply 1))
  have htraj_ret : (trajObsKernel 2 κ).map pairRet = Kernel.id := by
    refine Kernel.ext fun p ↦ ?_
    rw [Kernel.map_apply _ hpairRet_meas, Kernel.id_apply]
    have hdirac0 : κ 0 p = Measure.dirac (singleSensorInl p.1) := by
      rw [hκ0_eq, Kernel.map_apply _ measurable_singleSensorInl, hfst_apply p,
        Measure.map_dirac' measurable_singleSensorInl]
    have hdirac1 : κ 1 p = Measure.dirac (singleSensorInl p.2) := by
      rw [hκ1_eq, Kernel.map_apply _ measurable_singleSensorInl, hsnd_apply p,
        Measure.map_dirac' measurable_singleSensorInl]
    have hfun : (fun m : Fin 2 ↦ κ m p) =
        fun m ↦ Measure.dirac (![singleSensorInl p.1, singleSensorInl p.2] m) := by
      funext m; fin_cases m
      · exact hdirac0
      · exact hdirac1
    rw [trajObsKernel_apply, hfun, pi_dirac, Measure.map_dirac' hpairRet_meas]
    rfl
  have hid_eig : eigObjective π₀ (Kernel.id : Kernel (Bool × Bool) (Bool × Bool)) =
      ENNReal.ofReal (2 * Real.log 2) := by
    rw [eigObjective_eq_lintegral_klDiv_predictive, Measure.id_comp]
    have hdirac_prod : ∀ p : Bool × Bool,
        Measure.dirac p = (Measure.dirac p.1).prod (Measure.dirac p.2) := fun p ↦ by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.dirac_apply' _ (hs.prod ht), Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ ht]
      by_cases hp1 : p.1 ∈ s <;> by_cases hp2 : p.2 ∈ t <;> simp [hp1, hp2]
    have hpt : ∀ p : Bool × Bool, klDiv (Kernel.id p) π₀ =
        ENNReal.ofReal (2 * Real.log 2) := fun p ↦ by
      rw [Kernel.id_apply, hdirac_prod p, TauCeti.klDiv_prod_prod,
        klDiv_dirac_uniformBoolMeasure, klDiv_dirac_uniformBoolMeasure,
        ← ENNReal.ofReal_add hlog2_pos.le hlog2_pos.le, two_mul]
    simp_rw [hpt, lintegral_const, measure_univ, mul_one]
  have heig_ge : ENNReal.ofReal (2 * Real.log 2) ≤ eigObjective π₀ (trajObsKernel 2 κ) := by
    rw [← hid_eig, ← htraj_ret]
    exact eigObjective_map_le π₀ (trajObsKernel 2 κ) hpairRet_meas
  have hfin_inst : ∀ m : Fin 2, instStageMI π₀ κ m ≠ ∞ := fun m ↦ by
    fin_cases m
    · simpa only [Fin.zero_eta, hinst0] using ENNReal.ofReal_ne_top
    · simpa only [Fin.mk_one, hinst1] using ENNReal.ofReal_ne_top
  have heig_le_real := eigObjectiveReal_trajObsKernel_le_instSurrogateObjectiveReal π₀ κ hfin_inst
  have heig_fin : eigObjective π₀ (trajObsKernel 2 κ) ≠ ∞ :=
    eigObjective_trajObsKernel_ne_top_iff.mpr hfin_inst
  have heig_ge_real : 2 * Real.log 2 ≤ eigObjectiveReal π₀ (trajObsKernel 2 κ) := by
    have h := ENNReal.toReal_mono heig_fin heig_ge
    rwa [ENNReal.toReal_ofReal (by positivity), ← eigObjectiveReal_def] at h
  have heig_real : eigObjectiveReal π₀ (trajObsKernel 2 κ) = 2 * Real.log 2 :=
    le_antisymm (heig_le_real.trans_eq hsurr_real) heig_ge_real
  have hred0 : obsRedundancyMIReal π₀ κ 0 = 0 := obsRedundancyMIReal_zero π₀ κ (by omega)
  have hsum_red := instSurrogateObjectiveReal_sub_eigObjectiveReal_trajObsKernel π₀ κ hfin_inst
  rw [Fin.sum_univ_two, hsurr_real, heig_real, sub_self, hred0, zero_add] at hsum_red
  exact ⟨hact, hred0, hsum_red.symm, heig_real, hsurr_real, by linarith, by linarith⟩

end SharpnessWitnesses

end Papers.arxiv_2603_26431
