module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2606_08798.NGeneMetzler

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Logistic Structural Advantage and Parametric Robustness of State Feedback

Formalization of Section 3.3 and the
state-feedback remarks of Section 4 of Ismail
Belgacem, *"State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form Lyapunov
Certificates, Monostabilization, and Delay-Uniform Stability"* (`arXiv:2606.08798`), covering:

1. **Logistic structural advantage over Hill models and control architectures**: uniform positive
   logistic production and feedforward bounds, `κ i * lam / 4` Jacobian ceiling and strict
   regulator sensitivity, Hill vanishing and `Θ(x ^ (n - 1))` Jacobian decoupling as `x → 0⁺`,
   output-multiplicative controllability loss for Hill vs global sensitivity for logistic networks,
   and Architecture A boundary degeneracy vs open-orthant strict sensitivity.
2. **Closed-form local Lyapunov application and parametric model-mismatch robustness**: exact local
   decay rate `min (γ₁ + K₁) (γ₂ + K₂)` via `LogisticGRN.signStructMatrix`, open-loop (`K = 0`)
   local stability vs failure of the global quadratic condition at benchmark parameters, exact
   error decomposition under plant-controller parameter mismatch, explicit `D(R)` mismatch bound
   vanishing at zero mismatch, and linearized and exact nonlinear ISS ultimate offset bounds.

## Main declarations

- **Logistic structural advantage vs Hill decoupling and controllability**:
  `LogisticGRN.logisticProd_mul_pos_and_le`, `LogisticGRN.feedforward_mem_Ico`,
  `LogisticGRN.feedforward_mem_Icc`, `LogisticGRN.abs_twoGeneClosedLoopJacobian_offDiag`,
  `LogisticGRN.abs_regulatoryJacobian_le`, `LogisticGRN.abs_regulatoryJacobian_pos`,
  `LogisticGRN.tendsto_hillAct_nhdsGT_zero`, `LogisticGRN.hillFeedforward_eq_deg_of_mem_act_zero`,
  `LogisticGRN.tendsto_deriv_hillAct_nhdsGT_zero`,
  `LogisticGRN.isTheta_hillAct_jacobian_nhdsGT_zero`,
  `LogisticGRN.hillOutputMult_controllability_loss`,
  `LogisticGRN.outputMultField_strictMono_control`,
  `LogisticGRN.argModulatingField_congr_of_coord_zero`,
  `LogisticGRN.argModulatingField_strictMono_on_pos_act`,
  `LogisticGRN.argModulatingField_strictAnti_on_pos_rep`.
- **Closed-form local Lyapunov application and parametric mismatch robustness**:
  `LogisticGRN.twoGeneClosedLoopJacobian_linear_norm_decay`,
  `LogisticGRN.exists_gains_twoGene_localRate_ge`,
  `LogisticGRN.twoGeneOpenLoop_localStable_not_globalCond`, `LogisticGRN.paramMismatch`,
  `LogisticGRN.perturbedPlant_eq_closedLoopField_add_paramMismatch`,
  `LogisticGRN.paramMismatchBound`, `LogisticGRN.norm_paramMismatch_le`,
  `LogisticGRN.tendsto_paramMismatchBound_zero`,
  `LogisticGRN.limsup_norm_le_of_twoGene_paramMismatch`,
  `LogisticGRN.limsup_norm_le_of_twoGene_nonlinear_paramMismatch`.

## Source correspondence

- `Paper_StateFeedback_arxiv.tex` (`arXiv:2606.08798`):
  - Section 3.3 (`\label{sec:sf_advantage}`, output-multiplicative and Architecture A remark):
    `LogisticGRN.logisticProd_mul_pos_and_le`, `LogisticGRN.feedforward_mem_Ico`,
    `LogisticGRN.abs_twoGeneClosedLoopJacobian_offDiag`, `LogisticGRN.abs_regulatoryJacobian_le`,
    `LogisticGRN.abs_regulatoryJacobian_pos`, `LogisticGRN.tendsto_hillAct_nhdsGT_zero`,
    `LogisticGRN.hillFeedforward_eq_deg_of_mem_act_zero`,
    `LogisticGRN.tendsto_deriv_hillAct_nhdsGT_zero`,
    `LogisticGRN.isTheta_hillAct_jacobian_nhdsGT_zero`,
    `LogisticGRN.hillOutputMult_controllability_loss`,
    `LogisticGRN.outputMultField_strictMono_control`,
    `LogisticGRN.argModulatingField_congr_of_coord_zero`,
    `LogisticGRN.argModulatingField_strictMono_on_pos_act`,
    `LogisticGRN.argModulatingField_strictAnti_on_pos_rep`.
  - Section 4:
    `LogisticGRN.twoGeneClosedLoopJacobian_linear_norm_decay`,
    `LogisticGRN.exists_gains_twoGene_localRate_ge`,
    `LogisticGRN.twoGeneOpenLoop_localStable_not_globalCond`, `LogisticGRN.paramMismatch`,
    `LogisticGRN.perturbedPlant_eq_closedLoopField_add_paramMismatch`,
    `LogisticGRN.paramMismatchBound`, `LogisticGRN.norm_paramMismatch_le`,
    `LogisticGRN.tendsto_paramMismatchBound_zero`,
    `LogisticGRN.limsup_norm_le_of_twoGene_paramMismatch`,
    `LogisticGRN.limsup_norm_le_of_twoGene_nonlinear_paramMismatch`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Matrix Real Set
open scoped Topology Asymptotics

/-! ### 1. Logistic Structural Advantage, Hill Decoupling, and Control Authority -/

section LogisticAdvantage

variable {ι : Type*}

/-- Uniform strict positivity and `κ i` upper bound of the logistic regulatory production rate
`κ i * logisticProd A R θ lam i xd` everywhere on `EuclideanSpace ℝ ι`. -/
theorem logisticProd_mul_pos_and_le (A R : ι → Finset ι) {κ : ι → ℝ} (θ : ι → ι → ℝ)
    (lam : ℝ) {i : ι} (hκ : 0 < κ i) (xd : EuclideanSpace ℝ ι) :
    0 < κ i * logisticProd A R θ lam i xd ∧ κ i * logisticProd A R θ lam i xd ≤ κ i :=
  ⟨mul_pos hκ (logisticProd_pos A R θ lam i xd),
    mul_le_of_le_one_right hκ.le (logisticProd_le_one A R θ lam i xd)⟩

/-- Uniform containment of `LogisticGRN.feedforward` in `[γ i * xd i - κ i, γ i * xd i)` for every
setpoint `xd`. -/
theorem feedforward_mem_Ico (A R : ι → Finset ι) {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) {i : ι} (hκ : 0 < κ i) (xd : EuclideanSpace ℝ ι) :
    feedforward A R κ γ θ lam xd i ∈ Set.Ico (γ i * xd i - κ i) (γ i * xd i) := by
  obtain ⟨hpos, hle⟩ := logisticProd_mul_pos_and_le A R θ lam hκ xd
  rw [feedforward_apply]
  exact ⟨by linarith, by linarith⟩

/-- Closed-interval containment of `LogisticGRN.feedforward` in `[γ i * xd i - κ i, γ i * xd i]`. -/
theorem feedforward_mem_Icc (A R : ι → Finset ι) {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ)
    (lam : ℝ) {i : ι} (hκ : 0 < κ i) (xd : EuclideanSpace ℝ ι) :
    feedforward A R κ γ θ lam xd i ∈ Set.Icc (γ i * xd i - κ i) (γ i * xd i) :=
  Set.Ico_subset_Icc_self (feedforward_mem_Ico A R γ θ lam hκ xd)

/-- Exact off-diagonal magnitudes, strict positivity, and `κᵢ * lam / 4` upper bounds for
`LogisticGRN.twoGeneClosedLoopJacobian`. -/
theorem abs_twoGeneClosedLoopJacobian_offDiag {κ₁ κ₂ : ℝ} (γ₁ γ₂ θ₁ θ₂ : ℝ) {lam : ℝ}
    (K₁ K₂ : ℝ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (xd : EuclideanSpace ℝ (Fin 2)) :
    |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| =
        κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1)) ∧
      |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| =
        κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0)) ∧
      0 < |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| ∧
      |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| ≤ κ₁ * lam / 4 ∧
      0 < |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| ∧
      |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| ≤ κ₂ * lam / 4 := by
  have hrep_pos := logisticRep_pos θ₂ lam (xd 1)
  have hrep_1 : 0 < 1 - logisticRep θ₂ lam (xd 1) := sub_pos.mpr (logisticRep_lt_one _ _ _)
  have hact_pos := logisticAct_pos θ₁ lam (xd 0)
  have hact_1 : 0 < 1 - logisticAct θ₁ lam (xd 0) := sub_pos.mpr (logisticAct_lt_one _ _ _)
  have h01_pos : 0 < κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1)) := by
    positivity
  have h10_pos : 0 < κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0)) := by
    positivity
  have h01_eq : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1| =
      κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1)) := by
    rw [twoGeneClosedLoopJacobian_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [show -κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1)) =
      -(κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1))) by ring,
      abs_neg, abs_of_pos h01_pos]
  have h10_eq : |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0| =
      κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0)) := by
    rw [twoGeneClosedLoopJacobian_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    exact abs_of_pos h10_pos
  have h01_le : κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1)) ≤
      κ₁ * lam / 4 := by
    calc κ₁ * lam * logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1))
        = (κ₁ * lam) * (logisticRep θ₂ lam (xd 1) * (1 - logisticRep θ₂ lam (xd 1))) := by ring
      _ ≤ (κ₁ * lam) * (1 / 4) :=
          mul_le_mul_of_nonneg_left (mul_one_sub_le_quarter _) (by positivity)
      _ = κ₁ * lam / 4 := by ring
  have h10_le : κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0)) ≤
      κ₂ * lam / 4 := by
    calc κ₂ * lam * logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0))
        = (κ₂ * lam) * (logisticAct θ₁ lam (xd 0) * (1 - logisticAct θ₁ lam (xd 0))) := by ring
      _ ≤ (κ₂ * lam) * (1 / 4) :=
          mul_le_mul_of_nonneg_left (mul_one_sub_le_quarter _) (by positivity)
      _ = κ₂ * lam / 4 := by ring
  exact ⟨h01_eq, h10_eq, h01_eq.symm ▸ h01_pos, h01_eq.symm ▸ h01_le,
    h10_eq.symm ▸ h10_pos, h10_eq.symm ▸ h10_le⟩

/-- Uniform `n`-gene upper bound `|regulatoryJacobian A R κ θ lam xd i j| ≤ κ i * lam / 4`
everywhere on `EuclideanSpace ℝ ι` when `0 ≤ κ i` and `0 ≤ lam`. -/
theorem abs_regulatoryJacobian_le [DecidableEq ι] (A R : ι → Finset ι) {κ : ι → ℝ}
    (θ : ι → ι → ℝ) {lam : ℝ} {i : ι} (hκ : 0 ≤ κ i) (hlam : 0 ≤ lam) (j : ι)
    (xd : EuclideanSpace ℝ ι) :
    |regulatoryJacobian A R κ θ lam xd i j| ≤ κ i * lam / 4 := by
  rw [regulatoryJacobian_apply, abs_mul, abs_of_nonneg hκ]
  calc κ i * |logisticProdPartial A R θ lam i j xd|
      ≤ κ i * (lam / 4) :=
        mul_le_mul_of_nonneg_left (abs_logisticProdPartial_le A R θ hlam i j xd) hκ
    _ = κ i * lam / 4 := by ring

/-- Strict positivity `0 < |regulatoryJacobian A R κ θ lam xd i j|` for every regulator
`j ∈ A i ∪ R i` everywhere on `EuclideanSpace ℝ ι` when `0 < κ i` and `0 < lam`. -/
theorem abs_regulatoryJacobian_pos [DecidableEq ι] (A R : ι → Finset ι) {κ : ι → ℝ}
    (θ : ι → ι → ℝ) {lam : ℝ} {i j : ι} (hκ : 0 < κ i) (hlam : 0 < lam)
    (hj : j ∈ A i ∪ R i) (xd : EuclideanSpace ℝ ι) :
    0 < |regulatoryJacobian A R κ θ lam xd i j| := by
  rw [regulatoryJacobian_apply, abs_mul, abs_of_pos hκ]
  exact mul_pos hκ (abs_logisticProdPartial_pos A R θ hlam hj xd)

/-- Right-hand vanishing `hillAct θ n x → 0` as `x → 0⁺` for `0 < θ` and `0 < n`. -/
theorem tendsto_hillAct_nhdsGT_zero {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) :
    Tendsto (hillAct θ n) (𝓝[>] 0) (𝓝 0) := by
  have hfun : hillAct θ n = fun x ↦ x ^ n / (x ^ n + θ ^ n) := funext (hillAct_def θ n)
  rw [hfun]
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hn.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) n (Or.inr hn.le)).tendsto
  have h0θn : 0 + θ ^ n ≠ 0 := by rw [zero_add]; exact (Real.rpow_pos_of_pos hθ n).ne'
  have hlim : Tendsto (fun x : ℝ ↦ x ^ n / (x ^ n + θ ^ n)) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.div_def, zero_add, zero_div] using
      hrpow.div (hrpow.add tendsto_const_nhds) h0θn
  exact hlim.mono_left nhdsWithin_le_nhds

/-- When any activating regulator `j ∈ A i` is zero (`xd j = 0`) with `n ≠ 0`, the Hill regulatory
production vanishes (`hillProd A R θ n i xd = 0`), forcing the additive feedforward to supply the
full degradation flux `γ i * xd i` unaided. -/
theorem hillFeedforward_eq_deg_of_mem_act_zero (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) {n : ℝ} (hn : n ≠ 0) {i j : ι} (hj : j ∈ A i)
    {xd : EuclideanSpace ℝ ι} (hxd : xd j = 0) :
    γ i * xd i - κ i * hillProd A R θ n i xd = γ i * xd i := by
  rw [hillProd_eq_zero_of_mem A R θ hn hj hxd, mul_zero, sub_zero]

/-- Derivative decoupling `deriv (hillAct θ n) x → 0` as `x → 0⁺` for Hill cooperativity `1 < n`
and threshold `0 < θ`. -/
theorem tendsto_deriv_hillAct_nhdsGT_zero {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n) :
    Tendsto (deriv (hillAct θ n)) (𝓝[>] 0) (𝓝 0) := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hrpow_n : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hn0.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) n (Or.inr hn0.le)).tendsto
  have hrpow_n1 : Tendsto (fun x : ℝ ↦ x ^ (n - 1)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hn1.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) (n - 1) (Or.inr hn1.le)).tendsto
  have hθn2 : (θ ^ n) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos hθ n).ne'
  have hform : Tendsto (fun x : ℝ ↦ n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun x : ℝ ↦ n * θ ^ n * x ^ (n - 1)) (𝓝 0) (𝓝 0) := by
      simpa using hrpow_n1.const_mul (n * θ ^ n)
    have hden : Tendsto (fun x : ℝ ↦ (x ^ n + θ ^ n) ^ 2) (𝓝 0) (𝓝 ((θ ^ n) ^ 2)) := by
      simpa [zero_add] using (hrpow_n.add tendsto_const_nhds).pow 2
    have hdiv : Tendsto (fun x : ℝ ↦ n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2)
        (𝓝 0) (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hnum.div hden hθn2
    exact hdiv.mono_left nhdsWithin_le_nhds
  refine hform.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (hasDerivAt_hillAct hθ n hx).deriv.symm

/-- Exact asymptotic decoupling scaling
`κ * (n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) =Θ[𝓝[>] 0] x ^ (n - 1)` for `κ ≠ 0`,
`0 < θ`, and `0 < n`. -/
theorem isTheta_hillAct_jacobian_nhdsGT_zero {κ θ n : ℝ} (hκ : κ ≠ 0) (hθ : 0 < θ)
    (hn : 0 < n) :
    (fun x : ℝ ↦ κ * (n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2)) =Θ[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ (n - 1)) := by
  have hθn : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  have hκn : 0 < |κ * n| := abs_pos.mpr (mul_ne_zero hκ hn.ne')
  have hmem : Ioo 0 θ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hθ
  refine ⟨Asymptotics.IsBigO.of_bound (|κ * n| / θ ^ n) ?_,
    Asymptotics.IsBigO.of_bound (4 * θ ^ n / |κ * n|) ?_⟩
  · filter_upwards [hmem] with x hx
    have hxn_pos : 0 < x ^ n := Real.rpow_pos_of_pos hx.1 n
    have hxn1_pos : 0 < x ^ (n - 1) := Real.rpow_pos_of_pos hx.1 (n - 1)
    have hden_pos : 0 < (x ^ n + θ ^ n) ^ 2 := sq_pos_of_pos (add_pos hxn_pos hθn)
    have hq_pos : 0 < θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2 :=
      div_pos (mul_pos hθn hxn1_pos) hden_pos
    have hden_ge : (θ ^ n) ^ 2 ≤ (x ^ n + θ ^ n) ^ 2 :=
      pow_le_pow_left₀ hθn.le (by linarith) 2
    have hnorm_lhs : ‖κ * (n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2)‖ =
        |κ * n| * (θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) := by
      rw [Real.norm_eq_abs,
        show κ * (n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) =
          (κ * n) * (θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) by ring,
        abs_mul, abs_of_pos hq_pos]
    rw [hnorm_lhs, Real.norm_eq_abs, abs_of_pos hxn1_pos]
    calc |κ * n| * (θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2)
        ≤ |κ * n| * (θ ^ n * x ^ (n - 1) / (θ ^ n) ^ 2) := by gcongr
      _ = (|κ * n| / θ ^ n) * x ^ (n - 1) := by field_simp [hθn.ne']
  · filter_upwards [hmem] with x hx
    have hxn_lt : x ^ n < θ ^ n := Real.rpow_lt_rpow hx.1.le hx.2 hn
    have hxn_pos : 0 < x ^ n := Real.rpow_pos_of_pos hx.1 n
    have hxn1_pos : 0 < x ^ (n - 1) := Real.rpow_pos_of_pos hx.1 (n - 1)
    have hden_pos : 0 < (x ^ n + θ ^ n) ^ 2 := sq_pos_of_pos (add_pos hxn_pos hθn)
    have hq_pos : 0 < θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2 :=
      div_pos (mul_pos hθn hxn1_pos) hden_pos
    have hden_le : (x ^ n + θ ^ n) ^ 2 ≤ 4 * (θ ^ n) ^ 2 := by
      have hsum_le : x ^ n + θ ^ n ≤ 2 * θ ^ n := by linarith
      calc (x ^ n + θ ^ n) ^ 2 ≤ (2 * θ ^ n) ^ 2 :=
            pow_le_pow_left₀ (add_pos hxn_pos hθn).le hsum_le 2
        _ = 4 * (θ ^ n) ^ 2 := by ring
    have hnorm_rhs : ‖κ * (n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2)‖ =
        |κ * n| * (θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) := by
      rw [Real.norm_eq_abs,
        show κ * (n * θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) =
          (κ * n) * (θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2) by ring,
        abs_mul, abs_of_pos hq_pos]
    rw [hnorm_rhs, Real.norm_eq_abs, abs_of_pos hxn1_pos]
    have hdiv_ge : θ ^ n * x ^ (n - 1) / (4 * (θ ^ n) ^ 2) ≤
        θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2 :=
      div_le_div_of_nonneg_left (mul_pos hθn hxn1_pos).le hden_pos hden_le
    calc x ^ (n - 1)
        = (4 * θ ^ n / |κ * n|) * (|κ * n| * (θ ^ n * x ^ (n - 1) / (4 * (θ ^ n) ^ 2))) := by
          field_simp [hθn.ne', hκn.ne']
      _ ≤ (4 * θ ^ n / |κ * n|) *
            (|κ * n| * (θ ^ n * x ^ (n - 1) / (x ^ n + θ ^ n) ^ 2)) := by
          gcongr

/-- **Exact loss of output-multiplicative controllability for Hill activation**: whenever an
activating regulator `j ∈ A i` is zero (`x j = 0`) with `n ≠ 0`, the output-multiplicative Hill
rate `κ i * u i * hillProd A R θ n i x - γ i * x i` equals `-γ i * x i` independently of `u`. -/
theorem hillOutputMult_controllability_loss (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) {n : ℝ} (hn : n ≠ 0) {i j : ι} (hj : j ∈ A i)
    {x : EuclideanSpace ℝ ι} (hx : x j = 0) (u : EuclideanSpace ℝ ι) :
    κ i * u i * hillProd A R θ n i x - γ i * x i = -γ i * x i := by
  rw [hillProd_eq_zero_of_mem A R θ hn hj hx, mul_zero, zero_sub]
  ring

/-- **Strict output-multiplicative control authority for logistic networks**: for `0 < κ i`,
`LogisticGRN.outputMultField` is strictly increasing in the control coordinate `u i` at every state
`x : EuclideanSpace ℝ ι` (including on the boundary of the positive orthant and at `x = 0`). -/
theorem outputMultField_strictMono_control [DecidableEq ι] (A R : ι → Finset ι)
    {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ) {i : ι} (hκ : 0 < κ i)
    (u : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    StrictMono fun c : ℝ ↦
      outputMultField A R κ γ θ lam (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i c)) x i := by
  intro c₁ c₂ hc
  dsimp only
  rw [outputMultField_apply, outputMultField_apply]
  have h1 : (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i c₁) : EuclideanSpace ℝ ι) i = c₁ :=
    Function.update_self i c₁ (WithLp.ofLp u)
  have h2 : (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i c₂) : EuclideanSpace ℝ ι) i = c₂ :=
    Function.update_self i c₂ (WithLp.ofLp u)
  rw [h1, h2]
  have hpos : 0 < κ i * logisticProd A R θ lam i x :=
    mul_pos hκ (logisticProd_pos A R θ lam i x)
  have hlt : c₁ * (κ i * logisticProd A R θ lam i x) <
      c₂ * (κ i * logisticProd A R θ lam i x) := mul_lt_mul_of_pos_right hc hpos
  linarith

/-- **Boundary degeneracy of argument-modulating Architecture A**: when regulator coordinate
`x j = 0`, varying the control entry `u i j` leaves `argModulatingField A R κ γ θ lam u x i`
unchanged. -/
theorem argModulatingField_congr_of_coord_zero [DecidableEq ι] (A R : ι → Finset ι)
    (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam : ℝ) (u : ι → ι → ℝ)
    {x : EuclideanSpace ℝ ι} (i : ι) {j : ι} (hx : x j = 0) (c : ℝ) :
    argModulatingField A R κ γ θ lam (Function.update u i (Function.update (u i) j c)) x i =
      argModulatingField A R κ γ θ lam u x i := by
  rw [argModulatingField_apply, argModulatingField_apply, Function.update_self]
  have hA : (∏ a ∈ A i, logisticAct (θ i a) lam (Function.update (u i) j c a * x a)) =
      ∏ a ∈ A i, logisticAct (θ i a) lam (u i a * x a) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases haj : a = j
    · subst haj; simp [hx]
    · simp [Function.update_of_ne haj]
  have hR : (∏ k ∈ R i, logisticRep (θ i k) lam (Function.update (u i) j c k * x k)) =
      ∏ k ∈ R i, logisticRep (θ i k) lam (u i k * x k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [hx]
    · simp [Function.update_of_ne hkj]
  rw [hA, hR]

/-- **Open-orthant strict sensitivity of Architecture A (activating regulator)**: when
`Disjoint (A i) (R i)`, `0 < κ i`, `0 < lam`, `j ∈ A i`, and `0 < x j`,
`argModulatingField` is strictly increasing in `u i j`. -/
theorem argModulatingField_strictMono_on_pos_act [DecidableEq ι] (A R : ι → Finset ι)
    {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (u : ι → ι → ℝ)
    {i j : ι} (hdisj : Disjoint (A i) (R i)) (hκ : 0 < κ i) (hlam : 0 < lam)
    (hj : j ∈ A i) {x : EuclideanSpace ℝ ι} (hx : 0 < x j) :
    StrictMono fun c : ℝ ↦
      argModulatingField A R κ γ θ lam (Function.update u i (Function.update (u i) j c)) x i := by
  intro c₁ c₂ hc
  dsimp only
  rw [argModulatingField_apply, argModulatingField_apply, Function.update_self,
    Function.update_self]
  have hjR : j ∉ R i := Finset.disjoint_left.mp hdisj hj
  have hR_eq : ∀ c : ℝ,
      (∏ k ∈ R i, logisticRep (θ i k) lam (Function.update (u i) j c k * x k)) =
        ∏ k ∈ R i, logisticRep (θ i k) lam (u i k * x k) := fun c ↦ by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := fun h ↦ hjR (h ▸ hk)
    simp [Function.update_of_ne hkj]
  have hA_eq : ∀ c : ℝ,
      (∏ a ∈ A i, logisticAct (θ i a) lam (Function.update (u i) j c a * x a)) =
        logisticAct (θ i j) lam (c * x j) *
          ∏ a ∈ (A i).erase j, logisticAct (θ i a) lam (u i a * x a) := fun c ↦ by
    rw [← Finset.mul_prod_erase (A i) _ hj, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have haj : a ≠ j := Finset.ne_of_mem_erase ha
    simp [Function.update_of_ne haj]
  rw [hR_eq c₁, hR_eq c₂, hA_eq c₁, hA_eq c₂]
  have hrest_pos : 0 < (∏ a ∈ (A i).erase j, logisticAct (θ i a) lam (u i a * x a)) *
      (∏ k ∈ R i, logisticRep (θ i k) lam (u i k * x k)) :=
    mul_pos (Finset.prod_pos fun _ _ ↦ logisticAct_pos _ _ _)
      (Finset.prod_pos fun _ _ ↦ logisticRep_pos _ _ _)
  have hact_lt : logisticAct (θ i j) lam (c₁ * x j) < logisticAct (θ i j) lam (c₂ * x j) :=
    logisticAct_strictMono (θ i j) hlam (mul_lt_mul_of_pos_right hc hx)
  have hprod_lt := mul_lt_mul_of_pos_right hact_lt (mul_pos hκ hrest_pos)
  nlinarith

/-- **Open-orthant strict sensitivity of Architecture A (repressing regulator)**: when
`Disjoint (A i) (R i)`, `0 < κ i`, `0 < lam`, `j ∈ R i`, and `0 < x j`,
`argModulatingField` is strictly decreasing in `u i j`. -/
theorem argModulatingField_strictAnti_on_pos_rep [DecidableEq ι] (A R : ι → Finset ι)
    {κ : ι → ℝ} (γ : ι → ℝ) (θ : ι → ι → ℝ) {lam : ℝ} (u : ι → ι → ℝ)
    {i j : ι} (hdisj : Disjoint (A i) (R i)) (hκ : 0 < κ i) (hlam : 0 < lam)
    (hj : j ∈ R i) {x : EuclideanSpace ℝ ι} (hx : 0 < x j) :
    StrictAnti fun c : ℝ ↦
      argModulatingField A R κ γ θ lam (Function.update u i (Function.update (u i) j c)) x i := by
  intro c₁ c₂ hc
  dsimp only
  rw [argModulatingField_apply, argModulatingField_apply, Function.update_self,
    Function.update_self]
  have hjA : j ∉ A i := Finset.disjoint_right.mp hdisj hj
  have hA_eq : ∀ c : ℝ,
      (∏ a ∈ A i, logisticAct (θ i a) lam (Function.update (u i) j c a * x a)) =
        ∏ a ∈ A i, logisticAct (θ i a) lam (u i a * x a) := fun c ↦ by
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have haj : a ≠ j := fun h ↦ hjA (h ▸ ha)
    simp [Function.update_of_ne haj]
  have hR_eq : ∀ c : ℝ,
      (∏ k ∈ R i, logisticRep (θ i k) lam (Function.update (u i) j c k * x k)) =
        logisticRep (θ i j) lam (c * x j) *
          ∏ k ∈ (R i).erase j, logisticRep (θ i k) lam (u i k * x k) := fun c ↦ by
    rw [← Finset.mul_prod_erase (R i) _ hj, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hA_eq c₁, hA_eq c₂, hR_eq c₁, hR_eq c₂]
  have hrest_pos : 0 < (∏ a ∈ A i, logisticAct (θ i a) lam (u i a * x a)) *
      (∏ k ∈ (R i).erase j, logisticRep (θ i k) lam (u i k * x k)) :=
    mul_pos (Finset.prod_pos fun _ _ ↦ logisticAct_pos _ _ _)
      (Finset.prod_pos fun _ _ ↦ logisticRep_pos _ _ _)
  have hrep_gt : logisticRep (θ i j) lam (c₂ * x j) < logisticRep (θ i j) lam (c₁ * x j) :=
    logisticRep_strictAnti (θ i j) hlam (mul_lt_mul_of_pos_right hc hx)
  have hprod_gt := mul_lt_mul_of_pos_right hrep_gt (mul_pos hκ hrest_pos)
  nlinarith

end LogisticAdvantage

/-! ### 2. Closed-Form Local Lyapunov Application and Parametric Model Mismatch Robustness -/

section LyapunovAndRobustness

/-- Closed-form Euclidean norm decay at rate `min (γ₁ + K₁) (γ₂ + K₂)` along solutions of the
linearized two-gene state-feedback system `e'(t) = twoGeneClosedLoopJacobian ... e(t)`. -/
theorem twoGeneClosedLoopJacobian_linear_norm_decay
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (xd : EuclideanSpace ℝ (Fin 2))
    {e : ℝ → EuclideanSpace ℝ (Fin 2)}
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt e
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd) (e t)) (Ici 0) t) :
    let A := |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1|
    let B := |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0|
    ∀ t ≥ (0 : ℝ),
      ‖e t‖ ≤ Real.sqrt (max A B / min A B) * ‖e 0‖ *
        Real.exp (-min (γ₁ + K₁) (γ₂ + K₂) * t) := by
  intro A B
  obtain ⟨hA_eq, hB_eq, hA_pos, _, hB_pos, _⟩ :=
    abs_twoGeneClosedLoopJacobian_offDiag γ₁ γ₂ θ₁ θ₂ K₁ K₂ hκ₁ hκ₂ hlam xd
  have hmat : twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd =
      signStructMatrix (γ₁ + K₁) (γ₂ + K₂) A B := by
    dsimp only [A, B]
    rw [hA_eq, hB_eq, twoGeneClosedLoopJacobian_eq_signStructMatrix]
  rw [hmat] at he
  exact norm_decay_of_linear hA_pos hB_pos he

/-- Arbitrary local convergence rate assignment: for any prescribed rate `ρ_target : ℝ`, there
exist nonnegative proportional gains `K₁, K₂ ≥ 0` achieving `ρ_target ≤ min (γ₁ + K₁) (γ₂ + K₂)`. -/
theorem exists_gains_twoGene_localRate_ge (γ₁ γ₂ ρ_target : ℝ) :
    ∃ K₁ ≥ (0 : ℝ), ∃ K₂ ≥ (0 : ℝ), ρ_target ≤ min (γ₁ + K₁) (γ₂ + K₂) := by
  refine ⟨max 0 (ρ_target - γ₁), le_max_left _ _, max 0 (ρ_target - γ₂), le_max_left _ _, ?_⟩
  exact le_min (by linarith [le_max_right 0 (ρ_target - γ₁)])
    (by linarith [le_max_right 0 (ρ_target - γ₂)])

/-- **Open-loop (`K₁ = K₂ = 0`) local vs global separation**: feedforward-only control
(`K₁ = K₂ = 0`) renders `xd` locally exponentially stable for the nonlinear two-gene closed loop,
yet at the benchmark parameters `(κ₁, κ₂, γ₁, γ₂, lam) = (1, 1, 1/2, 1/2, 5)` the global quadratic
condition fails at `K₁ = K₂ = 0`. -/
theorem twoGeneOpenLoop_localStable_not_globalCond
    (θ₁ θ₂ : ℝ) (xd : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ((twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) θ₁ θ₂ 5 0 0 xd).IsHurwitzStable ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ C ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x
              (twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) θ₁ θ₂ 5 0 0 xd (x t))
              (Set.Ici 0) t) →
          ‖x 0 - xd‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - xd‖ < r ∧ ‖x t - xd‖ ≤ C * Real.exp (-α * t) * ‖x 0 - xd‖) ∧
      ¬ ((1 : ℝ) * 1 * 5 ^ 2 / 64 < (1 / 2 + 0) * (1 / 2 + 0)) := by
  have hHurwitz := twoGeneClosedLoopJacobian_isHurwitzStable_of_nonneg θ₁ θ₂
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 5) le_rfl le_rfl xd
  have hCLM : (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) θ₁ θ₂ 5 0 0 xd)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr hHurwitz
  have hloc := ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (twoGeneClosedLoopField_at_setpoint 1 1 (1 / 2) (1 / 2) θ₁ θ₂ 5 0 0 xd)
    (hasFDerivAt_twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) θ₁ θ₂ 5 0 0 xd) hCLM
  exact ⟨⟨hHurwitz, hloc⟩, by norm_num⟩

/-- Additive parametric model-mismatch perturbation
`η i = (κhat i * fhat_i(x) - κ i * f_i(x)) - (γhat i - γ i) * x i` induced when nominal parameters
`(κ, γ, θ, lam)` are used in the controller while the plant evolves under
`(κhat, γhat, θhat, lamhat)`. -/
noncomputable def paramMismatch {ι : Type*} (A R : ι → Finset ι) (κ γ κhat γhat : ι → ℝ)
    (θ θhat : ι → ι → ℝ) (lam lamhat : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    (κhat i * logisticProd A R θhat lamhat i x - κ i * logisticProd A R θ lam i x) -
      (γhat i - γ i) * x i

/-- Unfolding identity for `LogisticGRN.paramMismatch`. -/
theorem paramMismatch_def {ι : Type*} (A R : ι → Finset ι) (κ γ κhat γhat : ι → ℝ)
    (θ θhat : ι → ι → ℝ) (lam lamhat : ℝ) (x : EuclideanSpace ℝ ι) :
    paramMismatch A R κ γ κhat γhat θ θhat lam lamhat x =
      WithLp.toLp 2 fun i ↦
        (κhat i * logisticProd A R θhat lamhat i x - κ i * logisticProd A R θ lam i x) -
          (γhat i - γ i) * x i :=
  rfl

/-- Coordinate evaluation of `LogisticGRN.paramMismatch`. -/
@[simp, grind =] theorem paramMismatch_apply {ι : Type*} (A R : ι → Finset ι)
    (κ γ κhat γhat : ι → ℝ) (θ θhat : ι → ι → ℝ) (lam lamhat : ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) :
    paramMismatch A R κ γ κhat γhat θ θhat lam lamhat x i =
      (κhat i * logisticProd A R θhat lamhat i x - κ i * logisticProd A R θ lam i x) -
        (γhat i - γ i) * x i := rfl

/-- `LogisticGRN.paramMismatch` vanishes identically when plant and nominal parameters agree. -/
@[simp, grind =] theorem paramMismatch_self {ι : Type*} (A R : ι → Finset ι) (κ γ : ι → ℝ)
    (θ : ι → ι → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    paramMismatch A R κ γ κ γ θ θ lam lam x = 0 := by ext i; simp

/-- Exact error-dynamics decomposition under parametric mismatch: the true plant under nominal
`LogisticGRN.stateFeedbackControl` equals the nominal `LogisticGRN.closedLoopField` plus
`LogisticGRN.paramMismatch`. -/
theorem perturbedPlant_eq_closedLoopField_add_paramMismatch {ι : Type*}
    (A R : ι → Finset ι) (κ γ κhat γhat : ι → ℝ) (θ θhat : ι → ι → ℝ)
    (lam lamhat : ℝ) (K : ι → ℝ) (xd x : EuclideanSpace ℝ ι) :
    additiveOpenLoopField A R κhat γhat θhat lamhat
        (stateFeedbackControl A R κ γ θ lam K xd x) x =
      closedLoopField A R κ γ θ lam K xd x +
        paramMismatch A R κ γ κhat γhat θ θhat lam lamhat x := by
  ext i
  simp only [additiveOpenLoopField_apply, stateFeedbackControl_apply, PiLp.add_apply,
    closedLoopField_apply, paramMismatch_apply]
  ring

private lemma abs_prod_sub_prod_unit {κ : Type*} (s : Finset κ) (a b : κ → ℝ)
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j ≤ 1)
    (hb0 : ∀ j ∈ s, 0 ≤ b j) (hb1 : ∀ j ∈ s, b j ≤ 1) :
    |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ ∑ j ∈ s, |a j - b j| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.sum_insert hks]
    have ha_s0 : 0 ≤ ∏ j ∈ s, a j :=
      Finset.prod_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    have ha_s1 : ∏ j ∈ s, a j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    have hb_k0 : 0 ≤ b k := hb0 k (Finset.mem_insert_self k s)
    have hb_k1 : b k ≤ 1 := hb1 k (Finset.mem_insert_self k s)
    have hid : a k * ∏ j ∈ s, a j - b k * ∏ j ∈ s, b j =
        (a k - b k) * ∏ j ∈ s, a j + b k * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    have htri := abs_add_le ((a k - b k) * ∏ j ∈ s, a j) (b k * (∏ j ∈ s, a j - ∏ j ∈ s, b j))
    rw [← hid, abs_mul, abs_mul, abs_of_nonneg ha_s0, abs_of_nonneg hb_k0] at htri
    have h1 := mul_le_of_le_one_right (abs_nonneg (a k - b k)) ha_s1
    have h2 := mul_le_of_le_one_left (abs_nonneg (∏ j ∈ s, a j - ∏ j ∈ s, b j)) hb_k1
    have h3 := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb1 j (Finset.mem_insert_of_mem hj))
    linarith

private lemma abs_logisticAct_param_sub_le {θ θhat lam lamhat z R : ℝ} (hz : |z| ≤ R) :
    |logisticAct θhat lamhat z - logisticAct θ lam z| ≤
      (1 / 4) * (|lamhat - lam| * (R + |θ|) + |lamhat| * |θhat - θ|) := by
  have heq1 : logisticAct θhat lamhat z = logisticAct 0 1 (lamhat * (z - θhat)) := by
    rw [logisticAct_def, logisticAct_def]; congr 1; ring
  have heq2 : logisticAct θ lam z = logisticAct 0 1 (lam * (z - θ)) := by
    rw [logisticAct_def, logisticAct_def]; congr 1; ring
  rw [heq1, heq2]
  have hlip := abs_logisticAct_sub_le 0 zero_le_one (lamhat * (z - θhat)) (lam * (z - θ))
  have harg : |lamhat * (z - θhat) - lam * (z - θ)| ≤
      |lamhat - lam| * (R + |θ|) + |lamhat| * |θhat - θ| := by
    rw [show lamhat * (z - θhat) - lam * (z - θ) =
      (lamhat - lam) * (z - θ) + (-(lamhat * (θhat - θ))) by ring]
    have h1 := abs_add_le ((lamhat - lam) * (z - θ)) (-(lamhat * (θhat - θ)))
    rw [abs_mul, abs_neg, abs_mul] at h1
    have hzθ : |z - θ| ≤ R + |θ| := (abs_sub z θ).trans (add_le_add hz le_rfl)
    have hmul := mul_le_mul_of_nonneg_left hzθ (abs_nonneg (lamhat - lam))
    linarith
  linarith

private lemma abs_logisticRep_param_sub_le {θ θhat lam lamhat z R : ℝ} (hz : |z| ≤ R) :
    |logisticRep θhat lamhat z - logisticRep θ lam z| ≤
      (1 / 4) * (|lamhat - lam| * (R + |θ|) + |lamhat| * |θhat - θ|) := by
  rw [logisticRep_eq_one_sub, logisticRep_eq_one_sub,
    show (1 - logisticAct θhat lamhat z) - (1 - logisticAct θ lam z) =
      -(logisticAct θhat lamhat z - logisticAct θ lam z) by ring, abs_neg]
  exact abs_logisticAct_param_sub_le hz

/-- Explicit Euclidean norm bound `D(R)` on `LogisticGRN.paramMismatch` over the closed ball
`{x | ‖x‖ ≤ R}`. -/
noncomputable def paramMismatchBound {ι : Type*} [Fintype ι] (A Rset : ι → Finset ι)
    (κ γ κhat γhat : ι → ℝ) (θ θhat : ι → ι → ℝ) (lam lamhat R : ℝ) : ℝ :=
  Real.sqrt (∑ i : ι,
    (|κhat i - κ i| +
      |κ i| * ((1 / 4) *
        ((∑ j ∈ A i, (|lamhat - lam| * (R + |θ i j|) + |lamhat| * |θhat i j - θ i j|)) +
          ∑ k ∈ Rset i, (|lamhat - lam| * (R + |θ i k|) + |lamhat| * |θhat i k - θ i k|))) +
      |γhat i - γ i| * R) ^ 2)

/-- Unfolding identity for `LogisticGRN.paramMismatchBound`. -/
theorem paramMismatchBound_def {ι : Type*} [Fintype ι] (A Rset : ι → Finset ι)
    (κ γ κhat γhat : ι → ℝ) (θ θhat : ι → ι → ℝ) (lam lamhat R : ℝ) :
    paramMismatchBound A Rset κ γ κhat γhat θ θhat lam lamhat R =
      Real.sqrt (∑ i : ι,
        (|κhat i - κ i| +
          |κ i| * ((1 / 4) *
            ((∑ j ∈ A i, (|lamhat - lam| * (R + |θ i j|) + |lamhat| * |θhat i j - θ i j|)) +
              ∑ k ∈ Rset i,
                (|lamhat - lam| * (R + |θ i k|) + |lamhat| * |θhat i k - θ i k|))) +
          |γhat i - γ i| * R) ^ 2) :=
  rfl

/-- `LogisticGRN.paramMismatchBound` is nonnegative. -/
theorem paramMismatchBound_nonneg {ι : Type*} [Fintype ι] (A Rset : ι → Finset ι)
    (κ γ κhat γhat : ι → ℝ) (θ θhat : ι → ι → ℝ) (lam lamhat R : ℝ) :
    0 ≤ paramMismatchBound A Rset κ γ κhat γhat θ θhat lam lamhat R :=
  Real.sqrt_nonneg _

/-- `LogisticGRN.paramMismatchBound` vanishes when plant and nominal parameters agree. -/
@[simp, grind =] theorem paramMismatchBound_self {ι : Type*} [Fintype ι] (A Rset : ι → Finset ι)
    (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam R : ℝ) :
    paramMismatchBound A Rset κ γ κ γ θ θ lam lam R = 0 := by simp [paramMismatchBound_def]

/-- On any bounded operating region `‖x‖ ≤ R`, `‖paramMismatch ... x‖` is bounded above by
`LogisticGRN.paramMismatchBound`. -/
theorem norm_paramMismatch_le {ι : Type*} [Fintype ι] (A Rset : ι → Finset ι)
    (κ γ κhat γhat : ι → ℝ) (θ θhat : ι → ι → ℝ) (lam lamhat R : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ R) :
    ‖paramMismatch A Rset κ γ κhat γhat θ θhat lam lamhat x‖ ≤
      paramMismatchBound A Rset κ γ κhat γhat θ θhat lam lamhat R := by
  have hcoord_le : ∀ j : ι, |x j| ≤ R := fun j ↦ by
    have hxj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    exact hxj.trans hx
  have hbound_i : ∀ i : ι,
      |paramMismatch A Rset κ γ κhat γhat θ θhat lam lamhat x i| ≤
        |κhat i - κ i| +
          |κ i| * ((1 / 4) *
            ((∑ j ∈ A i, (|lamhat - lam| * (R + |θ i j|) + |lamhat| * |θhat i j - θ i j|)) +
              ∑ k ∈ Rset i, (|lamhat - lam| * (R + |θ i k|) + |lamhat| * |θhat i k - θ i k|))) +
          |γhat i - γ i| * R := fun i ↦ by
    rw [paramMismatch_apply]
    set fhat : ℝ := logisticProd A Rset θhat lamhat i x
    set f : ℝ := logisticProd A Rset θ lam i x
    set Δf : ℝ := (1 / 4) *
      ((∑ j ∈ A i, (|lamhat - lam| * (R + |θ i j|) + |lamhat| * |θhat i j - θ i j|)) +
        ∑ k ∈ Rset i, (|lamhat - lam| * (R + |θ i k|) + |lamhat| * |θhat i k - θ i k|))
    have hfhat0 : 0 ≤ fhat := (logisticProd_pos A Rset θhat lamhat i x).le
    have hfhat1 : fhat ≤ 1 := logisticProd_le_one A Rset θhat lamhat i x
    have hsplit : (κhat i * fhat - κ i * f) - (γhat i - γ i) * x i =
        (κhat i - κ i) * fhat + κ i * (fhat - f) + (-(γhat i - γ i) * x i) := by ring
    have h1 : |(κhat i - κ i) * fhat| ≤ |κhat i - κ i| := by
      rw [abs_mul, abs_of_nonneg hfhat0]; exact mul_le_of_le_one_right (abs_nonneg _) hfhat1
    have h3 : |-(γhat i - γ i) * x i| ≤ |γhat i - γ i| * R := by
      rw [neg_mul, abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord_le i) (abs_nonneg _)
    have hf_diff : |fhat - f| ≤ Δf := by
      dsimp [fhat, f, Δf]; rw [logisticProd_def, logisticProd_def]
      set pA1 := ∏ j ∈ A i, logisticAct (θhat i j) lamhat (x j)
      set pA2 := ∏ j ∈ A i, logisticAct (θ i j) lam (x j)
      set pR1 := ∏ k ∈ Rset i, logisticRep (θhat i k) lamhat (x k)
      set pR2 := ∏ k ∈ Rset i, logisticRep (θ i k) lam (x k)
      have hpR1_0 : 0 ≤ pR1 := Finset.prod_nonneg fun _ _ ↦ (logisticRep_pos _ _ _).le
      have hpR1_1 : pR1 ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ (logisticRep_pos _ _ _).le)
        (fun _ _ ↦ (logisticRep_lt_one _ _ _).le)
      have hpA2_0 : 0 ≤ pA2 := Finset.prod_nonneg fun _ _ ↦ (logisticAct_pos _ _ _).le
      have hpA2_1 : pA2 ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ (logisticAct_pos _ _ _).le)
        (fun _ _ ↦ (logisticAct_lt_one _ _ _).le)
      have hprod_tri : |pA1 * pR1 - pA2 * pR2| ≤ |pA1 - pA2| + |pR1 - pR2| := by
        rw [show pA1 * pR1 - pA2 * pR2 = (pA1 - pA2) * pR1 + pA2 * (pR1 - pR2) by ring]
        have ha := abs_add_le ((pA1 - pA2) * pR1) (pA2 * (pR1 - pR2))
        rw [abs_mul, abs_mul, abs_of_nonneg hpR1_0, abs_of_nonneg hpA2_0] at ha
        linarith [mul_le_of_le_one_right (abs_nonneg (pA1 - pA2)) hpR1_1,
          mul_le_of_le_one_left (abs_nonneg (pR1 - pR2)) hpA2_1]
      have hA_le : |pA1 - pA2| ≤ (1 / 4) *
          ∑ j ∈ A i, (|lamhat - lam| * (R + |θ i j|) + |lamhat| * |θhat i j - θ i j|) := by
        refine (abs_prod_sub_prod_unit (A i) _ _
          (fun _ _ ↦ (logisticAct_pos _ _ _).le) (fun _ _ ↦ (logisticAct_lt_one _ _ _).le)
          (fun _ _ ↦ (logisticAct_pos _ _ _).le) (fun _ _ ↦ (logisticAct_lt_one _ _ _).le)).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ abs_logisticAct_param_sub_le (hcoord_le j)
      have hR_le : |pR1 - pR2| ≤ (1 / 4) *
          ∑ k ∈ Rset i, (|lamhat - lam| * (R + |θ i k|) + |lamhat| * |θhat i k - θ i k|) := by
        refine (abs_prod_sub_prod_unit (Rset i) _ _
          (fun _ _ ↦ (logisticRep_pos _ _ _).le) (fun _ _ ↦ (logisticRep_lt_one _ _ _).le)
          (fun _ _ ↦ (logisticRep_pos _ _ _).le) (fun _ _ ↦ (logisticRep_lt_one _ _ _).le)).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ abs_logisticRep_param_sub_le (hcoord_le k)
      linarith
    have h2 : |κ i * (fhat - f)| ≤ |κ i| * Δf := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf_diff (abs_nonneg _)
    rw [hsplit]
    have htri1 := abs_add_le ((κhat i - κ i) * fhat + κ i * (fhat - f)) (-(γhat i - γ i) * x i)
    have htri2 := abs_add_le ((κhat i - κ i) * fhat) (κ i * (fhat - f))
    linarith
  have hsq : ‖paramMismatch A Rset κ γ κhat γhat θ θhat lam lamhat x‖ ^ 2 ≤
      (paramMismatchBound A Rset κ γ κhat γhat θ θhat lam lamhat R) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, paramMismatchBound_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs (paramMismatch A Rset κ γ κhat γhat θ θhat lam lamhat x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound_i i) 2
  exact le_of_sq_le_sq hsq (paramMismatchBound_nonneg _ _ _ _ _ _ _ _ _ _ _)

private lemma tendsto_sum_zero {α κ : Type*} {l : Filter α} (s : Finset κ) (f : κ → α → ℝ)
    (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ k ∈ s, f k a) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds (x := (0 : ℝ))
  | @insert k s hks ih =>
    have h1 := hf k (Finset.mem_insert_self k s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : Tendsto (fun a ↦ f k a + ∑ j ∈ s, f j a) l (𝓝 0) := by
      simpa using h1.add h2
    exact hadd.congr fun a ↦ (Finset.sum_insert hks).symm

/-- `LogisticGRN.paramMismatchBound` vanishes continuously as `(κhat, γhat, θhat, lamhat)`
converges to the nominal parameters `(κ, γ, θ, lam)`. -/
theorem tendsto_paramMismatchBound_zero {ι : Type*} [Fintype ι] (A Rset : ι → Finset ι)
    (κ γ : ι → ℝ) (θ : ι → ι → ℝ) (lam R : ℝ) :
    Tendsto
      (fun p : (ι → ℝ) × (ι → ℝ) × (ι → ι → ℝ) × ℝ ↦
        paramMismatchBound A Rset κ γ p.1 p.2.1 θ p.2.2.1 lam p.2.2.2 R)
      (𝓝 (κ, γ, θ, lam)) (𝓝 0) := by
  let P := (ι → ℝ) × (ι → ℝ) × (ι → ι → ℝ) × ℝ
  let p₀ : P := (κ, γ, θ, lam)
  have hκ_t : ∀ i : ι, Tendsto (fun p : P ↦ |p.1 i - κ i|) (𝓝 p₀) (𝓝 0) := fun i ↦ by
    have hc : Continuous (fun p : P ↦ |p.1 i - κ i|) :=
      (((continuous_apply i).comp continuous_fst).sub continuous_const).abs
    simpa [p₀] using (hc.continuousAt (x := p₀)).tendsto
  have hγ_t : ∀ i : ι, Tendsto (fun p : P ↦ |p.2.1 i - γ i| * R) (𝓝 p₀) (𝓝 0) := fun i ↦ by
    have hc : Continuous (fun p : P ↦ |p.2.1 i - γ i| * R) :=
      ((((continuous_apply i).comp (continuous_fst.comp continuous_snd)).sub
        continuous_const).abs).mul continuous_const
    simpa [p₀] using (hc.continuousAt (x := p₀)).tendsto
  have hterm_t : ∀ i j : ι, Tendsto (fun p : P ↦
      |p.2.2.2 - lam| * (R + |θ i j|) + |p.2.2.2| * |p.2.2.1 i j - θ i j|)
      (𝓝 p₀) (𝓝 0) := fun i j ↦ by
    have hlam_c : Continuous (fun p : P ↦ p.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hθ_c : Continuous (fun p : P ↦ p.2.2.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have hc : Continuous (fun p : P ↦
        |p.2.2.2 - lam| * (R + |θ i j|) + |p.2.2.2| * |p.2.2.1 i j - θ i j|) :=
      (((hlam_c.sub continuous_const).abs).mul continuous_const).add
        (hlam_c.abs.mul ((hθ_c.sub continuous_const).abs))
    simpa [p₀] using (hc.continuousAt (x := p₀)).tendsto
  have hcoord_t : ∀ i : ι, Tendsto (fun p : P ↦
      (|p.1 i - κ i| +
        |κ i| * ((1 / 4) *
          ((∑ j ∈ A i, (|p.2.2.2 - lam| * (R + |θ i j|) + |p.2.2.2| * |p.2.2.1 i j - θ i j|)) +
            ∑ k ∈ Rset i,
              (|p.2.2.2 - lam| * (R + |θ i k|) + |p.2.2.2| * |p.2.2.1 i k - θ i k|))) +
        |p.2.1 i - γ i| * R) ^ 2) (𝓝 p₀) (𝓝 0) := fun i ↦ by
    have hsumA := tendsto_sum_zero (A i) _ fun j _ ↦ hterm_t i j
    have hsumR := tendsto_sum_zero (Rset i) _ fun k _ ↦ hterm_t i k
    have hlin := ((hκ_t i).add (((hsumA.add hsumR).const_mul (1 / 4)).const_mul |κ i|)).add
      (hγ_t i)
    simpa using hlin.pow 2
  have hsum_all := tendsto_sum_zero Finset.univ _ fun i _ ↦ hcoord_t i
  have hsqrt_t := (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsum_all
  exact hsqrt_t.congr fun p ↦
    (paramMismatchBound_def A Rset κ γ p.1 p.2.1 θ p.2.2.1 lam p.2.2.2 R).symm

/-- **Linearized ISS steady-state offset bound under parametric model mismatch**: on any bounded
operating region `‖x t‖ ≤ R`, applying `LogisticGRN.limsup_norm_le_of_signStructPerturbed` bounds
the steady-state offset by `(max A B / min A B) * (D(R) / min (γ₁ + K₁) (γ₂ + K₂))`. -/
theorem limsup_norm_le_of_twoGene_paramMismatch
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ R : ℝ}
    (κhat γhat : Fin 2 → ℝ) (θhat : Fin 2 → Fin 2 → ℝ) (lamhat : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (xd : EuclideanSpace ℝ (Fin 2))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxR : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ R)
    (he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x s - xd)
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd) (x t - xd) +
          paramMismatch ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂] κhat γhat
            (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) θhat lam lamhat (x t))
        (Ici 0) t) :
    let A := |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 0 1|
    let B := |twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd 1 0|
    let D := paramMismatchBound ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂] κhat γhat
      (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) θhat lam lamhat R
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖x t - xd‖) ∧
      limsup (fun t ↦ ‖x t - xd‖) atTop ≤
        (max A B / min A B) * (D / min (γ₁ + K₁) (γ₂ + K₂)) := by
  intro A B D
  obtain ⟨hA_eq, hB_eq, hA_pos, _, hB_pos, _⟩ :=
    abs_twoGeneClosedLoopJacobian_offDiag γ₁ γ₂ θ₁ θ₂ K₁ K₂ hκ₁ hκ₂ hlam xd
  have hmat : twoGeneClosedLoopJacobian κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd =
      signStructMatrix (γ₁ + K₁) (γ₂ + K₂) A B := by
    dsimp only [A, B]
    rw [hA_eq, hB_eq, twoGeneClosedLoopJacobian_eq_signStructMatrix]
  rw [hmat] at he
  have hD_nn : 0 ≤ D := paramMismatchBound_nonneg _ _ _ _ _ _ _ _ _ _ _
  have hη : ∀ t ≥ (0 : ℝ),
      ‖paramMismatch ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂] κhat γhat
        (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) θhat lam lamhat (x t)‖ ≤ D :=
    fun t ht ↦ norm_paramMismatch_le _ _ _ _ _ _ _ _ _ _ _ (hxR t ht)
  exact limsup_norm_le_of_signStructPerturbed hα₁ hα₂ hA_pos hB_pos hD_nn hη he

/-- **Exact nonlinear ISS steady-state offset bound under parametric model mismatch**: when the
true two-gene plant runs on perturbed parameters `(κhat, γhat, θhat, lamhat)` under the nominal
`LogisticGRN.stateFeedbackControl` and trajectories remain in `{x | ‖x‖ ≤ R}`, the global quadratic
Lyapunov certificate bounds the exact nonlinear asymptotic offset by
`(max κ₁ κ₂ / min κ₁ κ₂) * (D(R) / ρ_glob)`. -/
theorem limsup_norm_le_of_twoGene_nonlinear_paramMismatch
    {κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ R : ℝ}
    (κhat γhat : Fin 2 → ℝ) (θhat : Fin 2 → Fin 2 → ℝ) (lamhat : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hlam : 0 < lam)
    (hα₁ : 0 < γ₁ + K₁) (hα₂ : 0 < γ₂ + K₂)
    (hglob : κ₁ * κ₂ * lam ^ 2 / 64 < (γ₁ + K₁) * (γ₂ + K₂))
    (xd : EuclideanSpace ℝ (Fin 2))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxR : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ R)
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (additiveOpenLoopField ![∅, {0}] ![{1}, ∅] κhat γhat θhat lamhat
          (stateFeedbackControl ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂]
            (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) lam ![K₁, K₂] xd (x t)) (x t))
        (Ici 0) t) :
    let D := paramMismatchBound ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂] κhat γhat
      (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) θhat lam lamhat R
    let ρ := globalRate (γ₁ + K₁) (γ₂ + K₂) (κ₁ * lam / 4) (κ₂ * lam / 4)
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖x t - xd‖) ∧
      limsup (fun t ↦ ‖x t - xd‖) atTop ≤ (max κ₁ κ₂ / min κ₁ κ₂) * (D / ρ) := by
  intro D ρ
  have hD_nn : 0 ≤ D := paramMismatchBound_nonneg _ _ _ _ _ _ _ _ _ _ _
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    paramMismatch ![∅, {0}] ![{1}, ∅] ![κ₁, κ₂] ![γ₁, γ₂] κhat γhat
      (fun i j ↦ if i = 0 ∧ j = 1 then θ₂ else θ₁) θhat lam lamhat (x t)
  have hη : ∀ t ≥ (0 : ℝ), ‖η t‖ ≤ D := fun t ht ↦
    norm_paramMismatch_le _ _ _ _ _ _ _ _ _ _ _ (hxR t ht)
  have he : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x s - xd)
        (twoGeneClosedLoopField κ₁ κ₂ γ₁ γ₂ θ₁ θ₂ lam K₁ K₂ xd (x t) + η t) (Ici 0) t :=
    fun t ht ↦ by
      have hd := (hx t ht).sub_const xd
      rw [perturbedPlant_eq_closedLoopField_add_paramMismatch,
        ← twoGeneClosedLoopField_eq_closedLoopField] at hd
      exact hd
  exact twoGeneClosedLoopField_perturbed_limsup_le (xd := fun _ ↦ xd)
    hκ₁ hκ₂ hlam hα₁ hα₂ hglob hD_nn hη he

end LyapunovAndRobustness

end LogisticGRN

end Papers.arxiv_2606_08798

end
