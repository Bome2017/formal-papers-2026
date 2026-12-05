module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, "Guidance Breaks the Fitted
   Operator: A Terminal-Fitted Repair for Classifier-Free Guidance", arXiv:2607.07665 (v1),
   https://arxiv.org/abs/2607.07665v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module

/-!
# Guided Flow Operators and Scalar Coordinate Factors

Foundational vector-space definitions, algebraic identities, and scalar coordinate factors for the
variance-exploding classifier-free guidance (CFG) flow, frozen DDIM+CFG discretization, and guided
fitted step of Shiheng Zhang, *Guidance Breaks the Fitted Operator: A Terminal-Fitted Repair for
Classifier-Free Guidance* (`arXiv:2607.07665v1`).

## Main declarations

* `Papers.arxiv_2607_07665.guidedDenoiser`: extrapolated guided denoiser
  $D_w = (1 + w) D_{\mathrm c} - w D_{\mathrm u}$.
* `Papers.arxiv_2607_07665.normalizedResidual`, `guidanceDirection`, `guidedVelocity`:
  normalized residuals $\eta_{\mathrm c}, \eta_{\mathrm u}$, guidance direction $\gamma$, and
  guided velocity $\eta_w$.
* `Papers.arxiv_2607_07665.ddimStep`, `cfgFrozenStep`, `guidedFittedStep`,
  `guidedFittedStepResidual`, `scalarGuidedStep`, `residualAmplification`: one-step discrete
  operators and trajectory residual-amplification certificate.
* `Papers.arxiv_2607_07665.residualFactor`, `discriminativeShare`, `guidedExponent`,
  `scalarDenoiser`, `exactGuidedFactor`, `cfgCoordFactor`, `pureCfgFactor`, `hFlat`, `hSharp`,
  `hInfty`, `fittedCoordFactor`: eigen-coordinate factors, guided exponent function, and log-step
  barrier thresholds.

## Source correspondence

* `guided_sections_2_3.tex:75-88` (`eq:guided-denoiser`, `eq:guided-flow`):
  `guidedDenoiser`, `normalizedResidual`, `guidanceDirection`, `guidedVelocity`,
  `normalizedResidual_sub_normalizedResidual`,
  `guidedVelocity_eq_normalizedResidual_guidedDenoiser`,
  `guidedVelocity_eq_add_guidanceDirection`.
* `guided_sections_2_3.tex:130-145` (`eq:AB`, `eq:mu`):
  `residualFactor`, `residualFactor_nonneg`, `residualFactor_le_one`,
  `residualFactor_antitone_var`, `discriminativeShare`, `guidedExponent`,
  `guidedExponent_eq_add_sub`.
* `guided_sections_2_3.tex:188-193` (`eq:exact-factor`): `exactGuidedFactor`.
* `guided_sections_2_3.tex:244-277` (`eq:cfg-step`, `eq:Gcfg`, `eq:Gw`, `eq:thresholds`):
  `cfgFrozenStep`, `cfgFrozenStep_eq_denoiser`, `cfgCoordFactor`, `pureCfgFactor`,
  `residualAmplification`, `hFlat`, `hSharp`, `hInfty`.
* `guided_sections_2_3.tex:380-396,425-427,450-455` (`defn:gfitted`, `eq:g2-denoiser`,
  `eq:g2-residual`, `eq:gfit-decomp`, `lem:g2-unique`):
  `guidedFittedStep`, `guidedFittedStepResidual`, `guidedFittedStep_eq_residual`,
  `scalarGuidedStep`, `fittedCoordFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07665

/-! ### Model-free guided denoiser, velocity field, and discrete one-step operators -/

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extrapolated classifier-free guidance denoiser
$D_w = (1 + w) D_{\mathrm c} - w D_{\mathrm u}$ with guidance weight $w$. -/
def guidedDenoiser (w : ℝ) (Dc Du : E) : E :=
  (1 + w) • Dc - w • Du

theorem guidedDenoiser_eq (w : ℝ) (Dc Du : E) :
    guidedDenoiser w Dc Du = (1 + w) • Dc - w • Du := by
  rfl

@[simp]
theorem guidedDenoiser_zero_weight (Dc Du : E) :
    guidedDenoiser 0 Dc Du = Dc := by
  simp [guidedDenoiser]

@[simp]
theorem guidedDenoiser_self (w : ℝ) (D : E) :
    guidedDenoiser w D D = D := by
  rw [guidedDenoiser, add_smul, one_smul, add_sub_cancel_right]

/-- Displacement form $D_w = D_{\mathrm c} - w(D_{\mathrm u} - D_{\mathrm c})$ of the extrapolated
guided denoiser relative to the conditional denoiser. -/
theorem guidedDenoiser_eq_sub_guidance (w : ℝ) (Dc Du : E) :
    guidedDenoiser w Dc Du = Dc - w • (Du - Dc) := by
  rw [guidedDenoiser]
  module

/-- Normalized noise-prediction residual $\eta = \sigma^{-1}(x - D)$ at noise scale $\sigma$. -/
noncomputable def normalizedResidual (σ : ℝ) (x D : E) : E :=
  σ⁻¹ • (x - D)

theorem normalizedResidual_eq (σ : ℝ) (x D : E) :
    normalizedResidual σ x D = σ⁻¹ • (x - D) := by
  rfl

@[simp]
theorem normalizedResidual_self (σ : ℝ) (x : E) :
    normalizedResidual σ x x = 0 := by
  simp [normalizedResidual]

/-- Normalized guidance direction $\gamma = \sigma^{-1}(D_{\mathrm u} - D_{\mathrm c})$ between
unconditional and conditional denoisers at noise scale $\sigma$. -/
noncomputable def guidanceDirection (σ : ℝ) (Dc Du : E) : E :=
  σ⁻¹ • (Du - Dc)

theorem guidanceDirection_eq (σ : ℝ) (Dc Du : E) :
    guidanceDirection σ Dc Du = σ⁻¹ • (Du - Dc) := by
  rfl

@[simp]
theorem guidanceDirection_self (σ : ℝ) (D : E) :
    guidanceDirection σ D D = 0 := by
  simp [guidanceDirection]

/-- The difference of conditional and unconditional normalized residuals equals the normalized
guidance direction $\sigma^{-1}(D_{\mathrm u} - D_{\mathrm c})$. -/
theorem normalizedResidual_sub_normalizedResidual (σ : ℝ) (x Dc Du : E) :
    normalizedResidual σ x Dc - normalizedResidual σ x Du = guidanceDirection σ Dc Du := by
  simp only [normalizedResidual, guidanceDirection, ← smul_sub]
  congr 1
  abel

/-- Guided velocity field $\eta_w = (1 + w)\eta_{\mathrm c} - w\eta_{\mathrm u}$ at guidance
weight $w$ and noise scale $\sigma$. -/
noncomputable def guidedVelocity (w σ : ℝ) (x Dc Du : E) : E :=
  (1 + w) • normalizedResidual σ x Dc - w • normalizedResidual σ x Du

theorem guidedVelocity_eq (w σ : ℝ) (x Dc Du : E) :
    guidedVelocity w σ x Dc Du =
      (1 + w) • normalizedResidual σ x Dc - w • normalizedResidual σ x Du := by
  rfl

/-- The guided velocity field equals the normalized residual of the extrapolated denoiser $D_w$. -/
theorem guidedVelocity_eq_normalizedResidual_guidedDenoiser (w σ : ℝ) (x Dc Du : E) :
    guidedVelocity w σ x Dc Du = normalizedResidual σ x (guidedDenoiser w Dc Du) := by
  simp only [guidedVelocity, normalizedResidual, guidedDenoiser]
  module

/-- Decomposition of the guided velocity field into the conditional velocity plus $w$ times the
normalized guidance direction: $\eta_w = \eta_{\mathrm c} + w\gamma$. -/
theorem guidedVelocity_eq_add_guidanceDirection (w σ : ℝ) (x Dc Du : E) :
    guidedVelocity w σ x Dc Du =
      normalizedResidual σ x Dc + w • guidanceDirection σ Dc Du := by
  rw [← normalizedResidual_sub_normalizedResidual σ x Dc Du, guidedVelocity]
  module

@[simp]
theorem guidedVelocity_zero_weight (σ : ℝ) (x Dc Du : E) :
    guidedVelocity 0 σ x Dc Du = normalizedResidual σ x Dc := by
  simp [guidedVelocity]

/-- Deterministic unguided DDIM ($\sigma$-clock Euler) update $D + r(x_n - D)$ for noise ratio
$r$. -/
def ddimStep (r : ℝ) (xn D : E) : E :=
  D + r • (xn - D)

theorem ddimStep_eq (r : ℝ) (xn D : E) :
    ddimStep r xn D = D + r • (xn - D) := by
  rfl

/-- Equivalence between denoiser and $\sigma$-clock Euler forms of unguided DDIM for
$\sigma_n \ne 0$. -/
theorem ddimStep_eq_add_normalizedResidual {σn σn1 : ℝ} (hσ : σn ≠ 0) (xn D : E) :
    ddimStep (σn1 / σn) xn D = xn + (σn1 - σn) • normalizedResidual σn xn D := by
  simp only [ddimStep, normalizedResidual, smul_smul]
  have h1 : (σn1 - σn) * σn⁻¹ = σn1 / σn - 1 := by
    rw [sub_mul, div_eq_mul_inv, mul_inv_cancel₀ hσ]
  rw [h1]
  module

/-- Frozen-field $\sigma$-clock Euler step with the guided velocity field (vanilla DDIM+CFG):
$x_{n+1} = x_n + (\sigma_{n+1} - \sigma_n)\eta_w(x_n, \sigma_n)$. -/
noncomputable def cfgFrozenStep (w σn σn1 : ℝ) (xn Dc Du : E) : E :=
  xn + (σn1 - σn) • guidedVelocity w σn xn Dc Du

theorem cfgFrozenStep_eq (w σn σn1 : ℝ) (xn Dc Du : E) :
    cfgFrozenStep w σn σn1 xn Dc Du = xn + (σn1 - σn) • guidedVelocity w σn xn Dc Du := by
  rfl

/-- Denoiser-form identity for the frozen DDIM+CFG step when $\sigma_n \ne 0$:
$x_{n+1} = D_{\mathrm c} + r(x_n - D_{\mathrm c}) + w(r - 1)(D_{\mathrm u} - D_{\mathrm c})$
with $r = \sigma_{n+1}/\sigma_n$. -/
theorem cfgFrozenStep_eq_denoiser {σn : ℝ} (hσ : σn ≠ 0) (w σn1 : ℝ) (xn Dc Du : E) :
    cfgFrozenStep w σn σn1 xn Dc Du =
      Dc + (σn1 / σn) • (xn - Dc) + (w * (σn1 / σn - 1)) • (Du - Dc) := by
  rw [cfgFrozenStep, guidedVelocity_eq_add_guidanceDirection, smul_add,
    normalizedResidual, guidanceDirection, smul_smul, smul_smul, smul_smul]
  have h1 : (σn1 - σn) * σn⁻¹ = σn1 / σn - 1 := by
    rw [sub_mul, div_eq_mul_inv, mul_inv_cancel₀ hσ]
  have h2 : (σn1 - σn) * w * σn⁻¹ = w * (σn1 / σn - 1) := by
    calc
      (σn1 - σn) * w * σn⁻¹ = w * ((σn1 - σn) * σn⁻¹) := by ring
      _ = w * (σn1 / σn - 1) := by rw [h1]
  rw [h1, h2]
  module

/-- The frozen DDIM+CFG step coincides with unguided DDIM applied to the extrapolated denoiser
$D_w$ whenever $\sigma_n \ne 0$. -/
theorem cfgFrozenStep_eq_ddimStep_guidedDenoiser {σn : ℝ} (hσ : σn ≠ 0)
    (w σn1 : ℝ) (xn Dc Du : E) :
    cfgFrozenStep w σn σn1 xn Dc Du = ddimStep (σn1 / σn) xn (guidedDenoiser w Dc Du) := by
  rw [cfgFrozenStep, guidedVelocity_eq_normalizedResidual_guidedDenoiser,
    ← ddimStep_eq_add_normalizedResidual hσ]

/-- Guided fitted step (fitted CFG) in denoiser form:
$x_{n+1} = D_{\mathrm c} + r(x_n - D_{\mathrm c}) +
(r^{1+w} - r)(D_{\mathrm u} - D_{\mathrm c})$. -/
noncomputable def guidedFittedStep (w r : ℝ) (xn Dc Du : E) : E :=
  Dc + r • (xn - Dc) + (r ^ (1 + w) - r) • (Du - Dc)

theorem guidedFittedStep_eq (w r : ℝ) (xn Dc Du : E) :
    guidedFittedStep w r xn Dc Du =
      Dc + r • (xn - Dc) + (r ^ (1 + w) - r) • (Du - Dc) := by
  rfl

/-- Guided fitted step in residual form:
$x_{n+1} = x_n + (\sigma_{n+1} - \sigma_n)\eta_{\mathrm c} + \sigma_n(r^{1+w} - r)\gamma$
with $r = \sigma_{n+1}/\sigma_n$. -/
noncomputable def guidedFittedStepResidual (w σn σn1 : ℝ) (xn Dc Du : E) : E :=
  xn + (σn1 - σn) • normalizedResidual σn xn Dc +
    (σn * ((σn1 / σn) ^ (1 + w) - σn1 / σn)) • guidanceDirection σn Dc Du

theorem guidedFittedStepResidual_eq (w σn σn1 : ℝ) (xn Dc Du : E) :
    guidedFittedStepResidual w σn σn1 xn Dc Du =
      xn + (σn1 - σn) • normalizedResidual σn xn Dc +
        (σn * ((σn1 / σn) ^ (1 + w) - σn1 / σn)) • guidanceDirection σn Dc Du := by
  rfl

/-- Equivalence of the denoiser and residual formulations of the guided fitted step whenever
$\sigma_n \ne 0$. -/
theorem guidedFittedStep_eq_residual {σn : ℝ} (hσ : σn ≠ 0) (w σn1 : ℝ) (xn Dc Du : E) :
    guidedFittedStep w (σn1 / σn) xn Dc Du =
      guidedFittedStepResidual w σn σn1 xn Dc Du := by
  rw [guidedFittedStep, guidedFittedStepResidual, normalizedResidual, guidanceDirection,
    smul_smul, smul_smul]
  have h1 : (σn1 - σn) * σn⁻¹ = σn1 / σn - 1 := by
    rw [sub_mul, div_eq_mul_inv, mul_inv_cancel₀ hσ]
  have h2 : σn * ((σn1 / σn) ^ (1 + w) - σn1 / σn) * σn⁻¹ =
      (σn1 / σn) ^ (1 + w) - σn1 / σn := by
    rw [mul_right_comm, mul_inv_cancel₀ hσ, one_mul]
  rw [h1, h2]
  module

/-- General family of scalar guidance-coefficient updates
$x_{n+1} = D_{\mathrm c} + r(x_n - D_{\mathrm c}) + \alpha(D_{\mathrm u} - D_{\mathrm c})$. -/
def scalarGuidedStep (α r : ℝ) (xn Dc Du : E) : E :=
  Dc + r • (xn - Dc) + α • (Du - Dc)

theorem scalarGuidedStep_eq (α r : ℝ) (xn Dc Du : E) :
    scalarGuidedStep α r xn Dc Du = Dc + r • (xn - Dc) + α • (Du - Dc) := by
  rfl

theorem guidedFittedStep_eq_scalarGuidedStep (w r : ℝ) (xn Dc Du : E) :
    guidedFittedStep w r xn Dc Du = scalarGuidedStep (r ^ (1 + w) - r) r xn Dc Du := by
  rfl

theorem cfgFrozenStep_eq_scalarGuidedStep {σn : ℝ} (hσ : σn ≠ 0) (w σn1 : ℝ) (xn Dc Du : E) :
    cfgFrozenStep w σn σn1 xn Dc Du =
      scalarGuidedStep (w * (σn1 / σn - 1)) (σn1 / σn) xn Dc Du := by
  rw [cfgFrozenStep_eq_denoiser hσ, scalarGuidedStep_eq]

end VectorSpace

section ResidualAmplification

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trajectory residual-amplification certificate
$\mathrm{amp} = \max_{0 \le n \le K} \|\eta_w(x_n, \sigma_n)\| / \|\eta_w(x_0, \sigma_0)\|$
over a $(K + 1)$-point discretization trajectory. -/
noncomputable def residualAmplification {K : ℕ} (w : ℝ) (σ : Fin (K + 1) → ℝ)
    (x Dc Du : Fin (K + 1) → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦
    ‖guidedVelocity w (σ n) (x n) (Dc n) (Du n)‖ /
      ‖guidedVelocity w (σ 0) (x 0) (Dc 0) (Du 0)‖

theorem residualAmplification_eq {K : ℕ} (w : ℝ) (σ : Fin (K + 1) → ℝ)
    (x Dc Du : Fin (K + 1) → E) :
    residualAmplification w σ x Dc Du =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦
        ‖guidedVelocity w (σ n) (x n) (Dc n) (Du n)‖ /
          ‖guidedVelocity w (σ 0) (x 0) (Dc 0) (Du 0)‖ := by
  rfl

theorem le_residualAmplification {K : ℕ} (w : ℝ) (σ : Fin (K + 1) → ℝ)
    (x Dc Du : Fin (K + 1) → E) (n : Fin (K + 1)) :
    ‖guidedVelocity w (σ n) (x n) (Dc n) (Du n)‖ /
        ‖guidedVelocity w (σ 0) (x 0) (Dc 0) (Du 0)‖ ≤
      residualAmplification w σ x Dc Du := by
  rw [residualAmplification]
  exact Finset.le_sup' (fun m ↦ ‖guidedVelocity w (σ m) (x m) (Dc m) (Du m)‖ /
    ‖guidedVelocity w (σ 0) (x 0) (Dc 0) (Du 0)‖) (Finset.mem_univ n)

theorem residualAmplification_le_iff {K : ℕ} {w : ℝ} {σ : Fin (K + 1) → ℝ}
    {x Dc Du : Fin (K + 1) → E} {M : ℝ} :
    residualAmplification w σ x Dc Du ≤ M ↔
      ∀ n : Fin (K + 1),
        ‖guidedVelocity w (σ n) (x n) (Dc n) (Du n)‖ /
          ‖guidedVelocity w (σ 0) (x 0) (Dc 0) (Du 0)‖ ≤ M := by
  rw [residualAmplification, Finset.sup'_le_iff]
  simp

end ResidualAmplification

/-! ### Scalar eigen-coordinate factors, guided exponent, and barrier thresholds -/

/-- Normalized residual factor $A(\sigma) = \sigma^2 / (c + \sigma^2)$ along a Gaussian
eigen-coordinate of variance $c$ at noise scale $\sigma$. -/
noncomputable def residualFactor (c σ : ℝ) : ℝ :=
  σ ^ 2 / (c + σ ^ 2)

theorem residualFactor_eq (c σ : ℝ) :
    residualFactor c σ = σ ^ 2 / (c + σ ^ 2) := by
  rfl

theorem residualFactor_zero_var {σ : ℝ} (hσ : σ ≠ 0) :
    residualFactor 0 σ = 1 := by
  rw [residualFactor, zero_add, div_self (pow_ne_zero 2 hσ)]

theorem one_sub_residualFactor {c σ : ℝ} (h : c + σ ^ 2 ≠ 0) :
    1 - residualFactor c σ = c / (c + σ ^ 2) := by
  rw [residualFactor, one_sub_div h, add_sub_cancel_right]

theorem residualFactor_nonneg {c : ℝ} (hc : 0 ≤ c) (σ : ℝ) :
    0 ≤ residualFactor c σ := by
  rw [residualFactor]
  exact div_nonneg (sq_nonneg σ) (add_nonneg hc (sq_nonneg σ))

theorem residualFactor_pos {c σ : ℝ} (hc : 0 ≤ c) (hσ : σ ≠ 0) :
    0 < residualFactor c σ := by
  rw [residualFactor]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact div_pos hσ2 (by linarith)

theorem residualFactor_le_one {c : ℝ} (hc : 0 ≤ c) (σ : ℝ) :
    residualFactor c σ ≤ 1 := by
  rw [residualFactor]
  by_cases h : c + σ ^ 2 = 0
  · simp [h]
  · have hpos : 0 < c + σ ^ 2 := lt_of_le_of_ne (add_nonneg hc (sq_nonneg σ)) (Ne.symm h)
    exact (div_le_one hpos).mpr (by linarith)

/-- Variance ordering $0 \le a \le b$ implies the reverse ordering
$0 \le B(\sigma) \le A(\sigma) \le 1$ of normalized residual factors. -/
theorem residualFactor_antitone_var {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (σ : ℝ) :
    residualFactor b σ ≤ residualFactor a σ := by
  by_cases hσ : σ = 0
  · simp [residualFactor, hσ]
  · rw [residualFactor, residualFactor]
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    exact div_le_div_of_nonneg_left hσ2.le (by linarith) (by linarith)

/-- Discriminative variance share $q(\sigma) = b / (b + \sigma^2)$ along a coordinate of marginal
variance $b$ and zero class variance. -/
noncomputable def discriminativeShare (b σ : ℝ) : ℝ :=
  b / (b + σ ^ 2)

theorem discriminativeShare_eq (b σ : ℝ) :
    discriminativeShare b σ = b / (b + σ ^ 2) := by
  rfl

theorem discriminativeShare_eq_one_sub_residualFactor {b σ : ℝ} (h : b + σ ^ 2 ≠ 0) :
    discriminativeShare b σ = 1 - residualFactor b σ := by
  rw [discriminativeShare, one_sub_residualFactor h]

/-- Guided exponent function $\mu_w(\sigma) = (1 + w)A(\sigma) - w B(\sigma)$ along an
eigen-coordinate with class variance $a$ and marginal variance $b$. -/
noncomputable def guidedExponent (a b w σ : ℝ) : ℝ :=
  (1 + w) * residualFactor a σ - w * residualFactor b σ

theorem guidedExponent_eq (a b w σ : ℝ) :
    guidedExponent a b w σ = (1 + w) * residualFactor a σ - w * residualFactor b σ := by
  rfl

/-- Additive guidance-correction form $\mu_w(\sigma) = A(\sigma) + w(A(\sigma) - B(\sigma))$ of the
guided exponent function. -/
theorem guidedExponent_eq_add_sub (a b w σ : ℝ) :
    guidedExponent a b w σ =
      residualFactor a σ + w * (residualFactor a σ - residualFactor b σ) := by
  rw [guidedExponent]
  ring

@[simp]
theorem guidedExponent_zero_weight (a b σ : ℝ) :
    guidedExponent a b 0 σ = residualFactor a σ := by
  simp [guidedExponent]

/-- Scalar linear Gaussian denoiser $(1 - A(\sigma))\xi$ along an eigen-coordinate of variance $c$
at noise scale $\sigma$. -/
noncomputable def scalarDenoiser (c σ ξ : ℝ) : ℝ :=
  (1 - residualFactor c σ) * ξ

theorem scalarDenoiser_eq (c σ ξ : ℝ) :
    scalarDenoiser c σ ξ = (1 - residualFactor c σ) * ξ := by
  rfl

/-- Exact one-step contraction factor
$\Phi_w = ((a + \sigma_{n+1}^2)/(a + \sigma_n^2))^{(1+w)/2}
((b + \sigma_n^2)/(b + \sigma_{n+1}^2))^{w/2}$
of the guided flow ODE along an eigen-coordinate with variances $(a, b)$. -/
noncomputable def exactGuidedFactor (a b w σn σn1 : ℝ) : ℝ :=
  ((a + σn1 ^ 2) / (a + σn ^ 2)) ^ ((1 + w) / 2) *
    ((b + σn ^ 2) / (b + σn1 ^ 2)) ^ (w / 2)

theorem exactGuidedFactor_eq (a b w σn σn1 : ℝ) :
    exactGuidedFactor a b w σn σn1 =
      ((a + σn1 ^ 2) / (a + σn ^ 2)) ^ ((1 + w) / 2) *
        ((b + σn ^ 2) / (b + σn1 ^ 2)) ^ (w / 2) := by
  rfl

/-- Coordinate contraction factor $G_{\mathrm{CFG}} = 1 - (1 - r)[(1 + w)A - wB]$ of the frozen
DDIM+CFG update. -/
def cfgCoordFactor (A B w r : ℝ) : ℝ :=
  1 - (1 - r) * ((1 + w) * A - w * B)

theorem cfgCoordFactor_eq (A B w r : ℝ) :
    cfgCoordFactor A B w r = 1 - (1 - r) * ((1 + w) * A - w * B) := by
  rfl

/-- Pure discriminative terminal-layer contraction factor
$G_w(h) = 1 - (1 + w)(1 - \mathrm{e}^{-h})$ of the frozen DDIM+CFG update for log-step $h$. -/
noncomputable def pureCfgFactor (w h : ℝ) : ℝ :=
  1 - (1 + w) * (1 - Real.exp (-h))

theorem pureCfgFactor_eq (w h : ℝ) :
    pureCfgFactor w h = 1 - (1 + w) * (1 - Real.exp (-h)) := by
  rfl

theorem pureCfgFactor_eq_sub (w h : ℝ) :
    pureCfgFactor w h = (1 + w) * Real.exp (-h) - w := by
  rw [pureCfgFactor]
  ring

theorem pureCfgFactor_eq_cfgCoordFactor (w h : ℝ) :
    pureCfgFactor w h = cfgCoordFactor 1 0 w (Real.exp (-h)) := by
  simp only [pureCfgFactor, cfgCoordFactor]
  ring

/-- Sign-reflection log-step threshold $h_\flat(w) = \log(1 + 1/w)$. -/
noncomputable def hFlat (w : ℝ) : ℝ :=
  Real.log (1 + 1 / w)

theorem hFlat_eq (w : ℝ) :
    hFlat w = Real.log (1 + 1 / w) := by
  rfl

/-- Residual-amplification log-step threshold $h_\sharp(w) = \log(1 + 2/w)$. -/
noncomputable def hSharp (w : ℝ) : ℝ :=
  Real.log (1 + 2 / w)

theorem hSharp_eq (w : ℝ) :
    hSharp w = Real.log (1 + 2 / w) := by
  rfl

/-- Absolute-stability log-step threshold $h_\infty(w) = \log((1 + w)/(w - 1))$. -/
noncomputable def hInfty (w : ℝ) : ℝ :=
  Real.log ((1 + w) / (w - 1))

theorem hInfty_eq (w : ℝ) :
    hInfty w = Real.log ((1 + w) / (w - 1)) := by
  rfl

/-- Coordinate contraction factor $G_{\mathrm{fit}} = 1 - (1 - r)A + (r^{1+w} - r)(A - B)$ of the
guided fitted step. -/
noncomputable def fittedCoordFactor (A B w r : ℝ) : ℝ :=
  1 - (1 - r) * A + (r ^ (1 + w) - r) * (A - B)

theorem fittedCoordFactor_eq (A B w r : ℝ) :
    fittedCoordFactor A B w r = 1 - (1 - r) * A + (r ^ (1 + w) - r) * (A - B) := by
  rfl

end Papers.arxiv_2607_07665
