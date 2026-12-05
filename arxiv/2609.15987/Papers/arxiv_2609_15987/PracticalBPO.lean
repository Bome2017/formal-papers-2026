module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Song, Haotian Xu, Xikun Zhang,
   Lidong Bing, "Bellman Policy Optimization", arXiv:2609.15987 (v1),
   https://arxiv.org/abs/2609.15987v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15987.Preliminaries
public import Papers.arxiv_2609_15987.GRPOAndBinaryKL
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Data.Fintype.Pi

/-!
# Practical Bellman Policy Optimization (BPO) Derivation and Binary KL Bounds

This module formalizes the canonical policy-level binary KL divergence and its unconditional
data-processing inequality, trajectory-indexed GRPO and BPO per-token quantities, and all four
steps of the practical BPO derivation from *Bellman Policy Optimization* (`arXiv:2609.15987v1`),
using only standard Lean axioms.

## Main declarations

- Policy binary KL: `pmfMassUnit`, `policyBinaryKL`, `policyBinaryKL_self`,
  `policyBinaryKL_eq_klDiv_bernoulli`, `policyBinaryKL_le_pmfKL`,
  `policyBinaryKL_toReal_eq_binaryKLDiv`, `policyBinaryKL_toReal_nonneg`,
  `policyBinaryKL_toReal_le_pmfKLReal`.
- Trajectory GRPO/BPO: `groupRewards`, `tokenImportanceRatio`, `tokenMismatchWeight`,
  `tokenMismatchWeight_bounds`, `policyBpoTokenLoss`.
- Step 1 (Fréchet & scalar decomposition): `responseSquaredResidualLoss`, `tokenLogPlusReverseKL`,
  `hasFDerivAt_pmfKLReal_right`, `hasFDerivAt_tokenLogPlusReverseKL`,
  `exactTokenFDerivContribution`, `linearizedTokenFDerivContribution`,
  `hasFDerivAt_responseSquaredResidualLoss_eq_sum`, `fderiv_responseSquaredResidualLoss_eq_sum`,
  `hasFDerivAt_responseSquaredResidualLoss_of_probs`,
  `exactTokenFDerivContribution_at_self_eq_linearized`, `exactTokenGradContribution`,
  `linearizedTokenGradContribution`, `hasDerivAt_responseSquaredResidualLoss_eq_sum`,
  `exactTokenGradContribution_at_self_eq_linearized`.
- Step 2 (unbiased group mean & variance): `expected_reward_eq_initial_valueFn`,
  `groupRolloutProb`, `sum_groupRolloutProb_eq_one`, `expected_groupMean_eq_initial_valueFn`,
  `rewardVariance`, `rewardVariance_nonneg`, `rewardVariance_pos_of_exists_ne`,
  `invStdPromptWeight`, `invStdPromptWeight_pos`, `step2_empirical_substitution_eq`,
  `step2_empirical_substitution_fderiv_eq`.
- Step 3 (binary KL gradient & smoothing): `hasFDerivAt_policy_log_add_reverse_binaryKL`,
  `fderiv_policy_log_add_reverse_binaryKL`, `hasDerivAt_policy_log_add_reverse_binaryKL`,
  `deriv_policy_log_add_reverse_binaryKL`, `fderiv_step3_binaryKL_grad_eq`,
  `step3_binaryKL_grad_eq`, `smoothedTokenGrad`, `smoothedTokenGrad_zero_eps`.
- Step 4 (BPO token loss gradients): `hasFDerivAt_policyBpoTokenLoss`,
  `fderiv_policyBpoTokenLoss`, `hasDerivAt_policyBpoTokenLoss`, `deriv_policyBpoTokenLoss`.

## Source correspondence

- `main.tex` (`arXiv:2609.15987v1`):
  Section 2.6, Section 3.0, and Section 3.2.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_15987

/-! ### Canonical Policy-Level Binary KL Divergence -/

/-- The point probability mass `(p y).toReal` of a `PMF` viewed in `unitInterval`. -/
noncomputable def pmfMassUnit {V : Type*} (p : PMF V) (y : V) : unitInterval :=
  ⟨(p y).toReal, pmf_toReal_nonneg p y, pmf_toReal_le_one p y⟩

/-- Coercion of `pmfMassUnit p y` to `ℝ` equals `(p y).toReal`. -/
@[simp]
theorem pmfMassUnit_coe {V : Type*} (p : PMF V) (y : V) :
    ((pmfMassUnit p y : unitInterval) : ℝ) = (p y).toReal := by rfl

/-- Policy-level binary KL divergence $D_{\mathrm{KL}}^{\mathrm{bin}}(\pi(\cdot \mid s) \,\Vert\,
\mu(\cdot \mid s); y)$ via canonical `InformationTheory.binaryKL`. -/
noncomputable def policyBinaryKL {V : Type*} (π μ : Policy V) (s : State V) (y : V) : ENNReal :=
  InformationTheory.binaryKL (pmfMassUnit (π s) y) (pmfMassUnit (μ s) y)

theorem policyBinaryKL_def {V : Type*} (π μ : Policy V) (s : State V) (y : V) :
    policyBinaryKL π μ s y =
      InformationTheory.binaryKL (pmfMassUnit (π s) y) (pmfMassUnit (μ s) y) := by rfl

/-- The policy-level binary KL divergence of a policy with itself vanishes. -/
@[simp]
theorem policyBinaryKL_self {V : Type*} (π : Policy V) (s : State V) (y : V) :
    policyBinaryKL π π s y = 0 := by
  rw [policyBinaryKL_def, InformationTheory.binaryKL_self]

/-- The policy-level binary KL divergence equals the KL divergence between the induced Bernoulli
measures on `{true, false}`. -/
theorem policyBinaryKL_eq_klDiv_bernoulli {V : Type*} (π μ : Policy V) (s : State V) (y : V) :
    policyBinaryKL π μ s y =
      InformationTheory.klDiv
        (ProbabilityTheory.bernoulliMeasure true false (pmfMassUnit (π s) y))
        (ProbabilityTheory.bernoulliMeasure true false (pmfMassUnit (μ s) y)) := by
  rw [policyBinaryKL_def, InformationTheory.binaryKL_def]

/-- Unconditional data-processing inequality: the binary KL divergence at any action $y$ is
bounded above by the full state-level KL divergence `pmfKL (π s) (μ s)`. -/
theorem policyBinaryKL_le_pmfKL {V : Type*} (π μ : Policy V) (s : State V) (y : V) :
    policyBinaryKL π μ s y ≤ pmfKL (π s) (μ s) := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have h := InformationTheory.binaryKL_measureReal_le_klDiv
    (@PMF.toMeasure V ⊤ (π s)) (@PMF.toMeasure V ⊤ (μ s)) (s := {y}) trivial
  have hmass : ∀ p : Policy V,
      (⟨(@PMF.toMeasure V ⊤ (p s)).real {y}, by simp⟩ : unitInterval) = pmfMassUnit (p s) y :=
    fun p ↦ Subtype.ext (by
      change (@PMF.toMeasure V ⊤ (p s)).real {y} = (p s y).toReal
      rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton _ y trivial])
  rw [hmass π, hmass μ] at h
  rw [policyBinaryKL_def, pmfKL_def]
  exact h

/-- When `0 < (μ s y).toReal < 1`, `(policyBinaryKL π μ s y).toReal` equals canonical
`InformationTheory.binaryKLDiv (π s y).toReal (μ s y).toReal`. -/
theorem policyBinaryKL_toReal_eq_binaryKLDiv {V : Type*} (π μ : Policy V) (s : State V) (y : V)
    (hμ₀ : 0 < (μ s y).toReal) (hμ₁ : (μ s y).toReal < 1) :
    (policyBinaryKL π μ s y).toReal =
      InformationTheory.binaryKLDiv (π s y).toReal (μ s y).toReal := by
  rw [policyBinaryKL_def,
    InformationTheory.binaryKL_of_pos_of_lt_one (pmfMassUnit (π s) y)
      (by simpa using hμ₀) (by simpa using hμ₁)]
  simp only [pmfMassUnit_coe, ← InformationTheory.binaryKLDiv_def]
  exact ENNReal.toReal_ofReal (InformationTheory.binaryKLDiv_nonneg
    ⟨pmf_toReal_nonneg (π s) y, pmf_toReal_le_one (π s) y⟩ ⟨hμ₀, hμ₁⟩)

/-- The real value of `policyBinaryKL` is non-negative. -/
theorem policyBinaryKL_toReal_nonneg {V : Type*} (π μ : Policy V) (s : State V) (y : V) :
    0 ≤ (policyBinaryKL π μ s y).toReal := ENNReal.toReal_nonneg

/-- Under support inclusion on a finite vocabulary, `(policyBinaryKL π μ s y).toReal` is bounded
above by `pmfKLReal (π s) (μ s)`. -/
theorem policyBinaryKL_toReal_le_pmfKLReal {V : Type*} [Fintype V] (π μ : Policy V) (s : State V)
    (y : V) (hsub : (π s).support ⊆ (μ s).support) :
    (policyBinaryKL π μ s y).toReal ≤ pmfKLReal (π s) (μ s) := by
  rw [← pmfKL_toReal_eq_pmfKLReal hsub]
  exact ENNReal.toReal_mono ((pmfKL_ne_top_iff (π s) (μ s)).mpr hsub)
    (policyBinaryKL_le_pmfKL π μ s y)

/-! ### Trajectory-Indexed GRPO and BPO Per-Token Objectives -/

/-- Vector of terminal rewards `R x (yGroup j)` across a group of `G` responses. -/
def groupRewards {V : Type*} {G : ℕ} (R : List V → List V → ℝ) (x : List V)
    (yGroup : Fin G → List V) : Fin G → ℝ := fun j ↦ R x (yGroup j)

theorem groupRewards_def {V : Type*} {G : ℕ} (R : List V → List V → ℝ) (x : List V)
    (yGroup : Fin G → List V) (j : Fin G) : groupRewards R x yGroup j = R x (yGroup j) := by rfl

/-- Token-level importance sampling ratio along trajectory `(x, y)` at step `t`. -/
noncomputable def tokenImportanceRatio {V : Type*} (π μ : Policy V) (x y : List V)
    (t : Fin y.length) : ℝ :=
  importanceRatio (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal
    (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal

theorem tokenImportanceRatio_def {V : Type*} (π μ : Policy V) (x y : List V) (t : Fin y.length) :
    tokenImportanceRatio π μ x y t =
      importanceRatio (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal
        (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal := by rfl

/-- When `π = μ` and the step token probability is positive, `tokenImportanceRatio` equals `1`. -/
@[simp]
theorem tokenImportanceRatio_self {V : Type*} (μ : Policy V) (x y : List V) (t : Fin y.length)
    (hpos : 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal) :
    tokenImportanceRatio μ μ x y t = 1 := importanceRatio_self hpos

/-- Token-level BPO mismatch-correction weight along trajectory `(x, y)` at step `t`. -/
noncomputable def tokenMismatchWeight {V : Type*} (π μ : Policy V) (eps : ℝ) (x y : List V)
    (t : Fin y.length) : ℝ :=
  bpoMismatchWeight (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal
    (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal eps

theorem tokenMismatchWeight_def {V : Type*} (π μ : Policy V) (eps : ℝ) (x y : List V)
    (t : Fin y.length) :
    tokenMismatchWeight π μ eps x y t =
      bpoMismatchWeight (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal
        (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal eps := by rfl

/-- When `π = μ` and `ε > 0`, `tokenMismatchWeight` equals `1`. -/
@[simp]
theorem tokenMismatchWeight_self {V : Type*} {eps : ℝ} (heps : 0 < eps) (μ : Policy V)
    (x y : List V) (t : Fin y.length) : tokenMismatchWeight μ μ eps x y t = 1 :=
  bpoMismatchWeight_self (pmf_toReal_le_one _ _) heps

/-- At `ε = 0`, `tokenMismatchWeight` equals `(1 - μ(y_t | s_t)) / (1 - π(y_t | s_t))`. -/
@[simp]
theorem tokenMismatchWeight_zero_eps {V : Type*} (π μ : Policy V) (x y : List V)
    (t : Fin y.length) :
    tokenMismatchWeight π μ 0 x y t =
      (1 - (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal) /
        (1 - (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal) := bpoMismatchWeight_zero_eps _ _

/-- For `ε > 0`, `tokenMismatchWeight` is strictly positive and lies in `[ε/(1+ε), (1+ε)/ε]`. -/
theorem tokenMismatchWeight_bounds {V : Type*} {eps : ℝ} (heps : 0 < eps) (π μ : Policy V)
    (x y : List V) (t : Fin y.length) :
    0 < tokenMismatchWeight π μ eps x y t ∧
      eps / (1 + eps) ≤ tokenMismatchWeight π μ eps x y t ∧
      tokenMismatchWeight π μ eps x y t ≤ (1 + eps) / eps := by
  let s := State.atStep x y t.1; let a := y[t.1]'t.2
  exact ⟨bpoMismatchWeight_pos heps (pmf_toReal_le_one (π s) a) (pmf_toReal_le_one (μ s) a),
    bpoMismatchWeight_ge heps (pmf_toReal_nonneg (π s) a) (pmf_toReal_le_one (π s) a)
      (pmf_toReal_le_one (μ s) a),
    bpoMismatchWeight_le heps (pmf_toReal_le_one (π s) a) (pmf_toReal_nonneg (μ s) a)⟩

/-- Per-token BPO loss for response `i` at step `t` with detached policy `πStop`. -/
noncomputable def policyBpoTokenLoss {V : Type*} {G : ℕ} (R : List V → List V → ℝ)
    (eps epsLow epsHigh cap : ℝ) (πStop μ π : Policy V) (x : List V) (yGroup : Fin G → List V)
    (i : Fin G) (t : Fin (yGroup i).length) : ℝ :=
  let adv := grpoAdvantage (groupRewards R x yGroup) i
  let w := tokenMismatchWeight πStop μ eps x (yGroup i) t
  bpoTokenLoss adv (bpoClipMask adv w epsLow epsHigh) w cap
    (π (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal

theorem policyBpoTokenLoss_def {V : Type*} {G : ℕ} (R : List V → List V → ℝ)
    (eps epsLow epsHigh cap : ℝ) (πStop μ π : Policy V) (x : List V) (yGroup : Fin G → List V)
    (i : Fin G) (t : Fin (yGroup i).length) :
    policyBpoTokenLoss R eps epsLow epsHigh cap πStop μ π x yGroup i t =
      bpoTokenLoss (grpoAdvantage (groupRewards R x yGroup) i)
        (bpoClipMask (grpoAdvantage (groupRewards R x yGroup) i)
          (tokenMismatchWeight πStop μ eps x (yGroup i) t) epsLow epsHigh)
        (tokenMismatchWeight πStop μ eps x (yGroup i) t) cap
        (π (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal := by rfl

/-! ### Practical Approximation Step 1: Exact Gradient Decomposition and Linearization -/

/-- Response-level critic-free squared-residual loss
$\mathcal{L}_i(\pi) = \phi(x) \frac{\delta(x, y; \pi, \mu)^2}{2 \eta}$. -/
noncomputable def responseSquaredResidualLoss {V : Type*} [Fintype V] (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (η : ℝ) (φ : List V → ℝ) (x y : List V) (π μ : Policy V) : ℝ :=
  φ x * (trajectoryResidual R eos T_max η x y π μ) ^ 2 / (2 * η)

theorem responseSquaredResidualLoss_def {V : Type*} [Fintype V] (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (η : ℝ) (φ : List V → ℝ) (x y : List V) (π μ : Policy V) :
    responseSquaredResidualLoss R eos T_max η φ x y π μ =
      φ x * (trajectoryResidual R eos T_max η x y π μ) ^ 2 / (2 * η) := by rfl

/-- Token-level log-probability plus reverse KL term
$\log \pi(a \mid s) + D_{\mathrm{KL}}(\mu(\cdot \mid s) \,\Vert\, \pi(\cdot \mid s))$. -/
noncomputable def tokenLogPlusReverseKL {V : Type*} [Fintype V] (π μ : Policy V) (s : State V)
    (a : V) : ℝ :=
  Real.log (π s a).toReal + pmfKLReal (μ s) (π s)

theorem tokenLogPlusReverseKL_def {V : Type*} [Fintype V] (π μ : Policy V) (s : State V) (a : V) :
    tokenLogPlusReverseKL π μ s a = Real.log (π s a).toReal + pmfKLReal (μ s) (π s) := by rfl

section Step1FDeriv

variable {V : Type*} [Fintype V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative of the reverse KL divergence $\theta \mapsto D_{\mathrm{KL}}(\mu(\cdot \mid
s) \,\Vert\, \pi_\theta(\cdot \mid s))$ from differentiable policy probabilities on the support of
$\mu(\cdot \mid s)$. -/
theorem hasFDerivAt_pmfKLReal_right (μ : Policy V) (s : State V)
    {πParam : E → Policy V} {p' : V → E →L[ℝ] ℝ} {θ₀ : E}
    (hp : ∀ a : V, 0 < (μ s a).toReal → HasFDerivAt (fun θ ↦ (πParam θ s a).toReal) (p' a) θ₀)
    (hpos : ∀ a : V, 0 < (μ s a).toReal → 0 < (πParam θ₀ s a).toReal) :
    HasFDerivAt (fun θ ↦ pmfKLReal (μ s) (πParam θ s))
      (∑ a : V, (-((μ s a).toReal / (πParam θ₀ s a).toReal)) • p' a) θ₀ := by
  simp_rw [pmfKLReal_eq_sum]
  refine HasFDerivAt.fun_sum fun a _ ↦ ?_
  rcases eq_or_lt_of_le (pmf_toReal_nonneg (μ s) a) with hμ0 | hμ_pos
  · have h0 : (μ s a).toReal = 0 := hμ0.symm
    simp only [h0, zero_mul, zero_div, neg_zero, zero_smul]
    exact hasFDerivAt_const (0 : ℝ) θ₀
  · have hp_a := hp a hμ_pos; have hπ_pos := hpos a hμ_pos
    have h_ev :
        (fun θ ↦ (μ s a).toReal * Real.log ((μ s a).toReal / (πParam θ s a).toReal)) =ᶠ[nhds θ₀]
          (fun θ ↦ (μ s a).toReal * (Real.log (μ s a).toReal - Real.log (πParam θ s a).toReal)) :=
      by
      filter_upwards [hp_a.continuousAt.eventually (isOpen_Ioi.mem_nhds hπ_pos)] with θ hθ
      rw [Real.log_div (ne_of_gt hμ_pos) (ne_of_gt hθ)]
    have h_diff := ((hasFDerivAt_const (Real.log (μ s a).toReal) θ₀).sub
      (hp_a.log (ne_of_gt hπ_pos))).const_mul (μ s a).toReal
    have h_alg : (μ s a).toReal • (0 - ((πParam θ₀ s a).toReal)⁻¹ • p' a) =
        (-((μ s a).toReal / (πParam θ₀ s a).toReal)) • p' a := by
      ext v; simp [div_eq_mul_inv, mul_assoc]
    rw [h_alg] at h_diff
    exact h_diff.congr_of_eventuallyEq h_ev

/-- Fréchet derivative of `tokenLogPlusReverseKL` from differentiable policy probabilities. -/
theorem hasFDerivAt_tokenLogPlusReverseKL (μ : Policy V) (s : State V) (a : V)
    {πParam : E → Policy V} {p' : V → E →L[ℝ] ℝ} {θ₀ : E}
    (hp_a : HasFDerivAt (fun θ ↦ (πParam θ s a).toReal) (p' a) θ₀)
    (hpos_a : 0 < (πParam θ₀ s a).toReal)
    (hp : ∀ b : V, 0 < (μ s b).toReal → HasFDerivAt (fun θ ↦ (πParam θ s b).toReal) (p' b) θ₀)
    (hpos : ∀ b : V, 0 < (μ s b).toReal → 0 < (πParam θ₀ s b).toReal) :
    HasFDerivAt (fun θ ↦ tokenLogPlusReverseKL (πParam θ) μ s a)
      (((πParam θ₀ s a).toReal)⁻¹ • p' a +
        ∑ b : V, (-((μ s b).toReal / (πParam θ₀ s b).toReal)) • p' b) θ₀ :=
  (hasFDerivAt_log_prob hp_a (ne_of_gt hpos_a)).add (hasFDerivAt_pmfKLReal_right μ s hp hpos)

/-- Exact Fréchet per-token contribution to the squared-residual loss gradient. -/
noncomputable def exactTokenFDerivContribution (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (φ : List V → ℝ) (x y : List V) (π μ : Policy V) (g : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  (-φ x * (trajectoryResidual R eos T_max η x y π μ / η)) • g

theorem exactTokenFDerivContribution_def (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) (η : ℝ)
    (φ : List V → ℝ) (x y : List V) (π μ : Policy V) (g : E →L[ℝ] ℝ) :
    exactTokenFDerivContribution R eos T_max η φ x y π μ g =
      (-φ x * (trajectoryResidual R eos T_max η x y π μ / η)) • g := by rfl

/-- Linearized Fréchet per-token contribution obtained by evaluating `δ / η` at `π = μ`. -/
noncomputable def linearizedTokenFDerivContribution (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (φ : List V → ℝ) (x y : List V) (μ : Policy V) (g : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  (-φ x * (R x y - valueFn R eos T_max μ (State.initial x))) • g

theorem linearizedTokenFDerivContribution_def (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (φ : List V → ℝ) (x y : List V) (μ : Policy V) (g : E →L[ℝ] ℝ) :
    linearizedTokenFDerivContribution R eos T_max φ x y μ g =
      (-φ x * (R x y - valueFn R eos T_max μ (State.initial x))) • g := by rfl

/-- At `π = μ`, the exact Fréchet per-token contribution equals its linearized counterpart. -/
theorem exactTokenFDerivContribution_at_self_eq_linearized (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) {η : ℝ} (hη : η ≠ 0) (φ : List V → ℝ) (x y : List V) (μ : Policy V)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (g : E →L[ℝ] ℝ) :
    exactTokenFDerivContribution R eos T_max η φ x y μ μ g =
      linearizedTokenFDerivContribution R eos T_max φ x y μ g := by
  rw [exactTokenFDerivContribution_def, linearizedTokenFDerivContribution_def,
    trajectoryResidual_self R eos T_max η x y μ hμ, mul_div_cancel_left₀ _ hη]

private theorem hasFDerivAt_trajectoryResidual_eq_neg_sum (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (η : ℝ) (x y : List V) (μ : Policy V)
    {πParam : E → Policy V} {g' : Fin y.length → E →L[ℝ] ℝ} {θ₀ : E}
    (hπ : ∀ t : Fin y.length, ∀ᶠ θ in nhds θ₀,
      0 < (πParam θ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hg : ∀ t : Fin y.length, HasFDerivAt
      (fun θ ↦ tokenLogPlusReverseKL (πParam θ) μ (State.atStep x y t.1) (y[t.1]'t.2))
      (g' t) θ₀) :
    HasFDerivAt (fun θ ↦ trajectoryResidual R eos T_max η x y (πParam θ) μ)
      (-∑ t : Fin y.length, g' t) θ₀ := by
  simp_rw [trajectoryResidual_def]
  have hsum : HasFDerivAt
      (fun θ ↦ ∑ t : Fin y.length,
        (Real.log ((πParam θ (State.atStep x y t.1) (y[t.1]'t.2)).toReal /
            (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal) +
          pmfKLReal (μ (State.atStep x y t.1)) (πParam θ (State.atStep x y t.1))))
      (∑ t : Fin y.length, g' t) θ₀ := by
    refine HasFDerivAt.fun_sum fun t _ ↦ ?_
    have hc := (hg t).sub_const (Real.log (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hπ t] with θ hθ
    rw [tokenLogPlusReverseKL_def, Real.log_div (ne_of_gt hθ) (ne_of_gt (hμ t))]; ring
  have h0 := (hasFDerivAt_const (η * (R x y - valueFn R eos T_max μ (State.initial x))) θ₀).sub
    hsum
  rwa [zero_sub] at h0

/-- Exact Fréchet chain-rule decomposition of `responseSquaredResidualLoss` into the sum of
per-token gradient contributions. -/
theorem hasFDerivAt_responseSquaredResidualLoss_eq_sum (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) {η : ℝ} (hη : η ≠ 0) (φ : List V → ℝ) (x y : List V) (μ : Policy V)
    {πParam : E → Policy V} {g' : Fin y.length → E →L[ℝ] ℝ} {θ₀ : E}
    (hπ : ∀ t : Fin y.length, ∀ᶠ θ in nhds θ₀,
      0 < (πParam θ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hg : ∀ t : Fin y.length, HasFDerivAt
      (fun θ ↦ tokenLogPlusReverseKL (πParam θ) μ (State.atStep x y t.1) (y[t.1]'t.2))
      (g' t) θ₀) :
    HasFDerivAt (fun θ ↦ responseSquaredResidualLoss R eos T_max η φ x y (πParam θ) μ)
      (∑ t : Fin y.length,
        exactTokenFDerivContribution R eos T_max η φ x y (πParam θ₀) μ (g' t)) θ₀ := by
  simp_rw [responseSquaredResidualLoss_def]
  have hδ := hasFDerivAt_trajectoryResidual_eq_neg_sum R eos T_max η x y μ hπ hμ hg
  have hsq : HasFDerivAt (fun θ ↦ (trajectoryResidual R eos T_max η x y (πParam θ) μ) ^ 2)
      ((2 * trajectoryResidual R eos T_max η x y (πParam θ₀) μ) • (-∑ t : Fin y.length, g' t))
      θ₀ := by
    have hmul := hδ.mul hδ
    have halg : trajectoryResidual R eos T_max η x y (πParam θ₀) μ • (-∑ t : Fin y.length, g' t) +
        trajectoryResidual R eos T_max η x y (πParam θ₀) μ • (-∑ t : Fin y.length, g' t) =
      (2 * trajectoryResidual R eos T_max η x y (πParam θ₀) μ) • (-∑ t : Fin y.length, g' t) := by
      rw [← add_smul, two_mul]
    rw [show (fun θ ↦ (trajectoryResidual R eos T_max η x y (πParam θ) μ) ^ 2) = fun θ ↦
      trajectoryResidual R eos T_max η x y (πParam θ) μ *
        trajectoryResidual R eos T_max η x y (πParam θ) μ from funext fun _ ↦ sq _]
    rwa [halg] at hmul
  have hloss : HasFDerivAt
      (fun θ ↦ φ x * (trajectoryResidual R eos T_max η x y (πParam θ) μ) ^ 2 / (2 * η))
      ((2 * η)⁻¹ • (φ x • ((2 * trajectoryResidual R eos T_max η x y (πParam θ₀) μ) •
        (-∑ t : Fin y.length, g' t)))) θ₀ := by
    simpa [div_eq_inv_mul] using (hsq.const_mul (φ x)).const_mul (2 * η)⁻¹
  have h_eq : (2 * η)⁻¹ • (φ x • ((2 * trajectoryResidual R eos T_max η x y (πParam θ₀) μ) •
        (-∑ t : Fin y.length, g' t))) =
      ∑ t : Fin y.length, exactTokenFDerivContribution R eos T_max η φ x y (πParam θ₀) μ (g' t) :=
    by
    simp only [exactTokenFDerivContribution_def, ← Finset.smul_sum, smul_neg, ← neg_smul,
      smul_smul]
    congr 1; field_simp [hη]
  rwa [h_eq] at hloss

/-- Exact Fréchet `fderiv` decomposition of `responseSquaredResidualLoss` into per-token terms. -/
theorem fderiv_responseSquaredResidualLoss_eq_sum (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) {η : ℝ} (hη : η ≠ 0) (φ : List V → ℝ) (x y : List V) (μ : Policy V)
    {πParam : E → Policy V} {g' : Fin y.length → E →L[ℝ] ℝ} {θ₀ : E}
    (hπ : ∀ t : Fin y.length, ∀ᶠ θ in nhds θ₀,
      0 < (πParam θ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hg : ∀ t : Fin y.length, HasFDerivAt
      (fun θ ↦ tokenLogPlusReverseKL (πParam θ) μ (State.atStep x y t.1) (y[t.1]'t.2))
      (g' t) θ₀) :
    fderiv ℝ (fun θ ↦ responseSquaredResidualLoss R eos T_max η φ x y (πParam θ) μ) θ₀ =
      ∑ t : Fin y.length, exactTokenFDerivContribution R eos T_max η φ x y (πParam θ₀) μ
        (fderiv ℝ (fun θ ↦ tokenLogPlusReverseKL (πParam θ) μ
          (State.atStep x y t.1) (y[t.1]'t.2)) θ₀) := by
  rw [(hasFDerivAt_responseSquaredResidualLoss_eq_sum R eos T_max hη φ x y μ hπ hμ hg).fderiv]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [(hg t).fderiv]

/-- End-to-end Fréchet derivative of `responseSquaredResidualLoss` directly from differentiable
policy token probabilities along trajectory `(x, y)`. -/
theorem hasFDerivAt_responseSquaredResidualLoss_of_probs (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) {η : ℝ} (hη : η ≠ 0) (φ : List V → ℝ) (x y : List V) (μ : Policy V)
    {πParam : E → Policy V} {p' : Fin y.length → V → E →L[ℝ] ℝ} {θ₀ : E}
    (hp : ∀ t : Fin y.length, ∀ a : V, 0 < (μ (State.atStep x y t.1) a).toReal →
      HasFDerivAt (fun θ ↦ (πParam θ (State.atStep x y t.1) a).toReal) (p' t a) θ₀)
    (hpos : ∀ t : Fin y.length, ∀ a : V, 0 < (μ (State.atStep x y t.1) a).toReal →
      0 < (πParam θ₀ (State.atStep x y t.1) a).toReal)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal) :
    HasFDerivAt (fun θ ↦ responseSquaredResidualLoss R eos T_max η φ x y (πParam θ) μ)
      (∑ t : Fin y.length, exactTokenFDerivContribution R eos T_max η φ x y (πParam θ₀) μ
        (((πParam θ₀ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)⁻¹ • p' t (y[t.1]'t.2) +
          ∑ b : V, (-((μ (State.atStep x y t.1) b).toReal /
            (πParam θ₀ (State.atStep x y t.1) b).toReal)) • p' t b)) θ₀ :=
  hasFDerivAt_responseSquaredResidualLoss_eq_sum R eos T_max hη φ x y μ
    (fun t ↦ (hp t _ (hμ t)).continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos t _ (hμ t)))) hμ
    (fun t ↦ hasFDerivAt_tokenLogPlusReverseKL μ _ _ (hp t _ (hμ t)) (hpos t _ (hμ t))
      (hp t) (hpos t))

end Step1FDeriv

/-- Scalar exact per-token contribution to the squared-residual loss derivative. -/
noncomputable def exactTokenGradContribution {V : Type*} [Fintype V] (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (η : ℝ) (φ : List V → ℝ) (x y : List V) (π μ : Policy V)
    (gradLogPlusKL : ℝ) : ℝ :=
  -φ x * (trajectoryResidual R eos T_max η x y π μ / η) * gradLogPlusKL

theorem exactTokenGradContribution_def {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (η : ℝ) (φ : List V → ℝ) (x y : List V) (π μ : Policy V) (gradLogPlusKL : ℝ) :
    exactTokenGradContribution R eos T_max η φ x y π μ gradLogPlusKL =
      -φ x * (trajectoryResidual R eos T_max η x y π μ / η) * gradLogPlusKL := by rfl

/-- Scalar linearized per-token contribution obtained by evaluating `δ / η` at `π = μ`. -/
noncomputable def linearizedTokenGradContribution {V : Type*} [Fintype V] (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (φ : List V → ℝ) (x y : List V) (μ : Policy V)
    (gradLogPlusKL : ℝ) : ℝ :=
  -φ x * (R x y - valueFn R eos T_max μ (State.initial x)) * gradLogPlusKL

theorem linearizedTokenGradContribution_def {V : Type*} [Fintype V] (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (φ : List V → ℝ) (x y : List V) (μ : Policy V) (gradLogPlusKL : ℝ) :
    linearizedTokenGradContribution R eos T_max φ x y μ gradLogPlusKL =
      -φ x * (R x y - valueFn R eos T_max μ (State.initial x)) * gradLogPlusKL := by rfl

/-- Scalar chain-rule decomposition of `responseSquaredResidualLoss` into per-token derivatives. -/
theorem hasDerivAt_responseSquaredResidualLoss_eq_sum {V : Type*} [Fintype V]
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) {η : ℝ} (hη : η ≠ 0) (φ : List V → ℝ)
    (x y : List V) (μ : Policy V) {πParam : ℝ → Policy V} {g' : Fin y.length → ℝ} {θ₀ : ℝ}
    (hπ : ∀ t : Fin y.length, ∀ᶠ θ in nhds θ₀,
      0 < (πParam θ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (hg : ∀ t : Fin y.length, HasDerivAt
      (fun θ ↦ tokenLogPlusReverseKL (πParam θ) μ (State.atStep x y t.1) (y[t.1]'t.2))
      (g' t) θ₀) :
    HasDerivAt (fun θ ↦ responseSquaredResidualLoss R eos T_max η φ x y (πParam θ) μ)
      (∑ t : Fin y.length,
        exactTokenGradContribution R eos T_max η φ x y (πParam θ₀) μ (g' t)) θ₀ := by
  have h := (hasFDerivAt_responseSquaredResidualLoss_eq_sum R eos T_max hη φ x y μ hπ hμ
    fun t ↦ (hg t).hasFDerivAt).hasDerivAt
  simpa [exactTokenFDerivContribution_def, exactTokenGradContribution_def] using h

/-- At `π = μ`, the exact scalar per-token contribution equals its linearized counterpart. -/
theorem exactTokenGradContribution_at_self_eq_linearized {V : Type*} [Fintype V]
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) {η : ℝ} (hη : η ≠ 0) (φ : List V → ℝ)
    (x y : List V) (μ : Policy V)
    (hμ : ∀ t : Fin y.length, 0 < (μ (State.atStep x y t.1) (y[t.1]'t.2)).toReal)
    (gradLogPlusKL : ℝ) :
    exactTokenGradContribution R eos T_max η φ x y μ μ gradLogPlusKL =
      linearizedTokenGradContribution R eos T_max φ x y μ gradLogPlusKL := by
  rw [exactTokenGradContribution_def, linearizedTokenGradContribution_def,
    trajectoryResidual_self R eos T_max η x y μ hμ, mul_div_cancel_left₀ _ hη]

/-! ### Practical Approximation Step 2: Group Estimation, Variance, and Normalization -/

/-- A single rollout reward `R x y` sampled from `ℙ_μ(· | x)` has expectation `V^μ(x)`. -/
theorem expected_reward_eq_initial_valueFn {V : Type*} [Fintype V] (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (μ : Policy V) (x : List V) :
    ∑ y ∈ validResponses eos T_max, completionProb μ (State.initial x) y * R x y =
      valueFn R eos T_max μ (State.initial x) := by
  rw [valueFn_def, validResponses_def]; simp

/-- Joint rollout probability of an independent group of `G` responses from `μ` given prompt `x`. -/
noncomputable def groupRolloutProb {V : Type*} {G : ℕ} (μ : Policy V) (x : List V)
    (yGroup : Fin G → List V) : ℝ :=
  ∏ j : Fin G, completionProb μ (State.initial x) (yGroup j)

theorem groupRolloutProb_def {V : Type*} {G : ℕ} (μ : Policy V) (x : List V)
    (yGroup : Fin G → List V) :
    groupRolloutProb μ x yGroup = ∏ j : Fin G, completionProb μ (State.initial x) (yGroup j) := by
  rfl

/-- The product rollout distribution over `G`-tuples of valid responses sums to `1`. -/
@[simp]
theorem sum_groupRolloutProb_eq_one {V : Type*} [Fintype V] {G : ℕ} (μ : Policy V) (eos : V)
    (T_max : ℕ) (x : List V) :
    ∑ yGroup ∈ Fintype.piFinset (fun _ : Fin G ↦ validResponses eos T_max),
      groupRolloutProb μ x yGroup = 1 := by
  simp only [groupRolloutProb_def]; rw [← Finset.prod_univ_sum]; simp

private theorem expected_ith_reward_eq_initial_valueFn {V : Type*} [Fintype V] {G : ℕ}
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) (μ : Policy V) (x : List V) (i : Fin G) :
    ∑ yGroup ∈ Fintype.piFinset (fun _ : Fin G ↦ validResponses eos T_max),
      (∏ j : Fin G, completionProb μ (State.initial x) (yGroup j)) * R x (yGroup i) =
      valueFn R eos T_max μ (State.initial x) := by
  let g : Fin G → List V → ℝ :=
    fun j y ↦ completionProb μ (State.initial x) y * if j = i then R x y else 1
  have hprod : ∀ yGroup : Fin G → List V,
      (∏ j : Fin G, completionProb μ (State.initial x) (yGroup j)) * R x (yGroup i) =
        ∏ j : Fin G, g j (yGroup j) := fun yGroup ↦ by
    dsimp [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
  simp_rw [hprod]; rw [← Finset.prod_univ_sum]
  have hfac : ∀ j : Fin G, ∑ y ∈ validResponses eos T_max, g j y =
      if j = i then valueFn R eos T_max μ (State.initial x) else 1 := fun j ↦ by
    dsimp [g]; by_cases hji : j = i
    · subst hji; simp [expected_reward_eq_initial_valueFn]
    · simp [hji]
  simp_rw [hfac]; simp

/-- For `G ≥ 1` independent rollouts from `μ`, `groupMean` is an unbiased estimator of `V^μ(x)`. -/
theorem expected_groupMean_eq_initial_valueFn {V : Type*} [Fintype V] {G : ℕ} (hG : 0 < G)
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) (μ : Policy V) (x : List V) :
    ∑ yGroup ∈ Fintype.piFinset (fun _ : Fin G ↦ validResponses eos T_max),
      groupRolloutProb μ x yGroup * groupMean (groupRewards R x yGroup) =
      valueFn R eos T_max μ (State.initial x) := by
  have hG_ne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hG)
  simp only [groupRolloutProb_def, groupMean_def, groupRewards_def]
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [expected_ith_reward_eq_initial_valueFn]; simp [hG_ne]

/-- Population reward variance $\mathrm{Var}_{y \sim \mathbb{P}_\mu(\cdot \mid x)}(R(x, y))$. -/
noncomputable def rewardVariance {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (μ : Policy V) (x : List V) : ℝ :=
  ∑ y ∈ validResponses eos T_max,
    completionProb μ (State.initial x) y * (R x y - valueFn R eos T_max μ (State.initial x)) ^ 2

theorem rewardVariance_def {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (μ : Policy V) (x : List V) :
    rewardVariance R eos T_max μ x = ∑ y ∈ validResponses eos T_max,
      completionProb μ (State.initial x) y *
        (R x y - valueFn R eos T_max μ (State.initial x)) ^ 2 := by rfl

/-- The population reward variance under `μ` is non-negative. -/
theorem rewardVariance_nonneg {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (μ : Policy V) (x : List V) : 0 ≤ rewardVariance R eos T_max μ x := by
  rw [rewardVariance_def]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (completionProb_nonneg μ _ y) (sq_nonneg _)

/-- The population reward variance is strictly positive whenever some positive-probability valid
response has reward differing from `V^μ(x)`. -/
theorem rewardVariance_pos_of_exists_ne {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (μ : Policy V) (x : List V)
    (h : ∃ y ∈ validResponses eos T_max, 0 < completionProb μ (State.initial x) y ∧
      R x y ≠ valueFn R eos T_max μ (State.initial x)) :
    0 < rewardVariance R eos T_max μ x := by
  rcases h with ⟨y, hy, hprob, hne⟩
  rw [rewardVariance_def]
  refine lt_of_lt_of_le (mul_pos hprob (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) ?_
  exact Finset.single_le_sum (f := fun z ↦ completionProb μ (State.initial x) z *
    (R x z - valueFn R eos T_max μ (State.initial x)) ^ 2)
    (fun z _ ↦ mul_nonneg (completionProb_nonneg μ _ z) (sq_nonneg _)) hy

/-- Prompt weight $\phi(x) = 1 / \sqrt{\mathrm{Var}_{y \sim \mathbb{P}_\mu(\cdot \mid x)}
(R(x, y))}$ normalizing by the inverse population reward standard deviation. -/
noncomputable def invStdPromptWeight {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (μ : Policy V) (x : List V) : ℝ :=
  1 / Real.sqrt (rewardVariance R eos T_max μ x)

theorem invStdPromptWeight_def {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (μ : Policy V) (x : List V) :
    invStdPromptWeight R eos T_max μ x = 1 / Real.sqrt (rewardVariance R eos T_max μ x) := by rfl

/-- When the population reward variance is positive, `invStdPromptWeight` is strictly positive. -/
theorem invStdPromptWeight_pos {V : Type*} [Fintype V] (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (μ : Policy V) (x : List V) (hvar : 0 < rewardVariance R eos T_max μ x) :
    0 < invStdPromptWeight R eos T_max μ x := by
  rw [invStdPromptWeight_def]; exact div_pos one_pos (Real.sqrt_pos.mpr hvar)

/-- Scalar empirical substitution turning the linearized gradient factor into `-A^i`. -/
theorem step2_empirical_substitution_eq {V : Type*} {G : ℕ} (R : List V → List V → ℝ) (x : List V)
    (yGroup : Fin G → List V) (i : Fin G) (gradLogPlusKL : ℝ) :
    -(1 / groupStd (groupRewards R x yGroup)) *
        (R x (yGroup i) - groupMean (groupRewards R x yGroup)) * gradLogPlusKL =
      -grpoAdvantage (groupRewards R x yGroup) i * gradLogPlusKL := by
  simp only [grpoAdvantage_def, groupRewards_def]; ring

/-- Fréchet empirical substitution turning the linearized gradient factor into `(-A^i) • g`. -/
theorem step2_empirical_substitution_fderiv_eq {V : Type*} {G : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : List V → List V → ℝ) (x : List V)
    (yGroup : Fin G → List V) (i : Fin G) (gradLogPlusKL : E →L[ℝ] ℝ) :
    (-(1 / groupStd (groupRewards R x yGroup)) *
        (R x (yGroup i) - groupMean (groupRewards R x yGroup))) • gradLogPlusKL =
      (-grpoAdvantage (groupRewards R x yGroup) i) • gradLogPlusKL := by
  congr 1; simp only [grpoAdvantage_def, groupRewards_def]; ring

/-! ### Practical Approximation Step 3: Binary KL Substitution and Additive Smoothing -/

section Step3And4FDeriv

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Policy-level Fréchet `HasFDerivAt` binary KL gradient identity directly on
`(policyBinaryKL μ (πParam θ) s y).toReal`. -/
theorem hasFDerivAt_policy_log_add_reverse_binaryKL (μ : Policy V) (s : State V) (y : V)
    {πParam : E → Policy V} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt (fun θ ↦ (πParam θ s y).toReal) p' θ₀)
    (hp₀ : 0 < (πParam θ₀ s y).toReal) (hp₁ : (πParam θ₀ s y).toReal < 1) :
    HasFDerivAt
      (fun θ ↦ Real.log (πParam θ s y).toReal + (policyBinaryKL μ (πParam θ) s y).toReal)
      (((1 - (μ s y).toReal) / (1 - (πParam θ₀ s y).toReal)) •
        (((πParam θ₀ s y).toReal)⁻¹ • p')) θ₀ := by
  refine (hasFDerivAt_log_add_reverse_binaryKLDiv (μ s y).toReal hp hp₀ hp₁).congr_of_eventuallyEq
    ?_
  filter_upwards [hp.continuousAt.eventually (isOpen_Ioi.mem_nhds hp₀),
    hp.continuousAt.eventually (isOpen_Iio.mem_nhds hp₁)] with θ hθ₀ hθ₁
  rw [policyBinaryKL_toReal_eq_binaryKLDiv μ (πParam θ) s y hθ₀ hθ₁]

/-- Policy-level Fréchet `fderiv` binary KL gradient identity on `policyBinaryKL`. -/
theorem fderiv_policy_log_add_reverse_binaryKL (μ : Policy V) (s : State V) (y : V)
    {πParam : E → Policy V} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt (fun θ ↦ (πParam θ s y).toReal) p' θ₀)
    (hp₀ : 0 < (πParam θ₀ s y).toReal) (hp₁ : (πParam θ₀ s y).toReal < 1) :
    fderiv ℝ (fun θ ↦ Real.log (πParam θ s y).toReal + (policyBinaryKL μ (πParam θ) s y).toReal)
        θ₀ =
      ((1 - (μ s y).toReal) / (1 - (πParam θ₀ s y).toReal)) •
        fderiv ℝ (fun θ ↦ Real.log (πParam θ s y).toReal) θ₀ := by
  rw [(hasFDerivAt_policy_log_add_reverse_binaryKL μ s y hp hp₀ hp₁).fderiv,
    (hasFDerivAt_log_prob hp (ne_of_gt hp₀)).fderiv]

/-- Fréchet binary KL gradient substitution producing `(-A^i * ω_t^i|_{ε=0}) • ∇ log π`. -/
theorem fderiv_step3_binaryKL_grad_eq {G : ℕ} (R : List V → List V → ℝ) (μ : Policy V)
    (x : List V) (yGroup : Fin G → List V) (i : Fin G) (t : Fin (yGroup i).length)
    {πParam : E → Policy V} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt
      (fun θ ↦ (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) p' θ₀)
    (hp₀ : 0 < (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal)
    (hp₁ : (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal < 1) :
    (-grpoAdvantage (groupRewards R x yGroup) i) •
        fderiv ℝ (fun θ ↦
          Real.log (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal +
            (policyBinaryKL μ (πParam θ) (State.atStep x (yGroup i) t.1)
              ((yGroup i)[t.1]'t.2)).toReal) θ₀ =
      (-grpoAdvantage (groupRewards R x yGroup) i *
          tokenMismatchWeight (πParam θ₀) μ 0 x (yGroup i) t) •
        fderiv ℝ (fun θ ↦
          Real.log (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) θ₀ := by
  rw [fderiv_policy_log_add_reverse_binaryKL μ _ _ hp hp₀ hp₁, tokenMismatchWeight_zero_eps,
    smul_smul]

/-! ### Practical Approximation Step 4: Masking and Clipping Gradients -/

/-- Fréchet `HasFDerivAt` formula for the per-token BPO loss with stop-gradient `πParam θ₀`. -/
theorem hasFDerivAt_policyBpoTokenLoss {G : ℕ} (R : List V → List V → ℝ)
    (eps epsLow epsHigh cap : ℝ) (μ : Policy V) (x : List V) (yGroup : Fin G → List V)
    (i : Fin G) (t : Fin (yGroup i).length) {πParam : E → Policy V} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt
      (fun θ ↦ (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) p' θ₀)
    (hpos : 0 < (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) :
    let adv := grpoAdvantage (groupRewards R x yGroup) i
    let w := tokenMismatchWeight (πParam θ₀) μ eps x (yGroup i) t
    let mask := bpoClipMask adv w epsLow epsHigh
    HasFDerivAt (fun θ ↦ policyBpoTokenLoss R eps epsLow epsHigh cap (πParam θ₀) μ (πParam θ)
        x yGroup i t)
      ((-adv * mask * min w cap) •
        (((πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal)⁻¹ • p')) θ₀ :=
  hasFDerivAt_bpoTokenLoss _ _ _ cap hp hpos

/-- Fréchet `fderiv` formula for the per-token BPO loss in terms of `∇ log π`. -/
theorem fderiv_policyBpoTokenLoss {G : ℕ} (R : List V → List V → ℝ) (eps epsLow epsHigh cap : ℝ)
    (μ : Policy V) (x : List V) (yGroup : Fin G → List V) (i : Fin G) (t : Fin (yGroup i).length)
    {πParam : E → Policy V} {p' : E →L[ℝ] ℝ} {θ₀ : E}
    (hp : HasFDerivAt
      (fun θ ↦ (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) p' θ₀)
    (hpos : 0 < (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) :
    let adv := grpoAdvantage (groupRewards R x yGroup) i
    let w := tokenMismatchWeight (πParam θ₀) μ eps x (yGroup i) t
    let mask := bpoClipMask adv w epsLow epsHigh
    fderiv ℝ (fun θ ↦ policyBpoTokenLoss R eps epsLow epsHigh cap (πParam θ₀) μ (πParam θ)
        x yGroup i t) θ₀ =
      (-adv * mask * min w cap) •
        fderiv ℝ (fun θ ↦
          Real.log (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) θ₀ := by
  dsimp only
  rw [(hasFDerivAt_policyBpoTokenLoss R eps epsLow epsHigh cap μ x yGroup i t hp hpos).fderiv,
    (hasFDerivAt_log_prob hp (ne_of_gt hpos)).fderiv]

end Step3And4FDeriv

/-- Policy-level scalar `HasDerivAt` binary KL gradient identity on `policyBinaryKL`. -/
theorem hasDerivAt_policy_log_add_reverse_binaryKL {V : Type*} (μ : Policy V) (s : State V) (y : V)
    {πParam : ℝ → Policy V} {p' θ₀ : ℝ} (hp : HasDerivAt (fun θ ↦ (πParam θ s y).toReal) p' θ₀)
    (hp₀ : 0 < (πParam θ₀ s y).toReal) (hp₁ : (πParam θ₀ s y).toReal < 1) :
    HasDerivAt
      (fun θ ↦ Real.log (πParam θ s y).toReal + (policyBinaryKL μ (πParam θ) s y).toReal)
      (((1 - (μ s y).toReal) / (1 - (πParam θ₀ s y).toReal)) *
        (p' / (πParam θ₀ s y).toReal)) θ₀ := by
  have h := (hasFDerivAt_policy_log_add_reverse_binaryKL μ s y hp.hasFDerivAt hp₀ hp₁).hasDerivAt
  simpa [div_eq_inv_mul] using h

/-- Policy-level scalar `deriv` binary KL gradient identity on `policyBinaryKL`. -/
theorem deriv_policy_log_add_reverse_binaryKL {V : Type*} (μ : Policy V) (s : State V) (y : V)
    {πParam : ℝ → Policy V} {p' θ₀ : ℝ} (hp : HasDerivAt (fun θ ↦ (πParam θ s y).toReal) p' θ₀)
    (hp₀ : 0 < (πParam θ₀ s y).toReal) (hp₁ : (πParam θ₀ s y).toReal < 1) :
    deriv (fun θ ↦ Real.log (πParam θ s y).toReal + (policyBinaryKL μ (πParam θ) s y).toReal) θ₀ =
      ((1 - (μ s y).toReal) / (1 - (πParam θ₀ s y).toReal)) *
        deriv (fun θ ↦ Real.log (πParam θ s y).toReal) θ₀ := by
  rw [(hasDerivAt_policy_log_add_reverse_binaryKL μ s y hp hp₀ hp₁).deriv,
    (hasDerivAt_log_prob hp (ne_of_gt hp₀)).deriv]

/-- Scalar binary KL gradient substitution producing `-A^i * ω_t^i|_{ε=0} * d/dθ log π`. -/
theorem step3_binaryKL_grad_eq {V : Type*} {G : ℕ} (R : List V → List V → ℝ) (μ : Policy V)
    (x : List V) (yGroup : Fin G → List V) (i : Fin G) (t : Fin (yGroup i).length)
    {πParam : ℝ → Policy V} {p' θ₀ : ℝ}
    (hp : HasDerivAt
      (fun θ ↦ (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) p' θ₀)
    (hp₀ : 0 < (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal)
    (hp₁ : (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal < 1) :
    -grpoAdvantage (groupRewards R x yGroup) i *
        deriv (fun θ ↦
          Real.log (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal +
            (policyBinaryKL μ (πParam θ) (State.atStep x (yGroup i) t.1)
              ((yGroup i)[t.1]'t.2)).toReal) θ₀ =
      -grpoAdvantage (groupRewards R x yGroup) i *
        tokenMismatchWeight (πParam θ₀) μ 0 x (yGroup i) t *
        deriv (fun θ ↦
          Real.log (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) θ₀ := by
  rw [deriv_policy_log_add_reverse_binaryKL μ _ _ hp hp₀ hp₁, tokenMismatchWeight_zero_eps,
    mul_assoc]

/-- Additively smoothed per-token gradient direction `-A^i * ω_t^i * ∇ log π`. -/
noncomputable def smoothedTokenGrad {V : Type*} {G : ℕ} (R : List V → List V → ℝ) (π μ : Policy V)
    (eps : ℝ) (x : List V) (yGroup : Fin G → List V) (i : Fin G) (t : Fin (yGroup i).length)
    (gradLogProb : ℝ) : ℝ :=
  -grpoAdvantage (groupRewards R x yGroup) i *
    tokenMismatchWeight π μ eps x (yGroup i) t * gradLogProb

theorem smoothedTokenGrad_def {V : Type*} {G : ℕ} (R : List V → List V → ℝ) (π μ : Policy V)
    (eps : ℝ) (x : List V) (yGroup : Fin G → List V) (i : Fin G) (t : Fin (yGroup i).length)
    (gradLogProb : ℝ) :
    smoothedTokenGrad R π μ eps x yGroup i t gradLogProb =
      -grpoAdvantage (groupRewards R x yGroup) i *
        tokenMismatchWeight π μ eps x (yGroup i) t * gradLogProb := by rfl

/-- At `ε = 0`, `smoothedTokenGrad` recovers the unsmoothed binary KL gradient direction. -/
@[simp]
theorem smoothedTokenGrad_zero_eps {V : Type*} {G : ℕ} (R : List V → List V → ℝ) (π μ : Policy V)
    (x : List V) (yGroup : Fin G → List V) (i : Fin G) (t : Fin (yGroup i).length)
    (gradLogProb : ℝ) :
    smoothedTokenGrad R π μ 0 x yGroup i t gradLogProb =
      -grpoAdvantage (groupRewards R x yGroup) i *
        ((1 - (μ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) /
          (1 - (π (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal)) *
        gradLogProb := by
  rw [smoothedTokenGrad_def, tokenMismatchWeight_zero_eps]

/-- Scalar `HasDerivAt` formula for the per-token BPO loss with stop-gradient `πParam θ₀`. -/
theorem hasDerivAt_policyBpoTokenLoss {V : Type*} {G : ℕ} (R : List V → List V → ℝ)
    (eps epsLow epsHigh cap : ℝ) (μ : Policy V) (x : List V) (yGroup : Fin G → List V)
    (i : Fin G) (t : Fin (yGroup i).length) {πParam : ℝ → Policy V} {p' θ₀ : ℝ}
    (hp : HasDerivAt
      (fun θ ↦ (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) p' θ₀)
    (hpos : 0 < (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) :
    let adv := grpoAdvantage (groupRewards R x yGroup) i
    let w := tokenMismatchWeight (πParam θ₀) μ eps x (yGroup i) t
    let mask := bpoClipMask adv w epsLow epsHigh
    HasDerivAt (fun θ ↦ policyBpoTokenLoss R eps epsLow epsHigh cap (πParam θ₀) μ (πParam θ)
        x yGroup i t)
      (-adv * mask * min w cap *
        (p' / (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal)) θ₀ :=
  hasDerivAt_bpoTokenLoss _ _ _ cap hp hpos

/-- Scalar `deriv` formula for the per-token BPO loss in terms of `d/dθ log π`. -/
theorem deriv_policyBpoTokenLoss {V : Type*} {G : ℕ} (R : List V → List V → ℝ)
    (eps epsLow epsHigh cap : ℝ) (μ : Policy V) (x : List V) (yGroup : Fin G → List V)
    (i : Fin G) (t : Fin (yGroup i).length) {πParam : ℝ → Policy V} {p' θ₀ : ℝ}
    (hp : HasDerivAt
      (fun θ ↦ (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) p' θ₀)
    (hpos : 0 < (πParam θ₀ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) :
    let adv := grpoAdvantage (groupRewards R x yGroup) i
    let w := tokenMismatchWeight (πParam θ₀) μ eps x (yGroup i) t
    let mask := bpoClipMask adv w epsLow epsHigh
    deriv (fun θ ↦ policyBpoTokenLoss R eps epsLow epsHigh cap (πParam θ₀) μ (πParam θ)
        x yGroup i t) θ₀ =
      -adv * mask * min w cap *
        deriv (fun θ ↦
          Real.log (πParam θ (State.atStep x (yGroup i) t.1) ((yGroup i)[t.1]'t.2)).toReal) θ₀ := by
  dsimp only
  rw [(hasDerivAt_policyBpoTokenLoss R eps epsLow epsHigh cap μ x yGroup i t hp hpos).deriv,
    (hasDerivAt_log_prob hp (ne_of_gt hpos)).deriv]

end Papers.arxiv_2609_15987

end
