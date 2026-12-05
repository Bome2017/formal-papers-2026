module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels", arXiv:2604.19061 (v1),
   https://arxiv.org/abs/2604.19061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Papers.arxiv_2604_19061.ScoreTweedieOnsager
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Module C: SISO-LMMSE Coupling Module for Three-Module SC-VAMP

This module formalizes the linear minimum mean-square error (LMMSE) coupling module (Module C)
of Three-Module Score-Based Vector Approximate Message Passing (SC-VAMP) under standard
Lean axioms. Given Gaussian pseudo-observations $R_X = X + \sqrt{v_x} N_X$ and
$R_W = H X + \sqrt{v_w} N_W$ with linear mixing matrix $H \in \mathbb{R}^{M \times N}$,
Module C computes the exact Gaussian posterior precision, covariance, posterior means, scalar
posterior variances, Onsager coefficients, and Onsager-corrected extrinsic messages.

## Main declarations

- `Papers.arxiv_2604_19061.moduleCPrecisionX`, `Papers.arxiv_2604_19061.moduleCCovX`,
  `Papers.arxiv_2604_19061.moduleCPostMeanX`, `Papers.arxiv_2604_19061.moduleCPostMeanW`,
  `Papers.arxiv_2604_19061.moduleCPostVarX`, `Papers.arxiv_2604_19061.moduleCPostVarW`,
  `Papers.arxiv_2604_19061.moduleCAlphaX`, `Papers.arxiv_2604_19061.moduleCAlphaW`,
  `Papers.arxiv_2604_19061.moduleCExtrinsicX`, `Papers.arxiv_2604_19061.moduleCExtrinsicW`,
  `Papers.arxiv_2604_19061.moduleCExtrinsicXClipped`,
  `Papers.arxiv_2604_19061.moduleCExtrinsicWClipped`: SISO-LMMSE operators and extrinsic
  message maps.
- `Papers.arxiv_2604_19061.moduleCPrecisionX_eq_smul_ridgePrecision`,
  `Papers.arxiv_2604_19061.posDef_moduleCPrecisionX`,
  `Papers.arxiv_2604_19061.posDef_moduleCCovX`,
  `Papers.arxiv_2604_19061.moduleC_completion_of_square`,
  `Papers.arxiv_2604_19061.moduleC_lmmse_optimality`: bridge to
  `ProbabilityTheory.ridgePrecision`, positive definiteness, quadratic completion of the square,
  and strict LMMSE optimality.
- `Papers.arxiv_2604_19061.moduleC_tweedie_x`,
  `Papers.arxiv_2604_19061.moduleC_tweedie_w`: Tweedie's derivative identities on the marginal
  quadratic exponent.
- `Papers.arxiv_2604_19061.moduleCCovW_woodbury`,
  `Papers.arxiv_2604_19061.moduleC_alpha_conservation`,
  `Papers.arxiv_2604_19061.moduleCAlphaX_pos`, `Papers.arxiv_2604_19061.moduleCAlphaX_le_one`,
  `Papers.arxiv_2604_19061.moduleCAlphaX_lt_one_of_ne_zero`,
  `Papers.arxiv_2604_19061.moduleCAlphaW_nonneg`,
  `Papers.arxiv_2604_19061.moduleCAlphaW_lt_one`,
  `Papers.arxiv_2604_19061.moduleCAlphaW_pos_of_ne_zero`: dual Woodbury identity, trace
  conservation law $(N \alpha_x^C + M \alpha_w^C = N)$, and strict Onsager bounds.
- `Papers.arxiv_2604_19061.eigenvalues_gram_nonneg`,
  `Papers.arxiv_2604_19061.moduleCPostVarX_eq_sum_eigenvalues`,
  `Papers.arxiv_2604_19061.moduleCAlphaX_eq_sum_eigenvalues`,
  `Papers.arxiv_2604_19061.moduleCPostVarW_eq_sum_eigenvalues`,
  `Papers.arxiv_2604_19061.moduleCAlphaW_eq_sum_eigenvalues`,
  `Papers.arxiv_2604_19061.moduleCAlphaW_eq_sum_eigenvalues_dual`: spectral eigendecomposition
  formulas for posterior variances and Onsager coefficients.
- `Papers.arxiv_2604_19061.blockDiagChannel`, `Papers.arxiv_2604_19061.blockDiagChannelFin`,
  `Papers.arxiv_2604_19061.moduleCPrecisionX_blockDiag`,
  `Papers.arxiv_2604_19061.moduleCCovX_blockDiag`,
  `Papers.arxiv_2604_19061.moduleCPostMeanX_blockDiag`,
  `Papers.arxiv_2604_19061.moduleCPostVarX_blockDiag`,
  `Papers.arxiv_2604_19061.moduleCPostVarW_blockDiag`,
  `Papers.arxiv_2604_19061.moduleCAlphaX_blockDiag`,
  `Papers.arxiv_2604_19061.moduleCAlphaW_blockDiag`: block-diagonal channel reduction.

## Source correspondence

- `arXiv:2604.19061v1`:
  - Section III-B1 (`sec:modC`): SISO-LMMSE precision, covariance, posterior means, scalar
    posterior variances, spectral eigenvalue formulas, and extrinsic outputs.
  - Section III-B3 (`sec:modB`): Onsager coefficient clipping to $[\varepsilon, 1 - \varepsilon]$.
  - Section IV-B (`sec:exp_tanh`): Block-diagonal channel reduction for shared $m \times n$
    sub-channel blocks.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_19061

open Matrix

section Definitions

/-- Posterior precision matrix $P_x^C = v_x^{-1} I_N + v_w^{-1} H^\top H$ of Module C for
channel matrix $H \in \mathbb{R}^{M \times N}$ and input pseudo-observation variances
$v_x, v_w \in \mathbb{R}$. -/
noncomputable def moduleCPrecisionX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  vx⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) + vw⁻¹ • (Hᵀ * H)

/-- Unfolding equation for `moduleCPrecisionX`. -/
lemma moduleCPrecisionX_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    moduleCPrecisionX H vx vw =
      vx⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) + vw⁻¹ • (Hᵀ * H) := rfl

/-- Entrywise evaluation of `moduleCPrecisionX`. -/
@[simp, grind =]
lemma moduleCPrecisionX_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ)
    (i j : Fin N) :
    moduleCPrecisionX H vx vw i j =
      vx⁻¹ * (1 : Matrix (Fin N) (Fin N) ℝ) i j + vw⁻¹ * (Hᵀ * H) i j := rfl

/-- Posterior covariance matrix $\Sigma_x^C = (v_x^{-1} I_N + v_w^{-1} H^\top H)^{-1}$ of
Module C. -/
noncomputable def moduleCCovX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (moduleCPrecisionX H vx vw)⁻¹

/-- Unfolding equation for `moduleCCovX`. -/
lemma moduleCCovX_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    moduleCCovX H vx vw = (moduleCPrecisionX H vx vw)⁻¹ := rfl

/-- Posterior mean vector $\hat{x}_{\mathrm{post}}^C = \Sigma_x^C (v_x^{-1} r_x +
v_w^{-1} H^\top r_w)$ on the $X$-side in Module C. -/
noncomputable def moduleCPostMeanX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) : Fin N → ℝ :=
  moduleCCovX H vx vw *ᵥ (vx⁻¹ • rx + vw⁻¹ • (Hᵀ *ᵥ rw))

/-- Unfolding equation for `moduleCPostMeanX`. -/
lemma moduleCPostMeanX_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) :
    moduleCPostMeanX H rx rw vx vw =
      moduleCCovX H vx vw *ᵥ (vx⁻¹ • rx + vw⁻¹ • (Hᵀ *ᵥ rw)) := rfl

/-- Posterior mean vector $\hat{w}_{\mathrm{post}}^C = H \hat{x}_{\mathrm{post}}^C$ on the
$W$-side in Module C. -/
noncomputable def moduleCPostMeanW {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) : Fin M → ℝ :=
  H *ᵥ moduleCPostMeanX H rx rw vx vw

/-- Unfolding equation for `moduleCPostMeanW`. -/
lemma moduleCPostMeanW_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) :
    moduleCPostMeanW H rx rw vx vw = H *ᵥ moduleCPostMeanX H rx rw vx vw := rfl

/-- Scalar posterior variance $v_{\mathrm{post}, x}^C = \frac{1}{N} \mathrm{Tr}(\Sigma_x^C)$ on
the $X$-side in Module C. -/
noncomputable def moduleCPostVarX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) : ℝ :=
  (Matrix.trace (moduleCCovX H vx vw)) / N

/-- Unfolding equation for `moduleCPostVarX`. -/
lemma moduleCPostVarX_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    moduleCPostVarX H vx vw = (Matrix.trace (moduleCCovX H vx vw)) / N := rfl

/-- Scalar posterior variance
$v_{\mathrm{post}, w}^C = \frac{1}{M} \mathrm{Tr}(H \Sigma_x^C H^\top)$ on the $W$-side in
Module C. -/
noncomputable def moduleCPostVarW {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) : ℝ :=
  (Matrix.trace (H * moduleCCovX H vx vw * Hᵀ)) / M

/-- Unfolding equation for `moduleCPostVarW`. -/
lemma moduleCPostVarW_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    moduleCPostVarW H vx vw = (Matrix.trace (H * moduleCCovX H vx vw * Hᵀ)) / M := rfl

/-- Onsager coefficient $\alpha_x^C = v_{\mathrm{post}, x}^C / v_x$ on the $X$-side in
Module C. -/
noncomputable def moduleCAlphaX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) : ℝ :=
  moduleCPostVarX H vx vw / vx

/-- Unfolding equation for `moduleCAlphaX`. -/
lemma moduleCAlphaX_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    moduleCAlphaX H vx vw = moduleCPostVarX H vx vw / vx := rfl

/-- Onsager coefficient $\alpha_w^C = v_{\mathrm{post}, w}^C / v_w$ on the $W$-side in
Module C. -/
noncomputable def moduleCAlphaW {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) : ℝ :=
  moduleCPostVarW H vx vw / vw

/-- Unfolding equation for `moduleCAlphaW`. -/
lemma moduleCAlphaW_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    moduleCAlphaW H vx vw = moduleCPostVarW H vx vw / vw := rfl

/-- Raw extrinsic message pair $(r_x^{C, \mathrm{out}}, v_x^{C, \mathrm{out}})$ produced by
Module C on the $X$-side. -/
noncomputable def moduleCExtrinsicX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) : (Fin N → ℝ) × ℝ :=
  let α := moduleCAlphaX H vx vw
  let μ := moduleCPostMeanX H rx rw vx vw
  ((1 - α)⁻¹ • (μ - α • rx), (α / (1 - α)) * vx)

/-- Unfolding equation for `moduleCExtrinsicX`. -/
lemma moduleCExtrinsicX_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) :
    moduleCExtrinsicX H rx rw vx vw =
      let α := moduleCAlphaX H vx vw
      let μ := moduleCPostMeanX H rx rw vx vw
      ((1 - α)⁻¹ • (μ - α • rx), (α / (1 - α)) * vx) := rfl

/-- Raw extrinsic message pair $(r_w^{C, \mathrm{out}}, v_w^{C, \mathrm{out}})$ produced by
Module C on the $W$-side. -/
noncomputable def moduleCExtrinsicW {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) : (Fin M → ℝ) × ℝ :=
  let α := moduleCAlphaW H vx vw
  let μ := moduleCPostMeanW H rx rw vx vw
  ((1 - α)⁻¹ • (μ - α • rw), (α / (1 - α)) * vw)

/-- Unfolding equation for `moduleCExtrinsicW`. -/
lemma moduleCExtrinsicW_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) :
    moduleCExtrinsicW H rx rw vx vw =
      let α := moduleCAlphaW H vx vw
      let μ := moduleCPostMeanW H rx rw vx vw
      ((1 - α)⁻¹ • (μ - α • rw), (α / (1 - α)) * vw) := rfl

/-- Clipped extrinsic message pair $(r_x^{C, \mathrm{out}}, v_x^{C, \mathrm{out}})$ on the
$X$-side with Onsager coefficient clipped to $[\varepsilon, 1 - \varepsilon]$. -/
noncomputable def moduleCExtrinsicXClipped {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw eps : ℝ) : (Fin N → ℝ) × ℝ :=
  let α := clipOnsager (moduleCAlphaX H vx vw) eps
  let μ := moduleCPostMeanX H rx rw vx vw
  ((1 - α)⁻¹ • (μ - α • rx), (α / (1 - α)) * vx)

/-- Unfolding equation for `moduleCExtrinsicXClipped`. -/
lemma moduleCExtrinsicXClipped_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw eps : ℝ) :
    moduleCExtrinsicXClipped H rx rw vx vw eps =
      let α := clipOnsager (moduleCAlphaX H vx vw) eps
      let μ := moduleCPostMeanX H rx rw vx vw
      ((1 - α)⁻¹ • (μ - α • rx), (α / (1 - α)) * vx) := rfl

/-- Clipped extrinsic message pair $(r_w^{C, \mathrm{out}}, v_w^{C, \mathrm{out}})$ on the
$W$-side with Onsager coefficient clipped to $[\varepsilon, 1 - \varepsilon]$. -/
noncomputable def moduleCExtrinsicWClipped {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw eps : ℝ) : (Fin M → ℝ) × ℝ :=
  let α := clipOnsager (moduleCAlphaW H vx vw) eps
  let μ := moduleCPostMeanW H rx rw vx vw
  ((1 - α)⁻¹ • (μ - α • rw), (α / (1 - α)) * vw)

/-- Unfolding equation for `moduleCExtrinsicWClipped`. -/
lemma moduleCExtrinsicWClipped_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw eps : ℝ) :
    moduleCExtrinsicWClipped H rx rw vx vw eps =
      let α := clipOnsager (moduleCAlphaW H vx vw) eps
      let μ := moduleCPostMeanW H rx rw vx vw
      ((1 - α)⁻¹ • (μ - α • rw), (α / (1 - α)) * vw) := rfl

/-- Positivity of the clipped $X$-side extrinsic variance when $0 < \varepsilon \le 1 / 2$ and
$0 < v_x$. -/
theorem moduleCExtrinsicXClipped_var_pos {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx : ℝ} (hvx : 0 < vx) (vw : ℝ)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2) :
    0 < (moduleCExtrinsicXClipped H rx rw vx vw eps).2 := by
  rw [moduleCExtrinsicXClipped_def]
  obtain ⟨hlo, hhi⟩ := clipOnsager_mem_Icc (moduleCAlphaX H vx vw) heps1
  have hα : 0 < clipOnsager (moduleCAlphaX H vx vw) eps := lt_of_lt_of_le heps0 hlo
  have h1α : 0 < 1 - clipOnsager (moduleCAlphaX H vx vw) eps := by linarith
  exact mul_pos (div_pos hα h1α) hvx

/-- Positivity of the clipped $W$-side extrinsic variance when $0 < \varepsilon \le 1 / 2$ and
$0 < v_w$. -/
theorem moduleCExtrinsicWClipped_var_pos {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx : ℝ) {vw : ℝ} (hvw : 0 < vw)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2) :
    0 < (moduleCExtrinsicWClipped H rx rw vx vw eps).2 := by
  rw [moduleCExtrinsicWClipped_def]
  obtain ⟨hlo, hhi⟩ := clipOnsager_mem_Icc (moduleCAlphaW H vx vw) heps1
  have hα : 0 < clipOnsager (moduleCAlphaW H vx vw) eps := lt_of_lt_of_le heps0 hlo
  have h1α : 0 < 1 - clipOnsager (moduleCAlphaW H vx vw) eps := by linarith
  exact mul_pos (div_pos hα h1α) hvw

end Definitions

section RidgeBridgeAndOptimality

private lemma inv_smul_eq_of_posDef {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
    A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]

/-- Bridge between `moduleCPrecisionX` and `ProbabilityTheory.ridgePrecision`: for $v_w \ne 0$,
$P_x^C = v_w^{-1} A(H, (v_w / v_x)\mathbf{1})$. -/
theorem moduleCPrecisionX_eq_smul_ridgePrecision {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (vx : ℝ) {vw : ℝ} (hvw : vw ≠ 0) :
    moduleCPrecisionX H vx vw =
      vw⁻¹ • ProbabilityTheory.ridgePrecision H (fun _ ↦ vw / vx) := by
  rw [moduleCPrecisionX_def, ProbabilityTheory.ridgePrecision_def, smul_add, add_comm]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · rw [mul_one, div_eq_mul_inv, inv_mul_cancel_left₀ hvw]
  · rw [mul_zero, mul_zero]

/-- Symmetry of the Module C posterior precision matrix $P_x^C$. -/
theorem isSymm_moduleCPrecisionX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    (moduleCPrecisionX H vx vw).IsSymm := by
  rw [moduleCPrecisionX_def]
  have hgram : (Hᵀ * H).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  exact (isSymm_one.smul vx⁻¹).add (hgram.smul vw⁻¹)

/-- Symmetry of the Module C posterior covariance matrix $\Sigma_x^C$. -/
theorem isSymm_moduleCCovX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (vx vw : ℝ) :
    (moduleCCovX H vx vw).IsSymm := by
  rw [moduleCCovX_def]
  exact (isSymm_moduleCPrecisionX H vx vw).inv

/-- Positive definiteness of $P_x^C$ when $0 < v_x$ and $0 < v_w$, deduced from
`ProbabilityTheory.posDef_ridgePrecision`. -/
theorem posDef_moduleCPrecisionX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    (moduleCPrecisionX H vx vw).PosDef := by
  rw [moduleCPrecisionX_eq_smul_ridgePrecision H vx hvw.ne']
  exact (ProbabilityTheory.posDef_ridgePrecision H fun _ ↦ div_pos hvw hvx).smul
    (inv_pos.mpr hvw)

/-- Positive definiteness of $\Sigma_x^C$ when $0 < v_x$ and $0 < v_w$. -/
theorem posDef_moduleCCovX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    (moduleCCovX H vx vw).PosDef := by
  rw [moduleCCovX_def]
  exact (posDef_moduleCPrecisionX H hvx hvw).inv

/-- Left-right inverse identity $P_x^C \Sigma_x^C = I_N$ for $0 < v_x$ and $0 < v_w$. -/
theorem moduleCPrecisionX_mul_moduleCCovX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCPrecisionX H vx vw * moduleCCovX H vx vw = 1 := by
  rw [moduleCCovX_def]
  exact (moduleCPrecisionX H vx vw).mul_nonsing_inv
    (isUnit_iff_ne_zero.mpr (posDef_moduleCPrecisionX H hvx hvw).det_pos.ne')

/-- Inverse-left identity $\Sigma_x^C P_x^C = I_N$ for $0 < v_x$ and $0 < v_w$. -/
theorem moduleCCovX_mul_moduleCPrecisionX {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCCovX H vx vw * moduleCPrecisionX H vx vw = 1 := by
  rw [moduleCCovX_def]
  exact (moduleCPrecisionX H vx vw).nonsing_inv_mul
    (isUnit_iff_ne_zero.mpr (posDef_moduleCPrecisionX H hvx hvw).det_pos.ne')

/-- Decomposition of `moduleCPostMeanX` into the $W$-side `ProbabilityTheory.ridgeMean` plus the
$X$-side prior precision term. -/
theorem moduleCPostMeanX_eq_add_ridgeMean {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCPostMeanX H rx rw vx vw =
      moduleCCovX H vx vw *ᵥ (vx⁻¹ • rx) +
        ProbabilityTheory.ridgeMean H (fun _ ↦ vw / vx) rw := by
  rw [moduleCPostMeanX_def, mulVec_add, ProbabilityTheory.ridgeMean_def]
  congr 1
  have hridge : (ProbabilityTheory.ridgePrecision H (fun _ ↦ vw / vx)).PosDef :=
    ProbabilityTheory.posDef_ridgePrecision H fun _ ↦ div_pos hvw hvx
  rw [moduleCCovX_def, moduleCPrecisionX_eq_smul_ridgePrecision H vx hvw.ne',
    inv_smul_eq_of_posDef (inv_ne_zero hvw.ne') hridge, inv_inv,
    smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hvw.ne', one_smul]

/-- **Module C quadratic completion of the square**: for $0 < v_x$, $0 < v_w$, $x, r_x \in
\mathbb{R}^N$, and $r_w \in \mathbb{R}^M$, writing $P = P_x^C$ and $\mu_x =
\hat{x}_{\mathrm{post}}^C$,
$v_x^{-1} \|x - r_x\|^2 + v_w^{-1} \|H x - r_w\|^2 =
(x - \mu_x)^\top P (x - \mu_x) + \bigl(v_x^{-1} \|r_x\|^2 + v_w^{-1} \|r_w\|^2 -
\mu_x^\top P \mu_x\bigr)$. -/
theorem moduleC_completion_of_square {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (x rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    vx⁻¹ * ((x - rx) ⬝ᵥ (x - rx)) + vw⁻¹ * ((H *ᵥ x - rw) ⬝ᵥ (H *ᵥ x - rw)) =
      (x - moduleCPostMeanX H rx rw vx vw) ⬝ᵥ
        (moduleCPrecisionX H vx vw *ᵥ (x - moduleCPostMeanX H rx rw vx vw)) +
        (vx⁻¹ * (rx ⬝ᵥ rx) + vw⁻¹ * (rw ⬝ᵥ rw) -
          moduleCPostMeanX H rx rw vx vw ⬝ᵥ
            (moduleCPrecisionX H vx vw *ᵥ moduleCPostMeanX H rx rw vx vw)) := by
  set P := moduleCPrecisionX H vx vw
  set μ := moduleCPostMeanX H rx rw vx vw
  set b : Fin N → ℝ := vx⁻¹ • rx + vw⁻¹ • (Hᵀ *ᵥ rw)
  have hPsymm : P.IsSymm := isSymm_moduleCPrecisionX H vx vw
  have hPμ : P *ᵥ μ = b := by
    dsimp [μ, P]
    rw [moduleCPostMeanX_def, mulVec_mulVec, moduleCPrecisionX_mul_moduleCCovX H hvx hvw,
      one_mulVec]
  have hμPx : μ ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPsymm.eq, hPμ, dotProduct_comm]
  have hxPμ : x ⬝ᵥ (P *ᵥ μ) = x ⬝ᵥ b := by rw [hPμ]
  have hxt : (H *ᵥ x) ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ ((Hᵀ * H) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hrwH : rw ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (Hᵀ *ᵥ rw) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hHrw : (H *ᵥ x) ⬝ᵥ rw = x ⬝ᵥ (Hᵀ *ᵥ rw) := by
    rw [dotProduct_comm, hrwH]
  have hxPx : x ⬝ᵥ (P *ᵥ x) = vx⁻¹ * (x ⬝ᵥ x) + vw⁻¹ * (x ⬝ᵥ ((Hᵀ * H) *ᵥ x)) := by
    dsimp [P]
    rw [moduleCPrecisionX_def, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hxb : x ⬝ᵥ b = vx⁻¹ * (x ⬝ᵥ rx) + vw⁻¹ * (x ⬝ᵥ (Hᵀ *ᵥ rw)) := by
    dsimp [b]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hrx : rx ⬝ᵥ x = x ⬝ᵥ rx := dotProduct_comm rx x
  have hL : vx⁻¹ * ((x - rx) ⬝ᵥ (x - rx)) + vw⁻¹ * ((H *ᵥ x - rw) ⬝ᵥ (H *ᵥ x - rw)) =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ b) + vx⁻¹ * (rx ⬝ᵥ rx) + vw⁻¹ * (rw ⬝ᵥ rw) := by
    simp only [sub_dotProduct, dotProduct_sub, hxt, hrwH, hHrw, hrx]
    rw [hxPx, hxb]
    ring
  have hR : (x - μ) ⬝ᵥ (P *ᵥ (x - μ)) +
      (vx⁻¹ * (rx ⬝ᵥ rx) + vw⁻¹ * (rw ⬝ᵥ rw) - μ ⬝ᵥ (P *ᵥ μ)) =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ b) + vx⁻¹ * (rx ⬝ᵥ rx) + vw⁻¹ * (rw ⬝ᵥ rw) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxPμ, hμPx]
    ring
  rw [hL, hR]

/-- **LMMSE optimality of Module C**: for $0 < v_x$ and $0 < v_w$, $\mu_x =
\hat{x}_{\mathrm{post}}^C$ strictly minimizes $x \mapsto v_x^{-1} \|x - r_x\|^2 +
v_w^{-1} \|H x - r_w\|^2$ over $\mathbb{R}^N$. -/
theorem moduleC_lmmse_optimality {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    (∀ x : Fin N → ℝ,
      vx⁻¹ * ((moduleCPostMeanX H rx rw vx vw - rx) ⬝ᵥ
        (moduleCPostMeanX H rx rw vx vw - rx)) +
        vw⁻¹ * ((H *ᵥ moduleCPostMeanX H rx rw vx vw - rw) ⬝ᵥ
          (H *ᵥ moduleCPostMeanX H rx rw vx vw - rw)) ≤
      vx⁻¹ * ((x - rx) ⬝ᵥ (x - rx)) + vw⁻¹ * ((H *ᵥ x - rw) ⬝ᵥ (H *ᵥ x - rw))) ∧
    (∀ x : Fin N → ℝ, x ≠ moduleCPostMeanX H rx rw vx vw →
      vx⁻¹ * ((moduleCPostMeanX H rx rw vx vw - rx) ⬝ᵥ
        (moduleCPostMeanX H rx rw vx vw - rx)) +
        vw⁻¹ * ((H *ᵥ moduleCPostMeanX H rx rw vx vw - rw) ⬝ᵥ
          (H *ᵥ moduleCPostMeanX H rx rw vx vw - rw)) <
      vx⁻¹ * ((x - rx) ⬝ᵥ (x - rx)) + vw⁻¹ * ((H *ᵥ x - rw) ⬝ᵥ (H *ᵥ x - rw))) := by
  set P := moduleCPrecisionX H vx vw
  set μ := moduleCPostMeanX H rx rw vx vw
  have hP : P.PosDef := posDef_moduleCPrecisionX H hvx hvw
  have hμ := moduleC_completion_of_square H μ rx rw hvx hvw
  rw [sub_self, mulVec_zero, zero_dotProduct, zero_add] at hμ
  have hstrict : ∀ x : Fin N → ℝ, x ≠ μ →
      vx⁻¹ * ((μ - rx) ⬝ᵥ (μ - rx)) + vw⁻¹ * ((H *ᵥ μ - rw) ⬝ᵥ (H *ᵥ μ - rw)) <
      vx⁻¹ * ((x - rx) ⬝ᵥ (x - rx)) + vw⁻¹ * ((H *ᵥ x - rw) ⬝ᵥ (H *ᵥ x - rw)) := by
    intro x hx
    rw [moduleC_completion_of_square H x rx rw hvx hvw, hμ]
    have hpos : 0 < (x - μ) ⬝ᵥ (P *ᵥ (x - μ)) := by
      simpa [star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 (sub_ne_zero.mpr hx)
    linarith
  refine ⟨fun x ↦ ?_, hstrict⟩
  by_cases hx : x = μ
  · subst hx; exact le_rfl
  · exact (hstrict x hx).le

/-- Marginal quadratic exponent $Q(r_x, r_w) = -\frac{1}{2}\bigl(v_x^{-1} \|r_x\|^2 +
v_w^{-1} \|r_w\|^2 - \mu_x^\top P \mu_x\bigr)$ of Module C. -/
noncomputable def moduleCMarginalQuad {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) : ℝ :=
  -(1 / 2) * (vx⁻¹ * (rx ⬝ᵥ rx) + vw⁻¹ * (rw ⬝ᵥ rw) -
    moduleCPostMeanX H rx rw vx vw ⬝ᵥ
      (moduleCPrecisionX H vx vw *ᵥ moduleCPostMeanX H rx rw vx vw))

/-- Unfolding equation for `moduleCMarginalQuad`. -/
lemma moduleCMarginalQuad_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) (vx vw : ℝ) :
    moduleCMarginalQuad H rx rw vx vw =
      -(1 / 2) * (vx⁻¹ * (rx ⬝ᵥ rx) + vw⁻¹ * (rw ⬝ᵥ rw) -
        moduleCPostMeanX H rx rw vx vw ⬝ᵥ
          (moduleCPrecisionX H vx vw *ᵥ moduleCPostMeanX H rx rw vx vw)) := rfl

private lemma deriv_quadratic {f : ℝ → ℝ} (a b c : ℝ)
    (hf : ∀ t, f t = a * t ^ 2 + b * t + c) (t₀ : ℝ) :
    deriv f t₀ = 2 * a * t₀ + b := by
  have hfun : f = fun t ↦ a * t ^ 2 + b * t + c := funext hf
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (a * (2 * t₀ ^ 1)) t₀ :=
    (hasDerivAt_pow 2 t₀).const_mul a
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t) (b * 1) t₀ :=
    (hasDerivAt_id t₀).const_mul b
  have h3 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * t₀ + b) t₀ := by
    convert (h1.add h2).add_const c using 1
    ring
  exact h3.deriv

/-- **Tweedie's derivative identity on the $X$-side**: for $0 < v_x$ and $0 < v_w$,
$r_{x, i} + v_x \frac{\partial Q}{\partial r_{x, i}}(r_x, r_w) = \hat{x}_{\mathrm{post}, i}^C$. -/
theorem moduleC_tweedie_x {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw)
    (i : Fin N) :
    rx i + vx * deriv (fun t ↦ moduleCMarginalQuad H (Function.update rx i t) rw vx vw) (rx i) =
      moduleCPostMeanX H rx rw vx vw i := by
  set P := moduleCPrecisionX H vx vw
  set cov := moduleCCovX H vx vw
  set r0 : Fin N → ℝ := Function.update rx i 0
  set ei : Fin N → ℝ := Pi.single i (1 : ℝ)
  set u0 : Fin N → ℝ := vx⁻¹ • r0 + vw⁻¹ • (Hᵀ *ᵥ rw)
  have hPcov : P * cov = 1 := moduleCPrecisionX_mul_moduleCCovX H hvx hvw
  have hcovSymm : cov.IsSymm := isSymm_moduleCCovX H vx vw
  have hupd : ∀ t : ℝ, Function.update rx i t = r0 + t • ei := by
    intro t; ext j
    by_cases hj : j = i
    · subst hj; simp [r0, ei]
    · simp [r0, ei, hj]
  have hr0ei : r0 ⬝ᵥ ei = 0 := by simp [r0, ei]
  have heiei : ei ⬝ᵥ ei = 1 := by simp [ei]
  have hquad : ∀ t : ℝ,
      moduleCMarginalQuad H (Function.update rx i t) rw vx vw =
        -(1 / 2) * (vx⁻¹ - vx⁻¹ ^ 2 * (ei ⬝ᵥ (cov *ᵥ ei))) * t ^ 2 +
          (vx⁻¹ * ((cov *ᵥ u0) ⬝ᵥ ei)) * t +
          -(1 / 2) * (vx⁻¹ * (r0 ⬝ᵥ r0) + vw⁻¹ * (rw ⬝ᵥ rw) - (cov *ᵥ u0) ⬝ᵥ u0) := by
    intro t
    rw [moduleCMarginalQuad_def, hupd t]
    have hrr : (r0 + t • ei) ⬝ᵥ (r0 + t • ei) = r0 ⬝ᵥ r0 + t ^ 2 := by
      simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm ei r0, hr0ei, heiei]
      ring
    have hrhs : vx⁻¹ • (r0 + t • ei) + vw⁻¹ • (Hᵀ *ᵥ rw) = u0 + (t * vx⁻¹) • ei := by
      dsimp [u0]
      rw [smul_add, smul_smul, mul_comm vx⁻¹ t]
      abel
    have hPμ : P *ᵥ moduleCPostMeanX H (r0 + t • ei) rw vx vw = u0 + (t * vx⁻¹) • ei := by
      rw [moduleCPostMeanX_def, hrhs, mulVec_mulVec]
      change (P * cov) *ᵥ (u0 + (t * vx⁻¹) • ei) = _
      rw [hPcov, one_mulVec]
    have hμ : moduleCPostMeanX H (r0 + t • ei) rw vx vw =
        cov *ᵥ u0 + (t * vx⁻¹) • (cov *ᵥ ei) := by
      rw [moduleCPostMeanX_def, hrhs, mulVec_add, mulVec_smul]
    have hsymm_dot : (cov *ᵥ ei) ⬝ᵥ u0 = (cov *ᵥ u0) ⬝ᵥ ei := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hcovSymm.eq]
    have hμPμ : moduleCPostMeanX H (r0 + t • ei) rw vx vw ⬝ᵥ
        (P *ᵥ moduleCPostMeanX H (r0 + t • ei) rw vx vw) =
        t ^ 2 * vx⁻¹ ^ 2 * (ei ⬝ᵥ (cov *ᵥ ei)) + 2 * t * vx⁻¹ * ((cov *ᵥ u0) ⬝ᵥ ei) +
          (cov *ᵥ u0) ⬝ᵥ u0 := by
      conv_lhs => rhs; rw [hPμ]
      rw [hμ]
      simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hsymm_dot, dotProduct_comm ei (cov *ᵥ ei)]
      ring
    rw [hrr, hμPμ]
    ring
  rw [deriv_quadratic _ _ _ hquad (rx i)]
  have hfull : rx = r0 + rx i • ei := by
    have h := hupd (rx i)
    rwa [Function.update_eq_self] at h
  have hμi : moduleCPostMeanX H rx rw vx vw i =
      (cov *ᵥ u0) ⬝ᵥ ei + rx i * vx⁻¹ * (ei ⬝ᵥ (cov *ᵥ ei)) := by
    have hμeq : moduleCPostMeanX H rx rw vx vw =
        cov *ᵥ u0 + (rx i * vx⁻¹) • (cov *ᵥ ei) := by
      conv_lhs => rw [hfull]
      rw [moduleCPostMeanX_def]
      have hrhs : vx⁻¹ • (r0 + rx i • ei) + vw⁻¹ • (Hᵀ *ᵥ rw) = u0 + (rx i * vx⁻¹) • ei := by
        dsimp [u0]; rw [smul_add, smul_smul, mul_comm vx⁻¹ (rx i)]; abel
      rw [hrhs, mulVec_add, mulVec_smul]
    have hdot : moduleCPostMeanX H rx rw vx vw ⬝ᵥ ei =
        (cov *ᵥ u0) ⬝ᵥ ei + rx i * vx⁻¹ * (ei ⬝ᵥ (cov *ᵥ ei)) := by
      rw [hμeq, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (cov *ᵥ ei) ei]
    simpa [ei, dotProduct_single] using hdot
  rw [hμi]
  have hvx0 : vx ≠ 0 := hvx.ne'
  field_simp
  ring

/-- **Tweedie's derivative identity on the $W$-side**: for $0 < v_x$ and $0 < v_w$,
$r_{w, m} + v_w \frac{\partial Q}{\partial r_{w, m}}(r_x, r_w) =
(H \hat{x}_{\mathrm{post}}^C)_m$. -/
theorem moduleC_tweedie_w {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw)
    (m : Fin M) :
    rw m + vw * deriv (fun t ↦ moduleCMarginalQuad H rx (Function.update rw m t) vx vw) (rw m) =
      (H *ᵥ moduleCPostMeanX H rx rw vx vw) m := by
  set P := moduleCPrecisionX H vx vw
  set cov := moduleCCovX H vx vw
  set r0 : Fin M → ℝ := Function.update rw m 0
  set fm : Fin M → ℝ := Pi.single m (1 : ℝ)
  set hfm : Fin N → ℝ := Hᵀ *ᵥ fm
  set v0 : Fin N → ℝ := vx⁻¹ • rx + vw⁻¹ • (Hᵀ *ᵥ r0)
  have hPcov : P * cov = 1 := moduleCPrecisionX_mul_moduleCCovX H hvx hvw
  have hcovSymm : cov.IsSymm := isSymm_moduleCCovX H vx vw
  have hupd : ∀ t : ℝ, Function.update rw m t = r0 + t • fm := by
    intro t; ext j
    by_cases hj : j = m
    · subst hj; simp [r0, fm]
    · simp [r0, fm, hj]
  have hr0fm : r0 ⬝ᵥ fm = 0 := by simp [r0, fm]
  have hfmfm : fm ⬝ᵥ fm = 1 := by simp [fm]
  have hquad : ∀ t : ℝ,
      moduleCMarginalQuad H rx (Function.update rw m t) vx vw =
        -(1 / 2) * (vw⁻¹ - vw⁻¹ ^ 2 * (hfm ⬝ᵥ (cov *ᵥ hfm))) * t ^ 2 +
          (vw⁻¹ * ((cov *ᵥ v0) ⬝ᵥ hfm)) * t +
          -(1 / 2) * (vx⁻¹ * (rx ⬝ᵥ rx) + vw⁻¹ * (r0 ⬝ᵥ r0) - (cov *ᵥ v0) ⬝ᵥ v0) := by
    intro t
    rw [moduleCMarginalQuad_def, hupd t]
    have hrr : (r0 + t • fm) ⬝ᵥ (r0 + t • fm) = r0 ⬝ᵥ r0 + t ^ 2 := by
      simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm fm r0, hr0fm, hfmfm]
      ring
    have hrhs : vx⁻¹ • rx + vw⁻¹ • (Hᵀ *ᵥ (r0 + t • fm)) = v0 + (t * vw⁻¹) • hfm := by
      dsimp [v0, hfm]
      rw [mulVec_add, mulVec_smul, smul_add, smul_smul, mul_comm vw⁻¹ t]
      abel
    have hPμ : P *ᵥ moduleCPostMeanX H rx (r0 + t • fm) vx vw = v0 + (t * vw⁻¹) • hfm := by
      rw [moduleCPostMeanX_def, hrhs, mulVec_mulVec]
      change (P * cov) *ᵥ (v0 + (t * vw⁻¹) • hfm) = _
      rw [hPcov, one_mulVec]
    have hμ : moduleCPostMeanX H rx (r0 + t • fm) vx vw =
        cov *ᵥ v0 + (t * vw⁻¹) • (cov *ᵥ hfm) := by
      rw [moduleCPostMeanX_def, hrhs, mulVec_add, mulVec_smul]
    have hsymm_dot : (cov *ᵥ hfm) ⬝ᵥ v0 = (cov *ᵥ v0) ⬝ᵥ hfm := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hcovSymm.eq]
    have hμPμ : moduleCPostMeanX H rx (r0 + t • fm) vx vw ⬝ᵥ
        (P *ᵥ moduleCPostMeanX H rx (r0 + t • fm) vx vw) =
        t ^ 2 * vw⁻¹ ^ 2 * (hfm ⬝ᵥ (cov *ᵥ hfm)) + 2 * t * vw⁻¹ * ((cov *ᵥ v0) ⬝ᵥ hfm) +
          (cov *ᵥ v0) ⬝ᵥ v0 := by
      conv_lhs => rhs; rw [hPμ]
      rw [hμ]
      simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hsymm_dot, dotProduct_comm hfm (cov *ᵥ hfm)]
      ring
    rw [hrr, hμPμ]
    ring
  rw [deriv_quadratic _ _ _ hquad (rw m)]
  have hfull : rw = r0 + rw m • fm := by
    have h := hupd (rw m)
    rwa [Function.update_eq_self] at h
  have hHμm : (H *ᵥ moduleCPostMeanX H rx rw vx vw) m =
      (cov *ᵥ v0) ⬝ᵥ hfm + rw m * vw⁻¹ * (hfm ⬝ᵥ (cov *ᵥ hfm)) := by
    have hμeq : moduleCPostMeanX H rx rw vx vw =
        cov *ᵥ v0 + (rw m * vw⁻¹) • (cov *ᵥ hfm) := by
      conv_lhs => rw [hfull]
      rw [moduleCPostMeanX_def]
      have hrhs : vx⁻¹ • rx + vw⁻¹ • (Hᵀ *ᵥ (r0 + rw m • fm)) = v0 + (rw m * vw⁻¹) • hfm := by
        dsimp [v0, hfm]
        rw [mulVec_add, mulVec_smul, smul_add, smul_smul, mul_comm vw⁻¹ (rw m)]
        abel
      rw [hrhs, mulVec_add, mulVec_smul]
    have hdot : (H *ᵥ moduleCPostMeanX H rx rw vx vw) ⬝ᵥ fm =
        moduleCPostMeanX H rx rw vx vw ⬝ᵥ hfm := by
      dsimp [hfm]; rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    have hdot2 : moduleCPostMeanX H rx rw vx vw ⬝ᵥ hfm =
        (cov *ᵥ v0) ⬝ᵥ hfm + rw m * vw⁻¹ * (hfm ⬝ᵥ (cov *ᵥ hfm)) := by
      rw [hμeq, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (cov *ᵥ hfm) hfm]
    simpa [fm, dotProduct_single] using hdot.trans hdot2
  rw [hHμm]
  have hvw0 : vw ≠ 0 := hvw.ne'
  field_simp
  ring

end RidgeBridgeAndOptimality

section WoodburyAndConservation

/-- **Dual Woodbury matrix identity** for Module C: for $0 < v_x$ and $0 < v_w$,
$v_w^{-1} (H \Sigma_x^C H^\top) = I_M - \bigl(I_M + (v_x / v_w) H H^\top\bigr)^{-1}$. -/
theorem moduleCCovW_woodbury {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    vw⁻¹ • (H * moduleCCovX H vx vw * Hᵀ) =
      (1 : Matrix (Fin M) (Fin M) ℝ) -
        ((1 : Matrix (Fin M) (Fin M) ℝ) + (vx / vw) • (H * Hᵀ))⁻¹ := by
  set P := moduleCPrecisionX H vx vw
  set cov := moduleCCovX H vx vw
  set A : Matrix (Fin M) (Fin M) ℝ := 1 + (vx / vw) • (H * Hᵀ)
  set B : Matrix (Fin M) (Fin M) ℝ := 1 - vw⁻¹ • (H * cov * Hᵀ)
  have hPcov : P * cov = 1 := moduleCPrecisionX_mul_moduleCCovX H hvx hvw
  have hgramCov : vw⁻¹ • (Hᵀ * H) * cov = 1 - vx⁻¹ • cov := by
    have hsplit : vw⁻¹ • (Hᵀ * H) = P - vx⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      dsimp [P]; rw [moduleCPrecisionX_def, add_sub_cancel_left]
    rw [hsplit, sub_mul, hPcov, smul_mul_assoc, one_mul]
  have hAB : A * B = 1 := by
    dsimp [A, B]
    have hcross : (vx / vw) • (H * Hᵀ) * (vw⁻¹ • (H * cov * Hᵀ)) =
        (vx / vw) • (H * Hᵀ) - vw⁻¹ • (H * cov * Hᵀ) := by
      rw [smul_mul_smul_comm]
      have hassoc : (H * Hᵀ) * (H * cov * Hᵀ) = H * ((Hᵀ * H) * cov) * Hᵀ := by
        simp only [Matrix.mul_assoc]
      have hsc : ((vx / vw) * vw⁻¹) • (H * ((Hᵀ * H) * cov) * Hᵀ) =
          (vx / vw) • (H * (vw⁻¹ • (Hᵀ * H) * cov) * Hᵀ) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [hassoc, hsc, hgramCov, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
      have hscalar : (vx / vw) * vx⁻¹ = vw⁻¹ := by
        have hvx0 : vx ≠ 0 := hvx.ne'
        have hvw0 : vw ≠ 0 := hvw.ne'
        field_simp
      rw [hscalar]
    simp only [add_mul, mul_sub, one_mul, mul_one, hcross]
    abel
  have hAinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  dsimp [B] at hAinv
  rw [hAinv, sub_sub_cancel]

/-- **Trace conservation law for Module C Onsager coefficients**: for $0 < v_x$ and $0 < v_w$,
$N \alpha_x^C + M \alpha_w^C = N$. -/
theorem moduleC_alpha_conservation {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    (N : ℝ) * moduleCAlphaX H vx vw + (M : ℝ) * moduleCAlphaW H vx vw = N := by
  set P := moduleCPrecisionX H vx vw
  set cov := moduleCCovX H vx vw
  have hcovP : cov * P = 1 := moduleCCovX_mul_moduleCPrecisionX H hvx hvw
  have hmat : vx⁻¹ • cov + vw⁻¹ • (cov * (Hᵀ * H)) = 1 := by
    calc vx⁻¹ • cov + vw⁻¹ • (cov * (Hᵀ * H))
        = cov * (vx⁻¹ • 1 + vw⁻¹ • (Hᵀ * H)) := by
          rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm]
      _ = cov * P := rfl
      _ = 1 := hcovP
  have htr : vx⁻¹ * Matrix.trace cov + vw⁻¹ * Matrix.trace (H * cov * Hᵀ) = N := by
    have hcycle : Matrix.trace (H * cov * Hᵀ) = Matrix.trace (cov * (Hᵀ * H)) := by
      rw [Matrix.trace_mul_comm (H * cov) Hᵀ, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hcycle]
    have h := congrArg Matrix.trace hmat
    simpa [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one] using h
  have htermX : (N : ℝ) * moduleCAlphaX H vx vw = vx⁻¹ * Matrix.trace cov := by
    rw [moduleCAlphaX_def, moduleCPostVarX_def]
    dsimp [cov]
    by_cases hN : N = 0
    · subst hN
      simp [Matrix.trace]
    · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hvx0 : vx ≠ 0 := hvx.ne'
      field_simp
  have htermW : (M : ℝ) * moduleCAlphaW H vx vw = vw⁻¹ * Matrix.trace (H * cov * Hᵀ) := by
    rw [moduleCAlphaW_def, moduleCPostVarW_def]
    dsimp [cov]
    by_cases hM : M = 0
    · subst hM
      simp [Matrix.trace]
    · have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
      have hvw0 : vw ≠ 0 := hvw.ne'
      field_simp
  rw [htermX, htermW, htr]

end WoodburyAndConservation

section SpectralFormulas

/-- Nonnegativity of all eigenvalues of the Gram matrix $H^\top H$. -/
theorem eigenvalues_gram_nonneg {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (n : Fin N) :
    0 ≤ (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n := by
  exact (Matrix.posSemidef_conjTranspose_mul_self H).eigenvalues_nonneg n

private lemma eigenvalues_mul_transpose_nonneg {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (m : Fin M) :
    0 ≤ (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m := by
  exact (Matrix.posSemidef_conjTranspose_mul_self Hᵀ).eigenvalues_nonneg m

private lemma moduleCCovX_eq_eigenvectorUnitary_mul_diagonal {M N : ℕ}
    (H : Matrix (Fin M) (Fin N) ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCCovX H vx vw =
      (Matrix.isHermitian_conjTranspose_mul_self H).eigenvectorUnitary *
        Matrix.diagonal (fun n ↦
          (vx⁻¹ + vw⁻¹ * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n)⁻¹) *
        star ((Matrix.isHermitian_conjTranspose_mul_self H).eigenvectorUnitary :
          Matrix (Fin N) (Fin N) ℝ) := by
  let hB := Matrix.isHermitian_conjTranspose_mul_self H
  let lam := hB.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℝ := hB.eigenvectorUnitary
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  have hUstarU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hBspec : Hᵀ * H = U * Matrix.diagonal lam * star U := by
    have hs := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let d : Fin N → ℝ := fun n ↦ vx⁻¹ + vw⁻¹ * lam n
  have hdpos : ∀ n : Fin N, 0 < d n := fun n ↦
    add_pos_of_pos_of_nonneg (inv_pos.mpr hvx)
      (mul_nonneg (inv_pos.mpr hvw).le (eigenvalues_gram_nonneg H n))
  have hPdiag : moduleCPrecisionX H vx vw = U * Matrix.diagonal d * star U := by
    calc moduleCPrecisionX H vx vw
        = vx⁻¹ • (U * 1 * star U) + vw⁻¹ • (U * Matrix.diagonal lam * star U) := by
          rw [moduleCPrecisionX_def, Matrix.mul_one, hUU, hBspec]
      _ = U * (vx⁻¹ • 1 + vw⁻¹ • Matrix.diagonal lam) * star U := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal d * star U := by
          congr 1
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
          ext i j
          simp [Matrix.mul_diagonal, d]
          ring
  rw [moduleCCovX_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [hPdiag]
  calc (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal (fun n ↦ (d n)⁻¹) * star U)
      = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal (fun n ↦ (d n)⁻¹) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun n ↦ (d n)⁻¹)) * star U := by
        rw [hUstarU, Matrix.mul_one, ← Matrix.mul_assoc]
    _ = U * 1 * star U := by
        rw [Matrix.diagonal_mul_diagonal]
        have hdiag1 : Matrix.diagonal (fun n ↦ d n * (d n)⁻¹) = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1; ext n; exact mul_inv_cancel₀ (hdpos n).ne'
        rw [hdiag1]
    _ = 1 := by rw [Matrix.mul_one, hUU]

/-- Spectral representation of $v_{\mathrm{post}, x}^C$ in terms of the eigenvalues $\lambda_n$
of $H^\top H$:
$v_{\mathrm{post}, x}^C = \frac{1}{N} \sum_{n=1}^N \frac{v_x v_w}{v_w + v_x \lambda_n}$. -/
theorem moduleCPostVarX_eq_sum_eigenvalues {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCPostVarX H vx vw =
      (∑ n : Fin N, (vx * vw) /
        (vw + vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n)) / N := by
  set hB := Matrix.isHermitian_conjTranspose_mul_self H
  have hUstarU : star (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  rw [moduleCPostVarX_def, moduleCCovX_eq_eigenvectorUnitary_mul_diagonal H hvx hvw,
    Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul, Matrix.trace_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hden : vw + vx * hB.eigenvalues n ≠ 0 :=
    (add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le (eigenvalues_gram_nonneg H n))).ne'
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hvw0 : vw ≠ 0 := hvw.ne'
  rw [inv_eq_iff_eq_inv]
  field_simp

/-- Spectral representation of $\alpha_x^C$ in terms of the eigenvalues $\lambda_n$ of
$H^\top H$:
$\alpha_x^C = \frac{1}{N} \sum_{n=1}^N \frac{v_w}{v_w + v_x \lambda_n}$. -/
theorem moduleCAlphaX_eq_sum_eigenvalues {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaX H vx vw =
      (∑ n : Fin N, vw /
        (vw + vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n)) / N := by
  rw [moduleCAlphaX_def, moduleCPostVarX_eq_sum_eigenvalues H hvx hvw, div_div, mul_comm (N : ℝ) vx,
    ← div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hvx0 : vx ≠ 0 := hvx.ne'
  field_simp

/-- Spectral representation of $v_{\mathrm{post}, w}^C$ in terms of the eigenvalues $\lambda_n$
of $H^\top H$:
$v_{\mathrm{post}, w}^C = \frac{1}{M} \sum_{n=1}^N \frac{v_x v_w \lambda_n}{v_w + v_x \lambda_n}$.
-/
theorem moduleCPostVarW_eq_sum_eigenvalues {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCPostVarW H vx vw =
      (∑ n : Fin N, (vx * vw * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n) /
        (vw + vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n)) / M := by
  let hB := Matrix.isHermitian_conjTranspose_mul_self H
  let lam := hB.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℝ := hB.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hBspec : Hᵀ * H = U * Matrix.diagonal lam * star U := by
    have hs := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let d : Fin N → ℝ := fun n ↦ vx⁻¹ + vw⁻¹ * lam n
  have htr : Matrix.trace (H * moduleCCovX H vx vw * Hᵀ) =
      ∑ n : Fin N, lam n * (d n)⁻¹ := by
    rw [Matrix.trace_mul_comm (H * moduleCCovX H vx vw) Hᵀ, ← Matrix.mul_assoc, hBspec,
      moduleCCovX_eq_eigenvectorUnitary_mul_diagonal H hvx hvw]
    calc Matrix.trace ((U * Matrix.diagonal lam * star U) *
            (U * Matrix.diagonal (fun n ↦ (d n)⁻¹) * star U))
        = Matrix.trace (U * Matrix.diagonal lam * (star U * U) *
            Matrix.diagonal (fun n ↦ (d n)⁻¹) * star U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (U * Matrix.diagonal (fun n ↦ lam n * (d n)⁻¹) * star U) := by
          rw [hUstarU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
      _ = Matrix.trace (star U * U * Matrix.diagonal (fun n ↦ lam n * (d n)⁻¹)) := by
          rw [Matrix.trace_mul_cycle]
      _ = ∑ n : Fin N, lam n * (d n)⁻¹ := by
          rw [hUstarU, Matrix.one_mul, Matrix.trace_diagonal]
  rw [moduleCPostVarW_def, htr]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp [lam, d]
  have hden : vw + vx * hB.eigenvalues n ≠ 0 :=
    (add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le (eigenvalues_gram_nonneg H n))).ne'
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hvw0 : vw ≠ 0 := hvw.ne'
  field_simp

/-- Spectral representation of $\alpha_w^C$ in terms of the eigenvalues $\lambda_n$ of
$H^\top H$:
$\alpha_w^C = \frac{1}{M} \sum_{n=1}^N \frac{v_x \lambda_n}{v_w + v_x \lambda_n}$. -/
theorem moduleCAlphaW_eq_sum_eigenvalues {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaW H vx vw =
      (∑ n : Fin N, (vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n) /
        (vw + vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n)) / M := by
  rw [moduleCAlphaW_def, moduleCPostVarW_eq_sum_eigenvalues H hvx hvw, div_div, mul_comm (M : ℝ) vw,
    ← div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hvw0 : vw ≠ 0 := hvw.ne'
  field_simp

/-- Dual spectral representation of $\alpha_w^C$ in terms of the eigenvalues $\mu_m$ of
$H H^\top$:
$\alpha_w^C = \frac{1}{M} \sum_{m=1}^M \frac{v_x \mu_m}{v_w + v_x \mu_m}$. -/
theorem moduleCAlphaW_eq_sum_eigenvalues_dual {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaW H vx vw =
      (∑ m : Fin M, (vx * (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m) /
        (vw + vx * (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m)) / M := by
  by_cases hM : M = 0
  · subst hM
    simp [moduleCAlphaW_def, moduleCPostVarW_def]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hvx0 : vx ≠ 0 := hvx.ne'
  have hwood := moduleCCovW_woodbury H hvx hvw
  have hPpos : (moduleCPrecisionX Hᵀ vx vw).PosDef := posDef_moduleCPrecisionX Hᵀ hvx hvw
  have hinv : ((1 : Matrix (Fin M) (Fin M) ℝ) + (vx / vw) • (H * Hᵀ))⁻¹ =
      vx⁻¹ • moduleCCovX Hᵀ vx vw := by
    rw [moduleCCovX_def, ← inv_smul_eq_of_posDef hvx0 hPpos]
    congr 1
    rw [moduleCPrecisionX_def, transpose_transpose, smul_add, smul_smul, mul_inv_cancel₀ hvx0,
      one_smul, smul_smul, div_eq_mul_inv]
  rw [hinv] at hwood
  have htr := congrArg Matrix.trace hwood
  simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, smul_eq_mul] at htr
  have hαW : moduleCAlphaW H vx vw = 1 - moduleCAlphaX Hᵀ vx vw := by
    rw [moduleCAlphaW_def, moduleCPostVarW_def, moduleCAlphaX_def, moduleCPostVarX_def]
    have htr' : Matrix.trace (H * moduleCCovX H vx vw * Hᵀ) / vw =
        (M : ℝ) - Matrix.trace (moduleCCovX Hᵀ vx vw) / vx := by
      simpa [div_eq_inv_mul] using htr
    calc (Matrix.trace (H * moduleCCovX H vx vw * Hᵀ) / M) / vw
        = (Matrix.trace (H * moduleCCovX H vx vw * Hᵀ) / vw) / M := by ring
      _ = ((M : ℝ) - Matrix.trace (moduleCCovX Hᵀ vx vw) / vx) / M := by rw [htr']
      _ = 1 - (Matrix.trace (moduleCCovX Hᵀ vx vw) / M) / vx := by field_simp
  rw [hαW, moduleCAlphaX_eq_sum_eigenvalues Hᵀ hvx hvw]
  have heig : (Matrix.isHermitian_conjTranspose_mul_self Hᵀ).eigenvalues =
      (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues := rfl
  rw [heig]
  have hsum1 : (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
  rw [one_sub_div hM', hsum1, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hden : vw + vx * (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m ≠ 0 :=
    (add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le (eigenvalues_mul_transpose_nonneg H m))).ne'
  field_simp
  ring

end SpectralFormulas

section OnsagerBounds

private lemma exists_pos_eigenvalue_conjTranspose_mul_self {M N : ℕ}
    {H : Matrix (Fin M) (Fin N) ℝ} (hH : H ≠ 0) :
    ∃ n0 : Fin N, 0 < (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n0 := by
  set hB := Matrix.isHermitian_conjTranspose_mul_self H
  have htr : Matrix.trace (Hᵀ * H) = ∑ n : Fin N, hB.eigenvalues n := by
    have hspec := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hUstarU : star (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
    have hgram : Hᵀ * H = (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal hB.eigenvalues *
        star (hB.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := hspec
    rw [hgram, Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul, Matrix.trace_diagonal]
  have htrpos : 0 < Matrix.trace (Hᵀ * H) := by
    obtain ⟨m0, n0, hm0n0⟩ : ∃ m0 n0, H m0 n0 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hH (Matrix.ext hzero)
    have hsum_sq : Matrix.trace (Hᵀ * H) = ∑ n : Fin N, ∑ m : Fin M, (H m n) ^ 2 := by
      simp [Matrix.trace, Matrix.mul_apply, sq]
    rw [hsum_sq]
    refine Finset.sum_pos' (fun n _ ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
      ⟨n0, Finset.mem_univ n0, Finset.sum_pos' (fun m _ ↦ sq_nonneg _)
        ⟨m0, Finset.mem_univ m0, sq_pos_of_ne_zero hm0n0⟩⟩
  by_contra hall
  push Not at hall
  have hle0 : Matrix.trace (Hᵀ * H) ≤ 0 := by
    rw [htr]
    exact Finset.sum_nonpos fun n _ ↦ hall n
  linarith

/-- Strict positivity $0 < \alpha_x^C$ when $0 < N$, $0 < v_x$, and $0 < v_w$. -/
theorem moduleCAlphaX_pos {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (hN : 0 < N) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    0 < moduleCAlphaX H vx vw := by
  rw [moduleCAlphaX_eq_sum_eigenvalues H hvx hvw]
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hsum : 0 < ∑ n : Fin N, vw /
      (vw + vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n) := by
    refine Finset.sum_pos (fun n _ ↦ ?_) Finset.univ_nonempty
    exact div_pos hvw (add_pos_of_pos_of_nonneg hvw
      (mul_nonneg hvx.le (eigenvalues_gram_nonneg H n)))
  exact div_pos hsum (Nat.cast_pos.mpr hN)

/-- Upper bound $\alpha_x^C \le 1$ when $0 < v_x$ and $0 < v_w$. -/
theorem moduleCAlphaX_le_one {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaX H vx vw ≤ 1 := by
  by_cases hN : N = 0
  · subst hN
    simp [moduleCAlphaX_def, moduleCPostVarX_def]
  rw [moduleCAlphaX_eq_sum_eigenvalues H hvx hvw]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [div_le_one hNpos]
  have hle : ∑ n : Fin N, vw /
      (vw + vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n) ≤
      ∑ _n : Fin N, (1 : ℝ) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hden : 0 < vw + vx * (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues n :=
      add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le (eigenvalues_gram_nonneg H n))
    rw [div_le_one hden]
    linarith [mul_nonneg hvx.le (eigenvalues_gram_nonneg H n)]
  simpa using hle

/-- Strict upper bound $\alpha_x^C < 1$ when $H \ne 0$, $0 < v_x$, and $0 < v_w$. -/
theorem moduleCAlphaX_lt_one_of_ne_zero {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    (hH : H ≠ 0) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaX H vx vw < 1 := by
  obtain ⟨n0, hn0⟩ := exists_pos_eigenvalue_conjTranspose_mul_self hH
  have hN : 0 < N := Fin.pos n0
  rw [moduleCAlphaX_eq_sum_eigenvalues H hvx hvw, div_lt_one (Nat.cast_pos.mpr hN)]
  set hB := Matrix.isHermitian_conjTranspose_mul_self H
  have hsum_lt : ∑ n : Fin N, vw / (vw + vx * hB.eigenvalues n) < ∑ _n : Fin N, (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨n0, Finset.mem_univ n0, ?_⟩
    · have hden : 0 < vw + vx * hB.eigenvalues n :=
        add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le (eigenvalues_gram_nonneg H n))
      rw [div_le_one hden]
      linarith [mul_nonneg hvx.le (eigenvalues_gram_nonneg H n)]
    · have hden : 0 < vw + vx * hB.eigenvalues n0 :=
        add_pos hvw (mul_pos hvx hn0)
      rw [div_lt_one hden]
      linarith [mul_pos hvx hn0]
  simpa using hsum_lt

/-- Unconditional nonnegativity $0 \le \alpha_w^C$ for all dimensions $M, N$ when $0 < v_x$ and
$0 < v_w$. -/
theorem moduleCAlphaW_nonneg {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    0 ≤ moduleCAlphaW H vx vw := by
  rw [moduleCAlphaW_eq_sum_eigenvalues_dual H hvx hvw]
  refine div_nonneg (Finset.sum_nonneg fun m _ ↦ ?_) (Nat.cast_nonneg M)
  have hμnn := eigenvalues_mul_transpose_nonneg H m
  exact div_nonneg (mul_nonneg hvx.le hμnn)
    (add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le hμnn)).le

/-- Unconditional strict upper bound $\alpha_w^C < 1$ for all dimensions $M, N$ when $0 < v_x$
and $0 < v_w$. -/
theorem moduleCAlphaW_lt_one {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaW H vx vw < 1 := by
  by_cases hM : M = 0
  · subst hM
    simp [moduleCAlphaW_def, moduleCPostVarW_def]
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hMpos
  rw [moduleCAlphaW_eq_sum_eigenvalues_dual H hvx hvw, div_lt_one (Nat.cast_pos.mpr hMpos)]
  have hlt : ∑ m : Fin M,
      (vx * (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m) /
        (vw + vx * (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m) <
      ∑ _m : Fin M, (1 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ ?_
    have hμnn := eigenvalues_mul_transpose_nonneg H m
    have hden : 0 < vw + vx * (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m :=
      add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le hμnn)
    rw [div_lt_one hden]
    linarith
  simpa using hlt

/-- Strict positivity $0 < \alpha_w^C$ when $H \ne 0$, $0 < v_x$, and $0 < v_w$. -/
theorem moduleCAlphaW_pos_of_ne_zero {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    (hH : H ≠ 0) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    0 < moduleCAlphaW H vx vw := by
  have hHt : Hᵀ ≠ 0 := fun h ↦ hH (by simpa using congrArg Matrix.transpose h)
  obtain ⟨m0, hm0⟩ := exists_pos_eigenvalue_conjTranspose_mul_self hHt
  have hm0' : 0 < (Matrix.isHermitian_mul_conjTranspose_self H).eigenvalues m0 := hm0
  have hM : 0 < M := Fin.pos m0
  rw [moduleCAlphaW_eq_sum_eigenvalues_dual H hvx hvw]
  set hB := Matrix.isHermitian_mul_conjTranspose_self H
  have hsum_pos : 0 < ∑ m : Fin M, (vx * hB.eigenvalues m) / (vw + vx * hB.eigenvalues m) := by
    refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m0, Finset.mem_univ m0, ?_⟩
    · have hμnn := eigenvalues_mul_transpose_nonneg H m
      exact div_nonneg (mul_nonneg hvx.le hμnn)
        (add_pos_of_pos_of_nonneg hvw (mul_nonneg hvx.le hμnn)).le
    · exact div_pos (mul_pos hvx hm0') (add_pos hvw (mul_pos hvx hm0'))
  exact div_pos hsum_pos (Nat.cast_pos.mpr hM)

/-- Positivity of the unclipped $X$-side extrinsic variance when $H \ne 0$, $0 < v_x$, and
$0 < v_w$. -/
theorem moduleCExtrinsicX_var_pos {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    (hH : H ≠ 0) (rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    0 < (moduleCExtrinsicX H rx rw vx vw).2 := by
  rw [moduleCExtrinsicX_def]
  have hN : 0 < N := by
    by_contra hN0
    rw [not_lt, Nat.le_zero] at hN0
    subst hN0
    exact hH (Matrix.ext fun _ j ↦ Fin.elim0 j)
  have hpos := moduleCAlphaX_pos H hN hvx hvw
  have hlt := moduleCAlphaX_lt_one_of_ne_zero hH hvx hvw
  exact mul_pos (div_pos hpos (sub_pos.mpr hlt)) hvx

/-- Positivity of the unclipped $W$-side extrinsic variance when $H \ne 0$, $0 < v_x$, and
$0 < v_w$. -/
theorem moduleCExtrinsicW_var_pos {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    (hH : H ≠ 0) (rx : Fin N → ℝ) (rw : Fin M → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    0 < (moduleCExtrinsicW H rx rw vx vw).2 := by
  rw [moduleCExtrinsicW_def]
  have hpos := moduleCAlphaW_pos_of_ne_zero hH hvx hvw
  have hlt := moduleCAlphaW_lt_one H hvx hvw
  exact mul_pos (div_pos hpos (sub_pos.mpr hlt)) hvw

end OnsagerBounds

section BlockDiagonalReduction

private lemma reindex_mul_eq {α β γ α' β' γ' R : Type*} [Fintype β] [Fintype β'] [Mul R]
    [AddCommMonoid R] (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β R) (B : Matrix β γ R) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  ext i k
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp e₂.symm (fun j ↦ A (e₁.symm i) j * B j (e₃.symm k))

private lemma reindex_one_eq {α α' R : Type*} [DecidableEq α] [DecidableEq α']
    [Zero R] [One R] (e : α ≃ α') :
    Matrix.reindex e e (1 : Matrix α α R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Block-diagonal channel matrix $\mathrm{blockdiag}(H_b, \ldots, H_b)$ indexed by
`Fin B × Fin m` and `Fin B × Fin n` with $B$ identical blocks $H_b \in \mathbb{R}^{m \times n}$. -/
def blockDiagChannel (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin B × Fin m) (Fin B × Fin n) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin m) (Fin B)) (Equiv.prodComm (Fin n) (Fin B))
    (Matrix.blockDiagonal (fun _ : Fin B ↦ Hb))

/-- Unfolding equation for `blockDiagChannel`. -/
lemma blockDiagChannel_def (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagChannel B Hb =
      Matrix.reindex (Equiv.prodComm (Fin m) (Fin B)) (Equiv.prodComm (Fin n) (Fin B))
        (Matrix.blockDiagonal (fun _ : Fin B ↦ Hb)) := rfl

/-- Entrywise evaluation of `blockDiagChannel`. -/
@[simp, grind =]
lemma blockDiagChannel_apply (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    (b₁ : Fin B) (i : Fin m) (b₂ : Fin B) (j : Fin n) :
    blockDiagChannel B Hb (b₁, i) (b₂, j) = if b₁ = b₂ then Hb i j else 0 := by
  simp [blockDiagChannel_def, Matrix.reindex_apply, Matrix.blockDiagonal_apply]

/-- Block-diagonal channel matrix reindexed via `finProdFinEquiv` to a concrete
`(B * m) × (B * n)` real matrix. -/
def blockDiagChannelFin (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (B * m)) (Fin (B * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (blockDiagChannel B Hb)

/-- Unfolding equation for `blockDiagChannelFin`. -/
lemma blockDiagChannelFin_def (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagChannelFin B Hb =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (blockDiagChannel B Hb) := rfl

private lemma blockDiagChannelFin_eq_reindex_blockDiagonal (B : ℕ) {m n : ℕ}
    (Hb : Matrix (Fin m) (Fin n) ℝ) :
    blockDiagChannelFin B Hb =
      Matrix.reindex ((Equiv.prodComm (Fin m) (Fin B)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin n) (Fin B)).trans finProdFinEquiv)
        (Matrix.blockDiagonal (fun _ : Fin B ↦ Hb)) := rfl

/-- Entrywise evaluation of `blockDiagChannelFin` on block coordinates. -/
@[simp, grind =]
lemma blockDiagChannelFin_apply (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    (b₁ : Fin B) (i : Fin m) (b₂ : Fin B) (j : Fin n) :
    blockDiagChannelFin B Hb (finProdFinEquiv (b₁, i)) (finProdFinEquiv (b₂, j)) =
      if b₁ = b₂ then Hb i j else 0 := by
  rw [blockDiagChannelFin_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockDiagChannel_apply]

/-- Block-diagonal structure of `moduleCPrecisionX` for `blockDiagChannelFin B Hb`: the precision
matrix of the $(B m) \times (B n)$ block-diagonal channel is block-diagonal with every diagonal
block equal to `moduleCPrecisionX Hb vx vw`. -/
theorem moduleCPrecisionX_blockDiag (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    (vx vw : ℝ) :
    moduleCPrecisionX (blockDiagChannelFin B Hb) vx vw =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (blockDiagChannel B (moduleCPrecisionX Hb vx vw)) := by
  let eM := (Equiv.prodComm (Fin m) (Fin B)).trans finProdFinEquiv
  let eN := (Equiv.prodComm (Fin n) (Fin B)).trans finProdFinEquiv
  have htr : (Matrix.reindex eM eN (Matrix.blockDiagonal (fun _ : Fin B ↦ Hb)))ᵀ =
      Matrix.reindex eN eM (Matrix.blockDiagonal (fun _ : Fin B ↦ Hbᵀ)) := by
    rw [← Matrix.blockDiagonal_transpose]
    rfl
  have h1 : (1 : Matrix (Fin (B * n)) (Fin (B * n)) ℝ) =
      Matrix.reindex eN eN
        (Matrix.blockDiagonal (fun _ : Fin B ↦ (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    have hb1 : Matrix.blockDiagonal (fun _ : Fin B ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
      Matrix.blockDiagonal_one
    rw [hb1, reindex_one_eq]
  rw [moduleCPrecisionX_def, blockDiagChannelFin_eq_reindex_blockDiagonal, htr,
    reindex_mul_eq eN eM eN, ← Matrix.blockDiagonal_mul]
  conv_lhs => lhs; rw [h1]
  change Matrix.reindex eN eN
      (vx⁻¹ • Matrix.blockDiagonal (fun _ : Fin B ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) +
        vw⁻¹ • Matrix.blockDiagonal (fun _ : Fin B ↦ Hbᵀ * Hb)) =
    Matrix.reindex eN eN
      (Matrix.blockDiagonal (fun _ : Fin B ↦ moduleCPrecisionX Hb vx vw))
  rw [← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_add]
  rfl

/-- Entrywise block evaluation of `moduleCPrecisionX (blockDiagChannelFin B Hb) vx vw`. -/
theorem moduleCPrecisionX_blockDiag_apply (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    (vx vw : ℝ) (b₁ b₂ : Fin B) (i j : Fin n) :
    moduleCPrecisionX (blockDiagChannelFin B Hb) vx vw
      (finProdFinEquiv (b₁, i)) (finProdFinEquiv (b₂, j)) =
      if b₁ = b₂ then moduleCPrecisionX Hb vx vw i j else 0 := by
  rw [moduleCPrecisionX_blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockDiagChannel_apply]

/-- Block-diagonal structure of `moduleCCovX` for `blockDiagChannelFin B Hb`: for $0 < v_x$ and
$0 < v_w$, the covariance matrix of the $(B m) \times (B n)$ block-diagonal channel is
block-diagonal with every diagonal block equal to `moduleCCovX Hb vx vw`. -/
theorem moduleCCovX_blockDiag (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCCovX (blockDiagChannelFin B Hb) vx vw =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (blockDiagChannel B (moduleCCovX Hb vx vw)) := by
  let eN := (Equiv.prodComm (Fin n) (Fin B)).trans finProdFinEquiv
  rw [moduleCCovX_def]
  refine Matrix.inv_eq_right_inv ?_
  have hcov : Matrix.reindex finProdFinEquiv finProdFinEquiv
      (blockDiagChannel B (moduleCCovX Hb vx vw)) =
      Matrix.reindex eN eN (Matrix.blockDiagonal (fun _ : Fin B ↦ moduleCCovX Hb vx vw)) := rfl
  have hprec : moduleCPrecisionX (blockDiagChannelFin B Hb) vx vw =
      Matrix.reindex eN eN
        (Matrix.blockDiagonal (fun _ : Fin B ↦ moduleCPrecisionX Hb vx vw)) := by
    rw [moduleCPrecisionX_blockDiag]
    rfl
  rw [hprec, hcov, reindex_mul_eq eN eN eN, ← Matrix.blockDiagonal_mul]
  have hmul : (fun _ : Fin B ↦ moduleCPrecisionX Hb vx vw * moduleCCovX Hb vx vw) =
      fun _ : Fin B ↦ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    funext _; exact moduleCPrecisionX_mul_moduleCCovX Hb hvx hvw
  have hb1 : Matrix.blockDiagonal (fun _ : Fin B ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
    Matrix.blockDiagonal_one
  rw [hmul, hb1, reindex_one_eq]

/-- Entrywise block evaluation of `moduleCCovX (blockDiagChannelFin B Hb) vx vw`. -/
theorem moduleCCovX_blockDiag_apply (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) (b₁ b₂ : Fin B) (i j : Fin n) :
    moduleCCovX (blockDiagChannelFin B Hb) vx vw
      (finProdFinEquiv (b₁, i)) (finProdFinEquiv (b₂, j)) =
      if b₁ = b₂ then moduleCCovX Hb vx vw i j else 0 := by
  rw [moduleCCovX_blockDiag B Hb hvx hvw, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockDiagChannel_apply]

/-- Block-by-block decoupling of `moduleCPostMeanX`: on each block $b \in \mathrm{Fin}\ B$, the
posterior mean of `blockDiagChannelFin B Hb` equals `moduleCPostMeanX Hb` applied to the $b$-th
sub-vectors of $r_x$ and $r_w$. -/
theorem moduleCPostMeanX_blockDiag (B : ℕ) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    (rx : Fin (B * n) → ℝ) (rw : Fin (B * m) → ℝ) {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw)
    (b : Fin B) :
    (fun i : Fin n ↦ moduleCPostMeanX (blockDiagChannelFin B Hb) rx rw vx vw
      (finProdFinEquiv (b, i))) =
      moduleCPostMeanX Hb (fun i ↦ rx (finProdFinEquiv (b, i)))
        (fun j ↦ rw (finProdFinEquiv (b, j))) vx vw := by
  ext i
  rw [moduleCPostMeanX_def, moduleCPostMeanX_def]
  simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := B) (n := n)), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [moduleCCovX_blockDiag_apply B Hb hvx hvw b b i j]
    simp only [↓reduceIte]
    congr 2
    rw [← Equiv.sum_comp (finProdFinEquiv (m := B) (n := m)), Fintype.sum_prod_type,
      Finset.sum_eq_single b]
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.transpose_apply,
        blockDiagChannelFin_apply B Hb b k b j]
      simp only [↓reduceIte]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.transpose_apply, blockDiagChannelFin_apply B Hb b' k b j]
      simp [hb']
    · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [moduleCCovX_blockDiag_apply B Hb hvx hvw b b' i j]
    simp [hb'.symm]
  · simp

private lemma trace_reindex_blockDiagChannel (B : ℕ) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    Matrix.trace (Matrix.reindex (finProdFinEquiv (m := B) (n := k))
      (finProdFinEquiv (m := B) (n := k)) (blockDiagChannel B A)) =
      (B : ℝ) * Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv (finProdFinEquiv (m := B) (n := k)).symm
      (fun i ↦ blockDiagChannel B A (finProdFinEquiv.symm i) (finProdFinEquiv.symm i))
      (fun x ↦ blockDiagChannel B A x x) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp [blockDiagChannel_apply, Finset.mul_sum]

/-- Equality of $X$-side scalar posterior variances between the $(B m) \times (B n)$
block-diagonal channel and a single $m \times n$ block $H_b$ when $0 < B$, $0 < v_x$, and
$0 < v_w$. -/
theorem moduleCPostVarX_blockDiag {B : ℕ} (hB : 0 < B) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCPostVarX (blockDiagChannelFin B Hb) vx vw = moduleCPostVarX Hb vx vw := by
  rw [moduleCPostVarX_def, moduleCPostVarX_def, moduleCCovX_blockDiag B Hb hvx hvw,
    trace_reindex_blockDiagChannel, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hB.ne')

/-- Equality of $W$-side scalar posterior variances between the $(B m) \times (B n)$
block-diagonal channel and a single $m \times n$ block $H_b$ when $0 < B$, $0 < v_x$, and
$0 < v_w$. -/
theorem moduleCPostVarW_blockDiag {B : ℕ} (hB : 0 < B) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCPostVarW (blockDiagChannelFin B Hb) vx vw = moduleCPostVarW Hb vx vw := by
  let eM := (Equiv.prodComm (Fin m) (Fin B)).trans finProdFinEquiv
  let eN := (Equiv.prodComm (Fin n) (Fin B)).trans finProdFinEquiv
  have hcov : moduleCCovX (blockDiagChannelFin B Hb) vx vw =
      Matrix.reindex eN eN (Matrix.blockDiagonal (fun _ : Fin B ↦ moduleCCovX Hb vx vw)) := by
    rw [moduleCCovX_blockDiag B Hb hvx hvw, blockDiagChannel_def]
    rfl
  have htr : (Matrix.reindex eM eN (Matrix.blockDiagonal (fun _ : Fin B ↦ Hb)))ᵀ =
      Matrix.reindex eN eM (Matrix.blockDiagonal (fun _ : Fin B ↦ Hbᵀ)) := by
    rw [← Matrix.blockDiagonal_transpose]
    rfl
  rw [moduleCPostVarW_def, moduleCPostVarW_def, hcov,
    blockDiagChannelFin_eq_reindex_blockDiagonal, htr,
    reindex_mul_eq eM eN eN, ← Matrix.blockDiagonal_mul,
    reindex_mul_eq eM eN eM, ← Matrix.blockDiagonal_mul]
  have hwrap : Matrix.reindex eM eM
      (Matrix.blockDiagonal (fun _ : Fin B ↦ Hb * moduleCCovX Hb vx vw * Hbᵀ)) =
      Matrix.reindex (finProdFinEquiv (m := B) (n := m)) (finProdFinEquiv (m := B) (n := m))
        (blockDiagChannel B (Hb * moduleCCovX Hb vx vw * Hbᵀ)) := by
    rw [blockDiagChannel_def]
    rfl
  rw [hwrap, trace_reindex_blockDiagChannel, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hB.ne')

/-- Equality of $X$-side Onsager coefficients between the $(B m) \times (B n)$ block-diagonal
channel and a single $m \times n$ block $H_b$ when $0 < B$, $0 < v_x$, and $0 < v_w$. -/
theorem moduleCAlphaX_blockDiag {B : ℕ} (hB : 0 < B) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaX (blockDiagChannelFin B Hb) vx vw = moduleCAlphaX Hb vx vw := by
  rw [moduleCAlphaX_def, moduleCAlphaX_def, moduleCPostVarX_blockDiag hB Hb hvx hvw]

/-- Equality of $W$-side Onsager coefficients between the $(B m) \times (B n)$ block-diagonal
channel and a single $m \times n$ block $H_b$ when $0 < B$, $0 < v_x$, and $0 < v_w$. -/
theorem moduleCAlphaW_blockDiag {B : ℕ} (hB : 0 < B) {m n : ℕ} (Hb : Matrix (Fin m) (Fin n) ℝ)
    {vx vw : ℝ} (hvx : 0 < vx) (hvw : 0 < vw) :
    moduleCAlphaW (blockDiagChannelFin B Hb) vx vw = moduleCAlphaW Hb vx vw := by
  rw [moduleCAlphaW_def, moduleCAlphaW_def, moduleCPostVarW_blockDiag hB Hb hvx hvw]

end BlockDiagonalReduction

end Papers.arxiv_2604_19061
