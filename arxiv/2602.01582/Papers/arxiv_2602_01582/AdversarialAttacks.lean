module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Lei, Mohammad Jalali, Chin Wa Lau,
   Farzan Farnia, "On the Fragility of AI-Based Channel Decoders under Small Channel
   Perturbations", arXiv:2602.01582 (v1), https://arxiv.org/abs/2602.01582. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2602_01582.Errata
public import Papers.arxiv_2602_01582.GaussianSmoothing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Sample-Wise and Universal Adversarial Attacks on Smoothed Channel Decoders

This module formalizes Euclidean `\ell_2`-ball projection, sample-wise Projected Gradient Descent
(PGD) and Fast Gradient Method (FGM) attacks, population and empirical universal adversarial
perturbation (UAP) objectives, UAP-Grad, UAP-PCA, and the exact top-eigenvector characterization
of the UAP-PCA quadratic surrogate under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_01582.l2BallProject`, `Papers.arxiv_2602_01582.norm_l2BallProject_le`,
  `Papers.arxiv_2602_01582.l2BallProject_eq_self_of_norm_le`,
  `Papers.arxiv_2602_01582.inner_sub_l2BallProject_nonpos`,
  `Papers.arxiv_2602_01582.norm_l2BallProject_sub_le` — Euclidean `\ell_2`-ball projection
  `\Pi_\varepsilon` and its variational inequality and contraction properties.
* `Papers.arxiv_2602_01582.pgdStep`, `Papers.arxiv_2602_01582.pgdAttack`,
  `Papers.arxiv_2602_01582.norm_pgdStep_le`, `Papers.arxiv_2602_01582.norm_pgdAttack_le` —
  multi-step Projected Gradient Descent attack and feasibility in the `\varepsilon`-ball.
* `Papers.arxiv_2602_01582.fgmAttack`, `Papers.arxiv_2602_01582.norm_fgmAttack_of_ne_zero`,
  `Papers.arxiv_2602_01582.norm_fgmAttack_le`,
  `Papers.arxiv_2602_01582.fgmAttack_maximizes_linear` — single-step Fast Gradient Method
  attack and optimality for the linearized objective.
* `Papers.arxiv_2602_01582.popUniversalObj`, `Papers.arxiv_2602_01582.empUniversalObj`,
  `Papers.arxiv_2602_01582.uapGradStep`, `Papers.arxiv_2602_01582.gradient_empUniversalObj`,
  `Papers.arxiv_2602_01582.uapGradStep_eq_pgdStep` — population and empirical universal
  adversarial objectives and UAP-Grad as PGD on the empirical objective.
* `Papers.arxiv_2602_01582.perSampleSmoothedLoss`, `Papers.arxiv_2602_01582.perSampleGrad`,
  `Papers.arxiv_2602_01582.empSecondMomentMatrix`,
  `Papers.arxiv_2602_01582.popSecondMomentMatrix`,
  `Papers.arxiv_2602_01582.isSymm_empSecondMomentMatrix`,
  `Papers.arxiv_2602_01582.posSemidef_empSecondMomentMatrix`,
  `Papers.arxiv_2602_01582.dotProduct_empSecondMomentMatrix_mulVec`,
  `Papers.arxiv_2602_01582.inner_toEuclideanLin_empSecondMomentMatrix` — per-sample smoothed
  gradients and empirical/population second-moment matrices.
* `Papers.arxiv_2602_01582.smoothness_quadratic_lower_bound`,
  `Papers.arxiv_2602_01582.perSampleSmoothedLoss_quadratic_lower_bound`,
  `Papers.arxiv_2602_01582.isGreatest_inner_quadratic`,
  `Papers.arxiv_2602_01582.inner_quadratic_max_eq`,
  `Papers.arxiv_2602_01582.uapPcaSurrogate`,
  `Papers.arxiv_2602_01582.uapPcaSurrogate_eq_rayleigh`,
  `Papers.arxiv_2602_01582.rayleigh_le_lambdaMax`,
  `Papers.arxiv_2602_01582.rayleigh_eq_lambdaMax_iff_isUnitTopEigenvector`,
  `Papers.arxiv_2602_01582.pca_characterization`,
  `Papers.arxiv_2602_01582.isUnitTopEigenvector_maximizes_uapPcaSurrogate` — quadratic
  smoothness lower bound, exact inner maximization, Rayleigh-quotient equivalence, and
  characterization of UAP-PCA maximizers as unit top eigenvectors of `\widehat\Sigma_q`.

## Source correspondence

* `main.tex`, Section 4.1 (`Sample-wise adversarial attacks`),
  eq. (10) (, line 275) and eq. (11) (, line 284): `l2BallProject`,
  `pgdStep`, `pgdAttack`, `fgmAttack`, `fgmAttack_maximizes_linear`.
* `main.tex`, Section 4.2 (`Universal adversarial perturbations`),
  eq. (12)–(13) (, , lines 297–310): `popUniversalObj`,
  `empUniversalObj`, `uapGradStep`, `gradient_empUniversalObj`, `uapGradStep_eq_pgdStep`.
* `main.tex`, Section 4.2, eq. (14)–(15) (,
  , lines 317–328): `perSampleSmoothedLoss`, `perSampleGrad`,
  `empSecondMomentMatrix`, `popSecondMomentMatrix`.
* `main.tex`, Section 4.2, Proposition 4.2
  (, eq. (16)–(17), lines 336–345) and Appendix A.2
  (, lines 585–609): `smoothness_quadratic_lower_bound`,
  `inner_quadratic_max_eq`, `uapPcaSurrogate`, `uapPcaSurrogate_eq_rayleigh`,
  `pca_characterization`, `isUnitTopEigenvector_maximizes_uapPcaSurrogate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2602_01582

/-! ### Section 4.1: Euclidean Ball Projection and Sample-Wise Attacks -/

/-- Euclidean projection `\Pi_\varepsilon(v)` onto the closed `\ell_2`-ball
`\{\delta \in \mathbb{R}^n : \|\delta\|_2 \le \varepsilon\}`. -/
def l2BallProject {n : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ‖v‖ ≤ ε then v else (ε / ‖v‖) • v

theorem l2BallProject_def {n : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    l2BallProject ε v = if ‖v‖ ≤ ε then v else (ε / ‖v‖) • v :=
  rfl

/-- Points already inside the closed `\ell_2`-ball of radius `\varepsilon` are fixed by
`l2BallProject`. -/
theorem l2BallProject_eq_self_of_norm_le {n : ℕ} {ε : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ ε) :
    l2BallProject ε v = v := by
  rw [l2BallProject_def, ite_eq_left]
  exact hv

/-- Points strictly outside the closed `\ell_2`-ball of radius `\varepsilon` are radially rescaled
to norm `\varepsilon`. -/
theorem l2BallProject_eq_smul_of_gt {n : ℕ} {ε : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : ε < ‖v‖) :
    l2BallProject ε v = (ε / ‖v‖) • v := by
  rw [l2BallProject_def, ite_eq_right]
  exact not_le.mpr hv

/-- For `\varepsilon \ge 0`, `l2BallProject ε v` lies in the closed `\ell_2`-ball of radius
`\varepsilon`. -/
theorem norm_l2BallProject_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖l2BallProject ε v‖ ≤ ε := by
  by_cases hv : ‖v‖ ≤ ε
  · rw [l2BallProject_eq_self_of_norm_le hv]
    exact hv
  · have hv_gt : ε < ‖v‖ := lt_of_not_ge hv
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hε hv_gt
    rw [l2BallProject_eq_smul_of_gt hv_gt, norm_smul,
      Real.norm_of_nonneg (div_nonneg hε hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']

/-- Variational inequality characterizing orthogonal projection onto the closed `\ell_2`-ball:
`\langle v - \Pi_\varepsilon(v), u - \Pi_\varepsilon(v) \rangle \le 0` whenever
`\|u\|_2 \le \varepsilon`. -/
theorem inner_sub_l2BallProject_nonpos {n : ℕ} {ε : ℝ}
    {v u : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hu : ‖u‖ ≤ ε) :
    ⟪v - l2BallProject ε v, u - l2BallProject ε v⟫_ℝ ≤ 0 := by
  by_cases hv : ‖v‖ ≤ ε
  · rw [l2BallProject_eq_self_of_norm_le hv, sub_self, inner_zero_left]
  · have hv_gt : ε < ‖v‖ := lt_of_not_ge hv
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt hε hv_gt
    set c : ℝ := ε / ‖v‖
    have hc_lt : c < 1 := (div_lt_one hv_pos).mpr hv_gt
    have hvp : v - l2BallProject ε v = (1 - c) • v := by
      rw [l2BallProject_eq_smul_of_gt hv_gt, sub_smul, one_smul]
    have hvu_le : ⟪v, u⟫_ℝ ≤ c * ‖v‖ ^ 2 := by
      calc
        ⟪v, u⟫_ℝ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
        _ ≤ ‖v‖ * ε := mul_le_mul_of_nonneg_left hu hv_pos.le
        _ = (ε / ‖v‖) * ‖v‖ ^ 2 := by
            rw [sq, ← mul_assoc, div_mul_cancel₀ _ hv_pos.ne', mul_comm]
    rw [hvp, l2BallProject_eq_smul_of_gt hv_gt, real_inner_smul_left, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_lt.le) (sub_nonpos.mpr hvu_le)

/-- Projection onto the closed `\ell_2`-ball decreases distance to every point `u` in the ball. -/
theorem norm_l2BallProject_sub_le {n : ℕ} {ε : ℝ}
    {v u : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hu : ‖u‖ ≤ ε) :
    ‖l2BallProject ε v - u‖ ≤ ‖v - u‖ := by
  set p : EuclideanSpace ℝ (Fin n) := l2BallProject ε v
  have hinner : 0 ≤ ⟪v - p, p - u⟫_ℝ := by
    have h := inner_sub_l2BallProject_nonpos (v := v) hε hu
    have hneg : ⟪v - p, p - u⟫_ℝ = -⟪v - p, u - p⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hsq : ‖p - u‖ ^ 2 ≤ ‖v - u‖ ^ 2 := by
    have hdecomp : v - u = (v - p) + (p - u) := by abel
    rw [hdecomp, norm_add_sq_real]
    nlinarith [sq_nonneg ‖v - p‖]
  nlinarith [norm_nonneg (p - u), norm_nonneg (v - u)]

/-- Single Projected Gradient Descent (PGD) ascent step
`\delta \mapsto \Pi_\varepsilon(\delta + \eta \nabla g(\delta))`. -/
def pgdStep {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε η : ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  l2BallProject ε (δ + η • gradient g δ)

theorem pgdStep_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε η : ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) :
    pgdStep g ε η δ = l2BallProject ε (δ + η • gradient g δ) :=
  rfl

@[simp, grind =]
theorem pgdStep_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε η : ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) :
    pgdStep g ε η δ = l2BallProject ε (δ + η • gradient g δ) :=
  rfl

/-- `T`-step Projected Gradient Descent (PGD) attack starting from `\delta_0`. -/
def pgdAttack {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε η : ℝ) (T : ℕ)
    (δ₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (pgdStep g ε η)^[T] δ₀

theorem pgdAttack_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε η : ℝ) (T : ℕ)
    (δ₀ : EuclideanSpace ℝ (Fin n)) :
    pgdAttack g ε η T δ₀ = (pgdStep g ε η)^[T] δ₀ :=
  rfl

@[simp, grind =]
theorem pgdAttack_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε η : ℝ)
    (δ₀ : EuclideanSpace ℝ (Fin n)) :
    pgdAttack g ε η 0 δ₀ = δ₀ :=
  rfl

@[simp, grind =]
theorem pgdAttack_succ {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε η : ℝ) (T : ℕ)
    (δ₀ : EuclideanSpace ℝ (Fin n)) :
    pgdAttack g ε η (T + 1) δ₀ = pgdStep g ε η (pgdAttack g ε η T δ₀) :=
  Function.iterate_succ_apply' (pgdStep g ε η) T δ₀

/-- Every PGD iterate satisfies the `\ell_2`-norm budget `\varepsilon`. -/
theorem norm_pgdStep_le {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    ‖pgdStep g ε η δ‖ ≤ ε :=
  norm_l2BallProject_le hε _

/-- The `T`-step PGD perturbation remains inside the `\ell_2`-ball of radius `\varepsilon`
whenever the initialization `\delta_0` does. -/
theorem norm_pgdAttack_le {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) (T : ℕ)
    {δ₀ : EuclideanSpace ℝ (Fin n)} (hδ₀ : ‖δ₀‖ ≤ ε) :
    ‖pgdAttack g ε η T δ₀‖ ≤ ε := by
  induction T with
  | zero => simpa only [pgdAttack_zero] using hδ₀
  | succ T _ =>
    rw [pgdAttack_succ]
    exact norm_pgdStep_le g hε η _

/-- Single-step Fast Gradient Method (FGM) perturbation
`\delta_{\mathrm{FGM}} = \varepsilon \nabla g(0) / \|\nabla g(0)\|_2`. -/
def fgmAttack {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (ε / ‖gradient g 0‖) • gradient g 0

theorem fgmAttack_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    fgmAttack g ε = (ε / ‖gradient g 0‖) • gradient g 0 :=
  rfl

/-- When `\nabla g(0) \neq 0` and `\varepsilon \ge 0`, the FGM perturbation has `\ell_2`-norm
exactly `\varepsilon`. -/
theorem norm_fgmAttack_of_ne_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hg : gradient g 0 ≠ 0) :
    ‖fgmAttack g ε‖ = ε := by
  have hpos : 0 < ‖gradient g 0‖ := norm_pos_iff.mpr hg
  rw [fgmAttack_def, norm_smul, Real.norm_of_nonneg (div_nonneg hε hpos.le),
    div_mul_cancel₀ _ hpos.ne']

/-- For any `\varepsilon \ge 0`, the FGM perturbation satisfies
`\|\delta_{\mathrm{FGM}}\|_2 \le \varepsilon`. -/
theorem norm_fgmAttack_le {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ‖fgmAttack g ε‖ ≤ ε := by
  by_cases hg : gradient g 0 = 0
  · simp [fgmAttack_def, hg, hε]
  · exact (norm_fgmAttack_of_ne_zero g hε hg).le

/-- FGM maximizes the first-order linear Taylor approximation `\langle \nabla g(0), \delta \rangle`
over the closed `\ell_2`-ball `\{\delta : \|\delta\|_2 \le \varepsilon\}`. -/
theorem fgmAttack_maximizes_linear {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hg : gradient g 0 ≠ 0)
    {δ : EuclideanSpace ℝ (Fin n)} (hδ : ‖δ‖ ≤ ε) :
    ⟪gradient g 0, δ⟫_ℝ ≤ ⟪gradient g 0, fgmAttack g ε⟫_ℝ := by
  have hpos : 0 < ‖gradient g 0‖ := norm_pos_iff.mpr hg
  have hcs_eq : ⟪gradient g 0, fgmAttack g ε⟫_ℝ = ‖fgmAttack g ε‖ * ‖gradient g 0‖ := by
    rw [fgmAttack_def, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg (div_nonneg hε hpos.le)]
    ring
  calc
    ⟪gradient g 0, δ⟫_ℝ ≤ ‖gradient g 0‖ * ‖δ‖ := real_inner_le_norm _ _
    _ ≤ ‖gradient g 0‖ * ε := mul_le_mul_of_nonneg_left hδ hpos.le
    _ = ‖fgmAttack g ε‖ * ‖gradient g 0‖ := by
        rw [norm_fgmAttack_of_ne_zero g hε hg, mul_comm]
    _ = ⟪gradient g 0, fgmAttack g ε⟫_ℝ := hcs_eq.symm

/-! ### Section 4.2: Universal Adversarial Objectives and UAP-Grad -/

/-- Population universal adversarial objective
`F(\delta) = \mathbb{E}_{(Y, X^\star) \sim \mu}[g(Y, \delta)]`. -/
def popUniversalObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (μ : Measure Ω)
    (Y XStar : Ω → EuclideanSpace ℝ (Fin n))
    (δ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ω, smoothedAdvLoss f ℓ (XStar ω) ν (Y ω) δ ∂μ

theorem popUniversalObj_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (μ : Measure Ω)
    (Y XStar : Ω → EuclideanSpace ℝ (Fin n)) :
    popUniversalObj f ℓ ν μ Y XStar =
      fun δ ↦ ∫ ω, smoothedAdvLoss f ℓ (XStar ω) ν (Y ω) δ ∂μ :=
  rfl

@[simp, grind =]
theorem popUniversalObj_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (μ : Measure Ω)
    (Y XStar : Ω → EuclideanSpace ℝ (Fin n))
    (δ : EuclideanSpace ℝ (Fin n)) :
    popUniversalObj f ℓ ν μ Y XStar δ =
      ∫ ω, smoothedAdvLoss f ℓ (XStar ω) ν (Y ω) δ ∂μ :=
  rfl

/-- Empirical universal adversarial objective
`\widehat F_N(\delta) = \frac{1}{N} \sum_{i=1}^N g(Y_i, \delta)`. -/
def empUniversalObj {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (Y XStar : Fin N → EuclideanSpace ℝ (Fin n))
    (δ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, smoothedAdvLoss f ℓ (XStar i) ν (Y i) δ

theorem empUniversalObj_def {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (Y XStar : Fin N → EuclideanSpace ℝ (Fin n)) :
    empUniversalObj f ℓ ν Y XStar =
      fun δ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, smoothedAdvLoss f ℓ (XStar i) ν (Y i) δ :=
  rfl

@[simp, grind =]
theorem empUniversalObj_apply {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (Y XStar : Fin N → EuclideanSpace ℝ (Fin n))
    (δ : EuclideanSpace ℝ (Fin n)) :
    empUniversalObj f ℓ ν Y XStar δ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, smoothedAdvLoss f ℓ (XStar i) ν (Y i) δ :=
  rfl

/-- Single UAP-Grad update step
`\Pi_\varepsilon(\delta + \eta \cdot \frac{1}{N} \sum_{i=1}^N \nabla_\delta g(Y_i, \delta))`. -/
def uapGradStep {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (Y XStar : Fin N → EuclideanSpace ℝ (Fin n))
    (ε η : ℝ) (δ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  l2BallProject ε
    (δ + η • ((N : ℝ)⁻¹ •
      ∑ i : Fin N, gradient (smoothedAdvLoss f ℓ (XStar i) ν (Y i)) δ))

theorem uapGradStep_def {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (Y XStar : Fin N → EuclideanSpace ℝ (Fin n))
    (ε η : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    uapGradStep f ℓ ν Y XStar ε η δ =
      l2BallProject ε
        (δ + η • ((N : ℝ)⁻¹ •
          ∑ i : Fin N, gradient (smoothedAdvLoss f ℓ (XStar i) ν (Y i)) δ)) :=
  rfl

@[simp, grind =]
theorem uapGradStep_apply {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (Y XStar : Fin N → EuclideanSpace ℝ (Fin n))
    (ε η : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    uapGradStep f ℓ ν Y XStar ε η δ =
      l2BallProject ε
        (δ + η • ((N : ℝ)⁻¹ •
          ∑ i : Fin N, gradient (smoothedAdvLoss f ℓ (XStar i) ν (Y i)) δ)) :=
  rfl

/-- Every UAP-Grad update lies in the closed `\ell_2`-ball of radius `\varepsilon`. -/
theorem norm_uapGradStep_le {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : ℝ) (Y XStar : Fin N → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    ‖uapGradStep f ℓ ν Y XStar ε η δ‖ ≤ ε :=
  norm_l2BallProject_le hε _

/-- Gradient of the empirical universal objective `\widehat F_N`:
`\nabla \widehat F_N(\delta) = \frac{1}{N} \sum_{i=1}^N \nabla_\delta g(Y_i, \delta)`. -/
theorem gradient_empUniversalObj {N n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ν : ℝ} {Y XStar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ i : Fin N, Differentiable ℝ (smoothedAdvLoss f ℓ (XStar i) ν (Y i)))
    (δ : EuclideanSpace ℝ (Fin n)) :
    gradient (empUniversalObj f ℓ ν Y XStar) δ =
      (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (smoothedAdvLoss f ℓ (XStar i) ν (Y i)) δ := by
  have hsum : HasFDerivAt
      (fun d : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin N, smoothedAdvLoss f ℓ (XStar i) ν (Y i) d)
      (∑ i : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (smoothedAdvLoss f ℓ (XStar i) ν (Y i)) δ)) δ :=
    (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hdiff i δ).hasGradientAt.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun d ↦ (Finset.sum_apply d Finset.univ _).symm)
  have hscaled : HasFDerivAt (empUniversalObj f ℓ ν Y XStar)
      ((N : ℝ)⁻¹ • ∑ i : Fin N, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (smoothedAdvLoss f ℓ (XStar i) ν (Y i)) δ)) δ := by
    rw [empUniversalObj_def]
    exact hsum.const_mul (N : ℝ)⁻¹
  have hgrad : HasGradientAt (empUniversalObj f ℓ ν Y XStar)
      ((N : ℝ)⁻¹ • ∑ i : Fin N, gradient (smoothedAdvLoss f ℓ (XStar i) ν (Y i)) δ) δ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum]
    exact hscaled
  exact hgrad.gradient

/-- UAP-Grad is Projected Gradient Descent applied to the empirical universal objective
`\widehat F_N`. -/
theorem uapGradStep_eq_pgdStep {N n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ν : ℝ} {Y XStar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ i : Fin N, Differentiable ℝ (smoothedAdvLoss f ℓ (XStar i) ν (Y i)))
    (ε η : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    uapGradStep f ℓ ν Y XStar ε η δ = pgdStep (empUniversalObj f ℓ ν Y XStar) ε η δ := by
  rw [uapGradStep_apply, pgdStep_apply, gradient_empUniversalObj hdiff δ]

/-- Under measurability and boundedness of `\ell(f(\cdot), X_i^\star)`, the empirical universal
objective is everywhere differentiable and UAP-Grad agrees with PGD on `\widehat F_N`. -/
theorem uapGradStep_eq_pgdStep_of_bounded {N n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ν C : ℝ} {Y XStar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hν : 0 < ν) (hC : 0 ≤ C)
    (hm : ∀ i : Fin N, Measurable (fun u ↦ ℓ (f u) (XStar i)))
    (hb : ∀ i : Fin N, ∀ u, 0 ≤ ℓ (f u) (XStar i) ∧ ℓ (f u) (XStar i) ≤ C)
    (ε η : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    uapGradStep f ℓ ν Y XStar ε η δ = pgdStep (empUniversalObj f ℓ ν Y XStar) ε η δ :=
  uapGradStep_eq_pgdStep
    (fun i ↦ differentiable_smoothedAdvLoss hν hC (hm i) (hb i) (Y i)) ε η δ

/-! ### Section 4.2 & Appendix A.2: UAP-PCA and Proposition 4.2 -/

/-- Per-sample Gaussian-smoothed loss
`\tilde g_i(u) = \mathbb{E}_{V \sim \mathcal{N}(0, \nu^2 I_n)}[\ell(f(u + V), X_i^\star)]`. -/
def perSampleSmoothedLoss {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (XStar : Fin N → EuclideanSpace ℝ (Fin n)) (ν : ℝ)
    (i : Fin N) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gaussianSmoothedLoss f ℓ (XStar i) ν u

theorem perSampleSmoothedLoss_def {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (XStar : Fin N → EuclideanSpace ℝ (Fin n)) (ν : ℝ) (i : Fin N) :
    perSampleSmoothedLoss f ℓ XStar ν i = gaussianSmoothedLoss f ℓ (XStar i) ν :=
  rfl

@[simp, grind =]
theorem perSampleSmoothedLoss_apply {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (XStar : Fin N → EuclideanSpace ℝ (Fin n)) (ν : ℝ)
    (i : Fin N) (u : EuclideanSpace ℝ (Fin n)) :
    perSampleSmoothedLoss f ℓ XStar ν i u = gaussianSmoothedLoss f ℓ (XStar i) ν u :=
  rfl

/-- Per-sample smoothed gradient `q_i = \nabla \tilde g_i(Y_i) \in \mathbb{R}^n`. -/
def perSampleGrad {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Y XStar : Fin N → EuclideanSpace ℝ (Fin n)) (ν : ℝ)
    (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  gradient (perSampleSmoothedLoss f ℓ XStar ν i) (Y i)

theorem perSampleGrad_def {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Y XStar : Fin N → EuclideanSpace ℝ (Fin n)) (ν : ℝ) (i : Fin N) :
    perSampleGrad f ℓ Y XStar ν i = gradient (perSampleSmoothedLoss f ℓ XStar ν i) (Y i) :=
  rfl

@[simp, grind =]
theorem perSampleGrad_apply {N n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (Y XStar : Fin N → EuclideanSpace ℝ (Fin n)) (ν : ℝ) (i : Fin N) :
    perSampleGrad f ℓ Y XStar ν i = gradient (gaussianSmoothedLoss f ℓ (XStar i) ν) (Y i) :=
  rfl

/-- Empirical second-moment matrix `\widehat\Sigma_q = \frac{1}{N} \sum_{i=1}^N q_i q_i^\top`. -/
def empSecondMomentMatrix {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (q i).ofLp (q i).ofLp

theorem empSecondMomentMatrix_def {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n)) :
    empSecondMomentMatrix q =
      (N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (q i).ofLp (q i).ofLp :=
  rfl

@[simp, grind =]
theorem empSecondMomentMatrix_apply {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n))
    (j k : Fin n) :
    empSecondMomentMatrix q j k = (N : ℝ)⁻¹ * ∑ i : Fin N, q i j * q i k := by
  simp only [empSecondMomentMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

/-- Population second-moment matrix `\Sigma_q = \mathbb{E}[q q^\top]`. -/
def popSecondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (q : Ω → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ProbabilityTheory.secondMomentMatrix μ q

theorem popSecondMomentMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (q : Ω → EuclideanSpace ℝ (Fin n)) :
    popSecondMomentMatrix μ q = ProbabilityTheory.secondMomentMatrix μ q :=
  rfl

@[simp, grind =]
theorem popSecondMomentMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (q : Ω → EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    popSecondMomentMatrix μ q j k = ∫ ω, q ω j * q ω k ∂μ := by
  rw [popSecondMomentMatrix_def, ProbabilityTheory.secondMomentMatrix_apply]

/-- The empirical second-moment matrix `\widehat\Sigma_q` is real symmetric. -/
theorem isSymm_empSecondMomentMatrix {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n)) :
    (empSecondMomentMatrix q).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, empSecondMomentMatrix_apply, mul_comm]

/-- Quadratic form of the empirical second-moment matrix in coordinate vectors:
`u^\top \widehat\Sigma_q u = \frac{1}{N} \sum_{i=1}^N (u^\top q_i)^2`. -/
theorem dotProduct_empSecondMomentMatrix_mulVec {N n : ℕ}
    (q : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin n → ℝ) :
    u ⬝ᵥ empSecondMomentMatrix q *ᵥ u = (N : ℝ)⁻¹ * ∑ i : Fin N, (u ⬝ᵥ (q i).ofLp) ^ 2 := by
  calc
    u ⬝ᵥ empSecondMomentMatrix q *ᵥ u
        = ∑ j : Fin n, u j * ∑ k : Fin n, ((N : ℝ)⁻¹ * ∑ i : Fin N, q i j * q i k) * u k := by
            simp only [dotProduct, Matrix.mulVec, empSecondMomentMatrix_apply]
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin N, (N : ℝ)⁻¹ * (u j * q i j * (u k * q i k)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    _ = ∑ j : Fin n, ∑ i : Fin N, ∑ k : Fin n, (N : ℝ)⁻¹ * (u j * q i j * (u k * q i k)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin n, ∑ k : Fin n, (N : ℝ)⁻¹ * (u j * q i j * (u k * q i k)) :=
          Finset.sum_comm
    _ = ∑ i : Fin N, (N : ℝ)⁻¹ * (∑ j : Fin n, u j * (q i).ofLp j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [sq, Finset.sum_mul]
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, (u ⬝ᵥ (q i).ofLp) ^ 2 := by
          rw [← Finset.mul_sum]
          rfl

/-- The empirical second-moment matrix `\widehat\Sigma_q` is positive semidefinite. -/
theorem posSemidef_empSecondMomentMatrix {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n)) :
    (empSecondMomentMatrix q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_empSecondMomentMatrix q)) fun u ↦ ?_
  rw [star_trivial, dotProduct_empSecondMomentMatrix_mulVec]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Rayleigh quadratic form of `\widehat\Sigma_q` on `EuclideanSpace ℝ (Fin n)`:
`\langle \delta, \widehat\Sigma_q \delta \rangle =`
`\frac{1}{N} \sum_{i=1}^N \langle \delta, q_i \rangle^2`. -/
theorem inner_toEuclideanLin_empSecondMomentMatrix {N n : ℕ}
    (q : Fin N → EuclideanSpace ℝ (Fin n)) (δ : EuclideanSpace ℝ (Fin n)) :
    ⟪δ, (empSecondMomentMatrix q).toEuclideanLin δ⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪δ, q i⟫_ℝ ^ 2 := by
  have hinner_eq : ∀ v : EuclideanSpace ℝ (Fin n), ⟪δ, v⟫_ℝ = δ.ofLp ⬝ᵥ v.ofLp := by
    intro v
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [hinner_eq, Matrix.toLpLin_apply, dotProduct_empSecondMomentMatrix_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hinner_eq]

/-- The population second-moment matrix `\Sigma_q` is real symmetric. -/
theorem isSymm_popSecondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (q : Ω → EuclideanSpace ℝ (Fin n)) :
    (popSecondMomentMatrix μ q).IsSymm := by
  rw [Matrix.IsSymm, popSecondMomentMatrix_def, ProbabilityTheory.secondMomentMatrix_transpose]

/-- The population second-moment matrix `\Sigma_q` is positive semidefinite when `q \in L^2(\mu)`.
-/
theorem posSemidef_popSecondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {q : Ω → EuclideanSpace ℝ (Fin n)} (hq : MemLp q 2 μ) :
    (popSecondMomentMatrix μ q).PosSemidef := by
  rw [popSecondMomentMatrix_def]
  exact ProbabilityTheory.posSemidef_secondMomentMatrix hq

/-- Quadratic form of the population second-moment matrix:
`\langle \delta, \Sigma_q \delta \rangle = \mathbb{E}[\langle \delta, q \rangle^2]`. -/
theorem inner_toEuclideanLin_popSecondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {q : Ω → EuclideanSpace ℝ (Fin n)} (hq : MemLp q 2 μ)
    (δ : EuclideanSpace ℝ (Fin n)) :
    ⟪δ, (popSecondMomentMatrix μ q).toEuclideanLin δ⟫_ℝ = ∫ ω, ⟪δ, q ω⟫_ℝ ^ 2 ∂μ := by
  have hinner_eq : ∀ v : EuclideanSpace ℝ (Fin n), ⟪δ, v⟫_ℝ = δ.ofLp ⬝ᵥ v.ofLp := by
    intro v
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [hinner_eq, Matrix.toLpLin_apply, popSecondMomentMatrix_def,
    ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec hq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hinner_eq]

private lemma continuous_gradient_of_lip {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ u v, ‖gradient g u - gradient g v‖ ≤ β * ‖u - v‖) :
    Continuous (gradient g) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (β + 1), by positivity, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  calc
    ‖gradient g v - gradient g u‖ ≤ β * ‖v - u‖ := hβ v u
    _ ≤ β * (ε / (β + 1)) := mul_le_mul_of_nonneg_left hv.le hβ0
    _ < (β + 1) * (ε / (β + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one β) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Smoothness quadratic lower bound: if `g` is differentiable with `\beta`-Lipschitz gradient and
`\|\delta\|_2 = 1`, then for all `\alpha \in \mathbb{R}`,
`g(y + \alpha \delta) \ge`
`g(y) + \alpha \langle \delta, \nabla g(y) \rangle - \frac{\beta}{2} \alpha^2`. -/
theorem smoothness_quadratic_lower_bound {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Differentiable ℝ g)
    {β : ℝ} (hβ : ∀ u v, ‖gradient g u - gradient g v‖ ≤ β * ‖u - v‖)
    (y : EuclideanSpace ℝ (Fin n)) {δ : EuclideanSpace ℝ (Fin n)} (hδ : ‖δ‖ = 1)
    (α : ℝ) :
    g y + α * ⟪δ, gradient g y⟫_ℝ - (β / 2) * α ^ 2 ≤ g (y + α • δ) := by
  have hβ0 : 0 ≤ β := by
    have h0 := hβ δ 0
    simpa only [sub_zero, hδ, mul_one] using (norm_nonneg _).trans h0
  have hcont_grad : Continuous (gradient g) := continuous_gradient_of_lip hβ0 hβ
  let φ : ℝ → ℝ := fun t ↦ g (y + t • δ)
  let h : ℝ → ℝ := fun t ↦ ⟪δ, gradient g (y + t • δ)⟫_ℝ - ⟪δ, gradient g y⟫_ℝ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) α,
      HasDerivAt φ (⟪δ, gradient g (y + t • δ)⟫_ℝ) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • δ) δ t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const δ).const_add y
    have hcomp := (hg (y + t • δ)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
    simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply,
      real_inner_comm] using hcomp
  have hcont_dφ : Continuous (fun t : ℝ ↦ ⟪δ, gradient g (y + t • δ)⟫_ℝ) := by
    refine Continuous.inner continuous_const ?_
    exact hcont_grad.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint_dφ : IntervalIntegrable (fun t : ℝ ↦ ⟪δ, gradient g (y + t • δ)⟫_ℝ) volume 0 α :=
    hcont_dφ.intervalIntegrable 0 α
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ ⟪δ, gradient g y⟫_ℝ) volume 0 α :=
    intervalIntegrable_const
  have hint_h : IntervalIntegrable h volume 0 α := hint_dφ.sub hint_const
  have hftc : g (y + α • δ) - g y - α * ⟪δ, gradient g y⟫_ℝ = ∫ t in (0 : ℝ)..α, h t := by
    have h1 : ∫ t in (0 : ℝ)..α, ⟪δ, gradient g (y + t • δ)⟫_ℝ = g (y + α • δ) - g y := by
      simpa only [φ, zero_smul, add_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_dφ
    have h2 : ∫ _ in (0 : ℝ)..α, ⟪δ, gradient g y⟫_ℝ = α * ⟪δ, gradient g y⟫_ℝ := by
      simp [smul_eq_mul]
    rw [intervalIntegral.integral_sub hint_dφ hint_const, h1, h2]
  have hpt : ∀ t : ℝ, |h t| ≤ β * |t| := by
    intro t
    have hsub : h t = ⟪δ, gradient g (y + t • δ) - gradient g y⟫_ℝ := by
      simp only [h, inner_sub_right]
    rw [hsub]
    calc
      |⟪δ, gradient g (y + t • δ) - gradient g y⟫_ℝ|
          ≤ ‖δ‖ * ‖gradient g (y + t • δ) - gradient g y‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient g (y + t • δ) - gradient g y‖ := by rw [hδ, one_mul]
      _ ≤ β * ‖(y + t • δ) - y‖ := hβ (y + t • δ) y
      _ = β * |t| := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hδ, mul_one]
  have hquad_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(β / 2) * s ^ 2) (-(β * t)) t := by
    intro t
    convert ((hasDerivAt_pow 2 t).const_mul (-(β / 2))) using 1
    ring
  have hint_quad : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ -(β * t)) volume a b := by
    intro a b
    exact (by fun_prop : Continuous fun t : ℝ ↦ -(β * t)).intervalIntegrable a b
  have hint_lower : -(β / 2) * α ^ 2 ≤ ∫ t in (0 : ℝ)..α, h t := by
    rcases le_or_gt 0 α with hα | hα
    · have hmono : ∫ t in (0 : ℝ)..α, -(β * t) ≤ ∫ t in (0 : ℝ)..α, h t := by
        refine intervalIntegral.integral_mono_on hα (hint_quad 0 α) hint_h fun t ht ↦ ?_
        have hbt := (abs_le.mp (hpt t)).1
        rw [abs_of_nonneg ht.1] at hbt
        exact hbt
      have hval : ∫ t in (0 : ℝ)..α, -(β * t) = -(β / 2) * α ^ 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hquad_deriv t) (hint_quad 0 α)]
        ring
      linarith
    · have hmono : ∫ t in α..0, h t ≤ ∫ t in α..0, -(β * t) := by
        refine intervalIntegral.integral_mono_on hα.le hint_h.symm (hint_quad α 0) fun t ht ↦ ?_
        have hbt := (abs_le.mp (hpt t)).2
        rw [abs_of_nonpos ht.2] at hbt
        linarith
      have hval : ∫ t in α..0, -(β * t) = (β / 2) * α ^ 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hquad_deriv t) (hint_quad α 0)]
        ring
      rw [intervalIntegral.integral_symm α 0]
      linarith
  linarith

/-- Per-sample smoothed loss quadratic lower bound obtained by combining dimension-free Gaussian
smoothing smoothness with `smoothness_quadratic_lower_bound`. -/
theorem perSampleSmoothedLoss_quadratic_lower_bound {N n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ν C : ℝ} {Y XStar : Fin N → EuclideanSpace ℝ (Fin n)}
    (hν : 0 < ν) (hC : 0 ≤ C)
    (hm : ∀ i : Fin N, Measurable (fun u ↦ ℓ (f u) (XStar i)))
    (hb : ∀ i : Fin N, ∀ u, 0 ≤ ℓ (f u) (XStar i) ∧ ℓ (f u) (XStar i) ≤ C)
    (i : Fin N) {δ : EuclideanSpace ℝ (Fin n)} (hδ : ‖δ‖ = 1) (α : ℝ) :
    perSampleSmoothedLoss f ℓ XStar ν i (Y i) +
      α * ⟪δ, perSampleGrad f ℓ Y XStar ν i⟫_ℝ -
      (((C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1)) / 2) * α ^ 2 ≤
        perSampleSmoothedLoss f ℓ XStar ν i (Y i + α • δ) := by
  simpa only [perSampleSmoothedLoss_def, perSampleGrad_def] using
    smoothness_quadratic_lower_bound
      (differentiable_gaussianSmoothedLoss hν hC (hm i) (hb i))
      (prop_smoothness_explicit hν hC (hm i) (hb i)) (Y i) hδ α

private lemma inner_quadratic_eq_sub_sq {c β : ℝ} (hβ : β ≠ 0) (α : ℝ) :
    α * c - (β / 2) * α ^ 2 = c ^ 2 / (2 * β) - (β / 2) * (α - c / β) ^ 2 := by
  field_simp [hβ]
  ring

/-- The one-dimensional concave quadratic
`\alpha \mapsto \alpha \langle \delta, q_i \rangle - \frac{\beta}{2} \alpha^2`
attains its maximum `\langle \delta, q_i \rangle^2 / (2\beta)` over `\mathbb{R}`. -/
theorem isGreatest_inner_quadratic {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (δ q_i : EuclideanSpace ℝ (Fin n)) :
    IsGreatest (Set.range fun α : ℝ ↦ α * ⟪δ, q_i⟫_ℝ - (β / 2) * α ^ 2)
      (⟪δ, q_i⟫_ℝ ^ 2 / (2 * β)) := by
  refine ⟨⟨⟪δ, q_i⟫_ℝ / β, ?_⟩, ?_⟩
  · dsimp only
    rw [inner_quadratic_eq_sub_sq hβ.ne', sub_self]
    ring
  · rintro _ ⟨α, rfl⟩
    dsimp only
    rw [inner_quadratic_eq_sub_sq hβ.ne']
    have hnn : 0 ≤ (β / 2) * (α - ⟪δ, q_i⟫_ℝ / β) ^ 2 := by positivity
    linarith

/-- Closed-form supremum of the inner quadratic surrogate:
`\sup_{\alpha \in \mathbb{R}} (\alpha \langle \delta, q_i \rangle - \frac{\beta}{2} \alpha^2)`
equals `\langle \delta, q_i \rangle^2 / (2\beta)`. -/
theorem inner_quadratic_max_eq {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (δ q_i : EuclideanSpace ℝ (Fin n)) :
    sSup (Set.range fun α : ℝ ↦ α * ⟪δ, q_i⟫_ℝ - (β / 2) * α ^ 2) =
      ⟪δ, q_i⟫_ℝ ^ 2 / (2 * β) :=
  (isGreatest_inner_quadratic hβ δ q_i).csSup_eq

/-- Unique attainment of the inner quadratic maximum at
`\alpha^\star = \langle \delta, q_i \rangle / \beta`. -/
theorem inner_quadratic_eq_max_iff {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (δ q_i : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    α * ⟪δ, q_i⟫_ℝ - (β / 2) * α ^ 2 = ⟪δ, q_i⟫_ℝ ^ 2 / (2 * β) ↔
      α = ⟪δ, q_i⟫_ℝ / β := by
  rw [inner_quadratic_eq_sub_sq hβ.ne']
  constructor
  · intro heq
    have hzero : (β / 2) * (α - ⟪δ, q_i⟫_ℝ / β) ^ 2 = 0 := by linarith
    have hsq : (α - ⟪δ, q_i⟫_ℝ / β) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hα
    rw [hα, sub_self]
    ring

/-- Global maximizer characterization for the inner quadratic objective. -/
theorem inner_quadratic_maximizer_iff {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (δ q_i : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    (∀ α' : ℝ, α' * ⟪δ, q_i⟫_ℝ - (β / 2) * α' ^ 2 ≤ α * ⟪δ, q_i⟫_ℝ - (β / 2) * α ^ 2) ↔
      α = ⟪δ, q_i⟫_ℝ / β := by
  have hg := isGreatest_inner_quadratic hβ δ q_i
  constructor
  · intro hmax
    have hle : α * ⟪δ, q_i⟫_ℝ - (β / 2) * α ^ 2 ≤ ⟪δ, q_i⟫_ℝ ^ 2 / (2 * β) :=
      hg.2 ⟨α, rfl⟩
    have hge : ⟪δ, q_i⟫_ℝ ^ 2 / (2 * β) ≤ α * ⟪δ, q_i⟫_ℝ - (β / 2) * α ^ 2 := by
      rcases hg.1 with ⟨α₀, hα₀⟩
      rw [← hα₀]
      exact hmax α₀
    exact (inner_quadratic_eq_max_iff hβ δ q_i α).mp (le_antisymm hle hge)
  · intro hα α'
    rw [(inner_quadratic_eq_max_iff hβ δ q_i α).mpr hα]
    exact hg.2 ⟨α', rfl⟩

/-- UAP-PCA surrogate maximization objective
`\frac{1}{N} \sum_{i=1}^N \sup_{\alpha \in \mathbb{R}}`
`(\alpha \langle \delta, q_i \rangle - \frac{\beta}{2} \alpha^2)`. -/
def uapPcaSurrogate {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, sSup (Set.range fun α : ℝ ↦ α * ⟪δ, q i⟫_ℝ - (β / 2) * α ^ 2)

theorem uapPcaSurrogate_def {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    uapPcaSurrogate q β =
      fun δ ↦ (N : ℝ)⁻¹ *
        ∑ i : Fin N, sSup (Set.range fun α : ℝ ↦ α * ⟪δ, q i⟫_ℝ - (β / 2) * α ^ 2) :=
  rfl

@[simp, grind =]
theorem uapPcaSurrogate_apply {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (δ : EuclideanSpace ℝ (Fin n)) :
    uapPcaSurrogate q β δ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, sSup (Set.range fun α : ℝ ↦ α * ⟪δ, q i⟫_ℝ - (β / 2) * α ^ 2) :=
  rfl

/-- Unnormalized sum-of-squares form of the UAP-PCA surrogate objective. -/
theorem uapPcaSurrogate_eq_inv_mul_sum_sq {N n : ℕ}
    (q : Fin N → EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β)
    (δ : EuclideanSpace ℝ (Fin n)) :
    uapPcaSurrogate q β δ = (2 * β * N : ℝ)⁻¹ * ∑ i : Fin N, ⟪δ, q i⟫_ℝ ^ 2 := by
  rw [uapPcaSurrogate_apply]
  simp_rw [inner_quadratic_max_eq hβ, div_eq_inv_mul, ← Finset.mul_sum]
  ring

/-- Exact Rayleigh-quotient identity for the UAP-PCA surrogate:
`uapPcaSurrogate q β δ = (2 * β)⁻¹ * \langle \delta, \widehat\Sigma_q \delta \rangle`. -/
theorem uapPcaSurrogate_eq_rayleigh {N n : ℕ} (q : Fin N → EuclideanSpace ℝ (Fin n))
    {β : ℝ} (hβ : 0 < β) (δ : EuclideanSpace ℝ (Fin n)) :
    uapPcaSurrogate q β δ = (2 * β)⁻¹ * ⟪δ, (empSecondMomentMatrix q).toEuclideanLin δ⟫_ℝ := by
  rw [uapPcaSurrogate_eq_inv_mul_sum_sq q hβ, inner_toEuclideanLin_empSecondMomentMatrix]
  ring

/-- The Rayleigh quotient of a real symmetric `n \times n` matrix (`n > 0`) on any unit vector is
at most `\lambda_{\max}(A)`. -/
theorem rayleigh_le_lambdaMax {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {δ : EuclideanSpace ℝ (Fin n)} (hδ : ‖δ‖ = 1) :
    ⟪δ, A.toEuclideanLin δ⟫_ℝ ≤ A.lambdaMax := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : A ≤ A.lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (hA.lambdaMax_le_iff_le_smul_one A.lambdaMax).mp le_rfl
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg δ.ofLp
  have hinner_eq : δ.ofLp ⬝ᵥ (A *ᵥ δ.ofLp) = ⟪δ, A.toEuclideanLin δ⟫_ℝ := by
    rw [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hnorm_eq : δ.ofLp ⬝ᵥ δ.ofLp = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq δ
    rw [hδ, one_pow] at hsq
    rw [dotProduct]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsq.symm
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hinner_eq, hnorm_eq, mul_one, sub_nonneg] at hq
  exact hq

/-- A unit vector `\delta` attains the maximum Rayleigh quotient
`\langle \delta, A \delta \rangle = \lambda_{\max}(A)` if and only if `\delta` is a unit top
eigenvector of `A`. -/
theorem rayleigh_eq_lambdaMax_iff_isUnitTopEigenvector {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {δ : EuclideanSpace ℝ (Fin n)} (hδ : ‖δ‖ = 1) :
    ⟪δ, A.toEuclideanLin δ⟫_ℝ = A.lambdaMax ↔ IsUnitTopEigenvector A δ := by
  rw [isUnitTopEigenvector_def]
  refine ⟨fun heq ↦ ⟨hδ, ?_⟩, fun ⟨_, heig⟩ ↦ ?_⟩
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAH
    let b := hAH.eigenvectorBasis
    let μ := hAH.eigenvalues
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hlam_eq : A.lambdaMax = hAH.eigenvalues₀ ⟨0, by simpa using hn⟩ :=
      hAH.lambdaMax_eq_eigenvalues₀
    have hμ_le (i : Fin n) : μ i ≤ A.lambdaMax := by
      rw [hlam_eq]
      have hμi : μ i = hAH.eigenvalues₀ (e.symm i) := by
        simpa [μ, e] using hAH.eigenvalues_apply_equivOfCardEq (e.symm i)
      rw [hμi]
      exact hAH.eigenvalues₀_antitone (Fin.zero_le _)
    have hb (i : Fin n) : A.toEuclideanLin (b i) = μ i • b i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hAH.toEuclideanLin_eigenvectorBasis i
    have hquad : ⟪δ, A.toEuclideanLin δ⟫_ℝ = ∑ i : Fin n, μ i * ‖b.repr δ i‖ ^ 2 := by
      rw [(hsymm δ δ).symm]
      simpa only [RCLike.re_to_real] using
        LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis A.toEuclideanLin b
          (fun i ↦ by simpa using hb i) δ
    have hparseval : ∑ i : Fin n, ‖b.repr δ i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map δ, hδ, one_pow]
    have hsum_zero : ∑ i : Fin n, (A.lambdaMax - μ i) * ‖b.repr δ i‖ ^ 2 = 0 := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hparseval, mul_one, ← hquad, heq, sub_self]
    have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (A.lambdaMax - μ i) * ‖b.repr δ i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (sub_nonneg.mpr (hμ_le i)) (sq_nonneg _)).mp hsum_zero
    apply b.repr.injective
    ext i
    have hrepr_lhs : b.repr (A.toEuclideanLin δ) i = μ i * b.repr δ i := by
      rw [b.repr_apply_apply, ← hsymm (b i) δ, hb i, real_inner_smul_left, ← b.repr_apply_apply]
    have hrepr_rhs : b.repr (A.lambdaMax • δ) i = A.lambdaMax * b.repr δ i := by
      simp
    rw [hrepr_lhs, hrepr_rhs]
    rcases mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i)) with hdiff | hcoord
    · rw [sub_eq_zero.mp hdiff]
    · have hc0 : b.repr δ i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcoord)
      simp [hc0]
  · rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hδ]
    ring

/-- **Exact PCA characterization of UAP-PCA**: for `N > 0`, `n > 0`, and `\beta > 0`, any unit
direction `\delta^\star` maximizing the UAP-PCA surrogate objective over the unit sphere is a unit
top eigenvector of the empirical second-moment matrix `\widehat\Sigma_q`. -/
theorem pca_characterization {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {q : Fin N → EuclideanSpace ℝ (Fin n)} {β : ℝ} (hβ : 0 < β)
    {δStar : EuclideanSpace ℝ (Fin n)} (hδStar : ‖δStar‖ = 1)
    (hmax : ∀ δ : EuclideanSpace ℝ (Fin n), ‖δ‖ = 1 →
      uapPcaSurrogate q β δ ≤ uapPcaSurrogate q β δStar) :
    IsUnitTopEigenvector (empSecondMomentMatrix q) δStar := by
  have hS : (empSecondMomentMatrix q).IsSymm := isSymm_empSecondMomentMatrix q
  obtain ⟨u₁, hu₁⟩ := exists_isUnitTopEigenvector hn hS
  have hle := hmax u₁ hu₁.1
  rw [uapPcaSurrogate_eq_inv_mul_sum_sq q hβ, uapPcaSurrogate_eq_inv_mul_sum_sq q hβ] at hle
  have hscale : 0 < (2 * β * N : ℝ)⁻¹ := by positivity
  have hsum : ∑ i : Fin N, ⟪u₁, q i⟫_ℝ ^ 2 ≤ ∑ i : Fin N, ⟪δStar, q i⟫_ℝ ^ 2 :=
    le_of_mul_le_mul_left hle hscale
  have hray_le :
      ⟪u₁, (empSecondMomentMatrix q).toEuclideanLin u₁⟫_ℝ ≤
        ⟪δStar, (empSecondMomentMatrix q).toEuclideanLin δStar⟫_ℝ := by
    rw [inner_toEuclideanLin_empSecondMomentMatrix, inner_toEuclideanLin_empSecondMomentMatrix]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hu₁_ray :
      ⟪u₁, (empSecondMomentMatrix q).toEuclideanLin u₁⟫_ℝ = (empSecondMomentMatrix q).lambdaMax :=
    (rayleigh_eq_lambdaMax_iff_isUnitTopEigenvector hn hS hu₁.1).mpr hu₁
  have hδStar_le :
      ⟪δStar, (empSecondMomentMatrix q).toEuclideanLin δStar⟫_ℝ ≤
        (empSecondMomentMatrix q).lambdaMax :=
    rayleigh_le_lambdaMax hn hS hδStar
  exact (rayleigh_eq_lambdaMax_iff_isUnitTopEigenvector hn hS hδStar).mp
    (le_antisymm hδStar_le (hu₁_ray ▸ hray_le))

/-- Converse of `pca_characterization`: every unit top eigenvector of `\widehat\Sigma_q`
maximizes the UAP-PCA surrogate objective over the unit sphere. -/
theorem isUnitTopEigenvector_maximizes_uapPcaSurrogate {N n : ℕ} (hn : 0 < n)
    {q : Fin N → EuclideanSpace ℝ (Fin n)} {β : ℝ} (hβ : 0 < β)
    {δStar : EuclideanSpace ℝ (Fin n)}
    (hδStar : IsUnitTopEigenvector (empSecondMomentMatrix q) δStar)
    {δ : EuclideanSpace ℝ (Fin n)} (hδ : ‖δ‖ = 1) :
    uapPcaSurrogate q β δ ≤ uapPcaSurrogate q β δStar := by
  have hS : (empSecondMomentMatrix q).IsSymm := isSymm_empSecondMomentMatrix q
  rw [uapPcaSurrogate_eq_rayleigh q hβ, uapPcaSurrogate_eq_rayleigh q hβ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ⟪δ, (empSecondMomentMatrix q).toEuclideanLin δ⟫_ℝ
        ≤ (empSecondMomentMatrix q).lambdaMax := rayleigh_le_lambdaMax hn hS hδ
    _ = ⟪δStar, (empSecondMomentMatrix q).toEuclideanLin δStar⟫_ℝ :=
        ((rayleigh_eq_lambdaMax_iff_isUnitTopEigenvector hn hS hδStar.1).mpr hδStar).symm

/-- Necessary and sufficient characterization of unit-sphere maximizers of `uapPcaSurrogate`. -/
theorem uapPcaSurrogate_maximizer_iff_isUnitTopEigenvector {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n)
    {q : Fin N → EuclideanSpace ℝ (Fin n)} {β : ℝ} (hβ : 0 < β)
    {δStar : EuclideanSpace ℝ (Fin n)} (hδStar : ‖δStar‖ = 1) :
    (∀ δ : EuclideanSpace ℝ (Fin n), ‖δ‖ = 1 →
      uapPcaSurrogate q β δ ≤ uapPcaSurrogate q β δStar) ↔
      IsUnitTopEigenvector (empSecondMomentMatrix q) δStar :=
  ⟨pca_characterization hN hn hβ hδStar,
    fun htop _ hδ ↦ isUnitTopEigenvector_maximizes_uapPcaSurrogate hn hβ htop hδ⟩

/-! ### Concrete Non-Vacuity Benchmarks in `ℝ²` -/

private lemma gradient_inner_const {n : ℕ} (c δ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪c, x⟫_ℝ) δ = c := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪c, x⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) c) δ :=
    (innerSL ℝ c).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient

/-- Benchmark evaluation of `fgmAttack` and two-step `pgdAttack` on a linear objective in `ℝ²`:
starting at `0` with gradient `(2, 0)`, budget `\varepsilon = 1`, and step size `\eta = 1`, both
FGM and PGD return the unit vector `(1, 0)`. -/
theorem bench_fgm_and_pgd_unitVec0 :
    fgmAttack (fun δ : EuclideanSpace ℝ (Fin 2) ↦ ⟪(2 : ℝ) • unitVec0, δ⟫_ℝ) 1 = unitVec0 ∧
      pgdAttack (fun δ : EuclideanSpace ℝ (Fin 2) ↦ ⟪(2 : ℝ) • unitVec0, δ⟫_ℝ) 1 1 2 0 =
        unitVec0 := by
  have hnorm2 : ‖(2 : ℝ) • unitVec0‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVec0, mul_one]
  have hfgm : fgmAttack (fun δ : EuclideanSpace ℝ (Fin 2) ↦ ⟪(2 : ℝ) • unitVec0, δ⟫_ℝ) 1 =
      unitVec0 := by
    rw [fgmAttack_def, gradient_inner_const, hnorm2, smul_smul]
    norm_num
  have hstep0 : pgdStep (fun δ : EuclideanSpace ℝ (Fin 2) ↦ ⟪(2 : ℝ) • unitVec0, δ⟫_ℝ) 1 1 0 =
      unitVec0 := by
    rw [pgdStep_apply, zero_add, one_smul, gradient_inner_const,
      l2BallProject_eq_smul_of_gt (by rw [hnorm2]; norm_num), hnorm2, smul_smul]
    norm_num
  have hstep1 :
      pgdStep (fun δ : EuclideanSpace ℝ (Fin 2) ↦ ⟪(2 : ℝ) • unitVec0, δ⟫_ℝ) 1 1 unitVec0 =
        unitVec0 := by
    have hnorm3 : ‖unitVec0 + (1 : ℝ) • ((2 : ℝ) • unitVec0)‖ = 3 := by
      have hvec : unitVec0 + (1 : ℝ) • ((2 : ℝ) • unitVec0) = (3 : ℝ) • unitVec0 := by module
      rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVec0, mul_one]
    rw [pgdStep_apply, gradient_inner_const,
      l2BallProject_eq_smul_of_gt (by rw [hnorm3]; norm_num), hnorm3]
    have hvec : unitVec0 + (1 : ℝ) • ((2 : ℝ) • unitVec0) = (3 : ℝ) • unitVec0 := by module
    rw [hvec, smul_smul]
    norm_num
  refine ⟨hfgm, ?_⟩
  rw [pgdAttack_succ, pgdAttack_succ, pgdAttack_zero, hstep0, hstep1]

/-- Benchmark evaluation of `empSecondMomentMatrix` and `pca_characterization` on the three-point
sample `qSample` (`(1, 0), (0, 1), (0, 1)`): `\widehat\Sigma_q = \mathrm{diag}(1/3, 2/3)` and
`unitVec1 = (0, 1)` is a unit top eigenvector maximizing `uapPcaSurrogate qSample 1`. -/
theorem bench_uapPca_qSample :
    (empSecondMomentMatrix qSample).lambdaMax = 2 / 3 ∧
      IsUnitTopEigenvector (empSecondMomentMatrix qSample) unitVec1 ∧
      ∀ δ : EuclideanSpace ℝ (Fin 2), ‖δ‖ = 1 →
        uapPcaSurrogate qSample 1 δ ≤ uapPcaSurrogate qSample 1 unitVec1 := by
  have hentry : ∀ j k : Fin 2, empSecondMomentMatrix qSample j k =
      if j = 0 ∧ k = 0 then (1 / 3 : ℝ)
      else if j = 1 ∧ k = 1 then (2 / 3 : ℝ)
      else 0 := by
    intro j k
    simp only [empSecondMomentMatrix_apply, Fin.sum_univ_three, qSample_zero, qSample_one,
      qSample_two, unitVec0_apply, unitVec1_apply]
    fin_cases j <;> fin_cases k <;> norm_num
  have hS : (empSecondMomentMatrix qSample).IsSymm := isSymm_empSecondMomentMatrix qSample
  have heig : (empSecondMomentMatrix qSample).toEuclideanLin unitVec1 = (2 / 3 : ℝ) • unitVec1 := by
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hentry, unitVec1_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> norm_num
  have hle_diag :
      empSecondMomentMatrix qSample ≤ (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact (Matrix.isSymm_one.smul (2 / 3 : ℝ)).sub hS
    · rw [star_trivial]
      have hq : x ⬝ᵥ ((2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          empSecondMomentMatrix qSample) *ᵥ x = (1 / 3 : ℝ) * x 0 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, hentry, Fin.isValue, and_true, zero_ne_one, one_ne_zero, and_false,
          ite_true, ite_false, smul_eq_mul]
        ring
      rw [hq]
      positivity
  have hlam : (empSecondMomentMatrix qSample).lambdaMax = 2 / 3 := by
    let _ : Nonempty (Fin 2) := ⟨0⟩
    refine le_antisymm ((hS.lambdaMax_le_iff_le_smul_one (2 / 3)).mpr hle_diag) ?_
    calc
      (2 / 3 : ℝ) = ⟪unitVec1, (empSecondMomentMatrix qSample).toEuclideanLin unitVec1⟫_ℝ := by
        rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec1]
        ring
      _ ≤ (empSecondMomentMatrix qSample).lambdaMax :=
        rayleigh_le_lambdaMax (by norm_num) hS norm_unitVec1
  have htop : IsUnitTopEigenvector (empSecondMomentMatrix qSample) unitVec1 := by
    rw [isUnitTopEigenvector_def, hlam]
    exact ⟨norm_unitVec1, heig⟩
  exact ⟨hlam, htop,
    fun δ hδ ↦ isUnitTopEigenvector_maximizes_uapPcaSurrogate (by norm_num) zero_lt_one htop hδ⟩

end Papers.arxiv_2602_01582
