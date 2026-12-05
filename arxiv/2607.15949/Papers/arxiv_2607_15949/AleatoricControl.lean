module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Alberto Padoan, Ivan
   Markovsky, Florian Dörfler, "Gaussian behaviors and stochastic data-driven control",
   arXiv:2607.15949 (v1), https://arxiv.org/abs/2607.15949. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2607_15949.BehavioralControlPrelims
public import Papers.arxiv_2607_15949.Preliminaries
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Quantile

/-!
# Control under Aleatoric Uncertainty

This module formalizes Section 5 ("Control under aleatoric uncertainty",
`main.tex` lines 633-802) of András Sasfi, Alberto Padoan, Ivan
Markovsky, and Florian Dörfler, *"Gaussian behaviors and stochastic data-driven control"*
(`arXiv:2607.15949v1`), under standard Lean axioms:

1. **Predictive distribution parameters and polytopic constraints**: `predControlGain`,
   `predControlCov`, `posSemidef_predControlCov`, `predInitGain`, `predInputGain`, `stackVec`,
   and `polytopicSet` (`convex_polytopicSet`).
2. **Gaussian chance constraints and CVaR comparison**: `normalChanceFactor`,
   `chanceConstraint_gaussianReal_iff`, `chanceConstraint_inner_multivariateGaussian_iff`,
   `cvarChanceFactor`, `cvarChanceFactor_pos`, and `normalChanceFactor_le_cvarChanceFactor`.
3. **Quadratic Gaussian expectation identity**: `integral_weightedSqNorm_multivariateGaussian`.
4. **Feedforward chance-constrained stochastic predictive control**: `feedforwardOutput`,
   `expected_predictiveControlCost_feedforward`, `isFeedforwardCCMinimizer_iff_detQP`, and
   `isFeedforwardCCMinimizer_half_iff_isSPCMinimizer`.
5. **Disturbance affine feedback policies and convex reformulation**:
   `IsCausalFeedbackGain`, `causalFeedbackSubmodule`, `ufPolicy`, `yfPolicy`, `hasLaw_ufPolicy`,
   `hasLaw_yfPolicy`, `affineFeedbackReformObjective`,
   `expected_predictiveControlCost_affineFeedback_eq`, `affineFeedbackChanceConstraints_iff`,
   `isAffineFeedbackCCMinimizer_iff_isConvexReformMinimizer`,
   `convexOn_affineFeedbackReformObjective`, `convex_affineFeedbackReformFeasible`, and
   `affineFeedbackReformObjective_zero_gain`.
6. **Non-vacuity witnesses**: `benchmarkCausalGain`,
   `benchmarkCausal_mem_affineFeedbackReformFeasible`, and
   `benchmarkCausal_affineFeedbackReformObjective_pos`.

## Source correspondence (`main.tex`)

- Section 5 intro (predictive distribution parameters and affine error model):
  `predControlGain`, `predControlCov`, `predInitGain`, `predInputGain`, `feedforwardOutput`.
- Subsection 5.1 (feedforward chance-constrained control and Lemma 2):
  `polytopicSet`, `normalChanceFactor`, `chanceConstraint_gaussianReal_iff`,
  `chanceConstraint_inner_multivariateGaussian_iff`, `cvarChanceFactor`,
  `normalChanceFactor_le_cvarChanceFactor`, `expected_predictiveControlCost_feedforward`,
  `isFeedforwardCCMinimizer_iff_detQP`, `isFeedforwardCCMinimizer_half_iff_isSPCMinimizer`.
- Subsection 5.2 (disturbance affine feedback policies and Theorem 1):
  `IsCausalFeedbackGain`, `causalFeedbackSubmodule`, `ufPolicy`, `yfPolicy`, `hasLaw_ufPolicy`,
  `hasLaw_yfPolicy`, `integral_weightedSqNorm_multivariateGaussian`,
  `expected_predictiveControlCost_affineFeedback_eq`, `affineFeedbackChanceConstraints_iff`,
  `isAffineFeedbackCCMinimizer_iff_isConvexReformMinimizer`,
  `convexOn_affineFeedbackReformObjective`, `convex_affineFeedbackReformFeasible`,
  `affineFeedbackReformObjective_zero_gain`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2607_15949

/-! ### 1. Predictive Distribution Parameters and Polytopic Constraint Sets -/

section PredictiveParams

/-- Data-driven predictive gain matrix
$\hat{M} = Y_{\mathrm{f}} [W_{\mathrm{p}}^\top \ U_{\mathrm{f}}^\top]^\top{}^\dagger$. -/
def predControlGain {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ :=
  futureOutputDataBlock W * (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv

/-- Data-driven prediction error covariance matrix
$\hat{\Sigma}^{\mathrm{e}} = \frac{1}{D} Y_{\mathrm{f}}
(I - W_{\mathrm{pu}}^\dagger W_{\mathrm{pu}}) Y_{\mathrm{f}}^\top$. -/
def predControlCov {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ :=
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  ((D : ℝ)⁻¹) • (futureOutputDataBlock W * (1 - Wpu.pinv * Wpu) * (futureOutputDataBlock W)ᵀ)

/-- The empirical prediction error covariance $\hat{\Sigma}^{\mathrm{e}}$ is positive
semi-definite. -/
theorem posSemidef_predControlCov {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    (predControlCov W).PosSemidef := by
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
  have hherm : Porth.IsHermitian := Matrix.isHermitian_one.sub (Matrix.isHermitian_pinv_mul Wpu)
  have hidemp : Porth * Porth = Porth := by
    simp only [Porth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]; abel
  have hgram : (futureOutputDataBlock W * Porth) * (futureOutputDataBlock W * Porth)ᴴ =
      futureOutputDataBlock W * Porth * (futureOutputDataBlock W)ᵀ := by
    rw [Matrix.conjTranspose_mul, hherm.eq, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mul_assoc, Matrix.mul_assoc (futureOutputDataBlock W) Porth Porth, hidemp]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg D))
  rw [← hgram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Past-trajectory block columns $\hat{M}_{\mathrm{ini}}$ of $\hat{M}$. -/
def predInitGain {pTf nIni mTf : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ) :
    Matrix (Fin pTf) (Fin nIni) ℝ := Mhat.submatrix id Sum.inl

/-- Future-input block columns $\hat{M}_u$ of $\hat{M}$. -/
def predInputGain {pTf nIni mTf : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ) :
    Matrix (Fin pTf) (Fin mTf) ℝ := Mhat.submatrix id Sum.inr

/-- Concatenated Euclidean vector $[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top$. -/
def stackVec {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin n₁)) (y : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

/-- Block-column decomposition
$\hat{M} \begin{bmatrix} w_{\mathrm{ini}} \\ u_{\mathrm{f}} \end{bmatrix} =
\hat{M}_{\mathrm{ini}} w_{\mathrm{ini}} + \hat{M}_u u_{\mathrm{f}}$. -/
theorem predGain_apply_stackVec {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (wi : EuclideanSpace ℝ (Fin nIni)) (uf : EuclideanSpace ℝ (Fin mTf)) :
    Mhat.toEuclideanLin (stackVec wi uf) =
      (predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp, stackVec, predInitGain, predInputGain,
    Matrix.submatrix_apply, id_eq, Sum.elim_inl, Sum.elim_inr]

/-- Applying `predControlGain W` to `stackVec wi uf` recovers `subspacePredictor W wi uf`. -/
theorem predControlGain_apply_stackVec_eq_subspacePredictor {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini))) (uf : EuclideanSpace ℝ (Fin (m * Tf))) :
    (predControlGain W).toEuclideanLin (stackVec wi uf) = subspacePredictor W wi uf := by
  ext i
  simp only [predControlGain, subspacePredictor_def, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, WithLp.ofLp_toLp, stackVec]

/-- Polytopic half-space intersection $\{x \in \mathbb{R}^N \mid \langle a_i, x \rangle \le b_i,\
\forall i\}$. -/
def polytopicSet {N ny : ℕ} (A : Fin ny → EuclideanSpace ℝ (Fin N)) (b : Fin ny → ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ i, ⟪A i, x⟫_ℝ ≤ b i}

/-- Membership characterization for `polytopicSet`. -/
@[simp, grind =] lemma mem_polytopicSet_iff {N ny : ℕ} (A : Fin ny → EuclideanSpace ℝ (Fin N))
    (b : Fin ny → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ polytopicSet A b ↔ ∀ i, ⟪A i, x⟫_ℝ ≤ b i := Iff.rfl

/-- Every polytopic set `polytopicSet A b` is convex. -/
theorem convex_polytopicSet {N ny : ℕ} (A : Fin ny → EuclideanSpace ℝ (Fin N)) (b : Fin ny → ℝ) :
    Convex ℝ (polytopicSet A b) := by
  intro x hx y hy a b' ha hb' hab i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 : a * ⟪A i, x⟫_ℝ ≤ a * b i := mul_le_mul_of_nonneg_left (hx i) ha
  have h2 : b' * ⟪A i, y⟫_ℝ ≤ b' * b i := mul_le_mul_of_nonneg_left (hy i) hb'
  calc a * ⟪A i, x⟫_ℝ + b' * ⟪A i, y⟫_ℝ ≤ a * b i + b' * b i := add_le_add h1 h2
    _ = (a + b') * b i := (add_mul a b' (b i)).symm
    _ = b i := by rw [hab, one_mul]

end PredictiveParams

/-! ### 2. Gaussian Chance Constraints and CVaR Factor -/

section ChanceConstraints

/-- Standard normal chance-constraint tightening factor
$c(\varepsilon) = \sqrt{2}\,\mathrm{erf}^{-1}(1 - 2\varepsilon)$. -/
def normalChanceFactor (ε : ℝ) : ℝ := √2 * Real.erfInv (1 - 2 * ε)

/-- At $\varepsilon = 1/2$, the normal chance-constraint factor vanishes: $c(1/2) = 0$. -/
theorem normalChanceFactor_half : normalChanceFactor (1 / 2) = 0 := by
  simp [normalChanceFactor, Real.erfInv_zero]

/-- For $\varepsilon \in (0, 1/2]$, the normal chance-constraint factor is nonnegative. -/
theorem normalChanceFactor_nonneg {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    0 ≤ normalChanceFactor ε := by
  have hmem : 1 - 2 * ε ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have herf : 0 ≤ Real.erfInv (1 - 2 * ε) := by
    rw [← Real.erfInv_zero]
    exact Real.strictMonoOn_erfInv.monotoneOn h0 hmem (by linarith [hε.2])
  exact mul_nonneg (Real.sqrt_nonneg 2) herf

/-- Deterministic reformulation of a scalar Gaussian chance constraint: for
$X \sim \mathcal{N}(\mu, \sigma^2)$ with $\sigma \ge 0$ and $\varepsilon \in (0, 1/2]$,
$\mathrm{Pr}(X \le \beta) \ge 1 - \varepsilon$ if and only if
$\mu + c(\varepsilon)\sigma \le \beta$. -/
theorem chanceConstraint_gaussianReal_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ β ε : ℝ} (hσ : 0 ≤ σ) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hX : HasLaw X (gaussianReal μ (Real.toNNReal (σ ^ 2))) P) :
    P.real {ω | X ω ≤ β} ≥ 1 - ε ↔ μ + normalChanceFactor ε * σ ≤ β := by
  let v : NNReal := Real.toNNReal (σ ^ 2)
  have hprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hcdf : P.real {ω | X ω ≤ β} = cdf (gaussianReal μ v) β := by
    rw [hX.measureReal_eq (measurableSet_Iic (a := β))]
    change (gaussianReal μ v).real (Set.Iic β) = cdf (gaussianReal μ v) β
    rw [ProbabilityTheory.cdf_eq_real]
  rw [ge_iff_le, hcdf]
  rcases eq_or_lt_of_le hσ with rfl | hσpos
  · have hv0 : v = 0 := by simp [v]
    rw [hv0, TauCeti.Probability.cdf_gaussianReal_zero]
    simp only [mul_zero, add_zero]
    split_ifs with hμβ
    · exact iff_of_true (by linarith [hε.1]) hμβ
    · exact iff_of_false (by linarith [hε.2]) hμβ
  · have hu : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    rw [← MeasureTheory.Measure.quantile_le_iff (gaussianReal μ v) hu.1 hu.2,
      TauCeti.Probability.quantile_gaussianReal μ v hu]
    have hv_real : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
    have hsqrt : √(2 * (v : ℝ)) = √2 * σ := by
      rw [hv_real, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ]
    have harg : 2 * (1 - ε) - 1 = 1 - 2 * ε := by ring
    rw [hsqrt, harg, normalChanceFactor]; ring_nf

/-- Deterministic second-order cone reformulation of a linear chance constraint on a multivariate
Gaussian vector $Y \sim \mathcal{N}(\mu, S)$ ($S \succeq 0$):
$\mathrm{Pr}(\langle a, Y \rangle \le \beta) \ge 1 - \varepsilon$ if and only if
$\langle a, \mu \rangle + c(\varepsilon)\|a\|_S \le \beta$. -/
theorem chanceConstraint_inner_multivariateGaussian_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin N)}
    {μ a : EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    {β ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hY : HasLaw Y (multivariateGaussian μ S) P) :
    P.real {ω | ⟪a, Y ω⟫_ℝ ≤ β} ≥ 1 - ε ↔
      ⟪a, μ⟫_ℝ + normalChanceFactor ε * weightedNorm S a ≤ β := by
  have hmap : (multivariateGaussian μ S).map (fun x ↦ ⟪a, x⟫_ℝ) =
      gaussianReal ⟪a, μ⟫_ℝ (Real.toNNReal ((weightedNorm S a) ^ 2)) := by
    rw [TauCeti.Probability.map_inner_multivariateGaussian μ a hS, ← weightedSqNorm_def,
      weightedNorm_sq S hS a]
  have hinnerLaw : HasLaw (fun ω ↦ ⟪a, Y ω⟫_ℝ)
      (gaussianReal ⟪a, μ⟫_ℝ (Real.toNNReal ((weightedNorm S a) ^ 2))) P := by
    rw [← hmap]
    exact (hasLaw_map (continuous_const.inner continuous_id).aemeasurable).fun_comp hY
  exact chanceConstraint_gaussianReal_iff (weightedNorm_nonneg S a) hε hinnerLaw

/-- Conditional Value-at-Risk (CVaR) standard-deviation multiplier
$c_{\mathrm{CVaR}}(\varepsilon) =
(\sqrt{2\pi}\,\varepsilon\,\exp(\mathrm{erf}^{-1}(1 - 2\varepsilon)^2))^{-1}$. -/
def cvarChanceFactor (ε : ℝ) : ℝ :=
  (√(2 * Real.pi) * ε * Real.exp (Real.erfInv (1 - 2 * ε) ^ 2))⁻¹

/-- Positivity of `cvarChanceFactor` for $\varepsilon \in (0, 1)$. -/
theorem cvarChanceFactor_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < cvarChanceFactor ε := by
  rw [cvarChanceFactor, inv_pos]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) hε.1)
    (Real.exp_pos _)

private lemma mills_ratio_stdGaussian {z : ℝ} :
    z * (gaussianReal 0 1).real (Set.Ioi z) ≤ gaussianPDFReal 0 1 z := by
  have hpdf_eq : ∀ t : ℝ,
      gaussianPDFReal 0 1 t = (√(Real.pi * 2))⁻¹ * Real.exp (t ^ 2 * (-1 / 2)) := by
    intro t; simp [gaussianPDFReal, div_eq_inv_mul]; ring
  have hderiv : ∀ t ∈ Set.Ici z,
      HasDerivAt (fun s ↦ -gaussianPDFReal 0 1 s) (t * gaussianPDFReal 0 1 t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (-1 / 2)) (-t) t := by
      convert (hasDerivAt_pow 2 t).mul_const (-1 / 2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ -((√(Real.pi * 2))⁻¹ * Real.exp (s ^ 2 * (-1 / 2))))
        (t * ((√(Real.pi * 2))⁻¹ * Real.exp (t ^ 2 * (-1 / 2)))) t := by
      convert (((Real.hasDerivAt_exp _).comp t h1).const_mul (√(Real.pi * 2))⁻¹).neg
      · rfl
      · ring
    have hfun : (fun s ↦ -gaussianPDFReal 0 1 s) =
        (fun s ↦ -((√(Real.pi * 2))⁻¹ * Real.exp (s ^ 2 * (-1 / 2)))) := by
      ext s; rw [hpdf_eq]
    rw [hfun, hpdf_eq]
    exact h2
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi z) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint_tpdf : IntegrableOn (fun t ↦ t * gaussianPDFReal 0 1 t) (Set.Ioi z) := by
    have hsub : ∀ t : ℝ, ‖t * gaussianPDFReal 0 1 t‖ ≤
        (√(Real.pi * 2))⁻¹ * ‖t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)‖ := by
      intro t
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hpdf_eq, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos Real.pi_pos two_pos))),
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have hexp : t ^ 2 * (-1 / 2) = -(1 / 2 : ℝ) * t ^ 2 := by ring
      rw [hexp]
      exact le_of_eq (by ring)
    refine Integrable.integrableOn ?_
    exact ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.const_mul
      (√(Real.pi * 2))⁻¹).mono'
      ((measurable_id.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable)
      (Filter.Eventually.of_forall hsub)
  have htend : Filter.Tendsto (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 * (-1 / 2 : ℝ)) Filter.atTop Filter.atBot :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const_of_neg
        (by norm_num : (-1 / 2 : ℝ) < 0)
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (t ^ 2 * (-1 / 2))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa only [hpdf_eq, mul_zero, neg_zero] using (hexp.const_mul (√(Real.pi * 2))⁻¹).neg
  have hint_id : ∫ t in Set.Ioi z, t * gaussianPDFReal 0 1 t = gaussianPDFReal 0 1 z := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_tpdf htend
    linarith
  have hmeas_Ioi :
      (gaussianReal 0 1).real (Set.Ioi z) = ∫ t in Set.Ioi z, gaussianPDFReal 0 1 t := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero z,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero z]
  rw [hmeas_Ioi, ← MeasureTheory.integral_const_mul, ← hint_id]
  exact MeasureTheory.setIntegral_mono_on (hint_pdf.const_mul z) hint_tpdf measurableSet_Ioi
    fun t ht ↦ mul_le_mul_of_nonneg_right (le_of_lt ht) (gaussianPDFReal_nonneg 0 1 t)

/-- The CVaR multiplier dominates the normal chance-constraint multiplier for all
$\varepsilon \in (0, 1/2]$: $c(\varepsilon) \le c_{\mathrm{CVaR}}(\varepsilon)$. -/
theorem normalChanceFactor_le_cvarChanceFactor {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    normalChanceFactor ε ≤ cvarChanceFactor ε := by
  rcases eq_or_lt_of_le hε.2 with rfl | hlt
  · rw [normalChanceFactor_half]
    exact le_of_lt (cvarChanceFactor_pos ⟨by norm_num, by norm_num⟩)
  · have hmem : 1 - 2 * ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hε.1]⟩
    have hmem' : 1 - 2 * ε ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hmem.1], hmem.2⟩
    let z : ℝ := normalChanceFactor ε
    have herf : TauCeti.Real.erf (z / √2) = 1 - 2 * ε := by
      have hz_div : z / √2 = Real.erfInv (1 - 2 * ε) := by
        simp only [z, normalChanceFactor, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
      rw [hz_div, Real.erf_erfInv hmem']
    have htail : (gaussianReal 0 1).real (Set.Ioi z) = ε := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero z]
      simp only [sub_zero, NNReal.coe_one, mul_one, TauCeti.Real.erfc_def, herf]; ring
    have hpdf : gaussianPDFReal 0 1 z =
        (√(2 * Real.pi) * Real.exp (Real.erfInv (1 - 2 * ε) ^ 2))⁻¹ := by
      have hz_sq : 2⁻¹ * -z ^ 2 = -(Real.erfInv (1 - 2 * ε) ^ 2) := by
        simp only [z, normalChanceFactor, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, div_eq_inv_mul]
      rw [hz_sq, Real.exp_neg, mul_inv]
    have hmills : z * (gaussianReal 0 1).real (Set.Ioi z) ≤ gaussianPDFReal 0 1 z :=
      mills_ratio_stdGaussian
    rw [htail, hpdf] at hmills
    have hcvar : cvarChanceFactor ε =
        (√(2 * Real.pi) * Real.exp (Real.erfInv (1 - 2 * ε) ^ 2))⁻¹ * ε⁻¹ := by
      rw [cvarChanceFactor]
      have : √(2 * Real.pi) * ε * Real.exp (Real.erfInv (1 - 2 * ε) ^ 2) =
          (√(2 * Real.pi) * Real.exp (Real.erfInv (1 - 2 * ε) ^ 2)) * ε := by ring
      rw [this, mul_inv]
    rw [hcvar]
    exact (le_mul_inv_iff₀ hε.1).mpr hmills

end ChanceConstraints

/-! ### 3. Quadratic Gaussian Expectation Identity -/

section QuadraticExpectation

private lemma memLp_coord_multivariateGaussian {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (i : Fin N) :
    MemLp (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) 2 (multivariateGaussian μ S) :=
  (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
    (ProbabilityTheory.measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := i))

private lemma integral_coord_multivariateGaussian {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (i : Fin N) :
    ∫ x : EuclideanSpace ℝ (Fin N), x i ∂(multivariateGaussian μ S) = μ i := by
  let proj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (multivariateGaussian μ S) := by
    rw [integrable_piLp_iff]
    intro k
    exact (memLp_coord_multivariateGaussian μ hS k).integrable one_le_two
  have h1 : (∫ x : EuclideanSpace ℝ (Fin N), proj x ∂(multivariateGaussian μ S)) =
      proj (∫ x, x ∂(multivariateGaussian μ S)) :=
    proj.integral_comp_comm hint_id
  simpa only [proj, PiLp.proj_apply, ProbabilityTheory.integral_id_multivariateGaussian] using h1

private lemma integral_coord_mul_multivariateGaussian {N : ℕ} (μ : EuclideanSpace ℝ (Fin N))
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (i j : Fin N) :
    ∫ x : EuclideanSpace ℝ (Fin N), x i * x j ∂(multivariateGaussian μ S) = μ i * μ j + S i j := by
  let ν := multivariateGaussian μ S
  have hcov := ProbabilityTheory.covariance_eq_sub
    (memLp_coord_multivariateGaussian μ hS i) (memLp_coord_multivariateGaussian μ hS j)
  rw [ProbabilityTheory.covariance_eval_multivariateGaussian hS i j] at hcov
  have hmi : ν[fun x ↦ x i] = μ i := integral_coord_multivariateGaussian μ hS i
  have hmj : ν[fun x ↦ x j] = μ j := integral_coord_multivariateGaussian μ hS j
  change S i j = (∫ x, x i * x j ∂ν) - ν[fun x ↦ x i] * ν[fun x ↦ x j] at hcov
  rw [hmi, hmj] at hcov
  linarith

private lemma integrable_finset_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : ι, f i x) μ := by
  classical
  have h : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; rw [Finset.sum_insert ha]
      rw [heq]; exact (hf a).add ih
  exact h Finset.univ

private lemma integral_finset_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, (∑ i : ι, f i x) ∂μ = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  have hs : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      have heq : (fun x ↦ ∑ i ∈ insert b s, f i x) = fun x ↦ f b x + ∑ i ∈ s, f i x := by
        ext x; rw [Finset.sum_insert hb]
      rw [heq]; exact (hf b).add ih
  have h : ∀ s : Finset ι, ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; rw [Finset.sum_insert ha]
      rw [heq, MeasureTheory.integral_add (hf a) (hs s), Finset.sum_insert ha, ih]
  exact h Finset.univ

private lemma integrable_weightedSqNorm_multivariateGaussian {N : ℕ}
    (μ : EuclideanSpace ℝ (Fin N)) {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (Q : Matrix (Fin N) (Fin N) ℝ) :
    Integrable (weightedSqNorm Q) (multivariateGaussian μ S) := by
  have hexp : weightedSqNorm Q = fun x : EuclideanSpace ℝ (Fin N) ↦
      ∑ i : Fin N, ∑ j : Fin N, Q i j * (x i * x j) := by
    ext x; rw [weightedSqNorm_eq_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  refine integrable_finset_sum_univ fun i ↦ integrable_finset_sum_univ fun j ↦ ?_
  exact ((memLp_coord_multivariateGaussian μ hS i).integrable_mul
    (memLp_coord_multivariateGaussian μ hS j)).const_mul (Q i j)

/-- Quadratic expectation identity for a multivariate Gaussian vector
$X \sim \mathcal{N}(\mu, S)$ ($S \succeq 0$):
$\mathbb{E}[\|X\|_Q^2] = \|\mu\|_Q^2 + \mathrm{tr}(Q S)$. -/
theorem integral_weightedSqNorm_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {X : Ω → EuclideanSpace ℝ (Fin N)}
    {μ : EuclideanSpace ℝ (Fin N)} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ S) P) (Q : Matrix (Fin N) (Fin N) ℝ) :
    ∫ ω, weightedSqNorm Q (X ω) ∂P = weightedSqNorm Q μ + (Q * S).trace := by
  have hint := integrable_weightedSqNorm_multivariateGaussian μ hS Q
  change P[weightedSqNorm Q ∘ X] = _
  rw [hX.integral_comp hint.aestronglyMeasurable]
  have hexp : ∀ x : EuclideanSpace ℝ (Fin N),
      weightedSqNorm Q x = ∑ i : Fin N, ∑ j : Fin N, Q i j * (x i * x j) := by
    intro x; rw [weightedSqNorm_eq_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  have hint1 : ∀ i : Fin N, Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ∑ j : Fin N, Q i j * (x i * x j)) (multivariateGaussian μ S) :=
    fun i ↦ integrable_finset_sum_univ fun j ↦
      ((memLp_coord_multivariateGaussian μ hS i).integrable_mul
        (memLp_coord_multivariateGaussian μ hS j)).const_mul (Q i j)
  rw [integral_finset_sum_univ hint1]
  have hsum : (∑ i : Fin N, ∫ x : EuclideanSpace ℝ (Fin N),
      ∑ j : Fin N, Q i j * (x i * x j) ∂(multivariateGaussian μ S)) =
      ∑ i : Fin N, ∑ j : Fin N, Q i j * (μ i * μ j + S i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint2 : ∀ j : Fin N, Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        Q i j * (x i * x j)) (multivariateGaussian μ S) :=
      fun j ↦ ((memLp_coord_multivariateGaussian μ hS i).integrable_mul
        (memLp_coord_multivariateGaussian μ hS j)).const_mul (Q i j)
    rw [integral_finset_sum_univ hint2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_coord_mul_multivariateGaussian μ hS i j]
  rw [hsum, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : S j i = S i j := congrFun (congrFun hS.isHermitian.eq i) j
  rw [hsymm]; ring

end QuadraticExpectation

/-! ### 4. Feedforward Chance-Constrained Stochastic Predictive Control -/

section FeedforwardControl

/-- Affine output prediction model
$y_{\mathrm{f}} = \hat{M}_{\mathrm{ini}} w_{\mathrm{ini}} + \hat{M}_u u_{\mathrm{f}} +
e_{\mathrm{pred}}$. -/
def feedforwardOutput {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (wi : EuclideanSpace ℝ (Fin nIni)) (uf : EuclideanSpace ℝ (Fin mTf))
    (e : EuclideanSpace ℝ (Fin pTf)) : EuclideanSpace ℝ (Fin pTf) :=
  (predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf + e

private lemma hasLaw_affine_mul_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin N)} {μ : EuclideanSpace ℝ (Fin N)}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ S) P) (c : EuclideanSpace ℝ (Fin N)) :
    HasLaw (fun ω ↦ X ω + c) (multivariateGaussian (μ + c) S) P := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin = LinearMap.id := by ext x i; simp
  have haff : (multivariateGaussian μ S).map (fun x : EuclideanSpace ℝ (Fin N) ↦ x + c) =
      multivariateGaussian (μ + c) S := by
    simpa [h1] using TauCeti.Probability.map_affine_multivariateGaussian μ hS 1 c
  rw [← haff]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ x + c) :=
    continuous_id.add continuous_const
  exact (hasLaw_map hcont.aemeasurable).fun_comp hX

/-- Under $e_{\mathrm{pred}} \sim \mathcal{N}(0, \hat{\Sigma}^{\mathrm{e}})$, the feedforward
predicted output $y_{\mathrm{f}}$ is Gaussian with mean
$\hat{M}_{\mathrm{ini}} w_{\mathrm{ini}} + \hat{M}_u u_{\mathrm{f}}$ and covariance
$\hat{\Sigma}^{\mathrm{e}}$. -/
theorem hasLaw_feedforwardOutput {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pTf nIni mTf : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin nIni)) (uf : EuclideanSpace ℝ (Fin mTf))
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P) :
    HasLaw (fun ω ↦ feedforwardOutput Mhat wi uf (epred ω))
      (multivariateGaussian
        ((predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf) Spred)
      P := by
  simpa [feedforwardOutput, add_comm] using
    hasLaw_affine_mul_one hS he
      ((predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf)

/-- Expected control cost under a feedforward input sequence $u_{\mathrm{f}}$:
$\mathbb{E}[J(u_{\mathrm{f}}, y_{\mathrm{f}})] =
J(u_{\mathrm{f}}, \hat{M}_{\mathrm{ini}} w_{\mathrm{ini}} + \hat{M}_u u_{\mathrm{f}}) +
\mathrm{tr}(Q \hat{\Sigma}^{\mathrm{e}})$. -/
theorem expected_predictiveControlCost_feedforward {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf))
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P) :
    ∫ ω, predictiveControlCost ur yr R Q uf (feedforwardOutput Mhat wi uf (epred ω)) ∂P =
      predictiveControlCost ur yr R Q uf
          ((predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf) +
        (Q * Spred).trace := by
  have hprob : IsProbabilityMeasure P := he.isProbabilityMeasure
  let μy := (predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf
  have hsubLaw : HasLaw (fun ω ↦ feedforwardOutput Mhat wi uf (epred ω) - yr)
      (multivariateGaussian (μy - yr) Spred) P := by
    simpa only [sub_eq_add_neg] using
      hasLaw_affine_mul_one hS (hasLaw_feedforwardOutput Mhat hS wi uf he) (-yr)
  have hintQ : Integrable (fun ω ↦ weightedSqNorm Q (feedforwardOutput Mhat wi uf (epred ω) - yr))
      P :=
    hsubLaw.integrable_comp (integrable_weightedSqNorm_multivariateGaussian (μy - yr) hS Q)
  simp_rw [predictiveControlCost_def]
  rw [MeasureTheory.integral_add (integrable_const _) hintQ, MeasureTheory.integral_const,
    probReal_univ, one_smul, integral_weightedSqNorm_multivariateGaussian hS hsubLaw Q]
  ring

/-- Stochastic feasibility for feedforward chance-constrained predictive control. -/
def IsFeedforwardCCFeasible {Ω : Type*} [MeasurableSpace Ω] {pTf nIni mTf ny nu : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
    (Au : Fin nu → EuclideanSpace ℝ (Fin mTf)) (bu : Fin nu → ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin pTf)) (by_ : Fin ny → ℝ) (ε : ℝ)
    (epred : Ω → EuclideanSpace ℝ (Fin pTf)) (P : Measure Ω)
    (uf : EuclideanSpace ℝ (Fin mTf)) : Prop :=
  uf ∈ polytopicSet Au bu ∧
    ∀ i : Fin ny, P.real {ω | ⟪Ay i, feedforwardOutput Mhat wi uf (epred ω)⟫_ℝ ≤ by_ i} ≥ 1 - ε

/-- Global optimality for feedforward chance-constrained predictive control. -/
def IsFeedforwardCCMinimizer {Ω : Type*} [MeasurableSpace Ω] {pTf nIni mTf ny nu : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin mTf)) (bu : Fin nu → ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin pTf)) (by_ : Fin ny → ℝ) (ε : ℝ)
    (epred : Ω → EuclideanSpace ℝ (Fin pTf)) (P : Measure Ω)
    (uf : EuclideanSpace ℝ (Fin mTf)) : Prop :=
  IsFeedforwardCCFeasible Mhat wi Au bu Ay by_ ε epred P uf ∧
    ∀ uf', IsFeedforwardCCFeasible Mhat wi Au bu Ay by_ ε epred P uf' →
      ∫ ω, predictiveControlCost ur yr R Q uf (feedforwardOutput Mhat wi uf (epred ω)) ∂P ≤
        ∫ ω, predictiveControlCost ur yr R Q uf' (feedforwardOutput Mhat wi uf' (epred ω)) ∂P

/-- Deterministic QP feasibility for the feedforward chance-constrained control reformulation. -/
def IsFeedforwardDetQPFeasible {pTf nIni mTf ny nu : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (Spred : Matrix (Fin pTf) (Fin pTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
    (Au : Fin nu → EuclideanSpace ℝ (Fin mTf)) (bu : Fin nu → ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin pTf)) (by_ : Fin ny → ℝ) (ε : ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf)) : Prop :=
  uf ∈ polytopicSet Au bu ∧
    ∀ i : Fin ny,
      ⟪Ay i, (predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf⟫_ℝ +
        normalChanceFactor ε * weightedNorm Spred (Ay i) ≤ by_ i

/-- Deterministic QP objective
$J(u_{\mathrm{f}}, \hat{M}_{\mathrm{ini}} w_{\mathrm{ini}} + \hat{M}_u u_{\mathrm{f}}) +
\mathrm{tr}(Q \hat{\Sigma}^{\mathrm{e}})$. -/
def feedforwardDetQPObjective {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (Spred : Matrix (Fin pTf) (Fin pTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf)) : ℝ :=
  predictiveControlCost ur yr R Q uf
      ((predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uf) +
    (Q * Spred).trace

/-- Global optimality for the deterministic QP reformulation of feedforward stochastic
predictive control. -/
def IsFeedforwardDetQPMinimizer {pTf nIni mTf ny nu : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (Spred : Matrix (Fin pTf) (Fin pTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin mTf)) (bu : Fin nu → ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin pTf)) (by_ : Fin ny → ℝ) (ε : ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf)) : Prop :=
  IsFeedforwardDetQPFeasible Mhat Spred wi Au bu Ay by_ ε uf ∧
    ∀ uf', IsFeedforwardDetQPFeasible Mhat Spred wi Au bu Ay by_ ε uf' →
      feedforwardDetQPObjective Mhat Spred wi ur yr R Q uf ≤
        feedforwardDetQPObjective Mhat Spred wi ur yr R Q uf'

/-- Equivalence of stochastic and deterministic feasibility for feedforward chance-constrained
control when $\varepsilon \in (0, 1/2]$ and $\hat{\Sigma}^{\mathrm{e}} \succeq 0$. -/
theorem isFeedforwardCCFeasible_iff_detQP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pTf nIni mTf ny nu : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin nIni))
    (Au : Fin nu → EuclideanSpace ℝ (Fin mTf)) (bu : Fin nu → ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin pTf)) (by_ : Fin ny → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P)
    (uf : EuclideanSpace ℝ (Fin mTf)) :
    IsFeedforwardCCFeasible Mhat wi Au bu Ay by_ ε epred P uf ↔
      IsFeedforwardDetQPFeasible Mhat Spred wi Au bu Ay by_ ε uf := by
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  exact chanceConstraint_inner_multivariateGaussian_iff hS hε
    (hasLaw_feedforwardOutput Mhat hS wi uf he)

/-- Equivalence of minimizers between the feedforward chance-constrained stochastic control
problem and its deterministic QP reformulation. -/
theorem isFeedforwardCCMinimizer_iff_detQP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pTf nIni mTf ny nu : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin mTf)) (bu : Fin nu → ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin pTf)) (by_ : Fin ny → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P)
    (uf : EuclideanSpace ℝ (Fin mTf)) :
    IsFeedforwardCCMinimizer Mhat wi ur yr R Q Au bu Ay by_ ε epred P uf ↔
      IsFeedforwardDetQPMinimizer Mhat Spred wi ur yr R Q Au bu Ay by_ ε uf := by
  simp only [IsFeedforwardCCMinimizer, IsFeedforwardDetQPMinimizer,
    isFeedforwardCCFeasible_iff_detQP Mhat hS wi Au bu Ay by_ hε he,
    expected_predictiveControlCost_feedforward Mhat hS wi ur yr R Q _ he]
  rfl

/-- At $\varepsilon = 1/2$, feedforward chance-constrained stochastic predictive control with
predictor $\hat{M} = Y_{\mathrm{f}} W_{\mathrm{pu}}^\dagger$ recovers the deterministic SPC
minimizer condition `IsSPCMinimizer`. -/
theorem isFeedforwardCCMinimizer_half_iff_isSPCMinimizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p Tini Tf D ny nu : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    {Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    {epred : Ω → EuclideanSpace ℝ (Fin (p * Tf))}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P)
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) :
    IsFeedforwardCCMinimizer (predControlGain W) wi ur yr R Q Au bu Ay by_ (1 / 2) epred P uf ↔
      IsSPCMinimizer W wi ur yr R Q (polytopicSet Au bu) (polytopicSet Ay by_) uf
        (subspacePredictor W wi uf) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  rw [isFeedforwardCCMinimizer_iff_detQP (predControlGain W) hS wi ur yr R Q Au bu Ay by_ hhalf he]
  have hmean : ∀ u : EuclideanSpace ℝ (Fin (m * Tf)),
      (predInitGain (predControlGain W)).toEuclideanLin wi +
        (predInputGain (predControlGain W)).toEuclideanLin u = subspacePredictor W wi u := by
    intro u
    rw [← predGain_apply_stackVec, predControlGain_apply_stackVec_eq_subspacePredictor]
  have hfeas : ∀ u : EuclideanSpace ℝ (Fin (m * Tf)),
      IsFeedforwardDetQPFeasible (predControlGain W) Spred wi Au bu Ay by_ (1 / 2) u ↔
        IsSPCFeasible W wi (polytopicSet Au bu) (polytopicSet Ay by_) u
          (subspacePredictor W wi u) := by
    intro u
    have h0 : normalChanceFactor (1 / 2) = 0 := by simp [normalChanceFactor, Real.erfInv_zero]
    rw [IsFeedforwardDetQPFeasible, isSPCFeasible_def]
    simp only [h0, zero_mul, add_zero, hmean u, mem_polytopicSet_iff, and_true]
  rw [IsFeedforwardDetQPMinimizer, isSPCMinimizer_def]
  simp only [feedforwardDetQPObjective, hmean, hfeas]
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, fun uf' yf' ⟨hu', hy', hyEq⟩ ↦ ?_⟩
    subst hyEq; have hle := hmin uf' ⟨hu', hy', rfl⟩; linarith
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, fun uf' ⟨hu', hy'⟩ ↦ ?_⟩
    have hle := hmin uf' (subspacePredictor W wi uf') ⟨hu', hy'⟩; linarith

end FeedforwardControl

/-! ### 5. Disturbance Affine Feedback Policies and Convex Reformulation -/

section AffineFeedback

/-- Strictly block lower-triangular causality predicate on a feedback gain matrix
$K \in \mathbb{R}^{(T_{\mathrm{f}} m) \times (T_{\mathrm{f}} p)}$: $K_{i,j} = 0$ for all
$i \le j$. -/
def IsCausalFeedbackGain {m p Tf : ℕ}
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) : Prop :=
  ∀ (i j : Fin Tf), i ≤ j → ∀ (r : Fin m) (c : Fin p), K (i, r) (j, c) = 0

/-- The zero feedback gain matrix is causal. -/
theorem isCausalFeedbackGain_zero (m p Tf : ℕ) :
    IsCausalFeedbackGain (0 : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) :=
  fun _ _ _ _ _ ↦ rfl

/-- Linear subspace $\mathcal{K}$ of causal strictly block lower-triangular feedback gains. -/
def causalFeedbackSubmodule (m p Tf : ℕ) :
    Submodule ℝ (Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) where
  carrier := {K | IsCausalFeedbackGain K}
  zero_mem' := isCausalFeedbackGain_zero m p Tf
  add_mem' {K₁ K₂} h₁ h₂ i j hij r c := by
    simp [Matrix.add_apply, h₁ i j hij r c, h₂ i j hij r c]
  smul_mem' c' {K} h i j hij r c := by
    simp [Matrix.smul_apply, h i j hij r c]

/-- Membership characterization for `causalFeedbackSubmodule`. -/
@[simp, grind =] lemma mem_causalFeedbackSubmodule_iff {m p Tf : ℕ}
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) :
    K ∈ causalFeedbackSubmodule m p Tf ↔ IsCausalFeedbackGain K := Iff.rfl

/-- The set of causal feedback gain matrices $\mathcal{K}$ is convex. -/
theorem convex_causalFeedbackSubmodule (m p Tf : ℕ) :
    Convex ℝ (causalFeedbackSubmodule m p Tf :
      Set (Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ)) :=
  (causalFeedbackSubmodule m p Tf).convex

/-- Reindexing a block-indexed feedback gain $K \in \mathbb{R}^{(T_{\mathrm{f}} m) \times
(T_{\mathrm{f}} p)}$ onto flattened horizon indices $\mathrm{Fin}(m T_{\mathrm{f}}) \times
\mathrm{Fin}(p T_{\mathrm{f}})$. -/
def flattenFeedbackGain {m p Tf : ℕ}
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) :
    Matrix (Fin (m * Tf)) (Fin (p * Tf)) ℝ :=
  K.submatrix (futureInputRowEquiv m Tf).symm (futureOutputRowEquiv p Tf).symm

/-- Flattening the zero feedback gain produces the zero matrix. -/
@[simp] theorem flattenFeedbackGain_zero (m p Tf : ℕ) :
    flattenFeedbackGain (0 : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) = 0 := by
  ext i j; rfl

private def flattenFeedbackGainLinearMap (m p Tf : ℕ) :
    Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ →ₗ[ℝ]
      Matrix (Fin (m * Tf)) (Fin (p * Tf)) ℝ where
  toFun := flattenFeedbackGain
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Disturbance affine feedback input policy
$u_{\mathrm{f}}(e) = K e + \overline{u}_{\mathrm{f}}$. -/
def ufPolicy {mTf pTf : ℕ} (uBar : EuclideanSpace ℝ (Fin mTf))
    (K : Matrix (Fin mTf) (Fin pTf) ℝ) (e : EuclideanSpace ℝ (Fin pTf)) :
    EuclideanSpace ℝ (Fin mTf) :=
  K.toEuclideanLin e + uBar

/-- Closed-loop predicted output under the disturbance affine feedback policy:
$y_{\mathrm{f}}(e) = \hat{M} \begin{bmatrix} w_{\mathrm{ini}} \\ \overline{u}_{\mathrm{f}}
\end{bmatrix} + (\hat{M}_u K + I) e$. -/
def yfPolicy {pTf nIni mTf : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (wi : EuclideanSpace ℝ (Fin nIni)) (uBar : EuclideanSpace ℝ (Fin mTf))
    (K : Matrix (Fin mTf) (Fin pTf) ℝ) (e : EuclideanSpace ℝ (Fin pTf)) :
    EuclideanSpace ℝ (Fin pTf) :=
  Mhat.toEuclideanLin (stackVec wi uBar) + (predInputGain Mhat * K + 1).toEuclideanLin e

private lemma toEuclideanLin_mul_vec {L M N : ℕ}
    (A : Matrix (Fin L) (Fin M) ℝ) (B : Matrix (Fin M) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Substituting $u_{\mathrm{f}} = K e + \overline{u}_{\mathrm{f}}$ into the predictive relation
$y_{\mathrm{f}} = \hat{M}_{\mathrm{ini}} w_{\mathrm{ini}} + \hat{M}_u u_{\mathrm{f}} + e$ yields
`yfPolicy Mhat wi uBar K e`. -/
theorem yfPolicy_eq_feedforwardOutput_ufPolicy {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (wi : EuclideanSpace ℝ (Fin nIni)) (uBar : EuclideanSpace ℝ (Fin mTf))
    (K : Matrix (Fin mTf) (Fin pTf) ℝ) (e : EuclideanSpace ℝ (Fin pTf)) :
    feedforwardOutput Mhat wi (ufPolicy uBar K e) e = yfPolicy Mhat wi uBar K e := by
  have h1 : (1 : Matrix (Fin pTf) (Fin pTf) ℝ).toEuclideanLin e = e := by ext i; simp
  rw [feedforwardOutput, ufPolicy, map_add, yfPolicy, map_add Matrix.toEuclideanLin,
    LinearMap.add_apply, toEuclideanLin_mul_vec, h1, predGain_apply_stackVec]
  abel

/-- Under $e_{\mathrm{pred}} \sim \mathcal{N}(0, \hat{\Sigma}^{\mathrm{e}})$, the closed-loop
input $u_{\mathrm{f}} = K e_{\mathrm{pred}} + \overline{u}_{\mathrm{f}}$ is distributed as
$\mathcal{N}(\overline{u}_{\mathrm{f}}, K \hat{\Sigma}^{\mathrm{e}} K^\top)$. -/
theorem hasLaw_ufPolicy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mTf pTf : ℕ} {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (uBar : EuclideanSpace ℝ (Fin mTf)) (K : Matrix (Fin mTf) (Fin pTf) ℝ)
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P) :
    HasLaw (fun ω ↦ ufPolicy uBar K (epred ω))
      (multivariateGaussian uBar (K * Spred * Kᵀ)) P := by
  have haff : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin pTf)) Spred).map
      (fun e ↦ K.toEuclideanLin e + uBar) =
      multivariateGaussian uBar (K * Spred * Kᵀ) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hS K uBar]
    simp [Matrix.mul_assoc]
  rw [← haff]
  have hcont : Continuous (fun e : EuclideanSpace ℝ (Fin pTf) ↦ K.toEuclideanLin e + uBar) :=
    K.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const
  exact (hasLaw_map hcont.aemeasurable).fun_comp he

/-- Under $e_{\mathrm{pred}} \sim \mathcal{N}(0, \hat{\Sigma}^{\mathrm{e}})$, the closed-loop
output $y_{\mathrm{f}}$ is distributed as
$\mathcal{N}(\hat{M}[w_{\mathrm{ini}}^\top \ \overline{u}_{\mathrm{f}}^\top]^\top,
(\hat{M}_u K + I)\hat{\Sigma}^{\mathrm{e}}(\hat{M}_u K + I)^\top)$. -/
theorem hasLaw_yfPolicy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pTf nIni mTf : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin nIni)) (uBar : EuclideanSpace ℝ (Fin mTf))
    (K : Matrix (Fin mTf) (Fin pTf) ℝ)
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P) :
    HasLaw (fun ω ↦ yfPolicy Mhat wi uBar K (epred ω))
      (multivariateGaussian (Mhat.toEuclideanLin (stackVec wi uBar))
        ((predInputGain Mhat * K + 1) * Spred * (predInputGain Mhat * K + 1)ᵀ)) P := by
  let μy := Mhat.toEuclideanLin (stackVec wi uBar)
  let L := predInputGain Mhat * K + 1
  have haff : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin pTf)) Spred).map
      (fun e ↦ L.toEuclideanLin e + μy) = multivariateGaussian μy (L * Spred * Lᵀ) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hS L μy]; simp [Matrix.mul_assoc]
  have hfn : (fun ω ↦ yfPolicy Mhat wi uBar K (epred ω)) =
      (fun e ↦ L.toEuclideanLin e + μy) ∘ epred := by
    ext ω; simp [yfPolicy, μy, L, add_comm]
  rw [hfn, ← haff]
  have hcont : Continuous (fun e : EuclideanSpace ℝ (Fin pTf) ↦ L.toEuclideanLin e + μy) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const
  exact (hasLaw_map hcont.aemeasurable).fun_comp he

/-- Deterministic convex reformulation objective for disturbance affine feedback predictive
control:
$J(\overline{u}_{\mathrm{f}}, \hat{M}[w_{\mathrm{ini}}^\top \ \overline{u}_{\mathrm{f}}^\top]^\top)
+ \mathrm{tr}(R K \hat{\Sigma}^{\mathrm{e}} K^\top) +
\mathrm{tr}(Q (\hat{M}_u K + I)\hat{\Sigma}^{\mathrm{e}}(\hat{M}_u K + I)^\top)$. -/
def affineFeedbackReformObjective {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (Spred : Matrix (Fin pTf) (Fin pTf) ℝ)
    (uBar : EuclideanSpace ℝ (Fin mTf))
    (K : Matrix (Fin mTf) (Fin pTf) ℝ) : ℝ :=
  predictiveControlCost ur yr R Q uBar (Mhat.toEuclideanLin (stackVec wi uBar)) +
    (R * (K * Spred * Kᵀ)).trace +
    (Q * ((predInputGain Mhat * K + 1) * Spred * (predInputGain Mhat * K + 1)ᵀ)).trace

private lemma posSemidef_conj_mul_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (A * S * Aᵀ).PosSemidef := by
  have h1 : (A * S * Aᴴ).PosSemidef := hS.mul_mul_conjTranspose_same A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1

/-- Exact expected-cost identity under the disturbance affine feedback policy
$u_{\mathrm{f}} = K e_{\mathrm{pred}} + \overline{u}_{\mathrm{f}}$:
$\mathbb{E}[J(u_{\mathrm{f}}, y_{\mathrm{f}})] =
\mathrm{affineFeedbackReformObjective}(\overline{u}_{\mathrm{f}}, K)$. -/
theorem expected_predictiveControlCost_affineFeedback_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (uBar : EuclideanSpace ℝ (Fin mTf)) (K : Matrix (Fin mTf) (Fin pTf) ℝ)
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P) :
    ∫ ω, predictiveControlCost ur yr R Q (ufPolicy uBar K (epred ω))
        (yfPolicy Mhat wi uBar K (epred ω)) ∂P =
      affineFeedbackReformObjective Mhat wi ur yr R Q Spred uBar K := by
  let Su := K * Spred * Kᵀ
  let L := predInputGain Mhat * K + 1
  let Sy := L * Spred * Lᵀ
  let μy := Mhat.toEuclideanLin (stackVec wi uBar)
  have hSu : Su.PosSemidef := posSemidef_conj_mul_transpose K hS
  have hSy : Sy.PosSemidef := posSemidef_conj_mul_transpose L hS
  have huSubLaw : HasLaw (fun ω ↦ ufPolicy uBar K (epred ω) - ur)
      (multivariateGaussian (uBar - ur) Su) P := by
    simpa only [sub_eq_add_neg] using hasLaw_affine_mul_one hSu (hasLaw_ufPolicy hS uBar K he) (-ur)
  have hySubLaw : HasLaw (fun ω ↦ yfPolicy Mhat wi uBar K (epred ω) - yr)
      (multivariateGaussian (μy - yr) Sy) P := by
    simpa only [sub_eq_add_neg] using
      hasLaw_affine_mul_one hSy (hasLaw_yfPolicy Mhat hS wi uBar K he) (-yr)
  have hintR : Integrable (fun ω ↦ weightedSqNorm R (ufPolicy uBar K (epred ω) - ur)) P :=
    huSubLaw.integrable_comp (integrable_weightedSqNorm_multivariateGaussian (uBar - ur) hSu R)
  have hintQ : Integrable (fun ω ↦ weightedSqNorm Q (yfPolicy Mhat wi uBar K (epred ω) - yr)) P :=
    hySubLaw.integrable_comp (integrable_weightedSqNorm_multivariateGaussian (μy - yr) hSy Q)
  simp_rw [predictiveControlCost_def]
  rw [MeasureTheory.integral_add hintR hintQ,
    integral_weightedSqNorm_multivariateGaussian hSu huSubLaw R,
    integral_weightedSqNorm_multivariateGaussian hSy hySubLaw Q,
    affineFeedbackReformObjective, predictiveControlCost_def]
  dsimp only [Su, Sy, L, μy]
  ring

private lemma weightedNorm_conj_mul_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) :
    weightedNorm (A * S * Aᵀ) a = weightedNorm S (Aᵀ.toEuclideanLin a) := by
  rw [weightedNorm_def, weightedNorm_def]
  congr 1
  have hadj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [weightedSqNorm_def, weightedSqNorm_def, toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
    ← LinearMap.adjoint_inner_left, hadj]

/-- Deterministic second-order cone reformulation of the closed-loop output and input chance
constraints under the disturbance affine feedback policy. -/
theorem affineFeedbackChanceConstraints_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {pTf nIni mTf ny nu : ℕ} (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    {Spred : Matrix (Fin pTf) (Fin pTf) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin nIni)) (uBar : EuclideanSpace ℝ (Fin mTf))
    (K : Matrix (Fin mTf) (Fin pTf) ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin pTf)) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin mTf)) (bu : Fin nu → ℝ)
    {εy εu : ℝ} (hεy : εy ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hεu : εu ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {epred : Ω → EuclideanSpace ℝ (Fin pTf)}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P) :
    ((∀ i : Fin ny, P.real {ω | ⟪Ay i, yfPolicy Mhat wi uBar K (epred ω)⟫_ℝ ≤ by_ i} ≥ 1 - εy) ∧
      (∀ j : Fin nu, P.real {ω | ⟪Au j, ufPolicy uBar K (epred ω)⟫_ℝ ≤ bu j} ≥ 1 - εu)) ↔
      ((∀ i : Fin ny, normalChanceFactor εy *
          weightedNorm Spred ((predInputGain Mhat * K + 1)ᵀ.toEuclideanLin (Ay i)) ≤
        by_ i - ⟪Ay i, Mhat.toEuclideanLin (stackVec wi uBar)⟫_ℝ) ∧
       (∀ j : Fin nu, normalChanceFactor εu * weightedNorm Spred (Kᵀ.toEuclideanLin (Au j)) ≤
        bu j - ⟪Au j, uBar⟫_ℝ)) := by
  let L := predInputGain Mhat * K + 1
  have hSy : (L * Spred * Lᵀ).PosSemidef := posSemidef_conj_mul_transpose L hS
  have hSu : (K * Spred * Kᵀ).PosSemidef := posSemidef_conj_mul_transpose K hS
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [chanceConstraint_inner_multivariateGaussian_iff hSy hεy
        (hasLaw_yfPolicy Mhat hS wi uBar K he),
      weightedNorm_conj_mul_transpose L Spred (Ay i)]
    exact le_sub_iff_add_le'.symm
  · rw [chanceConstraint_inner_multivariateGaussian_iff hSu hεu (hasLaw_ufPolicy hS uBar K he),
      weightedNorm_conj_mul_transpose K Spred (Au j)]
    exact le_sub_iff_add_le'.symm

/-- Stochastic feasibility for chance-constrained predictive control with disturbance affine
feedback policies. -/
def IsAffineFeedbackCCFeasible {Ω : Type*} [MeasurableSpace Ω] {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    (εy εu : ℝ) (epred : Ω → EuclideanSpace ℝ (Fin (p * Tf))) (P : Measure Ω)
    (uBar : EuclideanSpace ℝ (Fin (m * Tf)))
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) : Prop :=
  IsCausalFeedbackGain K ∧
    (∀ i : Fin ny, P.real {ω |
      ⟪Ay i, yfPolicy Mhat wi uBar (flattenFeedbackGain K) (epred ω)⟫_ℝ ≤ by_ i} ≥ 1 - εy) ∧
    (∀ j : Fin nu, P.real {ω |
      ⟪Au j, ufPolicy uBar (flattenFeedbackGain K) (epred ω)⟫_ℝ ≤ bu j} ≥ 1 - εu)

/-- Global optimality for chance-constrained predictive control with disturbance affine
feedback policies. -/
def IsAffineFeedbackCCMinimizer {Ω : Type*} [MeasurableSpace Ω] {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    (εy εu : ℝ) (epred : Ω → EuclideanSpace ℝ (Fin (p * Tf))) (P : Measure Ω)
    (uBar : EuclideanSpace ℝ (Fin (m * Tf)))
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) : Prop :=
  IsAffineFeedbackCCFeasible Mhat wi Ay by_ Au bu εy εu epred P uBar K ∧
    ∀ uBar' K', IsAffineFeedbackCCFeasible Mhat wi Ay by_ Au bu εy εu epred P uBar' K' →
      ∫ ω, predictiveControlCost ur yr R Q
          (ufPolicy uBar (flattenFeedbackGain K) (epred ω))
          (yfPolicy Mhat wi uBar (flattenFeedbackGain K) (epred ω)) ∂P ≤
        ∫ ω, predictiveControlCost ur yr R Q
          (ufPolicy uBar' (flattenFeedbackGain K') (epred ω))
          (yfPolicy Mhat wi uBar' (flattenFeedbackGain K') (epred ω)) ∂P

/-- Feasible set of the deterministic second-order cone reformulation in
$(\overline{u}_{\mathrm{f}}, K)$. -/
def affineFeedbackReformFeasible {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    (Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    (εy εu : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m * Tf)) × Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) :=
  {z | IsCausalFeedbackGain z.2 ∧
    (∀ i : Fin ny, normalChanceFactor εy *
        weightedNorm Spred ((predInputGain Mhat * flattenFeedbackGain z.2 + 1)ᵀ.toEuclideanLin
          (Ay i)) ≤
      by_ i - ⟪Ay i, Mhat.toEuclideanLin (stackVec wi z.1)⟫_ℝ) ∧
    (∀ j : Fin nu, normalChanceFactor εu *
        weightedNorm Spred ((flattenFeedbackGain z.2)ᵀ.toEuclideanLin (Au j)) ≤
      bu j - ⟪Au j, z.1⟫_ℝ)}

/-- Feasibility predicate for the deterministic convex reformulation. -/
def IsConvexReformFeasible {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    (Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    (εy εu : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m * Tf)))
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) : Prop :=
  (uBar, K) ∈ affineFeedbackReformFeasible Mhat Spred wi Ay by_ Au bu εy εu

/-- Global optimality predicate for the deterministic convex reformulation. -/
def IsConvexReformMinimizer {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    (Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    (εy εu : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m * Tf)))
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) : Prop :=
  IsConvexReformFeasible Mhat Spred wi Ay by_ Au bu εy εu uBar K ∧
    ∀ uBar' K', IsConvexReformFeasible Mhat Spred wi Ay by_ Au bu εy εu uBar' K' →
      affineFeedbackReformObjective Mhat wi ur yr R Q Spred uBar (flattenFeedbackGain K) ≤
        affineFeedbackReformObjective Mhat wi ur yr R Q Spred uBar' (flattenFeedbackGain K')

/-- Equivalence of stochastic and deterministic feasibility for disturbance affine feedback
control when $\varepsilon_y, \varepsilon_u \in (0, 1/2]$ and
$\hat{\Sigma}^{\mathrm{e}} \succeq 0$. -/
theorem isAffineFeedbackCCFeasible_iff_isConvexReformFeasible {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    {Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    {εy εu : ℝ} (hεy : εy ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hεu : εu ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {epred : Ω → EuclideanSpace ℝ (Fin (p * Tf))}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P)
    (uBar : EuclideanSpace ℝ (Fin (m * Tf)))
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) :
    IsAffineFeedbackCCFeasible Mhat wi Ay by_ Au bu εy εu epred P uBar K ↔
      IsConvexReformFeasible Mhat Spred wi Ay by_ Au bu εy εu uBar K :=
  and_congr_right fun _ ↦ affineFeedbackChanceConstraints_iff Mhat hS wi uBar
    (flattenFeedbackGain K) Ay by_ Au bu hεy hεu he

/-- Equivalence of minimizers between the chance-constrained predictive control problem with
disturbance affine feedback policies and its deterministic convex reformulation. -/
theorem isAffineFeedbackCCMinimizer_iff_isConvexReformMinimizer {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    {Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    {εy εu : ℝ} (hεy : εy ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hεu : εu ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {epred : Ω → EuclideanSpace ℝ (Fin (p * Tf))}
    (he : HasLaw epred (multivariateGaussian 0 Spred) P)
    (uBar : EuclideanSpace ℝ (Fin (m * Tf)))
    (K : Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ) :
    IsAffineFeedbackCCMinimizer Mhat wi ur yr R Q Ay by_ Au bu εy εu epred P uBar K ↔
      IsConvexReformMinimizer Mhat Spred wi ur yr R Q Ay by_ Au bu εy εu uBar K := by
  simp only [IsAffineFeedbackCCMinimizer, IsConvexReformMinimizer,
    isAffineFeedbackCCFeasible_iff_isConvexReformFeasible Mhat hS wi Ay by_ Au bu hεy hεu he,
    expected_predictiveControlCost_affineFeedback_eq Mhat hS wi ur yr R Q _ _ he]

private lemma stackVec_convex_comb {n₁ n₂ : ℕ}
    (wi : EuclideanSpace ℝ (Fin n₁)) (u₁ u₂ : EuclideanSpace ℝ (Fin n₂))
    {a b : ℝ} (hab : a + b = 1) :
    stackVec wi (a • u₁ + b • u₂) = a • stackVec wi u₁ + b • stackVec wi u₂ := by
  ext (i | j)
  · simp only [stackVec, WithLp.ofLp_toLp, Sum.elim_inl, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc wi i = (a + b) * wi i := by rw [hab, one_mul]
      _ = a * wi i + b * wi i := add_mul a b (wi i)
  · simp [stackVec]

/-- Joint convexity of the reformulated objective in $(\overline{u}_{\mathrm{f}}, K)$ when
$R \succeq 0$, $Q \succeq 0$, and $\hat{\Sigma}^{\mathrm{e}} \succeq 0$. -/
theorem convexOn_affineFeedbackReformObjective {m p Tini Tf : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (hR : R.PosSemidef)
    (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ) (hQ : Q.PosSemidef)
    (Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ) (hS : Spred.PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin (m * Tf)) ×
          Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ ↦
        affineFeedbackReformObjective Mhat wi ur yr R Q Spred z.1 (flattenFeedbackGain z.2)) := by
  have h1 : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin (m * Tf)) ×
          Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ ↦
        predictiveControlCost ur yr R Q z.1 (Mhat.toEuclideanLin (stackVec wi z.1))) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hmean : Mhat.toEuclideanLin (stackVec wi (a • z₁.1 + b • z₂.1)) =
        a • Mhat.toEuclideanLin (stackVec wi z₁.1) +
          b • Mhat.toEuclideanLin (stackVec wi z₂.1) := by
      rw [stackVec_convex_comb wi z₁.1 z₂.1 hab, map_add, map_smul, map_smul]
    dsimp only [Prod.smul_fst, Prod.fst_add]
    rw [hmean]
    exact (convexOn_predictiveControlCost ur yr R hR Q hQ).2
      (Set.mem_univ (z₁.1, Mhat.toEuclideanLin (stackVec wi z₁.1)))
      (Set.mem_univ (z₂.1, Mhat.toEuclideanLin (stackVec wi z₂.1))) ha hb hab
  let Lflat := (flattenFeedbackGainLinearMap m p Tf).comp
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin (m * Tf)))
      (Matrix (Fin Tf × Fin m) (Fin Tf × Fin p) ℝ))
  have h2 := (convexOn_trace_mul_transpose_mul R hR Spred hS).comp_linearMap Lflat
  have h3 := (convexOn_trace_mul_add_one_transpose_mul Q hQ Spred hS
    (predInputGain Mhat)).comp_linearMap Lflat
  have hsum := (h1.add h2).add h3
  convert hsum using 2 with z
  simp only [affineFeedbackReformObjective, Function.comp_apply, Pi.add_apply]
  change _ = predictiveControlCost ur yr R Q z.1 (Mhat.toEuclideanLin (stackVec wi z.1)) +
    (R * flattenFeedbackGain z.2 * Spred * (flattenFeedbackGain z.2)ᵀ).trace +
    (Q * (predInputGain Mhat * flattenFeedbackGain z.2 + 1) * Spred *
      (predInputGain Mhat * flattenFeedbackGain z.2 + 1)ᵀ).trace
  simp only [Matrix.mul_assoc]

/-- Joint convexity of the feasible set `affineFeedbackReformFeasible` in
$(\overline{u}_{\mathrm{f}}, K)$ when $\varepsilon_y, \varepsilon_u \in (0, 1/2]$ and
$\hat{\Sigma}^{\mathrm{e}} \succeq 0$. -/
theorem convex_affineFeedbackReformFeasible {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    {Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ} (hS : Spred.PosSemidef)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    {εy εu : ℝ} (hεy : εy ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hεu : εu ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Convex ℝ (affineFeedbackReformFeasible Mhat Spred wi Ay by_ Au bu εy εu) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases hz₁ with ⟨hc₁, hy₁, hu₁⟩
  rcases hz₂ with ⟨hc₂, hy₂, hu₂⟩
  refine ⟨(convex_causalFeedbackSubmodule m p Tf) hc₁ hc₂ ha hb hab, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hflat : flattenFeedbackGain (a • z₁.2 + b • z₂.2) =
        a • flattenFeedbackGain z₁.2 + b • flattenFeedbackGain z₂.2 := rfl
    have haffine :
        (predInputGain Mhat * flattenFeedbackGain (a • z₁.2 + b • z₂.2) + 1)ᵀ.toEuclideanLin
          (Ay i) =
        a • (predInputGain Mhat * flattenFeedbackGain z₁.2 + 1)ᵀ.toEuclideanLin (Ay i) +
          b • (predInputGain Mhat * flattenFeedbackGain z₂.2 + 1)ᵀ.toEuclideanLin (Ay i) := by
      have h1 : (1 : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ) = a • 1 + b • 1 := by
        rw [← add_smul, hab, one_smul]
      rw [hflat, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      conv_lhs => rw [h1]
      have hmat : a • (predInputGain Mhat * flattenFeedbackGain z₁.2) +
            b • (predInputGain Mhat * flattenFeedbackGain z₂.2) + (a • 1 + b • 1) =
          a • (predInputGain Mhat * flattenFeedbackGain z₁.2 + 1) +
            b • (predInputGain Mhat * flattenFeedbackGain z₂.2 + 1) := by
        rw [smul_add, smul_add]; abel
      rw [hmat, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
        map_smul Matrix.toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply]
    have hnorm := (convexOn_weightedNorm Spred hS).2
      (Set.mem_univ ((predInputGain Mhat * flattenFeedbackGain z₁.2 + 1)ᵀ.toEuclideanLin (Ay i)))
      (Set.mem_univ ((predInputGain Mhat * flattenFeedbackGain z₂.2 + 1)ᵀ.toEuclideanLin (Ay i)))
      ha hb hab
    dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add]
    rw [haffine]
    have hmean : ⟪Ay i, Mhat.toEuclideanLin (stackVec wi (a • z₁.1 + b • z₂.1))⟫_ℝ =
        a * ⟪Ay i, Mhat.toEuclideanLin (stackVec wi z₁.1)⟫_ℝ +
          b * ⟪Ay i, Mhat.toEuclideanLin (stackVec wi z₂.1)⟫_ℝ := by
      rw [stackVec_convex_comb wi z₁.1 z₂.1 hab, map_add, map_smul, map_smul,
        inner_add_right, inner_smul_right, inner_smul_right]
    rw [hmean]
    have hbound1 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mp (hy₁ i)) ha
    have hbound2 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mp (hy₂ i)) hb
    have hwn := mul_le_mul_of_nonneg_left hnorm (normalChanceFactor_nonneg hεy)
    simp only [smul_eq_mul] at hwn
    have hcomb : a * by_ i + b * by_ i = by_ i := by rw [← add_mul, hab, one_mul]
    rw [le_sub_iff_add_le']
    nlinarith
  · have hflat : (flattenFeedbackGain (a • z₁.2 + b • z₂.2))ᵀ.toEuclideanLin (Au j) =
        a • (flattenFeedbackGain z₁.2)ᵀ.toEuclideanLin (Au j) +
          b • (flattenFeedbackGain z₂.2)ᵀ.toEuclideanLin (Au j) := by
      have h1 : flattenFeedbackGain (a • z₁.2) = a • flattenFeedbackGain z₁.2 := rfl
      have h2 : flattenFeedbackGain (b • z₂.2) = b • flattenFeedbackGain z₂.2 := rfl
      change (flattenFeedbackGain (a • z₁.2) + flattenFeedbackGain (b • z₂.2))ᵀ.toEuclideanLin
        (Au j) = _
      rw [h1, h2, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
        map_smul Matrix.toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply]
    have hnorm := (convexOn_weightedNorm Spred hS).2
      (Set.mem_univ ((flattenFeedbackGain z₁.2)ᵀ.toEuclideanLin (Au j)))
      (Set.mem_univ ((flattenFeedbackGain z₂.2)ᵀ.toEuclideanLin (Au j))) ha hb hab
    dsimp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add]
    rw [hflat, inner_add_right, inner_smul_right, inner_smul_right]
    have hbound1 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mp (hu₁ j)) ha
    have hbound2 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mp (hu₂ j)) hb
    have hwn := mul_le_mul_of_nonneg_left hnorm (normalChanceFactor_nonneg hεu)
    simp only [smul_eq_mul] at hwn
    have hcomb : a * bu j + b * bu j = bu j := by rw [← add_mul, hab, one_mul]
    rw [le_sub_iff_add_le']
    nlinarith

/-- Setting the feedback gain $K = 0$ in `affineFeedbackReformObjective` recovers the
deterministic feedforward objective `feedforwardDetQPObjective`. -/
theorem affineFeedbackReformObjective_zero_gain {pTf nIni mTf : ℕ}
    (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
    (wi : EuclideanSpace ℝ (Fin nIni))
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (Spred : Matrix (Fin pTf) (Fin pTf) ℝ)
    (uBar : EuclideanSpace ℝ (Fin mTf)) :
    affineFeedbackReformObjective Mhat wi ur yr R Q Spred uBar 0 =
      feedforwardDetQPObjective Mhat Spred wi ur yr R Q uBar := by
  simp [affineFeedbackReformObjective, feedforwardDetQPObjective, predGain_apply_stackVec]

/-- Setting $K = 0$ in `IsConvexReformFeasible` recovers the deterministic feedforward
chance-constrained feasibility condition together with input chance constraints. -/
theorem isConvexReformFeasible_zero_gain_iff {m p Tini Tf ny nu : ℕ}
    (Mhat : Matrix (Fin (p * Tf)) (Fin ((m + p) * Tini) ⊕ Fin (m * Tf)) ℝ)
    (Spred : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Ay : Fin ny → EuclideanSpace ℝ (Fin (p * Tf))) (by_ : Fin ny → ℝ)
    (Au : Fin nu → EuclideanSpace ℝ (Fin (m * Tf))) (bu : Fin nu → ℝ)
    (εy εu : ℝ) (uBar : EuclideanSpace ℝ (Fin (m * Tf))) :
    IsConvexReformFeasible Mhat Spred wi Ay by_ Au bu εy εu uBar 0 ↔
      (∀ i : Fin ny,
        ⟪Ay i, (predInitGain Mhat).toEuclideanLin wi + (predInputGain Mhat).toEuclideanLin uBar⟫_ℝ +
          normalChanceFactor εy * weightedNorm Spred (Ay i) ≤ by_ i) ∧
      (∀ j : Fin nu, ⟪Au j, uBar⟫_ℝ ≤ bu j) := by
  have h1 : (1 : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ).toEuclideanLin = LinearMap.id := by
    ext x i; simp
  simp only [IsConvexReformFeasible, affineFeedbackReformFeasible, Set.mem_ofPred_eq,
    isCausalFeedbackGain_zero, true_and, flattenFeedbackGain_zero, Matrix.mul_zero, zero_add,
    Matrix.transpose_one, h1, LinearMap.id_coe, id_eq, Matrix.transpose_zero,
    map_zero, LinearMap.zero_apply, weightedNorm_zero_right, mul_zero,
    le_sub_iff_add_le', add_zero, predGain_apply_stackVec]

end AffineFeedback

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-zero strictly block lower-triangular causal feedback gain for
$T_{\mathrm{f}} = 2$, $m = 1$, $p = 1$, with $(1,0)$-block entry $-1/2$. -/
def benchmarkCausalGain : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  Matrix.of fun (i, _) (j, _) ↦ if j < i then -(1 / 2 : ℝ) else 0

/-- The benchmark causal feedback gain is nonzero. -/
theorem benchmarkCausalGain_ne_zero : benchmarkCausalGain ≠ 0 := by
  intro h
  have h0 : benchmarkCausalGain (1, 0) (0, 0) = (0 : Matrix _ _ ℝ) (1, 0) (0, 0) :=
    congrFun (congrFun h (1, 0)) (0, 0)
  simp [benchmarkCausalGain] at h0

/-- The benchmark causal feedback gain belongs to `causalFeedbackSubmodule 1 1 2`. -/
theorem benchmarkCausalGain_mem_submodule :
    benchmarkCausalGain ∈ causalFeedbackSubmodule 1 1 2 := by
  intro i j hij _ _
  have hnlt : ¬ j < i := not_lt.mpr hij
  simp [benchmarkCausalGain, hnlt]

/-- Non-degenerate covariance matrix $\hat{\Sigma}^{\mathrm{e}} = \frac{1}{10} I_2$ for the
$T_{\mathrm{f}} = 2, p = 1$ benchmark. -/
def benchmarkReformCov : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ := (1 / 10 : ℝ) • 1

/-- The benchmark prediction error covariance is positive semi-definite. -/
theorem benchmarkReformCov_posSemidef : benchmarkReformCov.PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num)

private lemma normalChanceFactor_quarter_le_two : normalChanceFactor (1 / 4) ≤ 2 := by
  have hε : (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hle := normalChanceFactor_le_cvarChanceFactor hε
  have hcvar : cvarChanceFactor (1 / 4) ≤ 2 := by
    rw [cvarChanceFactor]
    have hpi : (2 : ℝ) ≤ √(2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.two_le_pi]
    have hexp : (1 : ℝ) ≤ Real.exp (Real.erfInv (1 - 2 * (1 / 4 : ℝ)) ^ 2) :=
      Real.one_le_exp (sq_nonneg _)
    have h1 : (1 / 2 : ℝ) ≤ √(2 * Real.pi) * (1 / 4 : ℝ) := by linarith
    have hprod : (1 / 2 : ℝ) ≤
        √(2 * Real.pi) * (1 / 4 : ℝ) * Real.exp (Real.erfInv (1 - 2 * (1 / 4 : ℝ)) ^ 2) :=
      le_trans h1 (le_mul_of_one_le_right (by positivity) hexp)
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hprod)
  linarith

private lemma futureInputRowEquiv_symm_zero :
    (futureInputRowEquiv 1 2).symm 0 = (0, 0) := (Equiv.symm_apply_eq _).mpr rfl

private lemma futureInputRowEquiv_symm_one :
    (futureInputRowEquiv 1 2).symm 1 = (1, 0) := (Equiv.symm_apply_eq _).mpr rfl

private lemma futureOutputRowEquiv_symm_zero :
    (futureOutputRowEquiv 1 2).symm 0 = (0, 0) := (Equiv.symm_apply_eq _).mpr rfl

private lemma futureOutputRowEquiv_symm_one :
    (futureOutputRowEquiv 1 2).symm 1 = (1, 0) := (Equiv.symm_apply_eq _).mpr rfl

/-- Concrete non-vacuity witness showing that `(0, benchmarkCausalGain)` is feasible in
`affineFeedbackReformFeasible` for $T_{\mathrm{f}} = 2, m = 1, p = 1, T_{\mathrm{ini}} = 1$ with
$\varepsilon_y = \varepsilon_u = 1/4$. -/
theorem benchmarkCausal_mem_affineFeedbackReformFeasible :
    ((0 : EuclideanSpace ℝ (Fin (1 * 2))), benchmarkCausalGain) ∈
      affineFeedbackReformFeasible
        (0 : Matrix (Fin (1 * 2)) (Fin ((1 + 1) * 1) ⊕ Fin (1 * 2)) ℝ)
        benchmarkReformCov
        (0 : EuclideanSpace ℝ (Fin ((1 + 1) * 1)))
        (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ))
        (fun _ : Fin 1 ↦ (2 : ℝ))
        (fun _ : Fin 1 ↦ EuclideanSpace.single 1 (1 : ℝ))
        (fun _ : Fin 1 ↦ (2 : ℝ))
        (1 / 4) (1 / 4) := by
  have hε : (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hcf_nonneg : 0 ≤ normalChanceFactor (1 / 4) := normalChanceFactor_nonneg hε
  have hcf_le : normalChanceFactor (1 / 4) ≤ 2 := normalChanceFactor_quarter_le_two
  refine ⟨benchmarkCausalGain_mem_submodule, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hwn : weightedNorm benchmarkReformCov
        ((predInputGain (0 : Matrix (Fin (1 * 2)) (Fin ((1 + 1) * 1) ⊕ Fin (1 * 2)) ℝ) *
          flattenFeedbackGain benchmarkCausalGain + 1)ᵀ.toEuclideanLin
          (EuclideanSpace.single 0 (1 : ℝ))) ≤ 1 := by
      rw [weightedNorm_def, weightedSqNorm_eq_dotProduct]
      have hdot : (((predInputGain
            (0 : Matrix (Fin (1 * 2)) (Fin ((1 + 1) * 1) ⊕ Fin (1 * 2)) ℝ) *
            flattenFeedbackGain benchmarkCausalGain + 1)ᵀ.toEuclideanLin
            (EuclideanSpace.single 0 (1 : ℝ))).ofLp) ⬝ᵥ
          (benchmarkReformCov *ᵥ ((predInputGain
            (0 : Matrix (Fin (1 * 2)) (Fin ((1 + 1) * 1) ⊕ Fin (1 * 2)) ℝ) *
            flattenFeedbackGain benchmarkCausalGain + 1)ᵀ.toEuclideanLin
            (EuclideanSpace.single 0 (1 : ℝ))).ofLp) = 1 / 10 := by
        simp [predInputGain, benchmarkReformCov, dotProduct, Matrix.mulVec]
      rw [hdot]; exact Real.sqrt_le_one.mpr (by norm_num)
    simp only [map_zero, LinearMap.zero_apply, inner_zero_right, sub_zero]
    nlinarith [weightedNorm_nonneg benchmarkReformCov
      ((predInputGain (0 : Matrix (Fin (1 * 2)) (Fin ((1 + 1) * 1) ⊕ Fin (1 * 2)) ℝ) *
        flattenFeedbackGain benchmarkCausalGain + 1)ᵀ.toEuclideanLin
        (EuclideanSpace.single 0 (1 : ℝ)))]
  · have hwn : weightedNorm benchmarkReformCov
        ((flattenFeedbackGain benchmarkCausalGain)ᵀ.toEuclideanLin
          (EuclideanSpace.single 1 (1 : ℝ))) ≤ 1 := by
      rw [weightedNorm_def, weightedSqNorm_eq_dotProduct]
      have hv : ∀ k : Fin (1 * 2),
          (((flattenFeedbackGain benchmarkCausalGain)ᵀ.toEuclideanLin
            (EuclideanSpace.single 1 (1 : ℝ))).ofLp) k =
          if k = 0 then -(1 / 2 : ℝ) else 0 := by
        intro k
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        fin_cases k
        · change (((flattenFeedbackGain benchmarkCausalGain)ᵀ *ᵥ
              (EuclideanSpace.single 1 (1 : ℝ)).ofLp) 0) = if (0 : Fin (1 * 2)) = 0 then _ else _
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.univ_unique,
            Finset.sum_singleton, Fin.default_eq_zero, Fin.succ_zero_eq_one,
            Matrix.transpose_apply, flattenFeedbackGain, Matrix.submatrix_apply,
            futureInputRowEquiv_symm_zero, futureInputRowEquiv_symm_one,
            futureOutputRowEquiv_symm_zero, benchmarkCausalGain, Matrix.of_apply]
          norm_num
        · change (((flattenFeedbackGain benchmarkCausalGain)ᵀ *ᵥ
              (EuclideanSpace.single 1 (1 : ℝ)).ofLp) 1) = if (1 : Fin (1 * 2)) = 0 then _ else _
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.univ_unique,
            Finset.sum_singleton, Fin.default_eq_zero, Fin.succ_zero_eq_one,
            Matrix.transpose_apply, flattenFeedbackGain, Matrix.submatrix_apply,
            futureInputRowEquiv_symm_zero, futureInputRowEquiv_symm_one,
            futureOutputRowEquiv_symm_one, benchmarkCausalGain, Matrix.of_apply]
          norm_num
      have hdot : (((flattenFeedbackGain benchmarkCausalGain)ᵀ.toEuclideanLin
            (EuclideanSpace.single 1 (1 : ℝ))).ofLp) ⬝ᵥ
          (benchmarkReformCov *ᵥ ((flattenFeedbackGain benchmarkCausalGain)ᵀ.toEuclideanLin
            (EuclideanSpace.single 1 (1 : ℝ))).ofLp) = 1 / 40 := by
        simp only [dotProduct, Matrix.mulVec, hv, benchmarkReformCov, Fin.sum_univ_succ,
          Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Fin.succ_zero_eq_one,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        norm_num
      rw [hdot]; exact Real.sqrt_le_one.mpr (by norm_num)
    simp only [inner_zero_right, sub_zero]
    nlinarith [weightedNorm_nonneg benchmarkReformCov
      ((flattenFeedbackGain benchmarkCausalGain)ᵀ.toEuclideanLin
        (EuclideanSpace.single 1 (1 : ℝ)))]

/-- Strict positivity of `affineFeedbackReformObjective` at the concrete non-degenerate
benchmark policy `(0, benchmarkCausalGain)`. -/
theorem benchmarkCausal_affineFeedbackReformObjective_pos :
    0 < affineFeedbackReformObjective
      (0 : Matrix (Fin (1 * 2)) (Fin ((1 + 1) * 1) ⊕ Fin (1 * 2)) ℝ)
      (0 : EuclideanSpace ℝ (Fin ((1 + 1) * 1)))
      (0 : EuclideanSpace ℝ (Fin (1 * 2)))
      (0 : EuclideanSpace ℝ (Fin (1 * 2)))
      (1 : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ)
      (1 : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ)
      benchmarkReformCov
      (0 : EuclideanSpace ℝ (Fin (1 * 2)))
      (flattenFeedbackGain benchmarkCausalGain) := by
  have hpred0 :
      predInputGain (0 : Matrix (Fin (1 * 2)) (Fin ((1 + 1) * 1) ⊕ Fin (1 * 2)) ℝ) = 0 := by
    ext i j; rfl
  rw [affineFeedbackReformObjective, predictiveControlCost_def, hpred0]
  simp only [sub_zero, map_zero, LinearMap.zero_apply, weightedSqNorm_zero_right, zero_add,
    Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one]
  have htr1 : 0 ≤ (flattenFeedbackGain benchmarkCausalGain * benchmarkReformCov *
      (flattenFeedbackGain benchmarkCausalGain)ᵀ).trace := by
    simpa only [Matrix.one_mul] using
      trace_mul_transpose_mul_nonneg (1 : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ)
        Matrix.PosSemidef.one benchmarkReformCov benchmarkReformCov_posSemidef
        (flattenFeedbackGain benchmarkCausalGain)
  have htr2 : 0 < benchmarkReformCov.trace := by
    simp [benchmarkReformCov, Matrix.trace]
  linarith

end Witnesses

end Papers.arxiv_2607_15949
