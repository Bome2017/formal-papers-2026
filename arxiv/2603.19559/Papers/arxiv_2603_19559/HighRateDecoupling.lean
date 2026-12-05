module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2603_19559.CellMomentBounds
public import Papers.arxiv_2603_19559.CompandingQuantizer
public import Papers.arxiv_2603_19559.MixedCellLimits
public import Papers.arxiv_2603_19559.ScalarHighRate
public import Papers.arxiv_2603_19559.TailAndMixedLimits
public import Papers.arxiv_2603_19559.VarianceDecomposition

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# High-Rate Two-Scalar Decoupling and Companding Achievability

This module formalizes the high-rate decoupling of matrix multiplication mean squared error
(`matMulMSE`) into two weighted scalar quantization criteria (`weightedDistortion`) under the
pair-i.i.d. model (`IsPairIIDModel`) and high-rate regularity (`IsHighRateRegularJointDensity`,
`IsCompandingRegularPair`) from `arXiv:2603.19559v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19559».IsHighRateRegularJointDensity`: joint-density smoothness, strict
  positivity and continuity of marginals and conditional second moments, and `(f w)^{1/3}`
  integrability (`\label{as:regularity}`).
- `Papers.«arxiv-2603.19559».IsCompandingRegularPair`: companding point-density, tail-regularity,
  and mixed/first-moment tail-integrability hypotheses for a pair `(lamX, lamY)`.
- `Papers.«arxiv-2603.19559».integrable_weighted_marginals_of_hasLaw`: finite `(4 + ε)` moments
  yield finite `f_X w_X`, `x^2 f_X w_X`, `f_Y w_Y`, and `y^2 f_Y w_Y` marginals.
- `Papers.«arxiv-2603.19559».prop_bias_order_tendsto`: `E[D] = o(K_X^{-1} + K_Y^{-1})` and
  `k (k - 1) (E[D])^2 = o(K_X^{-2} + K_Y^{-2})` (`\label{prop:bias_order}`).
- `Papers.«arxiv-2603.19559».prop_mixed_terms_tendsto`: `o(K_X^{-2} + K_Y^{-2})` bounds for all
  four mixed terms in `E[D^2]` (`\label{prop:mixed_terms}`).
- `Papers.«arxiv-2603.19559».two_scalar_decoupling_companding` and
  `Papers.«arxiv-2603.19559».matMulMSE_optimalCompanding_tendsto`: full `matMulMSE` two-scalar
  decoupling and optimal-density companding achievability.

## Source correspondence

- Section 2.2 (`\label{as:regularity}`, `\label{eq:two_scalar_intro}`, `\label{thm:main_general}`)
  and Appendices A.3–A.5 (`\label{prop:bias_order}`, `\label{prop:mixed_terms}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_19559

open MeasureTheory Filter ProbabilityTheory Topology Set

/-! ### Part 1: High-Rate Regularity and Companding Regularity Predicates -/

/-- High-rate regularity conditions for a joint probability density `fXY : ℝ → ℝ → ℝ`
(`\label{as:regularity}` together with the `C^2` weighted conditional-mean smoothness used in
Appendix A.3): nonnegativity and `C^2` smoothness of `fXY`, continuity and strict positivity of
`f_X, f_Y, w_X, w_Y`, integrability of `(f_X w_X)^{1/3}` and `(f_Y w_Y)^{1/3}`, and smoothness of
`μ_{Y|X}`, `μ_{X|Y}`, `f_X μ_{Y|X}`, and `f_Y μ_{X|Y}`. -/
structure IsHighRateRegularJointDensity (fXY : ℝ → ℝ → ℝ) : Prop where
  /-- The joint density `f_{X,Y}(x, y)` is everywhere nonnegative on `ℝ^2`. -/
  nonneg : ∀ x y : ℝ, 0 ≤ fXY x y
  /-- The joint density `(x, y) ↦ f_{X,Y}(x, y)` is twice continuously differentiable on `ℝ^2`. -/
  contDiff_joint : ContDiff ℝ 2 (Function.uncurry fXY)
  /-- The first-coordinate marginal density `f_X` is continuous on `ℝ`. -/
  continuous_marginalX : Continuous (marginalX fXY)
  /-- The second-coordinate marginal density `f_Y` is continuous on `ℝ`. -/
  continuous_marginalY : Continuous (marginalY fXY)
  /-- The conditional second moment `w_X(x) = E[Y^2 | X = x]` is continuous on `ℝ`. -/
  continuous_condSecondMomentX : Continuous (condSecondMomentX fXY)
  /-- The conditional second moment `w_Y(y) = E[X^2 | Y = y]` is continuous on `ℝ`. -/
  continuous_condSecondMomentY : Continuous (condSecondMomentY fXY)
  /-- The marginal density `f_X` is strictly positive on `ℝ`. -/
  marginalX_pos : ∀ x : ℝ, 0 < marginalX fXY x
  /-- The marginal density `f_Y` is strictly positive on `ℝ`. -/
  marginalY_pos : ∀ y : ℝ, 0 < marginalY fXY y
  /-- The conditional second moment `w_X` is strictly positive on `ℝ`. -/
  condSecondMomentX_pos : ∀ x : ℝ, 0 < condSecondMomentX fXY x
  /-- The conditional second moment `w_Y` is strictly positive on `ℝ`. -/
  condSecondMomentY_pos : ∀ y : ℝ, 0 < condSecondMomentY fXY y
  /-- The one-third-power weighted density `(f_X w_X)^{1/3}` is integrable on `ℝ`. -/
  integrable_cubeRootX :
    Integrable (fun x : ℝ ↦ (marginalX fXY x * condSecondMomentX fXY x) ^ ((1 : ℝ) / 3))
  /-- The one-third-power weighted density `(f_Y w_Y)^{1/3}` is integrable on `ℝ`. -/
  integrable_cubeRootY :
    Integrable (fun y : ℝ ↦ (marginalY fXY y * condSecondMomentY fXY y) ^ ((1 : ℝ) / 3))
  /-- The conditional mean `μ_{Y|X}(x) = E[Y | X = x]` is continuously differentiable on `ℝ`. -/
  contDiff_condMeanYGivenX : ContDiff ℝ 1 (condMeanYGivenX fXY)
  /-- The conditional mean `μ_{X|Y}(y) = E[X | Y = y]` is continuously differentiable on `ℝ`. -/
  contDiff_condMeanXGivenY : ContDiff ℝ 1 (condMeanXGivenY fXY)
  /-- The weighted conditional mean `f_X μ_{Y|X}` is `C^2` on `ℝ`. -/
  contDiff_weightedMeanX : ContDiff ℝ 2 (fun x : ℝ ↦ marginalX fXY x * condMeanYGivenX fXY x)
  /-- The weighted conditional mean `f_Y μ_{X|Y}` is `C^2` on `ℝ`. -/
  contDiff_weightedMeanY : ContDiff ℝ 2 (fun y : ℝ ↦ marginalY fXY y * condMeanXGivenY fXY y)

/-- Companding regularity and tail-integrability conditions for a pair of point densities
`(lamX, lamY)` relative to a joint density `fXY`: `IsPointDensity`, `HasRegularCompandingTail`,
finite second moments for `lamX` and `lamY`, and integrability of the first-moment and mixed-term
tail quotients required in Appendix A.3–A.4. -/
structure IsCompandingRegularPair (fXY : ℝ → ℝ → ℝ) (lamX lamY : ℝ → ℝ) : Prop where
  /-- `lamX` is a continuously differentiable, strictly positive probability density on `ℝ`. -/
  isPointDensity_X : IsPointDensity lamX
  /-- `lamY` is a continuously differentiable, strictly positive probability density on `ℝ`. -/
  isPointDensity_Y : IsPointDensity lamY
  /-- `lamX` satisfies the regular companding tail decay condition. -/
  hasRegularTail_X : HasRegularCompandingTail lamX
  /-- `lamY` satisfies the regular companding tail decay condition. -/
  hasRegularTail_Y : HasRegularCompandingTail lamY
  /-- `lamX` has finite second moment. -/
  integrable_sq_X : Integrable (fun t : ℝ ↦ t ^ 2 * lamX t)
  /-- `lamY` has finite second moment. -/
  integrable_sq_Y : Integrable (fun t : ℝ ↦ t ^ 2 * lamY t)
  /-- First-moment tail quotient `|f_X μ_{Y|X}| / λ_X` is integrable on `ℝ`. -/
  integrable_firstMomentX_div :
    Integrable (fun x : ℝ ↦ |marginalX fXY x * condMeanYGivenX fXY x| / lamX x)
  /-- First-moment tail quotient `|f_Y μ_{X|Y}| / λ_Y` is integrable on `ℝ`. -/
  integrable_firstMomentY_div :
    Integrable (fun y : ℝ ↦ |marginalY fXY y * condMeanXGivenY fXY y| / lamY y)
  /-- Cross-error tail quotient `f_{X,Y} / (λ_X λ_Y)` is integrable on `ℝ^2`. -/
  integrable_cross_div : Integrable (fun p : ℝ × ℝ ↦ fXY p.1 p.2 / (lamX p.1 * lamY p.2))
  /-- Bilinear cross-term tail quotient `|x y| f_{X,Y}(x, y) / (λ_X(x) λ_Y(y))` is integrable. -/
  integrable_xy_cross_div :
    Integrable (fun p : ℝ × ℝ ↦ |p.1 * p.2| * fXY p.1 p.2 / (lamX p.1 * lamY p.2))
  /-- Asymmetric `Y e_X^2 e_Y` tail quotient `|y| f_{X,Y} / (λ_X^2 λ_Y)` is integrable. -/
  integrable_y_asym_div :
    Integrable (fun p : ℝ × ℝ ↦ |p.2| * fXY p.1 p.2 / (lamX p.1 ^ 2 * lamY p.2))
  /-- Asymmetric `X e_X e_Y^2` tail quotient `|x| f_{X,Y} / (λ_X λ_Y^2)` is integrable. -/
  integrable_x_asym_div :
    Integrable (fun p : ℝ × ℝ ↦ |p.1| * fXY p.1 p.2 / (lamX p.1 * lamY p.2 ^ 2))
  /-- Interpolated `(3/2, 1/2)` quartic tail quotient is integrable on `ℝ^2`. -/
  integrable_interp_div : Integrable (fun p : ℝ × ℝ ↦
    (|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1) * fXY p.1 p.2 /
      (lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2)))

/-! ### Part 2: Fourth-Moment `HasLaw` Bridges and Weighted Marginal Integrability -/

private theorem integrable_pow_four_of_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    {eps : ℝ} (heps : 0 < eps) (hInt : Integrable (fun ω ↦ |Z ω| ^ ((4 : ℝ) + eps)) μ) :
    Integrable (fun ω ↦ Z ω ^ 4) μ := by
  refine ((integrable_const (1 : ℝ)).add hInt).mono' (hZ.pow_const 4).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]; dsimp only [Pi.add_apply]
  rcases le_or_gt |Z ω| 1 with hle | hgt
  · linarith [pow_le_one₀ (n := 4) (abs_nonneg (Z ω)) hle,
      Real.rpow_nonneg (abs_nonneg (Z ω)) (4 + eps)]
  · have h1 : |Z ω| ^ (4 : ℕ) = |Z ω| ^ (4 : ℝ) := (Real.rpow_natCast |Z ω| 4).symm
    have h2 := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : (4 : ℝ) ≤ 4 + eps)
    exact (h1 ▸ h2).trans (le_add_of_nonneg_left zero_le_one)

private theorem prod_err_poly4_le {a b eX eY R : ℝ} (hR : 1 ≤ R)
    (heX : |eX| ≤ |a| + R) (heY : |eY| ≤ |b| + R) {a1 b1 j k : ℕ} (hsum : a1 + b1 + j + k ≤ 4) :
    |a ^ a1 * b ^ b1 * eX ^ j * eY ^ k| ≤ (1 + R) ^ 4 * (1 + a ^ 4 + b ^ 4) := by
  let M : ℝ := max (max |a| |b|) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have haM : |a| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hbM : |b| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hR0 : 0 ≤ R := by linarith
  have heXM : |eX| ≤ (1 + R) * M := heX.trans (by nlinarith)
  have heYM : |eY| ≤ (1 + R) * M := heY.trans (by nlinarith)
  have h1R : 1 ≤ 1 + R := by linarith
  have hpow : |a ^ a1 * b ^ b1 * eX ^ j * eY ^ k| ≤ (1 + R) ^ (j + k) * M ^ (a1 + b1 + j + k) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
    have h1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) haM a1)
      (pow_le_pow_left₀ (abs_nonneg _) hbM b1) (pow_nonneg (abs_nonneg _) b1) (by positivity)
    have h2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) heXM j)
      (pow_le_pow_left₀ (abs_nonneg _) heYM k) (pow_nonneg (abs_nonneg _) k) (by positivity)
    calc |a| ^ a1 * |b| ^ b1 * |eX| ^ j * |eY| ^ k
        = (|a| ^ a1 * |b| ^ b1) * (|eX| ^ j * |eY| ^ k) := by ring
      _ ≤ (M ^ a1 * M ^ b1) * (((1 + R) * M) ^ j * ((1 + R) * M) ^ k) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + R) ^ (j + k) * M ^ (a1 + b1 + j + k) := by rw [mul_pow, mul_pow]; ring
  have hM4 : M ^ 4 ≤ 1 + a ^ 4 + b ^ 4 := by
    have ha4 : |a| ^ 4 = a ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have hb4 : |b| ^ 4 = b ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have h0 : M ^ 4 ≤ max (max (|a| ^ 4) (|b| ^ 4)) 1 := by
      rcases le_total |a| |b| with hab | hba <;> rcases le_total (max |a| |b|) 1 with hm | hm
      · simp [M, max_eq_right hm]
      · simp only [M, max_eq_left hm, max_eq_right hab]
        exact (le_max_right _ _).trans (le_max_left _ _)
      · simp [M, max_eq_right hm]
      · simp only [M, max_eq_left hm, max_eq_left hba]
        exact (le_max_left _ _).trans (le_max_left _ _)
    rw [ha4, hb4] at h0
    have hnn : 0 ≤ a ^ 4 ∧ 0 ≤ b ^ 4 :=
      ⟨by rw [← ha4]; positivity, by rw [← hb4]; positivity⟩
    exact h0.trans (max_le (max_le (by linarith) (by linarith)) (by linarith))
  exact hpow.trans ((mul_le_mul (pow_le_pow_right₀ h1R (by omega))
    (pow_le_pow_right₀ hM1 hsum) (by positivity) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hM4 (by positivity)))

private theorem integrable_poly4_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nn : ∀ x y : ℝ, 0 ≤ fXY x y)
    (hMom : ∃ eps : ℝ, 0 < eps ∧ Integrable (fun ω ↦ |X₀ ω| ^ ((4 : ℝ) + eps)) μ ∧
      Integrable (fun ω ↦ |Y₀ ω| ^ ((4 : ℝ) + eps)) μ) :
    Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 4 + p.2 ^ 4) * fXY p.1 p.2) := by
  have hX₀ : AEMeasurable X₀ μ := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  have hY₀ : AEMeasurable Y₀ μ := measurable_snd.comp_aemeasurable hLaw.aemeasurable
  obtain ⟨eps, heps, hX_mom, hY_mom⟩ := hMom
  have hX4 := integrable_pow_four_of_abs_rpow μ hX₀ heps hX_mom
  have hY4 := integrable_pow_four_of_abs_rpow μ hY₀ heps hY_mom
  let φ : ℝ × ℝ → ℝ := fun p ↦ 1 + p.1 ^ 4 + p.2 ^ 4
  have hφ_meas : Measurable φ :=
    (measurable_const.add (measurable_fst.pow_const 4)).add (measurable_snd.pow_const 4)
  have h_nu : Integrable φ
      (volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2)) := by
    rw [← hLaw.map_eq, integrable_map_measure hφ_meas.aestronglyMeasurable hLaw.aemeasurable]
    exact ((integrable_const (1 : ℝ)).add hX4).add hY4
  have h_iff := (TauCeti.Probability.integrable_withDensity_ofReal_iff
    (ρ := fun p : ℝ × ℝ ↦ fXY p.1 p.2) (g := φ) hf_cont.aemeasurable
    (ae_of_all _ fun p ↦ hf_nn p.1 p.2)).mp h_nu
  simpa only [smul_eq_mul, mul_comm] using h_iff

private theorem integrable_poly4_bound {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nn : ∀ x y : ℝ, 0 ≤ fXY x y)
    (hPoly4 : Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 4 + p.2 ^ 4) * fXY p.1 p.2))
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ}
    (hg_bd : ∀ p : ℝ × ℝ, |g p| ≤ C * (1 + p.1 ^ 4 + p.2 ^ 4)) :
    Integrable (fun p : ℝ × ℝ ↦ g p * fXY p.1 p.2) := by
  refine (hPoly4.const_mul C).mono' (hg_meas.mul hf_cont.measurable).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn p.1 p.2)]
  exact (mul_le_mul_of_nonneg_right (hg_bd p) (hf_nn p.1 p.2)).trans_eq (by ring)

/-- Weighted marginal integrability under `HasLaw` and finite `(4 + ε)` moments:
`f_X w_X`, `(f_X w_X) x^2`, `f_Y w_Y`, and `(f_Y w_Y) y^2` are all integrable on `ℝ`. -/
theorem integrable_weighted_marginals_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hReg : IsHighRateRegularJointDensity fXY)
    (hMom : ∃ eps : ℝ, 0 < eps ∧ Integrable (fun ω ↦ |X₀ ω| ^ ((4 : ℝ) + eps)) μ ∧
      Integrable (fun ω ↦ |Y₀ ω| ^ ((4 : ℝ) + eps)) μ) :
    Integrable (fun x : ℝ ↦ marginalX fXY x * condSecondMomentX fXY x) ∧
      Integrable (fun x : ℝ ↦ (marginalX fXY x * condSecondMomentX fXY x) * x ^ 2) ∧
      Integrable (fun y : ℝ ↦ marginalY fXY y * condSecondMomentY fXY y) ∧
      Integrable (fun y : ℝ ↦ (marginalY fXY y * condSecondMomentY fXY y) * y ^ 2) := by
  have hPoly4 := integrable_poly4_of_hasLaw μ X₀ Y₀ fXY hLaw hReg.contDiff_joint.continuous
    hReg.nonneg hMom
  have hcont := hReg.contDiff_joint.continuous
  have h_y2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * fXY p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    refine integrable_poly4_bound hcont hReg.nonneg hPoly4 (C := (1 + 1 : ℝ) ^ 4)
      (measurable_snd.pow_const 2) fun p ↦ ?_
    simpa using prod_err_poly4_le (a := p.1) (b := p.2) (eX := 0) (eY := 0) (R := 1) le_rfl
      (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
      (a1 := 0) (b1 := 2) (j := 0) (k := 0) (by decide)
  have h_x2y2 :
      Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2 * fXY p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    refine integrable_poly4_bound hcont hReg.nonneg hPoly4 (C := (1 + 1 : ℝ) ^ 4)
      ((measurable_fst.pow_const 2).mul (measurable_snd.pow_const 2)) fun p ↦ ?_
    simpa using prod_err_poly4_le (a := p.1) (b := p.2) (eX := 0) (eY := 0) (R := 1) le_rfl
      (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
      (a1 := 2) (b1 := 2) (j := 0) (k := 0) (by decide)
  have h_x2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * fXY p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    refine integrable_poly4_bound hcont hReg.nonneg hPoly4 (C := (1 + 1 : ℝ) ^ 4)
      (measurable_fst.pow_const 2) fun p ↦ ?_
    simpa using prod_err_poly4_le (a := p.1) (b := p.2) (eX := 0) (eY := 0) (R := 1) le_rfl
      (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
      (a1 := 2) (b1 := 0) (j := 0) (k := 0) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine h_y2.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_)
    exact (marginalX_mul_condSecondMomentX fXY x (hReg.marginalX_pos x).ne').symm
  · refine h_x2y2.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have h_eq : (fun y : ℝ ↦ x ^ 2 * y ^ 2 * fXY x y) = fun y : ℝ ↦ x ^ 2 * (y ^ 2 * fXY x y) :=
      funext fun y ↦ by ring
    rw [h_eq, integral_const_mul,
      ← marginalX_mul_condSecondMomentX fXY x (hReg.marginalX_pos x).ne', mul_comm]
  · refine h_x2.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
    exact (marginalY_mul_condSecondMomentY fXY y (hReg.marginalY_pos y).ne').symm
  · refine h_x2y2.integral_prod_right.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have h_eq : (fun x : ℝ ↦ x ^ 2 * y ^ 2 * fXY x y) = fun x : ℝ ↦ y ^ 2 * (x ^ 2 * fXY x y) :=
      funext fun x ↦ by ring
    rw [h_eq, integral_const_mul,
      ← marginalY_mul_condSecondMomentY fXY y (hReg.marginalY_pos y).ne', mul_comm]

private theorem integrable_joint_klevel_terms {fXY : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nn : ∀ x y : ℝ, 0 ≤ fXY x y)
    (hPoly4 : Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 4 + p.2 ^ 4) * fXY p.1 p.2))
    {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ}
    (hQX : IsKLevelQuantizer K_X Q_X) (hQY : IsKLevelQuantizer K_Y Q_Y) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 * quantError Q_X p.1 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1 * quantError Q_Y p.2 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦ quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦
        quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦
        2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦
        2 * p.2 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 * fXY p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦
        2 * p.1 * quantError Q_X p.1 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) := by
  obtain ⟨hQX_meas, S_X, _, hSX⟩ := isKLevelQuantizer_iff.mp hQX
  obtain ⟨hQY_meas, S_Y, _, hSY⟩ := isKLevelQuantizer_iff.mp hQY
  let C_X : ℝ := S_X.sup' ⟨Q_X 0, hSX ⟨0, rfl⟩⟩ fun s ↦ |s|
  let C_Y : ℝ := S_Y.sup' ⟨Q_Y 0, hSY ⟨0, rfl⟩⟩ fun s ↦ |s|
  let R : ℝ := max (max C_X C_Y) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have heX : ∀ x, |quantError Q_X x| ≤ |x| + R := fun x ↦ by
    rw [quantError_def]
    have h1 : |Q_X x| ≤ C_X := Finset.le_sup' (fun s ↦ |s|) (hSX ⟨x, rfl⟩)
    have h2 : C_X ≤ R := (le_max_left C_X C_Y).trans (le_max_left (max C_X C_Y) 1)
    linarith [abs_sub x (Q_X x)]
  have heY : ∀ y, |quantError Q_Y y| ≤ |y| + R := fun y ↦ by
    rw [quantError_def]
    have h1 : |Q_Y y| ≤ C_Y := Finset.le_sup' (fun s ↦ |s|) (hSY ⟨y, rfl⟩)
    have h2 : C_Y ≤ R := (le_max_right C_X C_Y).trans (le_max_left (max C_X C_Y) 1)
    linarith [abs_sub y (Q_Y y)]
  have hqX : Measurable (fun p : ℝ × ℝ ↦ quantError Q_X p.1) := by
    simp_rw [quantError_def]; exact measurable_fst.sub (hQX_meas.comp measurable_fst)
  have hqY : Measurable (fun p : ℝ × ℝ ↦ quantError Q_Y p.2) := by
    simp_rw [quantError_def]; exact measurable_snd.sub (hQY_meas.comp measurable_snd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := (1 + R) ^ 4)
      (measurable_snd.mul hqX) fun p ↦ ?_
    simpa [mul_comm (quantError Q_X p.1)] using prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 0) (b1 := 1) (j := 1) (k := 0) (by decide)
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := (1 + R) ^ 4)
      (measurable_fst.mul hqY) fun p ↦ ?_
    simpa using prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 1) (b1 := 0) (j := 0) (k := 1) (by decide)
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := (1 + R) ^ 4) (hqX.mul hqY) fun p ↦ ?_
    simpa using prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 0) (b1 := 0) (j := 1) (k := 1) (by decide)
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := (1 + R) ^ 4)
      ((measurable_snd.pow_const 2).mul (hqX.pow_const 2)) fun p ↦ ?_
    simpa [mul_comm (quantError Q_X p.1 ^ 2)] using prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 0) (b1 := 2) (j := 2) (k := 0) (by decide)
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := (1 + R) ^ 4)
      ((measurable_fst.pow_const 2).mul (hqY.pow_const 2)) fun p ↦ ?_
    simpa using prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 2) (b1 := 0) (j := 0) (k := 2) (by decide)
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := (1 + R) ^ 4)
      ((hqX.pow_const 2).mul (hqY.pow_const 2)) fun p ↦ ?_
    simpa using prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 0) (b1 := 0) (j := 2) (k := 2) (by decide)
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := 2 * (1 + R) ^ 4)
      ((((measurable_const.mul measurable_fst).mul measurable_snd).mul hqX).mul hqY) fun p ↦ ?_
    have h := prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 1) (b1 := 1) (j := 1) (k := 1) (by decide)
    have h2 : |2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2| =
        2 * |p.1 ^ 1 * p.2 ^ 1 * quantError Q_X p.1 ^ 1 * quantError Q_Y p.2 ^ 1| := by
      rw [show 2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2 =
          2 * (p.1 ^ 1 * p.2 ^ 1 * quantError Q_X p.1 ^ 1 * quantError Q_Y p.2 ^ 1) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2]; linarith
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := 2 * (1 + R) ^ 4)
      (((measurable_const.mul measurable_snd).mul (hqX.pow_const 2)).mul hqY) fun p ↦ ?_
    have h := prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 0) (b1 := 1) (j := 2) (k := 1) (by decide)
    have h2 : |2 * p.2 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2| =
        2 * |p.1 ^ 0 * p.2 ^ 1 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 1| := by
      rw [show 2 * p.2 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 =
          2 * (p.1 ^ 0 * p.2 ^ 1 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 1) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2]; linarith
  · refine integrable_poly4_bound hf_cont hf_nn hPoly4 (C := 2 * (1 + R) ^ 4)
      (((measurable_const.mul measurable_fst).mul hqX).mul (hqY.pow_const 2)) fun p ↦ ?_
    have h := prod_err_poly4_le hR1 (heX p.1) (heY p.2)
      (a1 := 1) (b1 := 0) (j := 1) (k := 2) (by decide)
    have h2 : |2 * p.1 * quantError Q_X p.1 * quantError Q_Y p.2 ^ 2| =
        2 * |p.1 ^ 1 * p.2 ^ 0 * quantError Q_X p.1 ^ 1 * quantError Q_Y p.2 ^ 2| := by
      rw [show 2 * p.1 * quantError Q_X p.1 * quantError Q_Y p.2 ^ 2 =
          2 * (p.1 ^ 1 * p.2 ^ 0 * quantError Q_X p.1 ^ 1 * quantError Q_Y p.2 ^ 2) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2]; linarith

private theorem model_pairProdError_integrals {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hRef : ∀ ℓ : Fin k, IdentDistrib (fun ω ↦ (X ℓ ω, Y ℓ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) μ μ)
    (hf_cont : Continuous (Function.uncurry fXY)) (hf_nn : ∀ x y : ℝ, 0 ≤ fXY x y)
    (hMom : ∃ eps : ℝ, 0 < eps ∧ Integrable (fun ω ↦ |X₀ ω| ^ ((4 : ℝ) + eps)) μ ∧
      Integrable (fun ω ↦ |Y₀ ω| ^ ((4 : ℝ) + eps)) μ)
    {K_X K_Y : ℕ} {Q_X Q_Y : ℝ → ℝ}
    (hQX : IsKLevelQuantizer K_X Q_X) (hQY : IsKLevelQuantizer K_Y Q_Y) :
    Integrable (fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2) μ ∧
      Integrable (fun ω ↦ ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
        (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2) μ ∧
      (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ∂μ) =
        (∫ p : ℝ × ℝ, pairProdError Q_X Q_Y p.1 p.2 * fXY p.1 p.2) ∧
      (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ) =
        (∫ p : ℝ × ℝ, pairProdError Q_X Q_Y p.1 p.2 ^ 2 * fXY p.1 p.2) := by
  obtain ⟨hQX_meas, S_X, _, hSX⟩ := isKLevelQuantizer_iff.mp hQX
  obtain ⟨hQY_meas, S_Y, _, hSY⟩ := isKLevelQuantizer_iff.mp hQY
  let C_X : ℝ := S_X.sup' ⟨Q_X 0, hSX ⟨0, rfl⟩⟩ fun s ↦ |s|
  let C_Y : ℝ := S_Y.sup' ⟨Q_Y 0, hSY ⟨0, rfl⟩⟩ fun s ↦ |s|
  have hCX : ∀ x, |Q_X x| ≤ C_X := fun x ↦ Finset.le_sup' (fun s ↦ |s|) (hSX ⟨x, rfl⟩)
  have hCY : ∀ y, |Q_Y y| ≤ C_Y := fun y ↦ Finset.le_sup' (fun s ↦ |s|) (hSY ⟨y, rfl⟩)
  have hX₀ : AEMeasurable X₀ μ := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  have hY₀ : AEMeasurable Y₀ μ := measurable_snd.comp_aemeasurable hLaw.aemeasurable
  obtain ⟨eps, heps, hX_mom, hY_mom⟩ := hMom
  have hX4 := integrable_pow_four_of_abs_rpow μ hX₀ heps hX_mom
  have hY4 := integrable_pow_four_of_abs_rpow μ hY₀ heps hY_mom
  let φ2 : ℝ × ℝ → ℝ := fun p ↦ pairProdError Q_X Q_Y p.1 p.2 ^ 2
  have hφ2_meas : Measurable φ2 := by
    dsimp [φ2]; simp_rw [pairProdError_def]
    exact ((measurable_fst.mul measurable_snd).sub
      ((hQX_meas.comp measurable_fst).mul (hQY_meas.comp measurable_snd))).pow_const 2
  have hIntSq : Integrable (fun ω ↦ pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2) μ := by
    refine ((hX4.add hY4).add (integrable_const (2 * (C_X * C_Y) ^ 2))).mono'
      (hφ2_meas.comp_aemeasurable (hX₀.prodMk hY₀)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, pairProdError_def]; dsimp only [Pi.add_apply]
    have hQ_sq : (Q_X (X₀ ω) * Q_Y (Y₀ ω)) ^ 2 ≤ (C_X * C_Y) ^ 2 := by
      rw [← sq_abs (Q_X (X₀ ω) * Q_Y (Y₀ ω)), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hCX (X₀ ω)) (hCY (Y₀ ω)) (abs_nonneg (Q_Y (Y₀ ω)))
          ((abs_nonneg (Q_X (X₀ ω))).trans (hCX (X₀ ω)))) 2
    nlinarith [sq_nonneg (X₀ ω * Y₀ ω + Q_X (X₀ ω) * Q_Y (Y₀ ω)),
      sq_nonneg (X₀ ω ^ 2 - Y₀ ω ^ 2)]
  have hψ : Measurable (fun p : ℝ × ℝ ↦ pairProdError Q_X Q_Y p.1 p.2) := by
    simp_rw [pairProdError_def]
    exact (measurable_fst.mul measurable_snd).sub
      ((hQX_meas.comp measurable_fst).mul (hQY_meas.comp measurable_snd))
  have hInt : Integrable (fun ω ↦ ((∑ ℓ : Fin k, X ℓ ω * Y ℓ ω) -
      (∑ ℓ : Fin k, Q_X (X ℓ ω) * Q_Y (Y ℓ ω))) ^ 2) μ := by
    classical
    simp_rw [innerProdError_eq_sum_pairProdError]
    have h_sum := (Finset.aemeasurable_sum (Finset.univ : Finset (Fin k))
      (fun ℓ _ ↦ hψ.comp_aemeasurable (hRef ℓ).aemeasurable_fst)).pow_const 2
    have h_aem : AEStronglyMeasurable
        (fun ω ↦ (∑ ℓ : Fin k, pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω)) ^ 2) μ := by
      convert h_sum.aestronglyMeasurable using 2 with ω; simp [Function.comp_def]
    have h_fin_int : ∀ ℓ : Fin k,
        Integrable (fun ω ↦ pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω) ^ 2) μ :=
      fun ℓ ↦ ((hRef ℓ).comp hφ2_meas).integrable_iff.mpr hIntSq
    have h_sum_int : Integrable
        (fun ω ↦ (k : ℝ) * ∑ ℓ : Fin k, pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω) ^ 2) μ :=
      (MeasureTheory.integrable_finsetSum Finset.univ fun ℓ _ ↦ h_fin_int ℓ).const_mul (k : ℝ)
    refine h_sum_int.mono' h_aem (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun ℓ ↦ pairProdError Q_X Q_Y (X ℓ ω) (Y ℓ ω)))
  have h_eq1 : (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ∂μ) =
      ∫ p : ℝ × ℝ, pairProdError Q_X Q_Y p.1 p.2 * fXY p.1 p.2 := by
    change (∫ ω, (fun p : ℝ × ℝ ↦ pairProdError Q_X Q_Y p.1 p.2) (X₀ ω, Y₀ ω) ∂μ) = _
    rw [← integral_map hLaw.aemeasurable hψ.aestronglyMeasurable, hLaw.map_eq,
      TauCeti.Probability.integral_withDensity_ofReal
        (ρ := fun p : ℝ × ℝ ↦ fXY p.1 p.2) hf_cont.aemeasurable
        (ae_of_all _ fun p ↦ hf_nn p.1 p.2)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [smul_eq_mul, mul_comm]
  have h_eq2 : (∫ ω, pairProdError Q_X Q_Y (X₀ ω) (Y₀ ω) ^ 2 ∂μ) =
      ∫ p : ℝ × ℝ, pairProdError Q_X Q_Y p.1 p.2 ^ 2 * fXY p.1 p.2 := by
    change (∫ ω, φ2 (X₀ ω, Y₀ ω) ∂μ) = _
    rw [← integral_map hLaw.aemeasurable hφ2_meas.aestronglyMeasurable, hLaw.map_eq,
      TauCeti.Probability.integral_withDensity_ofReal
        (ρ := fun p : ℝ × ℝ ↦ fXY p.1 p.2) hf_cont.aemeasurable
        (ae_of_all _ fun p ↦ hf_nn p.1 p.2)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [φ2, smul_eq_mul, mul_comm]
  exact ⟨hIntSq, hInt, h_eq1, h_eq2⟩

/-! ### Part 3: Product-Error Bias Order Bound (`prop_bias_order`, Appendix A.3) -/

/-- Joint-density expectation decomposition of the single-pair product error
`D = XY - Q_X(X) Q_Y(Y)` into conditional-mean weighted first moments and the cross quantization
error expectation: `E[D] = ∫ f_X μ_{Y|X} e_X + ∫ f_Y μ_{X|Y} e_Y - E[e_X e_Y]`. -/
theorem integral_pairProdError_jointDensity_eq (fXY : ℝ → ℝ → ℝ) (Q_X Q_Y : ℝ → ℝ)
    (hInt1 : Integrable (fun p : ℝ × ℝ ↦ p.2 * quantError Q_X p.1 * fXY p.1 p.2))
    (hInt2 : Integrable (fun p : ℝ × ℝ ↦ p.1 * quantError Q_Y p.2 * fXY p.1 p.2))
    (hInt3 : Integrable (fun p : ℝ × ℝ ↦ quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2))
    (hposX : ∀ x : ℝ, marginalX fXY x ≠ 0) (hposY : ∀ y : ℝ, marginalY fXY y ≠ 0) :
    (∫ p : ℝ × ℝ, pairProdError Q_X Q_Y p.1 p.2 * fXY p.1 p.2) =
      (∫ x : ℝ, marginalX fXY x * condMeanYGivenX fXY x * quantError Q_X x) +
        (∫ y : ℝ, marginalY fXY y * condMeanXGivenY fXY y * quantError Q_Y y) -
        (∫ p : ℝ × ℝ, quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2) := by
  have hpoint : (fun p : ℝ × ℝ ↦ pairProdError Q_X Q_Y p.1 p.2 * fXY p.1 p.2) = fun p : ℝ × ℝ ↦
      (p.2 * quantError Q_X p.1 * fXY p.1 p.2 + p.1 * quantError Q_Y p.2 * fXY p.1 p.2) -
        quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2 := by
    ext p; rw [pairProdError_eq_bilinear]; ring
  have h12 : Integrable (fun p : ℝ × ℝ ↦
      p.2 * quantError Q_X p.1 * fXY p.1 p.2 + p.1 * quantError Q_Y p.2 * fXY p.1 p.2) :=
    hInt1.add hInt2
  rw [hpoint, integral_sub h12 hInt3, integral_add hInt1 hInt2,
    integral_y_mul_quantError_eq fXY Q_X hInt1 hposX,
    integral_x_mul_quantError_eq fXY Q_Y hInt2 hposY]

/-- Under `HasRegularCompandingTail` for `λ_X` and `λ_Y` and integrability of
`f_{X,Y} / (λ_X λ_Y)`, there exists `C_cross > 0` such that for all `K_X ≥ 2` and `K_Y ≥ 2`,
`|E[e_X e_Y]| ≤ C_cross / (K_X K_Y)` and `≤ (C_cross / 2)(K_X^{-2} + K_Y^{-2})`. -/
theorem abs_integral_quantError_mul_quantError_le {lamX lamY : ℝ → ℝ}
    (hlamX : IsPointDensity lamX) (htailX : HasRegularCompandingTail lamX)
    (hlamY : IsPointDensity lamY) (htailY : HasRegularCompandingTail lamY)
    (fXY : ℝ → ℝ → ℝ) (hfXY_nonneg : ∀ p : ℝ × ℝ, 0 ≤ fXY p.1 p.2)
    (hInt : Integrable (fun p : ℝ × ℝ ↦ fXY p.1 p.2 / (lamX p.1 * lamY p.2))) :
    ∃ C_cross > 0, ∀ K_X ≥ 2, ∀ K_Y ≥ 2,
      |(∫ p : ℝ × ℝ, quantError (compandingQuantizer lamX K_X) p.1 *
        quantError (compandingQuantizer lamY K_Y) p.2 * fXY p.1 p.2)| ≤
        C_cross / ((K_X : ℝ) * (K_Y : ℝ)) ∧
      |(∫ p : ℝ × ℝ, quantError (compandingQuantizer lamX K_X) p.1 *
        quantError (compandingQuantizer lamY K_Y) p.2 * fXY p.1 p.2)| ≤
        (C_cross / 2) * (1 / (K_X : ℝ) ^ 2 + 1 / (K_Y : ℝ) ^ 2) := by
  obtain ⟨cX, hcX_pos, hbdX⟩ := abs_sub_compandingQuantizer_le hlamX htailX
  obtain ⟨cY, hcY_pos, hbdY⟩ := abs_sub_compandingQuantizer_le hlamY htailY
  let dom : ℝ × ℝ → ℝ := fun p ↦ fXY p.1 p.2 / (lamX p.1 * lamY p.2)
  have hdom_int_nonneg : 0 ≤ ∫ p : ℝ × ℝ, dom p :=
    integral_nonneg fun p ↦ div_nonneg (hfXY_nonneg p)
      (mul_pos (hlamX.pos p.1) (hlamY.pos p.2)).le
  let C_cross : ℝ := (∫ p : ℝ × ℝ, dom p) / (4 * cX * cY) + 1
  refine ⟨C_cross, by positivity, fun K_X hKX K_Y hKY ↦ ?_⟩
  have hKX_pos : (0 : ℝ) < (K_X : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hKX)
  have hKY_pos : (0 : ℝ) < (K_Y : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hKY)
  have hfXY_aemeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fXY p.1 p.2) volume := by
    have hlam_cont : Continuous (fun p : ℝ × ℝ ↦ lamX p.1 * lamY p.2) :=
      (hlamX.continuous.comp continuous_fst).mul (hlamY.continuous.comp continuous_snd)
    refine (hInt.aestronglyMeasurable.mul hlam_cont.aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ ?_)
    dsimp [dom]; exact div_mul_cancel₀ _ (mul_ne_zero (hlamX.ne_zero p.1) (hlamY.ne_zero p.2))
  let g : ℝ × ℝ → ℝ := fun p ↦
    quantError (compandingQuantizer lamX K_X) p.1 *
      quantError (compandingQuantizer lamY K_Y) p.2 * fXY p.1 p.2
  have hg_aemeas : AEStronglyMeasurable g volume := by
    have hqX : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamX K_X) p.1) := by
      simp_rw [quantError_def]
      exact measurable_fst.sub ((measurable_compandingQuantizer hlamX K_X).comp measurable_fst)
    have hqY : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamY K_Y) p.2) := by
      simp_rw [quantError_def]
      exact measurable_snd.sub ((measurable_compandingQuantizer hlamY K_Y).comp measurable_snd)
    exact (hqX.mul hqY).aestronglyMeasurable.mul hfXY_aemeas
  have hpt : ∀ p : ℝ × ℝ, ‖g p‖ ≤ (1 / (4 * cX * cY * ((K_X : ℝ) * (K_Y : ℝ)))) * dom p := by
    intro p; dsimp [g, dom]
    rw [abs_mul, abs_mul, abs_of_nonneg (hfXY_nonneg p), quantError_def, quantError_def]
    have hlamXp := hlamX.pos p.1; have hlamYp := hlamY.pos p.2
    have hprod := mul_le_mul (hbdX K_X hKX p.1) (hbdY K_Y hKY p.2) (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hprod (hfXY_nonneg p)).trans_eq (by ring)
  have hmaj_int := hInt.const_mul (1 / (4 * cX * cY * ((K_X : ℝ) * (K_Y : ℝ))))
  have hg_int : Integrable g := hmaj_int.mono' hg_aemeas (Eventually.of_forall hpt)
  have h_abs_le : |∫ p : ℝ × ℝ, g p| ≤ C_cross / ((K_X : ℝ) * (K_Y : ℝ)) := by
    calc |∫ p : ℝ × ℝ, g p| = ‖∫ p : ℝ × ℝ, g p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p : ℝ × ℝ, ‖g p‖ := norm_integral_le_integral_norm g
      _ ≤ ∫ p : ℝ × ℝ, (1 / (4 * cX * cY * ((K_X : ℝ) * (K_Y : ℝ)))) * dom p :=
          integral_mono hg_int.norm hmaj_int hpt
      _ = ((∫ p : ℝ × ℝ, dom p) / (4 * cX * cY)) / ((K_X : ℝ) * (K_Y : ℝ)) := by
          rw [integral_const_mul]; ring
      _ ≤ C_cross / ((K_X : ℝ) * (K_Y : ℝ)) :=
          div_le_div_of_nonneg_right (by dsimp [C_cross]; linarith) (mul_pos hKX_pos hKY_pos).le
  refine ⟨h_abs_le, h_abs_le.trans ?_⟩
  calc C_cross / ((K_X : ℝ) * (K_Y : ℝ)) = C_cross * (1 / ((K_X : ℝ) * (K_Y : ℝ))) := by ring
    _ ≤ C_cross * ((1 / 2) * (1 / (K_X : ℝ) ^ 2 + 1 / (K_Y : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_div_mul_le_half_inv_sq_add_inv_sq _ _) (by positivity)
    _ = (C_cross / 2) * (1 / (K_X : ℝ) ^ 2 + 1 / (K_Y : ℝ) ^ 2) := by ring

/-- Appendix A.3 Proposition 1 (`\label{prop:bias_order}`): under high-rate regularity,
companding regularity, and finite fourth moments, the single-pair bias satisfies
`E[D] = o(K_X^{-1} + K_Y^{-1})` and the off-diagonal variance contribution satisfies
`k(k - 1)(E[D])^2 = o(K_X^{-2} + K_Y^{-2})` along `atTop ×ˢ atTop`. -/
theorem prop_bias_order_tendsto {fXY : ℝ → ℝ → ℝ} {lamX lamY : ℝ → ℝ} (k : ℕ)
    (hReg : IsHighRateRegularJointDensity fXY) (hComp : IsCompandingRegularPair fXY lamX lamY)
    (hPoly4 : Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 4 + p.2 ^ 4) * fXY p.1 p.2)) :
    Tendsto (fun K : ℕ × ℕ ↦
      (∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
        (compandingQuantizer lamY K.2) p.1 p.2 * fXY p.1 p.2) /
        (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun K : ℕ × ℕ ↦
      ((k : ℝ) * ((k : ℝ) - 1) * (∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
        (compandingQuantizer lamY K.2) p.1 p.2 * fXY p.1 p.2) ^ 2) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  let IX : ℕ → ℝ := fun K ↦
    ∫ x : ℝ, marginalX fXY x * condMeanYGivenX fXY x * quantError (compandingQuantizer lamX K) x
  let IY : ℕ → ℝ := fun K ↦
    ∫ y : ℝ, marginalY fXY y * condMeanXGivenY fXY y * quantError (compandingQuantizer lamY K) y
  have hIX_lim : Tendsto (fun K : ℕ ↦ (K : ℝ) * IX K) atTop (𝓝 0) := by
    have h := lem_first_moment_tendsto hComp.isPointDensity_X hComp.hasRegularTail_X
      hReg.contDiff_weightedMeanX hComp.integrable_firstMomentX_div
    refine h.congr fun K ↦ ?_
    dsimp [IX]; simp_rw [quantError_def]; rfl
  have hIY_lim : Tendsto (fun K : ℕ ↦ (K : ℝ) * IY K) atTop (𝓝 0) := by
    have h := lem_first_moment_tendsto hComp.isPointDensity_Y hComp.hasRegularTail_Y
      hReg.contDiff_weightedMeanY hComp.integrable_firstMomentY_div
    refine h.congr fun K ↦ ?_
    dsimp [IY]; simp_rw [quantError_def]; rfl
  obtain ⟨C_cross, _, hcross⟩ := abs_integral_quantError_mul_quantError_le
    hComp.isPointDensity_X hComp.hasRegularTail_X hComp.isPointDensity_Y hComp.hasRegularTail_Y
    fXY (fun p ↦ hReg.nonneg p.1 p.2) hComp.integrable_cross_div
  have h_upper : Tendsto (fun K : ℕ × ℕ ↦
      |(K.1 : ℝ) * IX K.1| + |(K.2 : ℝ) * IY K.2| +
        (C_cross / ((K.1 : ℝ) * (K.2 : ℝ))) / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (((hIX_lim.abs.comp tendsto_fst).add (hIY_lim.abs.comp tendsto_snd)).add
      (tendsto_inv_mul_div_inv_add_inv C_cross))
  have hED_lim : Tendsto (fun K : ℕ × ℕ ↦
      (∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
        (compandingQuantizer lamY K.2) p.1 p.2 * fXY p.1 p.2) /
        (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h_upper
    filter_upwards [prod_mem_prod (eventually_ge_atTop 2) (eventually_ge_atTop 2)] with K hK
    have hK1_ge2 : 2 ≤ K.1 := hK.1
    have hK2_ge2 : 2 ≤ K.2 := hK.2
    have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (by omega)
    have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (by omega)
    have hdenom : 0 < 1 / (K.1 : ℝ) + 1 / (K.2 : ℝ) := by positivity
    obtain ⟨hi1, hi2, hi3, _⟩ := integrable_joint_klevel_terms hReg.contDiff_joint.continuous
      hReg.nonneg hPoly4
      (isKLevelQuantizer_compandingQuantizer hComp.isPointDensity_X (K := K.1) (by omega))
      (isKLevelQuantizer_compandingQuantizer hComp.isPointDensity_Y (K := K.2) (by omega))
    have hdec := integral_pairProdError_jointDensity_eq fXY (compandingQuantizer lamX K.1)
      (compandingQuantizer lamY K.2) hi1 hi2 hi3 (fun x ↦ (hReg.marginalX_pos x).ne')
      (fun y ↦ (hReg.marginalY_pos y).ne')
    set IXY := ∫ p : ℝ × ℝ, quantError (compandingQuantizer lamX K.1) p.1 *
      quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2
    have h_abs : |IX K.1 + IY K.2 - IXY| ≤ |IX K.1| + |IY K.2| + |IXY| := by
      rw [sub_eq_add_neg]
      linarith [abs_add_le (IX K.1 + IY K.2) (-IXY), abs_add_le (IX K.1) (IY K.2), abs_neg IXY]
    have hb1 : |IX K.1| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) ≤ |(K.1 : ℝ) * IX K.1| := by
      have hK2pos : (0 : ℝ) < 1 / (K.2 : ℝ) := by positivity
      calc |IX K.1| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ))
          ≤ |IX K.1| / (1 / (K.1 : ℝ)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        _ = (K.1 : ℝ) * |IX K.1| := by rw [one_div, div_inv_eq_mul, mul_comm]
        _ = |(K.1 : ℝ) * IX K.1| := by rw [abs_mul, abs_of_pos hK1]
    have hb2 : |IY K.2| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) ≤ |(K.2 : ℝ) * IY K.2| := by
      have hK1pos : (0 : ℝ) < 1 / (K.1 : ℝ) := by positivity
      calc |IY K.2| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ))
          ≤ |IY K.2| / (1 / (K.2 : ℝ)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        _ = (K.2 : ℝ) * |IY K.2| := by rw [one_div, div_inv_eq_mul, mul_comm]
        _ = |(K.2 : ℝ) * IY K.2| := by rw [abs_mul, abs_of_pos hK2]
    have hb3 : |IXY| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) ≤
        (C_cross / ((K.1 : ℝ) * (K.2 : ℝ))) / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) :=
      div_le_div_of_nonneg_right (hcross K.1 hK.1 K.2 hK.2).1 hdenom.le
    rw [Real.norm_eq_abs, hdec, abs_div, abs_of_pos hdenom]
    calc |IX K.1 + IY K.2 - IXY| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ))
        ≤ (|IX K.1| + |IY K.2| + |IXY|) / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) :=
          div_le_div_of_nonneg_right h_abs hdenom.le
      _ = |IX K.1| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) +
            |IY K.2| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) +
            |IXY| / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) := by ring
      _ ≤ _ := add_le_add (add_le_add hb1 hb2) hb3
  refine ⟨hED_lim, ?_⟩
  have hsq_lim : Tendsto (fun K : ℕ × ℕ ↦ 2 * |(k : ℝ) * ((k : ℝ) - 1)| *
      ((∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
        (compandingQuantizer lamY K.2) p.1 p.2 * fXY p.1 p.2) /
        (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ))) ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (hED_lim.pow 2).const_mul (2 * |(k : ℝ) * ((k : ℝ) - 1)|)
  refine squeeze_zero_norm' ?_ hsq_lim
  filter_upwards [prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with K hK
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 hK.1
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 hK.2
  have hs1 : 0 < 1 / (K.1 : ℝ) + 1 / (K.2 : ℝ) := by positivity
  have hs2 : 0 < 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by positivity
  have h_amgm : (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) ^ 2 / 2 ≤
      1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by
    rw [← sub_nonneg]
    have hid : (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) -
        (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)) ^ 2 / 2 =
        (1 / (K.1 : ℝ) - 1 / (K.2 : ℝ)) ^ 2 / 2 := by ring
    rw [hid]; positivity
  set ED := ∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
    (compandingQuantizer lamY K.2) p.1 p.2 * fXY p.1 p.2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs2, abs_mul, abs_pow, sq_abs]
  have h_le : ED ^ 2 / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) ≤
      2 * (ED / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ))) ^ 2 := by
    have h_ratio := div_le_div_of_nonneg_left (sq_nonneg ED)
      (div_pos (sq_pos_of_pos hs1) zero_lt_two) h_amgm
    exact h_ratio.trans_eq (by field_simp)
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h_le (abs_nonneg ((k : ℝ) * ((k : ℝ) - 1)))).trans_eq (by ring)

/-! ### Part 4: Mixed Second-Moment Bounds and Two-Scalar Decoupling (`prop_mixed_terms`) -/

/-- Six-term joint-density expansion of `E[D^2]` into the two weighted scalar distortions
`D_X(Q_X)` and `D_Y(Q_Y)` plus the four mixed quantization error expectations. -/
theorem integral_pairProdError_sq_jointDensity_eq (fXY : ℝ → ℝ → ℝ) (Q_X Q_Y : ℝ → ℝ)
    (h1 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2))
    (h2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2))
    (h3 : Integrable (fun p : ℝ × ℝ ↦
      quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2))
    (h4 : Integrable (fun p : ℝ × ℝ ↦
      2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2))
    (h5 : Integrable (fun p : ℝ × ℝ ↦
      2 * p.2 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 * fXY p.1 p.2))
    (h6 : Integrable (fun p : ℝ × ℝ ↦
      2 * p.1 * quantError Q_X p.1 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2))
    (hposX : ∀ x : ℝ, marginalX fXY x ≠ 0) (hposY : ∀ y : ℝ, marginalY fXY y ≠ 0) :
    (∫ p : ℝ × ℝ, pairProdError Q_X Q_Y p.1 p.2 ^ 2 * fXY p.1 p.2) =
      weightedDistortion (fun x ↦ marginalX fXY x * condSecondMomentX fXY x) Q_X +
        weightedDistortion (fun y ↦ marginalY fXY y * condSecondMomentY fXY y) Q_Y +
        (∫ p : ℝ × ℝ, quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
        (∫ p : ℝ × ℝ, 2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2) -
        (∫ p : ℝ × ℝ, 2 * p.2 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 * fXY p.1 p.2) -
        (∫ p : ℝ × ℝ, 2 * p.1 * quantError Q_X p.1 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) := by
  have hpoint : (fun p : ℝ × ℝ ↦ pairProdError Q_X Q_Y p.1 p.2 ^ 2 * fXY p.1 p.2) = fun p : ℝ × ℝ ↦
      ((((p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2 +
          p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
          quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
          2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2) -
          2 * p.2 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 * fXY p.1 p.2) -
          2 * p.1 * quantError Q_X p.1 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2 := by
    ext p; rw [pairProdError_sq_eq]; ring
  have h12 : Integrable (fun p : ℝ × ℝ ↦
      p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2 +
        p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) := h1.add h2
  have h123 : Integrable (fun p : ℝ × ℝ ↦
      (p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2 +
        p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
        quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) := h12.add h3
  have h1234 : Integrable (fun p : ℝ × ℝ ↦
      ((p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2 +
        p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
        quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
        2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2) := h123.add h4
  have h12345 : Integrable (fun p : ℝ × ℝ ↦
      (((p.2 ^ 2 * quantError Q_X p.1 ^ 2 * fXY p.1 p.2 +
        p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
        quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 ^ 2 * fXY p.1 p.2) +
        2 * p.1 * p.2 * quantError Q_X p.1 * quantError Q_Y p.2 * fXY p.1 p.2) -
        2 * p.2 * quantError Q_X p.1 ^ 2 * quantError Q_Y p.2 * fXY p.1 p.2) := h1234.sub h5
  rw [hpoint, integral_sub h12345 h6, integral_sub h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2,
    integral_dominant_terms_eq_weighted_scalar fXY Q_X Q_Y h1 h2 hposX hposY]
  simp only [weightedDistortion_def, quantError_def]

/-- Appendix A.4 Proposition 2 (`\label{prop:mixed_terms}`): under high-rate regularity,
companding regularity, and finite fourth moments, every mixed term in `E[D^2]` is
`o(K_X^{-2} + K_Y^{-2})`, and consequently `E[D^2] - (D_X(Q_X) + D_Y(Q_Y)) = o(K_X^{-2} + K_Y^{-2})`
along `atTop ×ˢ atTop`. -/
theorem prop_mixed_terms_tendsto {fXY : ℝ → ℝ → ℝ} {lamX lamY : ℝ → ℝ}
    (hReg : IsHighRateRegularJointDensity fXY) (hComp : IsCompandingRegularPair fXY lamX lamY)
    (hPoly4 : Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 4 + p.2 ^ 4) * fXY p.1 p.2)) :
    Tendsto (fun K : ℕ × ℕ ↦
      ((∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
          (compandingQuantizer lamY K.2) p.1 p.2 ^ 2 * fXY p.1 p.2) -
        (weightedDistortion (fun x ↦ marginalX fXY x * condSecondMomentX fXY x)
            (compandingQuantizer lamX K.1) +
          weightedDistortion (fun y ↦ marginalY fXY y * condSecondMomentY fXY y)
            (compandingQuantizer lamY K.2))) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  have ht1 := tendsto_integral_quantError_sq_mul_quantError_sq_div
    hComp.isPointDensity_X hComp.hasRegularTail_X hComp.integrable_sq_X
    hComp.isPointDensity_Y hComp.hasRegularTail_Y hComp.integrable_sq_Y
    fXY (fun p ↦ hReg.nonneg p.1 p.2) hComp.integrable_interp_div
  have ht2 : Tendsto (fun K : ℕ × ℕ ↦
      (∫ p : ℝ × ℝ, p.1 * p.2 * quantError (compandingQuantizer lamX K.1) p.1 *
        quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
    let φ : ℝ → ℝ → ℝ := fun x y ↦ x * y * fXY x y
    have hφ : ContDiff ℝ 2 (Function.uncurry φ) := by
      change ContDiff ℝ 2 fun p : ℝ × ℝ ↦ p.1 * p.2 * fXY p.1 p.2
      exact (contDiff_fst.mul contDiff_snd).mul hReg.contDiff_joint
    have hφ_int : Integrable (fun p : ℝ × ℝ ↦ |φ p.1 p.2| / (lamX p.1 * lamY p.2)) := by
      refine hComp.integrable_xy_cross_div.congr (Eventually.of_forall fun p ↦ ?_)
      dsimp [φ]
      rw [abs_mul (p.1 * p.2) (fXY p.1 p.2), abs_of_nonneg (hReg.nonneg p.1 p.2)]
    have hlim := lem_mixed_cell_tendsto hComp.isPointDensity_X hComp.hasRegularTail_X
      hComp.isPointDensity_Y hComp.hasRegularTail_Y hφ hφ_int
    refine hlim.congr fun K ↦ ?_
    congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp [φ]; ring
  have ht3 := tendsto_integral_y_mul_quantError_sq_mul_quantError_div
    hComp.isPointDensity_X hComp.hasRegularTail_X hComp.isPointDensity_Y hComp.hasRegularTail_Y
    fXY (fun p ↦ hReg.nonneg p.1 p.2) hComp.integrable_y_asym_div
  have ht4 := tendsto_integral_x_mul_quantError_mul_quantError_sq_div
    hComp.isPointDensity_X hComp.hasRegularTail_X hComp.isPointDensity_Y hComp.hasRegularTail_Y
    fXY (fun p ↦ hReg.nonneg p.1 p.2) hComp.integrable_x_asym_div
  have hcomb : Tendsto (fun K : ℕ × ℕ ↦
      ((∫ p : ℝ × ℝ, quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
          quantError (compandingQuantizer lamY K.2) p.2 ^ 2 * fXY p.1 p.2) /
          (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) +
        2 * ((∫ p : ℝ × ℝ, p.1 * p.2 * quantError (compandingQuantizer lamX K.1) p.1 *
          quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2) /
          (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2))) -
        2 * ((∫ p : ℝ × ℝ, p.2 * quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
          quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2) /
          (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) -
        2 * ((∫ p : ℝ × ℝ, p.1 * quantError (compandingQuantizer lamX K.1) p.1 *
          quantError (compandingQuantizer lamY K.2) p.2 ^ 2 * fXY p.1 p.2) /
          (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2))) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (((ht1.add (ht2.const_mul 2)).sub (ht3.const_mul 2)).sub (ht4.const_mul 2))
  refine hcomb.congr' ?_
  filter_upwards [prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with K hK
  obtain ⟨_, _, _, hi1, hi2, hi3, hi4, hi5, hi6⟩ := integrable_joint_klevel_terms
    hReg.contDiff_joint.continuous hReg.nonneg hPoly4
    (isKLevelQuantizer_compandingQuantizer hComp.isPointDensity_X hK.1)
    (isKLevelQuantizer_compandingQuantizer hComp.isPointDensity_Y hK.2)
  have hdec := integral_pairProdError_sq_jointDensity_eq fXY (compandingQuantizer lamX K.1)
    (compandingQuantizer lamY K.2) hi1 hi2 hi3 hi4 hi5 hi6 (fun x ↦ (hReg.marginalX_pos x).ne')
    (fun y ↦ (hReg.marginalY_pos y).ne')
  have h_two2 : (∫ p : ℝ × ℝ, 2 * p.1 * p.2 * quantError (compandingQuantizer lamX K.1) p.1 *
      quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2) =
      2 * ∫ p : ℝ × ℝ, p.1 * p.2 * quantError (compandingQuantizer lamX K.1) p.1 *
        quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2 := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have h_two3 : (∫ p : ℝ × ℝ, 2 * p.2 * quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
      quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2) =
      2 * ∫ p : ℝ × ℝ, p.2 * quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
        quantError (compandingQuantizer lamY K.2) p.2 * fXY p.1 p.2 := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have h_two4 : (∫ p : ℝ × ℝ, 2 * p.1 * quantError (compandingQuantizer lamX K.1) p.1 *
      quantError (compandingQuantizer lamY K.2) p.2 ^ 2 * fXY p.1 p.2) =
      2 * ∫ p : ℝ × ℝ, p.1 * quantError (compandingQuantizer lamX K.1) p.1 *
        quantError (compandingQuantizer lamY K.2) p.2 ^ 2 * fXY p.1 p.2 := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  rw [hdec, h_two2, h_two3, h_two4]; ring

/-- High-rate two-scalar decoupling (`\eqref{eq:two_scalar_intro}`) directly on `matMulMSE`:
under `IsPairIIDModel`, `HasLaw`, `IsHighRateRegularJointDensity`, and `IsCompandingRegularPair`,
`matMulMSE μ (compandingQuantizer lamX K.1) (compandingQuantizer lamY K.2) A B = m * n * k *
(D_X(Q_X) + D_Y(Q_Y)) + o(K_X^{-2} + K_Y^{-2})` along `atTop ×ˢ atTop`. -/
theorem two_scalar_decoupling_companding {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m k n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ) (lamX lamY : ℝ → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hReg : IsHighRateRegularJointDensity fXY) (hComp : IsCompandingRegularPair fXY lamX lamY) :
    Tendsto (fun K : ℕ × ℕ ↦
      (matMulMSE μ (compandingQuantizer lamX K.1) (compandingQuantizer lamY K.2) A B -
        (m : ℝ) * (n : ℝ) * (k : ℝ) *
          (weightedDistortion (fun x ↦ marginalX fXY x * condSecondMomentX fXY x)
              (compandingQuantizer lamX K.1) +
            weightedDistortion (fun y ↦ marginalY fXY y * condSecondMomentY fXY y)
              (compandingQuantizer lamY K.2))) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hPoly4 := integrable_poly4_of_hasLaw μ X₀ Y₀ fXY hLaw hReg.contDiff_joint.continuous
    hReg.nonneg hModel.hasFiniteFourPlusEpsMoments
  have hmix := prop_mixed_terms_tendsto hReg hComp hPoly4
  have hbias := (prop_bias_order_tendsto k hReg hComp hPoly4).2
  have hcomb : Tendsto (fun K : ℕ × ℕ ↦ (m : ℝ) * (n : ℝ) * ((k : ℝ) *
      (((∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
          (compandingQuantizer lamY K.2) p.1 p.2 ^ 2 * fXY p.1 p.2) -
        (weightedDistortion (fun x ↦ marginalX fXY x * condSecondMomentX fXY x)
            (compandingQuantizer lamX K.1) +
          weightedDistortion (fun y ↦ marginalY fXY y * condSecondMomentY fXY y)
            (compandingQuantizer lamY K.2))) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) +
      ((k : ℝ) * ((k : ℝ) - 1) * (∫ p : ℝ × ℝ, pairProdError (compandingQuantizer lamX K.1)
        (compandingQuantizer lamY K.2) p.1 p.2 * fXY p.1 p.2) ^ 2) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2))) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ((hmix.const_mul (k : ℝ)).add hbias).const_mul ((m : ℝ) * (n : ℝ))
  refine hcomb.congr' ?_
  filter_upwards [prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with K hK
  have hQX := isKLevelQuantizer_compandingQuantizer hComp.isPointDensity_X hK.1
  have hQY := isKLevelQuantizer_compandingQuantizer hComp.isPointDensity_Y hK.2
  obtain ⟨hIntSq, hInt, h_eq1, h_eq2⟩ := model_pairProdError_integrals μ X Y X₀ Y₀ fXY hLaw
    hModel.refPair_identDistrib hReg.contDiff_joint.continuous hReg.nonneg
    hModel.hasFiniteFourPlusEpsMoments hQX hQY
  rw [matMulMSE_eq_variance_decomp μ (compandingQuantizer lamX K.1) (compandingQuantizer lamY K.2)
    A B X Y X₀ Y₀ hModel (isKLevelQuantizer_iff.mp hQX).1 (isKLevelQuantizer_iff.mp hQY).1
    hInt hIntSq, h_eq1, h_eq2]
  ring

/-! ### Part 5: Weighted Scalar Bridges and Optimal-Companding Achievability -/

/-- Bridge identity connecting `integralConstX fXY` to `scalarIntegralConst` of the weighted
marginal density `f_X w_X`. -/
theorem integralConstX_eq_scalarIntegralConst (fXY : ℝ → ℝ → ℝ) :
    integralConstX fXY =
      scalarIntegralConst (fun x ↦ marginalX fXY x * condSecondMomentX fXY x) := by
  rw [integralConstX_def, scalarIntegralConst_def]

/-- Bridge identity connecting `integralConstY fXY` to `scalarIntegralConst` of the weighted
marginal density `f_Y w_Y`. -/
theorem integralConstY_eq_scalarIntegralConst (fXY : ℝ → ℝ → ℝ) :
    integralConstY fXY =
      scalarIntegralConst (fun y ↦ marginalY fXY y * condSecondMomentY fXY y) := by
  rw [integralConstY_def, scalarIntegralConst_def]

/-- Bridge identity connecting `optimalDensityX fXY` to `optimalScalarDensity` of the weighted
marginal density `f_X w_X`. -/
theorem optimalDensityX_eq_optimalScalarDensity (fXY : ℝ → ℝ → ℝ) :
    optimalDensityX fXY =
      optimalScalarDensity (fun x ↦ marginalX fXY x * condSecondMomentX fXY x) := by
  ext x; rw [optimalDensityX_def, optimalScalarDensity_def, integralConstX_eq_scalarIntegralConst]

/-- Bridge identity connecting `optimalDensityY fXY` to `optimalScalarDensity` of the weighted
marginal density `f_Y w_Y`. -/
theorem optimalDensityY_eq_optimalScalarDensity (fXY : ℝ → ℝ → ℝ) :
    optimalDensityY fXY =
      optimalScalarDensity (fun y ↦ marginalY fXY y * condSecondMomentY fXY y) := by
  ext y; rw [optimalDensityY_def, optimalScalarDensity_def, integralConstY_eq_scalarIntegralConst]

/-- Two-variable high-rate limit lemma: if `K_X^2 D_X(K_X) → c_X` and `K_Y^2 D_Y(K_Y) → c_Y`,
then `(D_X(K_X) + D_Y(K_Y)) - (c_X / K_X^2 + c_Y / K_Y^2) = o(K_X^{-2} + K_Y^{-2})` along
`atTop ×ˢ atTop`. -/
theorem tendsto_two_var_sub_leading_div {D_X D_Y : ℕ → ℝ} {c_X c_Y : ℝ}
    (hX : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2 * D_X K) atTop (𝓝 c_X))
    (hY : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2 * D_Y K) atTop (𝓝 c_Y)) :
    Tendsto (fun K : ℕ × ℕ ↦
      ((D_X K.1 + D_Y K.2) - (c_X / (K.1 : ℝ) ^ 2 + c_Y / (K.2 : ℝ) ^ 2)) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hsum : Tendsto (fun K : ℕ × ℕ ↦
      |(K.1 : ℝ) ^ 2 * D_X K.1 - c_X| + |(K.2 : ℝ) ^ 2 * D_Y K.2 - c_Y|)
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (((hX.sub_const c_X).abs).comp tendsto_fst).add
      (((hY.sub_const c_Y).abs).comp tendsto_snd)
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with K hK
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 hK.1
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 hK.2
  set u : ℝ := 1 / (K.1 : ℝ) ^ 2; set v : ℝ := 1 / (K.2 : ℝ) ^ 2
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hnum : (D_X K.1 + D_Y K.2) - (c_X / (K.1 : ℝ) ^ 2 + c_Y / (K.2 : ℝ) ^ 2) =
      ((K.1 : ℝ) ^ 2 * D_X K.1 - c_X) * u + ((K.2 : ℝ) ^ 2 * D_Y K.2 - c_Y) * v := by
    dsimp [u, v]; field_simp; ring
  rw [Real.norm_eq_abs, hnum, show 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 = u + v from rfl,
    abs_div, abs_of_pos (add_pos hu hv), div_le_iff₀ (add_pos hu hv)]
  calc |((K.1 : ℝ) ^ 2 * D_X K.1 - c_X) * u + ((K.2 : ℝ) ^ 2 * D_Y K.2 - c_Y) * v|
      ≤ |((K.1 : ℝ) ^ 2 * D_X K.1 - c_X) * u| + |((K.2 : ℝ) ^ 2 * D_Y K.2 - c_Y) * v| :=
        abs_add_le _ _
    _ = |(K.1 : ℝ) ^ 2 * D_X K.1 - c_X| * u + |(K.2 : ℝ) ^ 2 * D_Y K.2 - c_Y| * v := by
        rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_pos hv]
    _ ≤ |(K.1 : ℝ) ^ 2 * D_X K.1 - c_X| * (u + v) + |(K.2 : ℝ) ^ 2 * D_Y K.2 - c_Y| * (u + v) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    _ = (|(K.1 : ℝ) ^ 2 * D_X K.1 - c_X| + |(K.2 : ℝ) ^ 2 * D_Y K.2 - c_Y|) * (u + v) := by ring

/-- High-rate achievability for `matMulMSE` using optimal companding point densities
`λ_X^\star = optimalDensityX fXY` and `λ_Y^\star = optimalDensityY fXY`:
`matMulMSE μ Q_X^\star Q_Y^\star A B = m n k (I_X^3 / (12 K_X^2) + I_Y^3 / (12 K_Y^2)) +
o(K_X^{-2} + K_Y^{-2})` along `atTop ×ˢ atTop`. -/
theorem matMulMSE_optimalCompanding_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m k n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin k) ℝ) (B : Ω → Matrix (Fin k) (Fin n) ℝ)
    (X Y : Fin k → Ω → ℝ) (X₀ Y₀ : Ω → ℝ) (fXY : ℝ → ℝ → ℝ)
    (hModel : IsPairIIDModel μ A B X Y X₀ Y₀)
    (hLaw : HasLaw (fun ω ↦ (X₀ ω, Y₀ ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fXY p.1 p.2))) μ)
    (hReg : IsHighRateRegularJointDensity fXY)
    (hComp : IsCompandingRegularPair fXY (optimalDensityX fXY) (optimalDensityY fXY)) :
    Tendsto (fun K : ℕ × ℕ ↦
      (matMulMSE μ (compandingQuantizer (optimalDensityX fXY) K.1)
          (compandingQuantizer (optimalDensityY fXY) K.2) A B -
        (m : ℝ) * (n : ℝ) * (k : ℝ) *
          ((integralConstX fXY) ^ 3 / (12 * (K.1 : ℝ) ^ 2) +
            (integralConstY fXY) ^ 3 / (12 * (K.2 : ℝ) ^ 2))) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨hIntX, hIntX2, hIntY, hIntY2⟩ := integrable_weighted_marginals_of_hasLaw μ X₀ Y₀ fXY
    hLaw hReg hModel.hasFiniteFourPlusEpsMoments
  have hdec := two_scalar_decoupling_companding μ A B X Y X₀ Y₀ fXY
    (optimalDensityX fXY) (optimalDensityY fXY) hModel hLaw hReg hComp
  have hX := (tendsto_optimalWeightedDistortion
    (h := fun x ↦ marginalX fXY x * condSecondMomentX fXY x)
    (hReg.continuous_marginalX.mul hReg.continuous_condSecondMomentX)
    (fun x ↦ mul_pos (hReg.marginalX_pos x) (hReg.condSecondMomentX_pos x)) hIntX hIntX2
    hReg.integrable_cubeRootX
    (optimalDensityX_eq_optimalScalarDensity fXY ▸ hComp.isPointDensity_X)
    (optimalDensityX_eq_optimalScalarDensity fXY ▸ hComp.hasRegularTail_X)).2
  have hY := (tendsto_optimalWeightedDistortion
    (h := fun y ↦ marginalY fXY y * condSecondMomentY fXY y)
    (hReg.continuous_marginalY.mul hReg.continuous_condSecondMomentY)
    (fun y ↦ mul_pos (hReg.marginalY_pos y) (hReg.condSecondMomentY_pos y)) hIntY hIntY2
    hReg.integrable_cubeRootY
    (optimalDensityY_eq_optimalScalarDensity fXY ▸ hComp.isPointDensity_Y)
    (optimalDensityY_eq_optimalScalarDensity fXY ▸ hComp.hasRegularTail_Y)).2
  rw [← integralConstX_eq_scalarIntegralConst, ← optimalDensityX_eq_optimalScalarDensity] at hX
  rw [← integralConstY_eq_scalarIntegralConst, ← optimalDensityY_eq_optimalScalarDensity] at hY
  have htwo := ((tendsto_two_var_sub_leading_div hX hY).const_mul ((m : ℝ) * (n : ℝ) * (k : ℝ)))
  rw [mul_zero] at htwo
  have hsum : Tendsto (fun K : ℕ × ℕ ↦
      (matMulMSE μ (compandingQuantizer (optimalDensityX fXY) K.1)
          (compandingQuantizer (optimalDensityY fXY) K.2) A B -
        (m : ℝ) * (n : ℝ) * (k : ℝ) *
          (weightedDistortion (fun x ↦ marginalX fXY x * condSecondMomentX fXY x)
              (compandingQuantizer (optimalDensityX fXY) K.1) +
            weightedDistortion (fun y ↦ marginalY fXY y * condSecondMomentY fXY y)
              (compandingQuantizer (optimalDensityY fXY) K.2))) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) +
      ((m : ℝ) * (n : ℝ) * (k : ℝ)) *
        (((weightedDistortion (fun x ↦ marginalX fXY x * condSecondMomentX fXY x)
              (compandingQuantizer (optimalDensityX fXY) K.1) +
            weightedDistortion (fun y ↦ marginalY fXY y * condSecondMomentY fXY y)
              (compandingQuantizer (optimalDensityY fXY) K.2)) -
          ((integralConstX fXY) ^ 3 / 12 / (K.1 : ℝ) ^ 2 +
            (integralConstY fXY) ^ 3 / 12 / (K.2 : ℝ) ^ 2)) /
          (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2))) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using hdec.add htwo
  exact hsum.congr fun K ↦ by ring

end Papers.arxiv_2603_19559
