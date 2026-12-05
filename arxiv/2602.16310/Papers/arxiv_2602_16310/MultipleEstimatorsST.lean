module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16310.MultipleEstimators
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Generalization to Multiple Estimators: Soft-Thresholding CI & Counterexample (Section 5)

This module formalizes the soft-thresholding confidence interval theorem (`prop:L_ST_multi`,
`eq:L_multi`) from Section 5 of `arXiv:2602.16310v1`, together with an analytic counterexample to
its literal coordinatewise monotonicity claim for $K \ge 2$.

## Main declarations

- `stExcessVec`, `multiDataSTCoverageProb`, `multiDataSTHalfLength`: excess shrinkage vector
  $\bm{u}'$, exact integral coverage formula, and critical value $\hat{L}_{\rm ST}$ (`eq:L_multi`).
- `measureReal_multiDataSTEstimator_eq`, `multiDataSTCoverageProb_neg`,
  `continuous_multiDataSTCoverageProb`, `strictMono_multiDataSTCoverageProb`,
  `tendsto_multiDataSTCoverageProb_atTop`, `thm_L_ST_multi`: exact formula, global reflection
  symmetry $p(-\bm{t}) = p(\bm{t})$, continuity, strict monotonicity in $L$, and the repaired
  general-$K$ version of Theorem `prop:L_ST_multi` (unique solution to the box-infimum equation,
  validity, and shortest symmetric centered CI).
- `multiDataST_not_antitone_abs`, `multiDataST_counterexample_concrete`: compiling analytic
  counterexamples for $K = 2$ showing that for every $\sigma_0 > 0$, $\sigma_1, \sigma_2 > 0$,
  $\alpha \in (0, 1)$, $L > 0$, and $t_1 > 0$,
  $\frac{\partial p}{\partial t_2}(t_1, 0) < 0$ and hence there exists $\varepsilon > 0$ with
  $p(t_1, -\varepsilon) > p(t_1, 0)$ despite $|-\varepsilon| > 0$.

## Source correspondence

Corresponds to Theorem `prop:L_ST_multi` (`Combine.tex` lines 952–977, proof lines 2201–2271) of
`arXiv:2602.16310v1`.

## Formalization Notes

Theorem `prop:L_ST_multi` (`arXiv:2602.16310v1`, `Combine.tex:960`, proof `2263`) states that for
$L > 0$, $\mathrm{P}_{\bm{\Delta}}(|\hat\tau_{\rm ST} - \tau| \le
L(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0)$ is monotonically decreasing in $|\Delta_j|$ for all
$j = 1, \dots, K$, and concludes that the worst-case coverage over $|\Delta_j/\sigma_0| \le b_j$ is
attained at $\bm{\Delta}/\sigma_0 = \bm{b}$. As shown by `multiDataST_not_antitone_abs` and
`multiDataST_counterexample_concrete`, for $K = 2$ and any $t_1 > 0$, the partial derivative at
$t_2 = 0$ is strictly negative, so coverage strictly increases when $\Delta_2$ moves from $0$ to
$-\varepsilon$ (opposite sign to $\Delta_1$). The exact integral formula, global symmetry
$p(-\bm{t}) = p(\bm{t})$, and box-infimum defining equation (`thm_L_ST_multi`) all hold for every
$K$.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Soft-Thresholding Coverage Formula and Repaired Theorem `prop:L_ST_multi` -/

/-- Coordinatewise soft-thresholding excess shrinkage vector
$u'_j = [u_j - (1 + \gamma_j^{-1})^{1/2} c_{\alpha/2} \mathrm{sign}(u_j)]
\mathbf{1}(|u_j| > (1 + \gamma_j^{-1})^{1/2} c_{\alpha/2})$ (Theorem `prop:L_ST_multi`). -/
noncomputable def stExcessVec {K : ℕ} (γ : Fin K → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin K)) : Fin K → ℝ :=
  fun j ↦
    if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |u j|
    then u j - √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) * SignType.sign (u j)
    else 0

theorem stExcessVec_def {K : ℕ} (γ : Fin K → ℝ) (α : ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    stExcessVec γ α u = fun j ↦
      if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |u j|
      then u j - √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) * SignType.sign (u j)
      else 0 := by rfl

/-- Clamping helper $\mathrm{clamp}_c(x) = \max(-c, \min(c, x))$. -/
private noncomputable def clampSym (c x : ℝ) : ℝ := max (-c) (min c x)

/-- For $c > 0$, `x - stExcessVec` coincides with `clampSym c x`. -/
private theorem sub_stExcessVec_eq_clampSym {c x : ℝ} (hc : 0 < c) :
    x - (if c < |x| then x - c * SignType.sign x else 0) = clampSym c x := by
  unfold clampSym
  by_cases h : c < |x|
  · simp only [h, ite_true]
    have hxne : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h; linarith
    rcases lt_or_gt_of_ne hxne with hneg | hpos
    · have hlt : x < -c := by rw [abs_of_neg hneg] at h; linarith
      have hs : (SignType.sign x : ℝ) = -1 := by rw [sign_neg hneg]; norm_num
      rw [hs, min_eq_right (by linarith), max_eq_left hlt.le]; ring
    · have hgt : c < x := by rw [abs_of_pos hpos] at h; linarith
      have hs : (SignType.sign x : ℝ) = 1 := by rw [sign_pos hpos]; norm_num
      rw [hs, min_eq_left hgt.le, max_eq_right (by linarith)]; ring
  · simp only [h, ite_false, sub_zero]
    have hle := abs_le.mp (not_lt.mp h)
    rw [min_eq_right hle.2, max_eq_right hle.1]

/-- `clampSym c` is 1-Lipschitz for every $c \in \mathbb{R}$. -/
private theorem abs_clampSym_sub_le (c x y : ℝ) : |clampSym c x - clampSym c y| ≤ |x - y| := by
  unfold clampSym
  have h1 : |max (-c) (min c x) - max (-c) (min c y)| ≤ |min c x - min c y| := by
    have h := abs_max_sub_max_le_max (-c) (min c x) (-c) (min c y)
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (min c x - min c y))] at h
  have h2 : |min c x - min c y| ≤ |x - y| := by
    have h := abs_min_sub_min_le_max c x c y
    rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h
  exact h1.trans h2

/-- `stExcessVec γ α u j` is odd in `u`: `stExcessVec γ α (-u) j = -stExcessVec γ α u j`. -/
theorem stExcessVec_neg {K : ℕ} (γ : Fin K → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    stExcessVec γ α (-u) j = -stExcessVec γ α u j := by
  unfold stExcessVec
  simp only [PiLp.neg_apply, abs_neg]
  have hsign : (SignType.sign (-u j) : ℝ) = -(SignType.sign (u j) : ℝ) := by
    rcases lt_trichotomy (u j) 0 with hneg | hzero | hpos
    · rw [sign_neg hneg, sign_pos (neg_pos.mpr hneg)]; norm_num
    · rw [hzero, neg_zero, sign_zero]; norm_num
    · rw [sign_pos hpos, sign_neg (neg_lt_zero.mpr hpos)]; norm_num
  rw [hsign]
  split_ifs <;> ring

/-- Continuity of `stExcessVec γ α · j` when $\gamma_j > 0$ and $\alpha \in (0, 1)$. -/
theorem continuous_stExcessVec {K : ℕ} {γ : Fin K → ℝ} {α : ℝ}
    (hγ : ∀ j, 0 < γ j) (hα0 : 0 < α) (hα1 : α < 1) (j : Fin K) :
    Continuous (fun u : EuclideanSpace ℝ (Fin K) ↦ stExcessVec γ α u j) := by
  set c := √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2)
  have hc : 0 < c := by
    have h1 : 0 < 1 + (γ j)⁻¹ := by have := hγ j; positivity
    exact mul_pos (Real.sqrt_pos.mpr h1) (stdNormalUpperQuantile_half_pos hα0 hα1)
  have heq : (fun u : EuclideanSpace ℝ (Fin K) ↦ stExcessVec γ α u j) =
      fun u ↦ u j - clampSym c (u j) := by
    funext u
    have h := sub_stExcessVec_eq_clampSym (x := u j) hc
    unfold stExcessVec; linarith
  rw [heq]
  have hproj : Continuous fun u : EuclideanSpace ℝ (Fin K) ↦ u j :=
    (EuclideanSpace.proj j).continuous
  unfold clampSym
  exact hproj.sub (continuous_const.max (continuous_const.min hproj))

/-- Measurability of `stExcessVec γ α · j` for all parameters. -/
theorem measurable_stExcessVec {K : ℕ} (γ : Fin K → ℝ) (α : ℝ) (j : Fin K) :
    Measurable (fun u : EuclideanSpace ℝ (Fin K) ↦ stExcessVec γ α u j) := by
  unfold stExcessVec
  have hproj : Measurable fun u : EuclideanSpace ℝ (Fin K) ↦ u j :=
    (EuclideanSpace.proj j).continuous.measurable
  have hsign : Measurable fun x : ℝ ↦ (SignType.sign x : ℝ) := by
    have heq : (fun x : ℝ ↦ (SignType.sign x : ℝ)) =
        fun x ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
      funext x
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · have hnot : ¬ (0 < x) := not_lt.mpr hneg.le
        simp [sign_neg hneg, hnot, hneg]
      · simp
      · simp [sign_pos hpos, hpos]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)
  exact Measurable.ite
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hproj))
    (hproj.sub (measurable_const.mul (hsign.comp hproj))) measurable_const

/-- Explicit integral formula for the multiple-estimator soft-thresholding coverage probability
$\mathrm{P}_{\bm{\Delta}/\sigma_0 = \bm{t}}(|\hat\tau_{\rm ST} - \tau| \le
L(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0)$ (Theorem `prop:L_ST_multi`). -/
noncomputable def multiDataSTCoverageProb {K : ℕ} (γ : Fin K → ℝ) (α L : ℝ)
    (t : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∫ u : EuclideanSpace ℝ (Fin K),
    foldedNormalProb L ((∑ j : Fin K, γ j * (t j - stExcessVec γ α u j)) / √(1 + gammaL1 γ)) *
      TauCeti.Probability.multivariateGaussianPDFReal t (diffCovMatrix γ) u

theorem multiDataSTCoverageProb_def {K : ℕ} (γ : Fin K → ℝ) (α L : ℝ)
    (t : EuclideanSpace ℝ (Fin K)) :
    multiDataSTCoverageProb γ α L t =
      ∫ u : EuclideanSpace ℝ (Fin K),
        foldedNormalProb L
          ((∑ j : Fin K, γ j * (t j - stExcessVec γ α u j)) / √(1 + gammaL1 γ)) *
          TauCeti.Probability.multivariateGaussianPDFReal t (diffCovMatrix γ) u := by rfl

/-- Exact coverage probability identity for $\hat\tau_{\rm ST}$ (Theorem `prop:L_ST_multi`). -/
theorem measureReal_multiDataSTEstimator_eq {K : ℕ} {τ σ₀ α L : ℝ} {Δ σ : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hL : 0 ≤ L) :
    (multiDataLaw τ σ₀ Δ σ).real
      {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |multiDataSTEstimator x.1 x.2 σ₀ (gammaVec σ₀ σ) α - τ| ≤
          L * (1 + gammaL1 (gammaVec σ₀ σ)) ^ (-(1 : ℝ) / 2) * σ₀} =
      multiDataSTCoverageProb (gammaVec σ₀ σ) α L (WithLp.toLp 2 fun j ↦ Δ j / σ₀) := by
  set γ := gammaVec σ₀ σ
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγpos j).le
  have hsqG_pos : 0 < √(1 + gammaL1 γ) := Real.sqrt_pos.mpr hGpos
  have hrpow : (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) = (√(1 + gammaL1 γ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hGpos.le]; congr 1; ring
  let g : EuclideanSpace ℝ (Fin K) → ℝ := fun u ↦
    (∑ j : Fin K, γ j * stExcessVec γ α u j) / √(1 + gammaL1 γ)
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (measurable_stExcessVec γ α j)).div_const _
  have hdiff_id : ∀ x : ℝ × EuclideanSpace ℝ (Fin K),
      √(1 + gammaL1 γ) / σ₀ * (multiDataSTEstimator x.1 x.2 σ₀ γ α - τ) =
        √(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ) -
          g (WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀) := fun ⟨t₀, t⟩ ↦ by
    have hst_sub : multiDataSTEstimator t₀ t σ₀ γ α =
        multiDataPWEstimator t₀ t γ -
          ∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
            stExcessVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j := by
      rw [multiDataSTEstimator_def, multiDataPWEstimator_def, stExcessVec_def]
      dsimp only
      have hterm : ∀ j : Fin K,
          γ j / (1 + gammaL1 γ) *
            (if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
              then t j - t₀
              else √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2) *
                SignType.sign (t j - t₀)) =
          γ j / (1 + gammaL1 γ) * (t j - t₀) -
            γ j / (1 + gammaL1 γ) * σ₀ *
              (if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|
                then (t j - t₀) / σ₀ -
                  √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) *
                    SignType.sign ((t j - t₀) / σ₀)
                else 0) := fun j ↦ by
        have hcond : (|t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)) ↔
            ¬ (√(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|) := by
          rw [not_lt, abs_div, abs_of_pos h₀, div_le_iff₀ h₀]
          constructor <;> intro h <;> linarith
        have hsign : SignType.sign ((t j - t₀) / σ₀) = SignType.sign (t j - t₀) := by
          rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr h₀), mul_one]
        by_cases hc : √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|
        · have hc' : ¬ (|t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)) :=
            fun h ↦ hcond.mp h hc
          simp only [hc, hc', ite_true, ite_false, hsign]
          field_simp [h₀.ne']; ring
        · have hc' : |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2) :=
            hcond.mpr hc
          simp only [hc, hc', ite_true, ite_false, mul_zero, sub_zero]
      calc
        t₀ + ∑ j : Fin K, γ j / (1 + gammaL1 γ) *
            (if |t j - t₀| ≤ √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2)
              then t j - t₀
              else √(1 + (γ j)⁻¹) * σ₀ * stdNormalUpperQuantile (α / 2) *
                SignType.sign (t j - t₀))
          = t₀ + ∑ j : Fin K, (γ j / (1 + gammaL1 γ) * (t j - t₀) -
              γ j / (1 + gammaL1 γ) * σ₀ *
                (if √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) < |(t j - t₀) / σ₀|
                  then (t j - t₀) / σ₀ -
                    √(1 + (γ j)⁻¹) * stdNormalUpperQuantile (α / 2) *
                      SignType.sign ((t j - t₀) / σ₀)
                  else 0)) := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = _ := by rw [Finset.sum_sub_distrib]; ring
    rw [hst_sub]
    dsimp only [g]
    have hmul : √(1 + gammaL1 γ) / σ₀ *
        (∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
          stExcessVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) =
        (∑ j : Fin K, γ j * stExcessVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) /
          √(1 + gammaL1 γ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : √(1 + gammaL1 γ) ^ 2 = 1 + gammaL1 γ := Real.sq_sqrt hGpos.le
      field_simp [h₀.ne', hGpos.ne', hsqG_pos.ne']; rw [hsq]
    linarith [show √(1 + gammaL1 γ) / σ₀ *
        (multiDataPWEstimator t₀ t γ -
          (∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
            stExcessVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) - τ) =
        √(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator t₀ t γ - τ) -
          √(1 + gammaL1 γ) / σ₀ *
            (∑ j : Fin K, γ j / (1 + gammaL1 γ) * σ₀ *
              stExcessVec γ α (WithLp.toLp 2 fun j ↦ (t j - t₀) / σ₀) j) by ring]
  have hset : {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |multiDataSTEstimator x.1 x.2 σ₀ γ α - τ| ≤ L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} =
      {x : ℝ × EuclideanSpace ℝ (Fin K) |
        |√(1 + gammaL1 γ) / σ₀ * (multiDataPWEstimator x.1 x.2 γ - τ) -
          g (WithLp.toLp 2 fun j : Fin K ↦ (x.2 j - x.1) / σ₀)| ≤ L} := by
    ext x
    simp only [mem_ofPred_eq, ← hdiff_id x, abs_mul, abs_of_pos (div_pos hsqG_pos h₀), hrpow]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (div_pos hsqG_pos h₀).le
      calc
        √(1 + gammaL1 γ) / σ₀ * |multiDataSTEstimator x.1 x.2 σ₀ γ α - τ|
          ≤ √(1 + gammaL1 γ) / σ₀ * (L * (√(1 + gammaL1 γ))⁻¹ * σ₀) := this
        _ = L := by field_simp [h₀.ne', hsqG_pos.ne']
    · intro h
      have hpos : 0 < (√(1 + gammaL1 γ))⁻¹ * σ₀ := by positivity
      have := mul_le_mul_of_nonneg_left h hpos.le
      calc
        |multiDataSTEstimator x.1 x.2 σ₀ γ α - τ|
          = (√(1 + gammaL1 γ))⁻¹ * σ₀ *
              (√(1 + gammaL1 γ) / σ₀ * |multiDataSTEstimator x.1 x.2 σ₀ γ α - τ|) := by
            field_simp [h₀.ne', hsqG_pos.ne']
        _ ≤ (√(1 + gammaL1 γ))⁻¹ * σ₀ * L := this
        _ = L * (√(1 + gammaL1 γ))⁻¹ * σ₀ := by ring
  rw [hset, measureReal_stdError_eq_integral h₀ hσ hL hg]
  unfold multiDataSTCoverageProb
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have harg : (∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ) - g u =
      (∑ j : Fin K, γ j * (Δ j / σ₀ - stExcessVec γ α u j)) / √(1 + gammaL1 γ) := by
    dsimp only [g]; rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change foldedNormalProb L ((∑ j : Fin K, γ j * (Δ j / σ₀)) / √(1 + gammaL1 γ) - g u) * _ = _
  rw [harg]

/-- Global reflection symmetry $p(-\bm{t}) = p(\bm{t})$ of the soft-thresholding coverage
probability (Theorem `prop:L_ST_multi`). -/
theorem multiDataSTCoverageProb_neg {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (α L : ℝ) (t : EuclideanSpace ℝ (Fin K)) :
    multiDataSTCoverageProb γ α L (-t) = multiDataSTCoverageProb γ α L t := by
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  rw [multiDataSTCoverageProb_def, multiDataSTCoverageProb_def,
    integral_mul_multivariateGaussianPDFReal_eq_centered hV (-t),
    integral_mul_multivariateGaussianPDFReal_eq_centered hV t]
  have hneg_map :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ)).map (fun z ↦ -z) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin K)) hV.posSemidef (-1 : Matrix (Fin K) (Fin K) ℝ) 0
    have hfun : (fun x : EuclideanSpace ℝ (Fin K) ↦
        (-1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x + 0) = fun x ↦ -x := by
      funext x; simp
    simpa [hfun] using h
  have hf_meas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin K) ↦ foldedNormalProb L
        ((∑ j : Fin K, γ j * ((-t) j - stExcessVec γ α (z + (-t)) j)) / √(1 + gammaL1 γ)))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ)).map fun z ↦ -z) :=
    (continuous_foldedNormalProb.measurable.comp (measurable_const.prodMk
      ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_const.sub
        ((measurable_stExcessVec γ α j).comp (measurable_id.add measurable_const)))).div_const
        _))).aestronglyMeasurable
  conv_lhs => rw [← hneg_map]
  rw [integral_map (by fun_prop) hf_meas]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have harg : (∑ j : Fin K, γ j * ((-t) j - stExcessVec γ α (-z + -t) j)) / √(1 + gammaL1 γ) =
      -((∑ j : Fin K, γ j * (t j - stExcessVec γ α (z + t) j)) / √(1 + gammaL1 γ)) := by
    have hsum_neg : -z + -t = -(z + t) := by abel
    rw [hsum_neg, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stExcessVec_neg, PiLp.neg_apply]; ring
  dsimp only
  rw [harg, foldedNormalProb_neg]

/-- Continuity of `multiDataSTCoverageProb γ α` jointly in `(L, t)` for $\gamma_j > 0$ and
$\alpha \in (0, 1)$. -/
theorem continuous_multiDataSTCoverageProb {K : ℕ} {γ : Fin K → ℝ} {α : ℝ}
    (hγ : ∀ j, 0 < γ j) (hα0 : 0 < α) (hα1 : α < 1) :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦
      multiDataSTCoverageProb γ α q.1 q.2 := by
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  have hrew : ∀ q : ℝ × EuclideanSpace ℝ (Fin K),
      multiDataSTCoverageProb γ α q.1 q.2 =
        ∫ z : EuclideanSpace ℝ (Fin K),
          foldedNormalProb q.1
            ((∑ j : Fin K, γ j * (q.2 j - stExcessVec γ α (z + q.2) j)) / √(1 + gammaL1 γ))
          ∂(multivariateGaussian 0 (diffCovMatrix γ)) := fun q ↦
    integral_mul_multivariateGaussianPDFReal_eq_centered hV q.2 _
  simp_rw [hrew]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro ⟨L, t⟩
    exact (continuous_foldedNormalProb.measurable.comp (measurable_const.prodMk
      ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_const.sub
        ((measurable_stExcessVec γ α j).comp (measurable_id.add measurable_const)))).div_const _)))
      |>.aestronglyMeasurable
  · intro ⟨L, t⟩
    refine ae_of_all _ fun z ↦ ?_
    set μ := (∑ j : Fin K, γ j * (t j - stExcessVec γ α (z + t) j)) / √(1 + gammaL1 γ)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (foldedNormalProb_lt_one L μ).le⟩
    rw [foldedNormalProb_def]
    linarith [stdNormalCdf_pos (L - μ), stdNormalCdf_lt_one (-L - μ)]
  · refine ae_of_all _ fun z ↦ ?_
    refine continuous_foldedNormalProb.comp (continuous_fst.prodMk (Continuous.div_const ?_ _))
    have hterm : ∀ j : Fin K,
        Continuous fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦
          γ j * (q.2 j - stExcessVec γ α (z + q.2) j) := fun j ↦
      continuous_const.mul (((EuclideanSpace.proj j).continuous.comp continuous_snd).sub
        ((continuous_stExcessVec hγ hα0 hα1 j).comp (continuous_const.add continuous_snd)))
    exact Finset.induction_on (s := (Finset.univ : Finset (Fin K)))
      (by simpa using (continuous_const :
        Continuous fun _ : ℝ × EuclideanSpace ℝ (Fin K) ↦ (0 : ℝ)))
      (fun j s hjs ih ↦ by
        have hadd : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin K) ↦
            γ j * (q.2 j - stExcessVec γ α (z + q.2) j) +
              ∑ i ∈ s, γ i * (q.2 i - stExcessVec γ α (z + q.2) i) :=
          (hterm j).add ih
        simpa [Finset.sum_insert hjs] using hadd)

/-- `multiDataSTCoverageProb` vanishes at $L = 0$. -/
@[simp]
theorem multiDataSTCoverageProb_zero {K : ℕ} (γ : Fin K → ℝ) (α : ℝ)
    (t : EuclideanSpace ℝ (Fin K)) :
    multiDataSTCoverageProb γ α 0 t = 0 := by
  simp [multiDataSTCoverageProb]

/-- Strict monotonicity of `multiDataSTCoverageProb` in $L \in \mathbb{R}$. -/
theorem strictMono_multiDataSTCoverageProb {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (α : ℝ) (t : EuclideanSpace ℝ (Fin K)) :
    StrictMono fun L ↦ multiDataSTCoverageProb γ α L t := by
  intro L₁ L₂ hlt
  dsimp only
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  rw [multiDataSTCoverageProb_def, multiDataSTCoverageProb_def,
    integral_mul_multivariateGaussianPDFReal_eq_centered hV t,
    integral_mul_multivariateGaussianPDFReal_eq_centered hV t]
  have hint : ∀ L : ℝ, Integrable (fun z : EuclideanSpace ℝ (Fin K) ↦
      foldedNormalProb L ((∑ j : Fin K, γ j * (t j - stExcessVec γ α (z + t) j)) /
        √(1 + gammaL1 γ))) (multivariateGaussian 0 (diffCovMatrix γ)) := fun L ↦ by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
    · exact (continuous_foldedNormalProb.measurable.comp (measurable_const.prodMk
        ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_const.sub
          ((measurable_stExcessVec γ α j).comp (measurable_id.add measurable_const)))).div_const
            _))).aestronglyMeasurable
    · set μ := (∑ j : Fin K, γ j * (t j - stExcessVec γ α (z + t) j)) / √(1 + gammaL1 γ)
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, (foldedNormalProb_lt_one L μ).le⟩
      rw [foldedNormalProb_def]
      linarith [stdNormalCdf_pos (L - μ), stdNormalCdf_lt_one (-L - μ)]
  let d : EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦
    foldedNormalProb L₂ ((∑ j : Fin K, γ j * (t j - stExcessVec γ α (z + t) j)) /
        √(1 + gammaL1 γ)) -
      foldedNormalProb L₁ ((∑ j : Fin K, γ j * (t j - stExcessVec γ α (z + t) j)) /
        √(1 + gammaL1 γ))
  have hd_pos : ∀ z, 0 < d z := fun z ↦ sub_pos.mpr (strictMono_foldedNormalProb_left _ hlt)
  have hd_int : Integrable d (multivariateGaussian 0 (diffCovMatrix γ)) := (hint L₂).sub (hint L₁)
  have hdiff_pos : 0 < ∫ z, d z ∂(multivariateGaussian 0 (diffCovMatrix γ)) := by
    refine lt_of_le_of_ne (integral_nonneg fun z ↦ (hd_pos z).le) fun hzero ↦ ?_
    have hae := (integral_eq_zero_iff_of_nonneg (fun z ↦ (hd_pos z).le) hd_int).mp hzero.symm
    have hfalse : ∀ᵐ _ : EuclideanSpace ℝ (Fin K)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (diffCovMatrix γ)), False := by
      filter_upwards [hae] with z hz; exact (hd_pos z).ne' hz
    have hmeas := ae_iff.mp hfalse; simp at hmeas
  dsimp only [d] at hdiff_pos
  rw [integral_sub (hint L₂) (hint L₁)] at hdiff_pos
  linarith

/-- `multiDataSTCoverageProb γ α L t → 1` as $L \to +\infty$. -/
theorem tendsto_multiDataSTCoverageProb_atTop {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ j, 0 < γ j) (α : ℝ) (t : EuclideanSpace ℝ (Fin K)) :
    Tendsto (fun L ↦ multiDataSTCoverageProb γ α L t) atTop (𝓝 1) := by
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  simp_rw [multiDataSTCoverageProb_def, integral_mul_multivariateGaussianPDFReal_eq_centered hV t]
  have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin K), (1 : ℝ)
      ∂(multivariateGaussian 0 (diffCovMatrix γ)) := by simp
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) (ae_of_all _ fun z ↦ tendsto_foldedNormalProb_left_atTop _)
  · refine Eventually.of_forall fun L ↦ ?_
    exact (continuous_foldedNormalProb.measurable.comp (measurable_const.prodMk
      ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_const.sub
        ((measurable_stExcessVec γ α j).comp (measurable_id.add measurable_const)))).div_const _)))
      |>.aestronglyMeasurable
  · refine eventually_atTop.mpr ⟨0, fun L hL ↦ ae_of_all _ fun z ↦ ?_⟩
    rw [Real.norm_of_nonneg (foldedNormalProb_nonneg hL _)]
    exact (foldedNormalProb_lt_one _ _).le

/-- The soft-thresholding critical value $\hat{L}_{\rm ST}(\bm{b}, \zeta, \bm{\gamma}, \alpha)$
defined by equation `eq:L_multi`. -/
noncomputable def multiDataSTHalfLength {K : ℕ} (b γ : Fin K → ℝ) (ζ α : ℝ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ 1 - ζ ≤
    sInf ((multiDataSTCoverageProb γ α L) ''
      {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j})}

theorem multiDataSTHalfLength_def {K : ℕ} (b γ : Fin K → ℝ) (ζ α : ℝ) :
    multiDataSTHalfLength b γ ζ α =
      sInf {L : ℝ | 0 ≤ L ∧ 1 - ζ ≤
        sInf ((multiDataSTCoverageProb γ α L) ''
          {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j})} := by rfl

/-- **Repaired Theorem `prop:L_ST_multi`** (`Combine.tex:959-974`): for $\zeta, \alpha \in (0, 1)$,
$\sigma_0 > 0$, $\sigma_j > 0$, and $b_j \ge 0$, $\hat{L}_{\rm ST} > 0$ (from `eq:L_multi`) is the
unique nonnegative solution to the worst-case box-infimum equation
$\inf_{\bm{\Delta} : |\Delta_j/\sigma_0| \le b_j}
  \mathrm{P}_{\bm{\Delta}}(|\hat\tau_{\rm ST} - \tau| \le L(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0)
  = 1 - \zeta$,
and $[\hat\tau_{\rm ST} - \hat{L}_{\rm ST}(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0,
  \hat\tau_{\rm ST} + \hat{L}_{\rm ST}(1 + \|\bm{\gamma}\|_1)^{-1/2}\sigma_0]$
is the shortest symmetric centered confidence interval satisfying `IsValidMultiDataCI`. -/
theorem thm_L_ST_multi {K : ℕ} {τ σ₀ ζ α : ℝ} {σ b : Fin K → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hb : ∀ j, 0 ≤ b j)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    let γ := gammaVec σ₀ σ
    let Lhat := multiDataSTHalfLength b γ ζ α
    let infCov : ℝ → ℝ := fun L ↦
      sInf {p : ℝ | ∃ Δ : Fin K → ℝ, (∀ j, |Δ j / σ₀| ≤ b j) ∧
        p = (multiDataLaw τ σ₀ Δ σ).real
          {x : ℝ × EuclideanSpace ℝ (Fin K) |
            |multiDataSTEstimator x.1 x.2 σ₀ γ α - τ| ≤
              L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀}}
    0 < Lhat ∧
    infCov Lhat = 1 - ζ ∧
    (∀ L : ℝ, 0 ≤ L → infCov L = 1 - ζ → L = Lhat) ∧
    IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataSTEstimator t₀ t σ₀ γ α)
      (fun b' ζ' _ _ ↦
        Icc (-(multiDataSTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
            (multiDataSTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)) ∧
    (∀ c : ℝ, 0 ≤ c →
      IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataSTEstimator t₀ t σ₀ γ α)
        (fun _ _ _ _ ↦ Icc (-c) c) →
      Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c) := by
  intro γ Lhat infCov
  have hγpos : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγpos j).le
  have hscale_pos : 0 < (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ := by
    have : 0 < (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hGpos _; positivity
  have hinf_eq : ∀ L : ℝ, 0 ≤ L →
      infCov L = sInf ((multiDataSTCoverageProb γ α L) ''
        {t : EuclideanSpace ℝ (Fin K) | ∀ j, |t j| ≤ b j}) := fun L hL ↦ by
    dsimp only [infCov]; congr 1; ext p; simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨Δ, hΔ, rfl⟩
      exact ⟨WithLp.toLp 2 fun j ↦ Δ j / σ₀, fun j ↦ hΔ j,
        (measureReal_multiDataSTEstimator_eq h₀ hσ hL).symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun j ↦ σ₀ * t j, fun j ↦ by rw [mul_div_cancel_left₀ _ h₀.ne']; exact ht j, ?_⟩
      rw [measureReal_multiDataSTEstimator_eq h₀ hσ hL]
      have ht_eq : (WithLp.toLp 2 fun j ↦ σ₀ * t j / σ₀) = t := by
        apply PiLp.ext; intro j; exact mul_div_cancel_left₀ _ h₀.ne'
      rw [ht_eq]
  rcases existsUnique_inf_coverage_eq (isCompact_biasBox b) (nonempty_biasBox hb)
      (continuous_multiDataSTCoverageProb hγpos hα0 hα1)
      (fun t _ ↦ multiDataSTCoverageProb_zero γ α t)
      (fun t _ ↦ strictMono_multiDataSTCoverageProb hγpos α t)
      (fun t _ ↦ tendsto_multiDataSTCoverageProb_atTop hγpos α t) hζ0 hζ1 with
    ⟨_, _, _, _, hLpos, hLeq, hLuniq, hLmin⟩
  have hinfLhat : infCov Lhat = 1 - ζ := by rw [hinf_eq Lhat hLpos.le]; exact hLeq
  have huniq : ∀ L : ℝ, 0 ≤ L → infCov L = 1 - ζ → L = Lhat := fun L hL hcov ↦ by
    rw [hinf_eq L hL] at hcov; exact hLuniq L hL hcov
  have hvalid : IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataSTEstimator t₀ t σ₀ γ α)
      (fun b' ζ' _ _ ↦
        Icc (-(multiDataSTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
            (multiDataSTHalfLength b' γ ζ' α * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)) := by
    have hset_eq : {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataSTEstimator x.1 x.2 σ₀ γ α - τ ∈
            Icc (-(Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀))
                (Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)} =
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          |multiDataSTEstimator x.1 x.2 σ₀ γ α - τ| ≤
            Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} := by
      ext x; simp [abs_le]
    rw [IsValidMultiDataCI_def]
    dsimp only [Lhat] at hset_eq
    simp_rw [hset_eq]; exact hinfLhat.ge
  have hshort : ∀ c : ℝ, 0 ≤ c →
      IsValidMultiDataCI τ σ₀ σ b ζ (fun t₀ t ↦ multiDataSTEstimator t₀ t σ₀ γ α)
        (fun _ _ _ _ ↦ Icc (-c) c) →
      Lhat * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ ≤ c := by
    intro c hc hvalc
    let L := c / ((1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀)
    have hLnonneg : 0 ≤ L := div_nonneg hc hscale_pos.le
    have hc_eq : c = L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀ := by
      dsimp only [L]; field_simp [hscale_pos.ne']
    have hset_eq : {x : ℝ × EuclideanSpace ℝ (Fin K) |
          multiDataSTEstimator x.1 x.2 σ₀ γ α - τ ∈ Icc (-c) c} =
        {x : ℝ × EuclideanSpace ℝ (Fin K) |
          |multiDataSTEstimator x.1 x.2 σ₀ γ α - τ| ≤
            L * (1 + gammaL1 γ) ^ (-(1 : ℝ) / 2) * σ₀} := by
      ext x; rw [hc_eq]; simp [abs_le]
    rw [IsValidMultiDataCI_def] at hvalc
    simp_rw [hset_eq] at hvalc
    change 1 - ζ ≤ infCov L at hvalc
    rw [hinf_eq L hLnonneg] at hvalc
    have hLL : Lhat ≤ L := hLmin L hLnonneg hvalc
    have := mul_le_mul_of_nonneg_right hLL hscale_pos.le
    linarith [hc_eq]
  exact ⟨hLpos, hinfLhat, huniq, hvalid, hshort⟩

/-! ### $K = 2$ Analytic Derivative Formula and Counterexample -/

/-- The partial derivative $\partial_\mu H(L, \mu) = \phi(L + \mu) - \phi(L - \mu)$. -/
private noncomputable def hDeriv (L μ : ℝ) : ℝ :=
  stdNormalPdf (L + μ) - stdNormalPdf (L - μ)

private theorem hDeriv_neg (L μ : ℝ) : hDeriv L (-μ) = -hDeriv L μ := by
  unfold hDeriv
  have h1 : L + -μ = L - μ := by ring
  have h2 : L - -μ = L + μ := by ring
  rw [h1, h2]; ring

private theorem hDeriv_neg_of_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    hDeriv L μ < 0 := by
  unfold hDeriv
  have habs : |L - μ| < |L + μ| := by
    rw [abs_of_pos (show 0 < L + μ by linarith), abs_lt]; constructor <;> linarith
  linarith [stdNormalPdf_lt_of_abs_lt habs]

private theorem abs_hDeriv_le (L μ : ℝ) : |hDeriv L μ| ≤ 2 * stdNormalPdf 0 := by
  unfold hDeriv
  have hle : ∀ x : ℝ, stdNormalPdf x ≤ stdNormalPdf 0 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact le_rfl
    · exact (stdNormalPdf_lt_of_abs_lt (by simpa using abs_pos.mpr hx)).le
  have h1 : 0 < stdNormalPdf (L + μ) := stdNormalPdf_pos _
  have h2 : 0 < stdNormalPdf (L - μ) := stdNormalPdf_pos _
  have h3 := hle (L + μ)
  have h4 := hle (L - μ)
  rw [abs_le]; constructor <;> linarith

/-- Lipschitz bound on $m \mapsto H(L, m)$. -/
private theorem abs_foldedNormalProb_sub_le (L m₁ m₂ : ℝ) :
    |foldedNormalProb L m₁ - foldedNormalProb L m₂| ≤ 2 * stdNormalPdf 0 * |m₁ - m₂| := by
  let K : ℝ≥0 := ⟨2 * stdNormalPdf 0, by have := stdNormalPdf_pos 0; positivity⟩
  have hlip : LipschitzWith K (fun m ↦ foldedNormalProb L m) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun m ↦ (hasDerivAt_foldedNormalProb_right L m).differentiableAt)
      (fun m ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      (hasDerivAt_foldedNormalProb_right L m).deriv]
    exact abs_hDeriv_le L m
  have h := hlip.dist_le_mul m₁ m₂
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h

/-- Bivariate Gaussian decomposition of `multivariateGaussian 0 (diffCovMatrix γ)` for $K = 2$:
$Z_1 \sim N(0, v_1)$ and $Z_2 = \rho Z_1 + \sigma_c W$ with $W \sim N(0, 1)$ independent of $Z_1$,
where $v_1 = 1 + \gamma_0^{-1}$, $\rho = 1 / v_1$, and
$\sigma_c = \sqrt{1 + \gamma_1^{-1} - 1 / v_1}$. -/
private theorem bivariate_diffCov_decomposition {γ : Fin 2 → ℝ} (hγ : ∀ j, 0 < γ j) :
    let v₁ : ℝ := 1 + (γ 0)⁻¹
    let ρ : ℝ := v₁⁻¹
    let v₂c : ℝ := 1 + (γ 1)⁻¹ - v₁⁻¹
    0 < v₁ ∧ 0 < v₂c ∧
    ((gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, ρ * p.1 + √v₂c * p.2]) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diffCovMatrix γ) := by
  intro v₁ ρ v₂c
  have hγ0 : 0 < γ 0 := hγ 0
  have hγ1 : 0 < γ 1 := hγ 1
  have hv₁ : 0 < v₁ := by dsimp only [v₁]; positivity
  have hv₁_gt1 : 1 < v₁ := by dsimp only [v₁]; linarith [inv_pos.mpr hγ0]
  have hρ_lt1 : v₁⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hv₁_gt1))
  have hv₂c : 0 < v₂c := by dsimp only [v₂c]; linarith [inv_pos.mpr hγ1]
  refine ⟨hv₁, hv₂c, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![√v₁, 0], ![ρ * √v₁, √v₂c]]
  have hstd : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (√v₁ * x 0, x 1)) =
      (gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 1) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hcomp : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (√v₁ * x 0, x 1)) ∘ WithLp.toLp 2) =
        Prod.map (fun x ↦ √v₁ * x) id ∘ (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) := by
      funext v; rfl
    rw [hcomp, ← Measure.map_map ((by fun_prop : Measurable fun x : ℝ ↦ √v₁ * x).prodMap
        measurable_id) (MeasurableEquiv.piFinTwo _).measurable]
    have hpi : (Measure.pi fun i : Fin 2 ↦ (gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1 :
        Measure ℝ)).map (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      have hm : (fun i : Fin 2 ↦ (gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1 : Measure ℝ)) =
          fun _ : Fin 2 ↦ gaussianReal 0 1 := by funext i; simp
      rw [hm]
      exact (MeasureTheory.measurePreserving_piFinTwo
        (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ))).map_eq
    rw [hpi, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    congr 1
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mk, Real.sq_sqrt hv₁.le, Real.coe_toNNReal _ hv₁.le]
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![p.1, ρ * p.1 + √v₂c * p.2]
  have hF_meas : Measurable F :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_fst
      · exact (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
  rw [← hstd, Measure.map_map hF_meas (by fun_prop)]
  have hFA : (F ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦ (√v₁ * x 0, x 1)) =
      fun x ↦ A.toEuclideanLin x + 0 := by
    funext x; apply PiLp.ext; intro i
    fin_cases i
    · simp [F, A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [F, A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
  rw [hFA, TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one A 0]
  simp only [map_zero, add_zero, Matrix.mul_one]
  congr 1
  ext i j
  rw [diffCovMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, ite_true, ite_false, Fin.reduceEq, mul_zero, zero_mul, add_zero]
  · exact Real.mul_self_sqrt hv₁.le
  · calc √v₁ * (ρ * √v₁) = ρ * (√v₁ * √v₁) := by ring
      _ = v₁⁻¹ * v₁ := by rw [Real.mul_self_sqrt hv₁.le]
      _ = 1 := inv_mul_cancel₀ hv₁.ne'
  · calc ρ * √v₁ * √v₁ = ρ * (√v₁ * √v₁) := by ring
      _ = v₁⁻¹ * v₁ := by rw [Real.mul_self_sqrt hv₁.le]
      _ = 1 := inv_mul_cancel₀ hv₁.ne'
  · calc ρ * √v₁ * (ρ * √v₁) + √v₂c * √v₂c
        = ρ ^ 2 * (√v₁ * √v₁) + v₂c := by rw [Real.mul_self_sqrt hv₂c.le]; ring
      _ = v₁⁻¹ ^ 2 * v₁ + (1 + (γ 1)⁻¹ - v₁⁻¹) := by rw [Real.mul_self_sqrt hv₁.le]
      _ = 1 + (γ 1)⁻¹ := by field_simp [hv₁.ne']; ring

/-- Marginal-conditional weight function
$q(z_1) = \phi_{0, v_1}(z_1) \cdot \mathrm{P}(|\rho z_1 + \sigma_c W + t_2| < c_2)$
(at $t_2 = 0$, $q(z_1)$ is positive, even, and strictly decreasing in $|z_1|$). -/
private noncomputable def condAcceptWeight (v₁ ρ σc c₂ t₂ z₁ : ℝ) : ℝ :=
  gaussianPDFReal 0 v₁.toNNReal z₁ *
    (stdNormalCdf ((c₂ - t₂ - ρ * z₁) / σc) - stdNormalCdf ((-c₂ - t₂ - ρ * z₁) / σc))

/-- At $t_2 = 0$, the conditional acceptance probability is even and strictly decreasing in
$|z_1|$. -/
private theorem condAcceptWeight_zero_even {v₁ ρ σc c₂ : ℝ} (z₁ : ℝ) :
    condAcceptWeight v₁ ρ σc c₂ 0 (-z₁) = condAcceptWeight v₁ ρ σc c₂ 0 z₁ := by
  unfold condAcceptWeight
  have hpdf : gaussianPDFReal 0 v₁.toNNReal (-z₁) =
      gaussianPDFReal 0 v₁.toNNReal z₁ :=
    TauCeti.Probability.gaussianPDFReal_zero_neg _ z₁
  have hcdf : stdNormalCdf ((c₂ - 0 - ρ * -z₁) / σc) - stdNormalCdf ((-c₂ - 0 - ρ * -z₁) / σc) =
      stdNormalCdf ((c₂ - 0 - ρ * z₁) / σc) - stdNormalCdf ((-c₂ - 0 - ρ * z₁) / σc) := by
    have h1 : (c₂ - 0 - ρ * -z₁) / σc = -((-c₂ - 0 - ρ * z₁) / σc) := by ring
    have h2 : (-c₂ - 0 - ρ * -z₁) / σc = -((c₂ - 0 - ρ * z₁) / σc) := by ring
    rw [h1, h2, stdNormalCdf_neg, stdNormalCdf_neg]; ring
  rw [hpdf, hcdf]

/-- At $t_2 = 0$, `condAcceptWeight` is strictly positive for all $z_1$. -/
private theorem condAcceptWeight_zero_pos {v₁ ρ σc c₂ : ℝ}
    (hv₁ : 0 < v₁) (hσc : 0 < σc) (hc₂ : 0 < c₂) (z₁ : ℝ) :
    0 < condAcceptWeight v₁ ρ σc c₂ 0 z₁ := by
  unfold condAcceptWeight
  have hvne : v₁.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ hv₁.le, NNReal.coe_zero] at this; linarith
  have hpdf : 0 < gaussianPDFReal 0 v₁.toNNReal z₁ :=
    gaussianPDFReal_pos 0 _ z₁ hvne
  have hlt : (-c₂ - 0 - ρ * z₁) / σc < (c₂ - 0 - ρ * z₁) / σc :=
    div_lt_div_of_pos_right (by linarith) hσc
  have hdiff : 0 < stdNormalCdf ((c₂ - 0 - ρ * z₁) / σc) -
      stdNormalCdf ((-c₂ - 0 - ρ * z₁) / σc) :=
    sub_pos.mpr (strictMono_stdNormalCdf hlt)
  exact mul_pos hpdf hdiff

/-- At $t_2 = 0$, `condAcceptWeight` is strictly decreasing in $|z_1|$:
for $|b| < |a|$, `condAcceptWeight ... a < condAcceptWeight ... b`. -/
private theorem condAcceptWeight_zero_lt_of_abs_lt {v₁ ρ σc c₂ a b : ℝ}
    (hv₁ : 0 < v₁) (hρ : 0 < ρ) (hσc : 0 < σc) (hc₂ : 0 < c₂) (hab : |b| < |a|) :
    condAcceptWeight v₁ ρ σc c₂ 0 a < condAcceptWeight v₁ ρ σc c₂ 0 b := by
  -- Use `foldedNormalProb (c₂ / σc) (ρ * z / σc)` for the second factor.
  have hfactor : ∀ z : ℝ,
      stdNormalCdf ((c₂ - 0 - ρ * z) / σc) - stdNormalCdf ((-c₂ - 0 - ρ * z) / σc) =
        foldedNormalProb (c₂ / σc) (ρ * z / σc) := fun z ↦ by
    rw [foldedNormalProb_def]
    congr 1 <;> congr 1 <;> ring
  unfold condAcceptWeight
  rw [hfactor a, hfactor b]
  have hvne : v₁.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ hv₁.le, NNReal.coe_zero] at this; linarith
  have hpdf_lt : gaussianPDFReal 0 v₁.toNNReal a <
      gaussianPDFReal 0 v₁.toNNReal b := by
    rw [gaussianPDFReal_def]
    dsimp only
    have hvcoe : (v₁.toNNReal : ℝ) = v₁ := Real.coe_toNNReal v₁ hv₁.le
    rw [hvcoe]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    refine Real.exp_lt_exp.mpr ?_
    have hsq : b ^ 2 < a ^ 2 := sq_lt_sq.mpr hab
    simp only [sub_zero]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hfold_le : foldedNormalProb (c₂ / σc) (ρ * a / σc) ≤
      foldedNormalProb (c₂ / σc) (ρ * b / σc) := by
    refine foldedNormalProb_le_of_abs_le (div_pos hc₂ hσc).le ?_
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hρ, abs_of_pos hσc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab.le hρ.le) hσc.le
  have hfold_pos : 0 < foldedNormalProb (c₂ / σc) (ρ * a / σc) := by
    have := strictMono_foldedNormalProb_left (ρ * a / σc) (div_pos hc₂ hσc)
    simpa using this
  have hpdf_pos : 0 < gaussianPDFReal 0 v₁.toNNReal b :=
    gaussianPDFReal_pos 0 _ b hvne
  calc
    gaussianPDFReal 0 v₁.toNNReal a * foldedNormalProb (c₂ / σc) (ρ * a / σc)
      < gaussianPDFReal 0 v₁.toNNReal b * foldedNormalProb (c₂ / σc) (ρ * a / σc) :=
        mul_lt_mul_of_pos_right hpdf_lt hfold_pos
    _ ≤ gaussianPDFReal 0 v₁.toNNReal b * foldedNormalProb (c₂ / σc) (ρ * b / σc) :=
        mul_le_mul_of_nonneg_left hfold_le hpdf_pos.le

/-- Core partial derivative theorem for $K = 2$:
$\frac{\partial}{\partial t_2} p_{\rm ST}(t_1, t_2) =
s_2 \int_{\mathbb{R}^2} H_2'(L, s_1 (\mathrm{clamp}_{c_1}(z_1 + t_1) - z_1) +
s_2 (\mathrm{clamp}_{c_2}(z_2 + t_2) - z_2)) \mathbf{1}_{|z_2 + t_2| < c_2}
\,d\mathrm{N}(0, V)(z)$. -/
private theorem hasDerivAt_multiDataSTCoverageProb_snd {γ : Fin 2 → ℝ} {α L : ℝ}
    (hγ : ∀ j, 0 < γ j) (hα0 : 0 < α) (hα1 : α < 1) (t₁ t₂ : ℝ) :
    let s₀ := γ 0 / √(1 + gammaL1 γ)
    let s₁ := γ 1 / √(1 + gammaL1 γ)
    let c₀ := √(1 + (γ 0)⁻¹) * stdNormalUpperQuantile (α / 2)
    let c₁ := √(1 + (γ 1)⁻¹) * stdNormalUpperQuantile (α / 2)
    HasDerivAt (fun s : ℝ ↦ multiDataSTCoverageProb γ α L (WithLp.toLp 2 ![t₁, s]))
      (∫ z : EuclideanSpace ℝ (Fin 2),
        (if |z 1 + t₂| < c₁ then
          hDeriv L (s₀ * (clampSym c₀ (z 0 + t₁) - z 0) +
            s₁ * (clampSym c₁ (z 1 + t₂) - z 1)) * s₁
        else 0) ∂(multivariateGaussian 0 (diffCovMatrix γ))) t₂ := by
  intro s₀ s₁ c₀ c₁
  have hV : (diffCovMatrix γ).PosDef := posDef_diffCovMatrix hγ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγ j).le
  have hc₀ : 0 < c₀ := mul_pos (Real.sqrt_pos.mpr (by have := hγ 0; positivity))
    (stdNormalUpperQuantile_half_pos hα0 hα1)
  have hc₁ : 0 < c₁ := mul_pos (Real.sqrt_pos.mpr (by have := hγ 1; positivity))
    (stdNormalUpperQuantile_half_pos hα0 hα1)
  have hs₁ : 0 < s₁ := div_pos (hγ 1) (Real.sqrt_pos.mpr hGpos)
  -- Express integrand in terms of `clampSym`.
  let μfun : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s z ↦
    s₀ * (clampSym c₀ (z 0 + t₁) - z 0) + s₁ * (clampSym c₁ (z 1 + s) - z 1)
  have hrew : (fun s : ℝ ↦ multiDataSTCoverageProb γ α L (WithLp.toLp 2 ![t₁, s])) =
      fun s ↦ ∫ z : EuclideanSpace ℝ (Fin 2), foldedNormalProb L (μfun s z)
        ∂(multivariateGaussian 0 (diffCovMatrix γ)) := by
    funext s
    rw [multiDataSTCoverageProb_def,
      integral_mul_multivariateGaussianPDFReal_eq_centered hV (WithLp.toLp 2 ![t₁, s])]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    congr 1
    rw [Fin.sum_univ_two, add_div]
    have h0 : γ 0 * (t₁ - stExcessVec γ α (z + WithLp.toLp 2 ![t₁, s]) 0) / √(1 + gammaL1 γ) =
        s₀ * (clampSym c₀ (z 0 + t₁) - z 0) := by
      have hcl := sub_stExcessVec_eq_clampSym (x := z 0 + t₁) hc₀
      have hst : stExcessVec γ α (z + WithLp.toLp 2 ![t₁, s]) 0 =
          if c₀ < |z 0 + t₁| then (z 0 + t₁) - c₀ * SignType.sign (z 0 + t₁) else 0 := rfl
      rw [hst]
      have hsub : t₁ - (if c₀ < |z 0 + t₁| then z 0 + t₁ - c₀ * SignType.sign (z 0 + t₁) else 0) =
          clampSym c₀ (z 0 + t₁) - z 0 := by linarith
      rw [hsub]; dsimp only [s₀]; ring
    have h1 : γ 1 * (s - stExcessVec γ α (z + WithLp.toLp 2 ![t₁, s]) 1) / √(1 + gammaL1 γ) =
        s₁ * (clampSym c₁ (z 1 + s) - z 1) := by
      have hcl := sub_stExcessVec_eq_clampSym (x := z 1 + s) hc₁
      have hst : stExcessVec γ α (z + WithLp.toLp 2 ![t₁, s]) 1 =
          if c₁ < |z 1 + s| then (z 1 + s) - c₁ * SignType.sign (z 1 + s) else 0 := rfl
      rw [hst]
      have hsub : s - (if c₁ < |z 1 + s| then z 1 + s - c₁ * SignType.sign (z 1 + s) else 0) =
          clampSym c₁ (z 1 + s) - z 1 := by linarith
      rw [hsub]; dsimp only [s₁]; ring
    simpa [μfun] using congrArg₂ (· + ·) h0 h1
  rw [hrew]
  -- Apply `hasDerivAt_integral_of_dominated_loc_of_lip`.
  let K_lip : ℝ := 2 * stdNormalPdf 0 * s₁
  have hKpos : 0 ≤ K_lip := by have := stdNormalPdf_pos 0; positivity
  let F' : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    if |z 1 + t₂| < c₁ then hDeriv L (μfun t₂ z) * s₁ else 0
  have hμ_cont : ∀ s, Continuous (μfun s) := fun s ↦ by
    unfold μfun clampSym
    have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
      (EuclideanSpace.proj 0).continuous
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
      (EuclideanSpace.proj 1).continuous
    exact (continuous_const.mul ((continuous_const.max (continuous_const.min (h0.add
      continuous_const))).sub h0)).add (continuous_const.mul ((continuous_const.max
      (continuous_const.min (h1.add continuous_const))).sub h1))
  have hF_meas : ∀ᶠ s in 𝓝 t₂, AEStronglyMeasurable (fun z ↦ foldedNormalProb L (μfun s z))
      (multivariateGaussian 0 (diffCovMatrix γ)) :=
    Eventually.of_forall fun s ↦
      (continuous_foldedNormalProb.comp (continuous_const.prodMk (hμ_cont s))).aestronglyMeasurable
  have hF_int : Integrable (fun z ↦ foldedNormalProb L (μfun t₂ z))
      (multivariateGaussian 0 (diffCovMatrix γ)) := by
    refine Integrable.of_bound
      (continuous_foldedNormalProb.comp (continuous_const.prodMk (hμ_cont t₂))).aestronglyMeasurable
      1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, (foldedNormalProb_lt_one L _).le⟩
    rw [foldedNormalProb_def]
    linarith [stdNormalCdf_pos (L - μfun t₂ z), stdNormalCdf_lt_one (-L - μfun t₂ z)]
  have hF'_meas : AEStronglyMeasurable F' (multivariateGaussian 0 (diffCovMatrix γ)) := by
    have h1 : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
      (EuclideanSpace.proj 1).continuous.measurable
    have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | |z 1 + t₂| < c₁} :=
      measurableSet_lt (continuous_abs.measurable.comp (h1.add measurable_const)) measurable_const
    have hbody : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ hDeriv L (μfun t₂ z) * s₁ := by
      unfold hDeriv
      exact (((continuous_stdNormalPdf.comp (continuous_const.add (hμ_cont t₂))).sub
        (continuous_stdNormalPdf.comp (continuous_const.sub (hμ_cont t₂)))).mul
        continuous_const).measurable
    exact (Measurable.ite hset hbody measurable_const).aestronglyMeasurable
  have hlip : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diffCovMatrix γ)),
      LipschitzOnWith (Real.nnabs K_lip) (fun s ↦ foldedNormalProb L (μfun s z)) univ := by
    refine ae_of_all _ fun z ↦ ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    rw [Real.coe_nnabs, abs_of_nonneg hKpos, Real.dist_eq, Real.dist_eq]
    have h1 := abs_foldedNormalProb_sub_le L (μfun x z) (μfun y z)
    have h2 : |μfun x z - μfun y z| ≤ s₁ * |x - y| := by
      have hsub : μfun x z - μfun y z = s₁ * (clampSym c₁ (z 1 + x) - clampSym c₁ (z 1 + y)) := by
        dsimp only [μfun]; ring
      rw [hsub, abs_mul, abs_of_pos hs₁]
      refine mul_le_mul_of_nonneg_left ?_ hs₁.le
      calc |clampSym c₁ (z 1 + x) - clampSym c₁ (z 1 + y)|
          ≤ |(z 1 + x) - (z 1 + y)| := abs_clampSym_sub_le c₁ _ _
        _ = |x - y| := by ring_nf
    calc |foldedNormalProb L (μfun x z) - foldedNormalProb L (μfun y z)|
        ≤ 2 * stdNormalPdf 0 * |μfun x z - μfun y z| := h1
      _ ≤ 2 * stdNormalPdf 0 * (s₁ * |x - y|) :=
          mul_le_mul_of_nonneg_left h2 (by have := stdNormalPdf_pos 0; positivity)
      _ = K_lip * |x - y| := by dsimp only [K_lip]; ring
  have hdiff : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diffCovMatrix γ)),
      HasDerivAt (fun s ↦ foldedNormalProb L (μfun s z)) (F' z) t₂ := by
    have h1 : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diffCovMatrix γ)),
        z 1 ≠ c₁ - t₂ := by
      rw [ae_iff]; simp only [not_not]; exact multivariateGaussian_coord_eq_zero hV 1 _
    have h2 : ∀ᵐ z ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (diffCovMatrix γ)),
        z 1 ≠ -c₁ - t₂ := by
      rw [ae_iff]; simp only [not_not]; exact multivariateGaussian_coord_eq_zero hV 1 _
    filter_upwards [h1, h2] with z hz1 hz2
    have hne : |z 1 + t₂| ≠ c₁ := fun heq ↦ by
      rcases eq_or_eq_neg_of_abs_eq heq with h | h
      · exact hz1 (by linarith)
      · exact hz2 (by linarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Inside `|z 1 + t₂| < c₁`: `clampSym c₁ (z 1 + s) = z 1 + s` locally.
      have hloc : (fun s ↦ foldedNormalProb L (μfun s z)) =ᶠ[𝓝 t₂]
          fun s ↦ foldedNormalProb L (s₀ * (clampSym c₀ (z 0 + t₁) - z 0) + s₁ * s) := by
        have hev : ∀ᶠ s in 𝓝 t₂, |z 1 + s| < c₁ :=
          ((continuous_const.add continuous_id).abs.continuousAt (x := t₂)).eventually
            (Iio_mem_nhds hlt)
        filter_upwards [hev] with s hs
        have hle := abs_le.mp hs.le
        have hcl : clampSym c₁ (z 1 + s) = z 1 + s := by
          unfold clampSym; rw [min_eq_right hle.2, max_eq_right hle.1]
        dsimp only [μfun]; rw [hcl]; ring_nf
      have hder_inner : HasDerivAt
          (fun s ↦ s₀ * (clampSym c₀ (z 0 + t₁) - z 0) + s₁ * s) s₁ t₂ := by
        simpa using ((hasDerivAt_id t₂).const_mul s₁).const_add
          (s₀ * (clampSym c₀ (z 0 + t₁) - z 0))
      have hcl0 : clampSym c₁ (z 1 + t₂) = z 1 + t₂ := by
        have hle := abs_le.mp hlt.le
        unfold clampSym; rw [min_eq_right hle.2, max_eq_right hle.1]
      have hμeq : s₀ * (clampSym c₀ (z 0 + t₁) - z 0) + s₁ * t₂ = μfun t₂ z := by
        dsimp only [μfun]; rw [hcl0]; ring
      have hder := (hasDerivAt_foldedNormalProb_right L
        (s₀ * (clampSym c₀ (z 0 + t₁) - z 0) + s₁ * t₂)).comp t₂ hder_inner
      rw [hμeq] at hder
      have hF'eq : F' z = (stdNormalPdf (L + μfun t₂ z) - stdNormalPdf (L - μfun t₂ z)) * s₁ := by
        simp [F', hlt, hDeriv]
      rw [hF'eq]
      exact hder.congr_of_eventuallyEq hloc
    · -- Outside `|z 1 + t₂| > c₁`: `clampSym c₁ (z 1 + s)` is locally constant.
      have hloc : (fun s ↦ foldedNormalProb L (μfun s z)) =ᶠ[𝓝 t₂]
          fun _ ↦ foldedNormalProb L (μfun t₂ z) := by
        have hnz : z 1 + t₂ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
        rcases lt_or_gt_of_ne hnz with hneg | hpos
        · have hev_neg : ∀ᶠ s in 𝓝 t₂, z 1 + s < -c₁ :=
            (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ ↦ z 1 + s)).eventually
              (Iio_mem_nhds (by rw [abs_of_neg hneg] at hgt; linarith))
          filter_upwards [hev_neg] with s hs
          have hcl_s : clampSym c₁ (z 1 + s) = -c₁ := by
            unfold clampSym; rw [min_eq_right (by linarith), max_eq_left hs.le]
          have hcl_t : clampSym c₁ (z 1 + t₂) = -c₁ := by
            unfold clampSym
            have ht : z 1 + t₂ < -c₁ := by rw [abs_of_neg hneg] at hgt; linarith
            rw [min_eq_right (by linarith), max_eq_left ht.le]
          dsimp only [μfun]; rw [hcl_s, hcl_t]
        · have hev_pos : ∀ᶠ s in 𝓝 t₂, c₁ < z 1 + s :=
            (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ ↦ z 1 + s)).eventually
              (Ioi_mem_nhds (by rw [abs_of_pos hpos] at hgt; linarith))
          filter_upwards [hev_pos] with s hs
          have hcl_s : clampSym c₁ (z 1 + s) = c₁ := by
            unfold clampSym; rw [min_eq_left hs.le, max_eq_right (by linarith)]
          have hcl_t : clampSym c₁ (z 1 + t₂) = c₁ := by
            unfold clampSym
            have ht : c₁ < z 1 + t₂ := by rw [abs_of_pos hpos] at hgt; linarith
            rw [min_eq_left ht.le, max_eq_right (by linarith)]
          dsimp only [μfun]; rw [hcl_s, hcl_t]
      have hF'eq : F' z = 0 := by simp [F', not_lt.mpr hgt.le]
      rw [hF'eq]
      exact (hasDerivAt_const t₂ _).congr_of_eventuallyEq hloc
  exact (hasDerivAt_integral_of_dominated_loc_of_lip univ_mem hF_meas hF_int hF'_meas
    hlip (integrable_const K_lip) hdiff).2

/-- Right-translation invariance of Bochner set integrals over `(a, ∞)`. -/
private theorem setIntegral_comp_add_right_Ioi (a b : ℝ) (f : ℝ → ℝ) :
    (∫ y in Ioi a, f (y + b)) = ∫ z in Ioi (a + b), f z := by
  have hA : MeasurableEmbedding (fun y : ℝ ↦ y + b) :=
    (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
  have h := MeasurableEmbedding.setIntegral_map (μ := volume) hA f (Ioi (a + b))
  rw [MeasureTheory.map_add_right_eq_self (volume : Measure ℝ) b] at h
  have hpre : (fun y : ℝ ↦ y + b) ⁻¹' Ioi (a + b) = Ioi a := by
    ext y; simp
  rw [hpre] at h
  exact h.symm

/-- Key 1D integral sign lemma: for $L > 0$, $s_0 > 0$, $c_0 > 0$, $t_1 > 0$, and an even,
continuous, strictly-decreasing-in-$|z|$, integrable positive weight $q$,
$\int_{\mathbb{R}} H_2'(L, s_0 (\mathrm{clamp}_{c_0}(z + t_1) - z)) q(z)\,dz < 0$. -/
private theorem integral_hDeriv_clamp_neg {L s₀ c₀ t₁ : ℝ}
    (hL : 0 < L) (hs₀ : 0 < s₀) (hc₀ : 0 < c₀) (ht₁ : 0 < t₁)
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q)
    (hq_pos : ∀ z, 0 < q z) (hq_even : ∀ z, q (-z) = q z)
    (hq_dec : ∀ a b, |b| < |a| → q a < q b) :
    ∫ z : ℝ, hDeriv L (s₀ * (clampSym c₀ (z + t₁) - z)) * q z < 0 := by
  let f : ℝ → ℝ := fun z ↦ hDeriv L (s₀ * (clampSym c₀ (z + t₁) - z)) * q z
  have hf_int : Integrable f := by
    have hcont : Continuous f := by
      unfold f hDeriv clampSym
      have hcl : Continuous fun z : ℝ ↦ s₀ * (max (-c₀) (min c₀ (z + t₁)) - z) :=
        continuous_const.mul ((continuous_const.max (continuous_const.min
          (continuous_id.add continuous_const))).sub continuous_id)
      exact (((continuous_stdNormalPdf.comp (continuous_const.add hcl)).sub
        (continuous_stdNormalPdf.comp (continuous_const.sub hcl))).mul hq_cont)
    refine Integrable.mono' (hq_int.const_mul (2 * stdNormalPdf 0)) hcont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos z)]
    exact mul_le_mul_of_nonneg_right (abs_hDeriv_le L _) (hq_pos z).le
  -- Split ℝ into `Iic (-c₀ - t₁)`, `Ioc (-c₀ - t₁) (c₀ - t₁)`, and `Ioi (c₀ - t₁)`.
  let a := -c₀ - t₁
  let b := c₀ - t₁
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsplit1 : (∫ z : ℝ, f z) = (∫ z in Iic b, f z) + ∫ z in Ioi b, f z := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hsplit2 : (∫ z in Iic b, f z) = (∫ z in Iic a, f z) + ∫ z in Ioc a b, f z := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioc_eq_Iic hab.le]
  -- Step 1: On `Ioc a b`, `clampSym c₀ (z + t₁) - z = t₁ > 0`, so `f z < 0`.
  have hmid_neg : ∫ z in Ioc a b, f z < 0 := by
    have hval : ∀ z ∈ Ioc a b, f z = hDeriv L (s₀ * t₁) * q z := fun z ⟨hza, hzb⟩ ↦ by
      have hcl : clampSym c₀ (z + t₁) = z + t₁ := by
        unfold clampSym; rw [min_eq_right (by dsimp only [b] at hzb; linarith),
          max_eq_right (by dsimp only [a] at hza; linarith)]
      dsimp only [f]; rw [hcl]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioc hval, integral_const_mul]
    have hqIoc : 0 < ∫ z in Ioc a b, q z := by
      have hpos_meas : 0 < (volume : Measure ℝ) (Ioc a b) := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun z ↦ (hq_pos z).le) hq_int.integrableOn]
      have hsupp : Function.support q ∩ Ioc a b = Ioc a b := by
        ext z; simp [(hq_pos z).ne']
      rwa [hsupp]
    exact mul_neg_of_neg_of_pos (hDeriv_neg_of_pos hL (mul_pos hs₀ ht₁)) hqIoc
  -- Step 2: Combine the two tails `Iic a` and `Ioi b` via translation & negation.
  -- On `Ioi b` (`z > c₀ - t₁`): `clampSym c₀ (z + t₁) - z = c₀ - z`.
  -- Substitute `z = y + c₀` (`y ∈ Ioi (-t₁)`): integrand is `-hDeriv L (s₀ * y) * q (y + c₀)`.
  have hright_eq : ∫ z in Ioi b, f z =
      ∫ y in Ioi (-t₁), (-hDeriv L (s₀ * y)) * q (y + c₀) := by
    have hval : ∀ z ∈ Ioi b, f z = (-hDeriv L (s₀ * (z - c₀))) * q z := fun z hz ↦ by
      have hz' : b < z := mem_Ioi.mp hz
      have hgt : c₀ < z + t₁ := by dsimp only [b] at hz'; linarith
      have hcl : clampSym c₀ (z + t₁) = c₀ := by
        unfold clampSym; rw [min_eq_left hgt.le, max_eq_right (by linarith)]
      dsimp only [f]; rw [hcl]
      have harg : s₀ * (c₀ - z) = -(s₀ * (z - c₀)) := by ring
      rw [harg, hDeriv_neg]
    rw [setIntegral_congr_fun measurableSet_Ioi hval]
    have htrans := setIntegral_comp_add_right_Ioi (-t₁) c₀
      (fun z ↦ (-hDeriv L (s₀ * (z - c₀))) * q z)
    have heq_set : Ioi (-t₁ + c₀) = Ioi b := by dsimp only [b]; congr 1; ring
    rw [heq_set] at htrans
    simpa [add_sub_cancel_right] using htrans.symm
  -- On `Iic a` (`z ≤ -c₀ - t₁`): `clampSym c₀ (z + t₁) - z = -c₀ - z`.
  -- Substitute `z = -u` (`u ∈ Ioi (c₀ + t₁)`), then `u = y + c₀` (`y ∈ Ioi t₁`):
  -- integrand is `hDeriv L (s₀ * y) * q (y + c₀)`.
  have hleft_eq : ∫ z in Iic a, f z =
      ∫ y in Ioi t₁, hDeriv L (s₀ * y) * q (y + c₀) := by
    have hval : ∀ z ∈ Iic a, f z = hDeriv L (s₀ * (-z - c₀)) * q (-z) := fun z hz ↦ by
      have hz' : z ≤ a := mem_Iic.mp hz
      have hlt : z + t₁ ≤ -c₀ := by dsimp only [a] at hz'; linarith
      have hcl : clampSym c₀ (z + t₁) = -c₀ := by
        unfold clampSym; rw [min_eq_right (by linarith), max_eq_left hlt]
      dsimp only [f]; rw [hcl, hq_even z]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Iic hval]
    have hneg := integral_comp_neg_Iic a (fun u ↦ hDeriv L (s₀ * (u - c₀)) * q u)
    have hneg_a : -a = t₁ + c₀ := by dsimp only [a]; ring
    rw [hneg_a] at hneg
    rw [hneg]
    have htrans := setIntegral_comp_add_right_Ioi t₁ c₀
      (fun u ↦ hDeriv L (s₀ * (u - c₀)) * q u)
    simpa [add_sub_cancel_right] using htrans.symm
  -- Step 3: Split `Ioi (-t₁) = Ioc (-t₁) t₁ ∪ Ioi t₁`: the `Ioi t₁` tails CANCEL identically!
  let g : ℝ → ℝ := fun y ↦ hDeriv L (s₀ * y) * q (y + c₀)
  have hg_int : Integrable g := by
    have hq_shift : Integrable (fun y ↦ q (y + c₀)) := hq_int.comp_add_right c₀
    have hcont : Continuous g := by
      unfold g hDeriv
      exact (((continuous_stdNormalPdf.comp (continuous_const.add (continuous_const.mul
        continuous_id))).sub (continuous_stdNormalPdf.comp (continuous_const.sub
        (continuous_const.mul continuous_id)))).mul (hq_cont.comp (continuous_id.add
        continuous_const)))
    refine Integrable.mono' (hq_shift.const_mul (2 * stdNormalPdf 0)) hcont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos _)]
    exact mul_le_mul_of_nonneg_right (abs_hDeriv_le L _) (hq_pos _).le
  have hright_split : (∫ y in Ioi (-t₁), (-hDeriv L (s₀ * y)) * q (y + c₀)) =
      -(∫ y in Ioc (-t₁) t₁, g y) - ∫ y in Ioi t₁, g y := by
    have hneg_fun : (fun y ↦ (-hDeriv L (s₀ * y)) * q (y + c₀)) = fun y ↦ -g y := by
      funext y; dsimp only [g]; ring
    rw [hneg_fun, integral_neg]
    have hunion : Ioi (-t₁) = Ioc (-t₁) t₁ ∪ Ioi t₁ := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg_int.integrableOn hg_int.integrableOn]
    ring
  -- Step 4: On `Ioc (-t₁) t₁`, fold `(-t₁, 0]` onto `(0, t₁]` to get a nonpositive integral.
  have hfold_nonpos : -(∫ y in Ioc (-t₁) t₁, g y) ≤ 0 := by
    have hsp : Ioc (-t₁) t₁ = Ioc (-t₁) 0 ∪ Ioc 0 t₁ :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) ht₁.le).symm
    rw [hsp, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hg_int.integrableOn hg_int.integrableOn]
    -- Change `y ↦ -y` on `Ioc (-t₁) 0`:
    have hneg_part : (∫ y in Ioc (-t₁) 0, g y) =
        ∫ y in Ioc 0 t₁, (-hDeriv L (s₀ * y)) * q (c₀ - y) := by
      have h1 : (∫ y in Ioc (-t₁) 0, g y) = ∫ y in (-t₁)..0, g y :=
        (intervalIntegral.integral_of_le (by linarith)).symm
      have h2 : (∫ y in Ioc 0 t₁, (-hDeriv L (s₀ * y)) * q (c₀ - y)) =
          ∫ y in (0 : ℝ)..t₁, (-hDeriv L (s₀ * y)) * q (c₀ - y) :=
        (intervalIntegral.integral_of_le ht₁.le).symm
      rw [h1, h2]
      have hsub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t₁) (f := g)
      simp only [neg_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [g]
      have harg : s₀ * -y = -(s₀ * y) := by ring
      have harg2 : -y + c₀ = c₀ - y := by ring
      rw [harg, hDeriv_neg, harg2]
    rw [hneg_part, ← integral_add (by
      have hdom := (hq_int.comp_sub_left c₀).const_mul (2 * stdNormalPdf 0)
      refine Integrable.mono' hdom.integrableOn ?_ (ae_of_all _ fun y ↦ ?_)
      · unfold hDeriv
        exact ((((continuous_stdNormalPdf.comp (continuous_const.add (continuous_const.mul
          continuous_id))).sub (continuous_stdNormalPdf.comp (continuous_const.sub
          (continuous_const.mul continuous_id)))).neg.mul (hq_cont.comp (continuous_const.sub
          continuous_id)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (hq_pos _)]
        exact mul_le_mul_of_nonneg_right (abs_hDeriv_le L _) (hq_pos _).le) hg_int.integrableOn]
    have hnonneg : 0 ≤ ∫ y in Ioc 0 t₁, ((-hDeriv L (s₀ * y)) * q (c₀ - y) + g y) := by
      refine setIntegral_nonneg measurableSet_Ioc fun y ⟨hy0, _⟩ ↦ ?_
      dsimp only [g]
      have hcomb : (-hDeriv L (s₀ * y)) * q (c₀ - y) + hDeriv L (s₀ * y) * q (y + c₀) =
          (-hDeriv L (s₀ * y)) * (q (c₀ - y) - q (y + c₀)) := by ring
      rw [hcomb]
      have h1 : 0 < -hDeriv L (s₀ * y) := neg_pos.mpr (hDeriv_neg_of_pos hL (mul_pos hs₀ hy0))
      have h2 : 0 < q (c₀ - y) - q (y + c₀) := by
        have habs : |c₀ - y| < |y + c₀| := by
          rw [abs_of_pos (show 0 < y + c₀ by linarith), abs_lt]; constructor <;> linarith
        linarith [hq_dec (y + c₀) (c₀ - y) habs]
      exact (mul_pos h1 h2).le
    linarith
  linarith [hsplit1, hsplit2, hmid_neg, hright_eq, hleft_eq, hright_split, hfold_nonpos]

/-- Helper: `HasDerivAt f D 0` with `D < 0` implies `∃ ε > 0, f 0 < f (-ε)`. -/
private theorem exists_neg_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {D : ℝ}
    (hf : HasDerivAt f D 0) (hD : D < 0) :
    ∃ ε : ℝ, 0 < ε ∧ f 0 < f (-ε) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), slope f 0 x < 0 :=
    hslope.eventually (Iio_mem_nhds hD)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, by linarith, ?_⟩
  have hmem : - (δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
  have hne : -(δ / 2) ≠ (0 : ℝ) := by linarith
  have hneg : slope f 0 (-(δ / 2)) < 0 := hball hmem hne
  rw [slope_def_field, sub_zero] at hneg
  have hmul := mul_pos_of_neg_of_neg hneg (show -(δ / 2) < 0 by linarith)
  rw [div_mul_cancel₀ _ hne] at hmul
  linarith

/-- **Counterexample to Literal Coordinatewise Monotonicity in `prop:L_ST_multi`** (Erratum #2,
`Combine.tex:960`, proof `2263`): for $K = 2$ and **any** valid parameters $\sigma_0 > 0$,
$\sigma_1, \sigma_2 > 0$, $\alpha \in (0, 1)$, $L > 0$, and $t_1 > 0$, the partial derivative
$\left.\frac{\partial}{\partial t_2}\right|_{t_2 = 0} p_{\rm ST}(t_1, t_2)$ is strictly negative,
so there exists $\varepsilon > 0$ such that
$$p_{\rm ST}(t_1, 0) < p_{\rm ST}(t_1, -\varepsilon)$$
despite $|-\varepsilon| = \varepsilon > 0 = |0|$. -/
theorem multiDataST_not_antitone_abs {σ₀ α L t₁ : ℝ} {σ : Fin 2 → ℝ}
    (h₀ : 0 < σ₀) (hσ : ∀ j, 0 < σ j) (hα0 : 0 < α) (hα1 : α < 1)
    (hL : 0 < L) (ht₁ : 0 < t₁) :
    let γ := gammaVec σ₀ σ
    ∃ ε : ℝ, 0 < ε ∧
      multiDataSTCoverageProb γ α L (WithLp.toLp 2 ![t₁, 0]) <
        multiDataSTCoverageProb γ α L (WithLp.toLp 2 ![t₁, -ε]) := by
  intro γ
  have hγ : ∀ j, 0 < γ j := gammaVec_pos h₀ hσ
  have hGpos : 0 < 1 + gammaL1 γ := one_add_gammaL1_pos fun j ↦ (hγ j).le
  set s₀ := γ 0 / √(1 + gammaL1 γ)
  set s₁ := γ 1 / √(1 + gammaL1 γ)
  set c₀ := √(1 + (γ 0)⁻¹) * stdNormalUpperQuantile (α / 2)
  set c₁ := √(1 + (γ 1)⁻¹) * stdNormalUpperQuantile (α / 2)
  have hs₀ : 0 < s₀ := div_pos (hγ 0) (Real.sqrt_pos.mpr hGpos)
  have hs₁ : 0 < s₁ := div_pos (hγ 1) (Real.sqrt_pos.mpr hGpos)
  have hc₀ : 0 < c₀ := mul_pos (Real.sqrt_pos.mpr (by have := hγ 0; positivity))
    (stdNormalUpperQuantile_half_pos hα0 hα1)
  have hc₁ : 0 < c₁ := mul_pos (Real.sqrt_pos.mpr (by have := hγ 1; positivity))
    (stdNormalUpperQuantile_half_pos hα0 hα1)
  have hder := hasDerivAt_multiDataSTCoverageProb_snd hγ hα0 hα1 (L := L) t₁ 0
  -- Simplify the derivative at `t₂ = 0` using the bivariate Gaussian decomposition.
  rcases bivariate_diffCov_decomposition hγ with ⟨hv₁, hv₂c, hdecomp⟩
  set v₁ : ℝ := 1 + (γ 0)⁻¹
  set ρ : ℝ := v₁⁻¹
  set v₂c : ℝ := 1 + (γ 1)⁻¹ - v₁⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hv₁
  have hσc : 0 < √v₂c := Real.sqrt_pos.mpr hv₂c
  set D := ∫ z : EuclideanSpace ℝ (Fin 2),
      (if |z 1 + 0| < c₁ then
        hDeriv L (s₀ * (clampSym c₀ (z 0 + t₁) - z 0) +
          s₁ * (clampSym c₁ (z 1 + 0) - z 1)) * s₁
      else 0) ∂(multivariateGaussian 0 (diffCovMatrix γ))
  have hD_neg : D < 0 := by
    -- On `|z 1| < c₁`, `clampSym c₁ (z 1) - z 1 = 0`.
    let G_int : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      if |z 1| < c₁ then hDeriv L (s₀ * (clampSym c₀ (z 0 + t₁) - z 0)) * s₁ else 0
    have hD_eq1 : D = ∫ z, G_int z ∂(multivariateGaussian 0 (diffCovMatrix γ)) := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [add_zero, G_int]
      split_ifs with hz
      · have hle := abs_le.mp hz.le
        have hcl : clampSym c₁ (z 1) = z 1 := by
          unfold clampSym; rw [min_eq_right hle.2, max_eq_right hle.1]
        rw [hcl, sub_self, mul_zero, add_zero]
      · rfl
    have hG_meas : Measurable G_int := by
      have h0 : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
        (EuclideanSpace.proj 0).continuous.measurable
      have h1 : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
        (EuclideanSpace.proj 1).continuous.measurable
      refine Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp h1) measurable_const)
        ?_ measurable_const
      unfold hDeriv clampSym
      have hcl : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
          s₀ * (max (-c₀) (min c₀ (z 0 + t₁)) - z 0) :=
        continuous_const.mul ((continuous_const.max (continuous_const.min
          ((EuclideanSpace.proj 0).continuous.add continuous_const))).sub
          (EuclideanSpace.proj 0).continuous)
      exact (((continuous_stdNormalPdf.comp (continuous_const.add hcl)).sub
        (continuous_stdNormalPdf.comp (continuous_const.sub hcl))).mul
        continuous_const).measurable
    let Φ2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![p.1, ρ * p.1 + √v₂c * p.2]
    have hΦ2_meas : Measurable Φ2 :=
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ by
        fin_cases i
        · exact measurable_fst
        · exact (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
    have hD_eq2 : D = ∫ p : ℝ × ℝ, G_int (Φ2 p)
        ∂((gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 1)) := by
      rw [hD_eq1, ← hdecomp, integral_map hΦ2_meas.aemeasurable hG_meas.aestronglyMeasurable]
    have : IsProbabilityMeasure (gaussianReal 0 v₁.toNNReal) :=
      instIsProbabilityMeasureGaussianReal _ _
    have : IsProbabilityMeasure (gaussianReal 0 1) :=
      instIsProbabilityMeasureGaussianReal _ _
    have hGΦ_int : Integrable (fun p : ℝ × ℝ ↦ G_int (Φ2 p))
        ((gaussianReal 0 v₁.toNNReal).prod (gaussianReal 0 1)) := by
      refine Integrable.of_bound (hG_meas.comp hΦ2_meas).aestronglyMeasurable
        (2 * stdNormalPdf 0 * s₁) (ae_of_all _ fun p ↦ ?_)
      dsimp only [G_int]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs₁]
        exact mul_le_mul_of_nonneg_right (abs_hDeriv_le L _) hs₁.le
      · rw [norm_zero]; have := stdNormalPdf_pos 0; positivity
    rw [hD_eq2, integral_prod _ hGΦ_int]
    -- Evaluate the inner `w`-integral for each fixed `z₁`:
    have hinner : ∀ z₁ : ℝ, (∫ w : ℝ, G_int (Φ2 (z₁, w)) ∂(gaussianReal 0 1)) =
        hDeriv L (s₀ * (clampSym c₀ (z₁ + t₁) - z₁)) * s₁ *
          (stdNormalCdf ((c₁ - 0 - ρ * z₁) / √v₂c) -
            stdNormalCdf ((-c₁ - 0 - ρ * z₁) / √v₂c)) := fun z₁ ↦ by
      have hset : {w : ℝ | |ρ * z₁ + √v₂c * w| < c₁} =
          Ioo ((-c₁ - 0 - ρ * z₁) / √v₂c) ((c₁ - 0 - ρ * z₁) / √v₂c) := by
        ext w
        simp only [mem_ofPred_eq, mem_Ioo, abs_lt, lt_div_iff₀ hσc, div_lt_iff₀ hσc]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hfun : (fun w : ℝ ↦ G_int (Φ2 (z₁, w))) =
          Set.indicator {w : ℝ | |ρ * z₁ + √v₂c * w| < c₁}
            (fun _ ↦ hDeriv L (s₀ * (clampSym c₀ (z₁ + t₁) - z₁)) * s₁) := by
        funext w; simp [G_int, Φ2, Set.indicator]
      rw [hfun, integral_indicator (hset ▸ measurableSet_Ioo), setIntegral_const,
        smul_eq_mul, mul_comm, hset]
      congr 1
      have hle : (-c₁ - 0 - ρ * z₁) / √v₂c ≤ (c₁ - 0 - ρ * z₁) / √v₂c :=
        div_le_div_of_nonneg_right (by linarith) hσc.le
      simpa [stdNormalCdf_def] using
        TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hle
          Subset.rfl Ioo_subset_Icc_self
    simp_rw [hinner]
    -- Convert `gaussianReal 0 v₁.toNNReal` integral to Lebesgue integral with `gaussianPDFReal`.
    have hv₁_ne : v₁.toNNReal ≠ 0 := by
      intro h; have := congrArg NNReal.toReal h
      rw [Real.coe_toNNReal _ hv₁.le, NNReal.coe_zero] at this; linarith
    rw [gaussianReal_of_var_ne_zero 0 hv₁_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hrew_q : (fun z₁ : ℝ ↦ (gaussianPDF 0 v₁.toNNReal z₁).toReal •
        (hDeriv L (s₀ * (clampSym c₀ (z₁ + t₁) - z₁)) * s₁ *
          (stdNormalCdf ((c₁ - 0 - ρ * z₁) / √v₂c) -
            stdNormalCdf ((-c₁ - 0 - ρ * z₁) / √v₂c)))) =
        fun z₁ ↦ s₁ * (hDeriv L (s₀ * (clampSym c₀ (z₁ + t₁) - z₁)) *
          condAcceptWeight v₁ ρ √v₂c c₁ 0 z₁) := by
      funext z₁
      rw [smul_eq_mul, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
      unfold condAcceptWeight; ring
    rw [hrew_q, integral_const_mul]
    have hq_cont : Continuous (condAcceptWeight v₁ ρ √v₂c c₁ 0) := by
      unfold condAcceptWeight gaussianPDFReal
      exact ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul
        ((continuous_stdNormalCdf.comp (by fun_prop)).sub
          (continuous_stdNormalCdf.comp (by fun_prop))))
    have hq_int : Integrable (condAcceptWeight v₁ ρ √v₂c c₁ 0) := by
      refine Integrable.mono' (integrable_gaussianPDFReal 0 v₁.toNNReal)
        hq_cont.aestronglyMeasurable (ae_of_all _ fun z₁ ↦ ?_)
      rw [Real.norm_of_nonneg (condAcceptWeight_zero_pos hv₁ hσc hc₁ z₁).le]
      unfold condAcceptWeight
      refine mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) ?_
      linarith [stdNormalCdf_lt_one ((c₁ - 0 - ρ * z₁) / √v₂c),
        stdNormalCdf_pos ((-c₁ - 0 - ρ * z₁) / √v₂c)]
    exact mul_neg_of_pos_of_neg hs₁ (integral_hDeriv_clamp_neg hL hs₀ hc₀ ht₁ hq_cont hq_int
      (condAcceptWeight_zero_pos hv₁ hσc hc₁)
      condAcceptWeight_zero_even
      (fun a b hab ↦ condAcceptWeight_zero_lt_of_abs_lt hv₁ hρ hσc hc₁ hab))
  exact exists_neg_gt_of_hasDerivAt_neg hder hD_neg

/-- Concrete compiling counterexample to literal coordinatewise $|\Delta_j|$ monotonicity in
Theorem `prop:L_ST_multi` (`Combine.tex:960`) under all standing assumptions (`sec:data_fusion`):
with $K = 2$, $\tau = 0$, $\sigma_0 = 1$, $\sigma = (1, 1)$, $\alpha = 1/2$, $L = 1$, and
$\Delta_1 = 1$, there exists $\varepsilon > 0$ such that the exact soft-thresholding coverage
probability strictly increases when $\Delta_2$ moves from $0$ to $-\varepsilon$ despite
$|-\varepsilon| > 0$. -/
theorem multiDataST_counterexample_concrete :
    ∃ ε : ℝ, 0 < ε ∧
      (multiDataLaw 0 1 ![1, 0] ![1, 1]).real
        {x : ℝ × EuclideanSpace ℝ (Fin 2) |
          |multiDataSTEstimator x.1 x.2 1 (gammaVec 1 ![1, 1]) (1 / 2) - 0| ≤
            1 * (1 + gammaL1 (gammaVec 1 ![1, 1])) ^ (-(1 : ℝ) / 2) * 1} <
      (multiDataLaw 0 1 ![1, -ε] ![1, 1]).real
        {x : ℝ × EuclideanSpace ℝ (Fin 2) |
          |multiDataSTEstimator x.1 x.2 1 (gammaVec 1 ![1, 1]) (1 / 2) - 0| ≤
            1 * (1 + gammaL1 (gammaVec 1 ![1, 1])) ^ (-(1 : ℝ) / 2) * 1} := by
  have hσ : ∀ j : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  rcases multiDataST_not_antitone_abs (σ₀ := 1) (σ := ![1, 1]) (α := 1 / 2) (L := 1) (t₁ := 1)
      one_pos hσ (by norm_num) (by norm_num) one_pos one_pos with ⟨ε, hε, hlt⟩
  refine ⟨ε, hε, ?_⟩
  rw [measureReal_multiDataSTEstimator_eq one_pos hσ zero_le_one,
    measureReal_multiDataSTEstimator_eq one_pos hσ zero_le_one]
  have h1 : (WithLp.toLp 2 fun j : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) j / 1) =
      WithLp.toLp 2 ![1, 0] := by apply PiLp.ext; intro j; fin_cases j <;> simp
  have h2 : (WithLp.toLp 2 fun j : Fin 2 ↦ (![1, -ε] : Fin 2 → ℝ) j / 1) =
      WithLp.toLp 2 ![1, -ε] := by apply PiLp.ext; intro j; fin_cases j <;> simp
  rw [h1, h2]
  exact hlt

end Papers.arxiv_2602_16310
