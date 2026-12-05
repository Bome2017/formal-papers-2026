module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, "Resolution of a Conjecture
   on Shifted R'enyi Divergence", arXiv:2608.07842, https://arxiv.org/abs/2608.07842v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal,
"Resolution of a Conjecture on Shifted Rényi Divergence", arXiv:2608.07842 (v1),
https://arxiv.org/abs/2608.07842v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_07842/README.md.
-/

public import Papers.arxiv_2608_07842.GaussianBudget
public import Papers.arxiv_2608_07842.OrliczWasserstein

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import Papers.arxiv_2608_07842.KLCase
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Rank-1 Gaussian Perturbation Family and Counterexample to Shifted Rényi Divergence for $q > 1$

This module constructs the rank-1 affine Gaussian perturbation family on `EuclideanSpace ℝ (Fin d)`
and proves that the deterministic mean-shrinkage formula for $\psi_2$-Orlicz–Wasserstein shifted
Rényi divergence between isotropic Gaussians fails strictly for every order $q > 1$ in the
nondegenerate regime $0 < w\sqrt{\log 2} < \|x\|$:

1. For $x \in \mathbb{R}^d \setminus \{0\}$ with unit direction $u = \|x\|^{-1} x$, the rank-1
   affine displacement $D_\beta(y) = (\alpha(\|x\|, w, \sigma, \beta) + \beta \langle u, y \rangle)
   u$ (`InformationTheory.radialDisplacement`) and the perturbed law
   $\mu'_\beta = \mathrm{law}(X - D_\beta(X))$ (`InformationTheory.perturbedGaussian`) under
   $X \sim \mathcal{N}(x, \sigma^2 I_d)$ satisfy $\langle u, D_\beta(X) \rangle \sim
   \mathcal{N}(\mu_D(\beta), (\beta\sigma)^2)$, exact sub-Gaussian Orlicz norm
   $\|D_\beta\|_{\psi_2} = w$, and Orlicz–Wasserstein feasibility $W_{\psi_2}(\mu, \mu'_\beta) \le
   w$.
2. Under $\mu'_\beta$, the law is Gaussian (`InformationTheory.isGaussian_perturbedGaussian`) with
   radial marginal $\mathcal{N}(\|x\| - \mu_D(\beta), (1 - \beta)^2\sigma^2)$ along $u$ and
   untouched marginals $\mathcal{N}(0, \sigma^2)$ along every unit direction orthogonal to $u$,
   yielding the exact Rényi divergence identity $R_q(\mu'_\beta \Vert \mathcal{N}(0, \sigma^2 I_d))
   = J(\beta)$ (`InformationTheory.renyiDiv_perturbedGaussian`) for $q > 1$ and $\beta \in [0, 1)$.
3. Since $J(0) = q(\|x\| - w\sqrt{\log 2})^2 / (2\sigma^2)$ and $J'(0) < 0$, for all sufficiently
   small $\beta > 0$ one has $R^{(w)}_{q,\psi_2}(\mu \Vert \nu) \le J(\beta) < J(0)$, strictly
   refuting `InformationTheory.AltschulerChewiConjectureAt` for every $q > 1$
   (`InformationTheory.not_altschulerChewiConjectureAt_of_one_lt`), witnessed explicitly on
   $\mathbb{R}^2$ (`InformationTheory.exists_fin_two_shiftedRenyiDiv_counterexample`).

## Main declarations

* `InformationTheory.radialDisplacement`, `InformationTheory.radialDisplacement_def`,
  `InformationTheory.inner_unit_radialDisplacement`, `InformationTheory.norm_radialDisplacement`.
* `InformationTheory.perturbedGaussian`, `InformationTheory.perturbedGaussian_def`,
  `InformationTheory.instIsProbabilityMeasurePerturbedGaussian`,
  `InformationTheory.map_inner_unit_radialDisplacement`,
  `InformationTheory.eOrliczNorm_radialDisplacement`,
  `InformationTheory.orliczWassersteinEDist_perturbedGaussian_le`.
* `InformationTheory.isGaussian_perturbedGaussian`,
  `InformationTheory.map_inner_unit_perturbedGaussian`,
  `InformationTheory.map_inner_orthog_perturbedGaussian`,
  `InformationTheory.map_inner_unit_orthog_perturbedGaussian`,
  `InformationTheory.renyiDiv_perturbedGaussian`.
* `InformationTheory.eventually_shiftedRenyiDiv_le_perturbedRenyiObjective_lt`,
  `InformationTheory.exists_pos_shiftedRenyiDiv_le_perturbedRenyiObjective_lt`,
  `InformationTheory.shiftedRenyiDiv_lt_of_one_lt`,
  `InformationTheory.not_altschulerChewiConjectureAt_of_one_lt`,
  `InformationTheory.altschulerChewiConjectureAt_iff_eq_one`,
  `InformationTheory.exists_fin_two_shiftedRenyiDiv_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.07842v1`):
* `\label{eq:family}` and Section 3 construction (lines 150–179):
  `InformationTheory.radialDisplacement`, `InformationTheory.inner_unit_radialDisplacement`,
  `InformationTheory.norm_radialDisplacement`, `InformationTheory.perturbedGaussian`,
  `InformationTheory.map_inner_unit_radialDisplacement`,
  `InformationTheory.eOrliczNorm_radialDisplacement`,
  `InformationTheory.orliczWassersteinEDist_perturbedGaussian_le`.
* `\label{lem:pushforward}` and `\label{eq:J}` (lines 186–199):
  `InformationTheory.isGaussian_perturbedGaussian`,
  `InformationTheory.map_inner_unit_perturbedGaussian`,
  `InformationTheory.map_inner_orthog_perturbedGaussian`,
  `InformationTheory.map_inner_unit_orthog_perturbedGaussian`,
  `InformationTheory.renyiDiv_perturbedGaussian`.
* `\label{thm:qbig}` and resolution of `\label{conj:main}` across $q \ge 1$ (lines 207–230):
  `InformationTheory.eventually_shiftedRenyiDiv_le_perturbedRenyiObjective_lt`,
  `InformationTheory.exists_pos_shiftedRenyiDiv_le_perturbedRenyiObjective_lt`,
  `InformationTheory.shiftedRenyiDiv_lt_of_one_lt`,
  `InformationTheory.not_altschulerChewiConjectureAt_of_one_lt`,
  `InformationTheory.altschulerChewiConjectureAt_iff_eq_one`,
  `InformationTheory.exists_fin_two_shiftedRenyiDiv_counterexample`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Rank-1 Gaussian perturbation family and exact Orlicz feasibility -/

section PerturbedFamily

/-- Rank-1 affine radial displacement
$D_\beta(y) = (\alpha(\|x\|, w, \sigma, \beta) + \beta \langle u, y \rangle) u$ along the unit
direction $u = \|x\|^{-1} x$ in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def radialDisplacement {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (displacementAlpha ‖x‖ w σ β + β * ⟪‖x‖⁻¹ • x, y⟫) • (‖x‖⁻¹ • x)

/-- Definitional expansion of `InformationTheory.radialDisplacement`. -/
theorem radialDisplacement_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    radialDisplacement x w σ β y =
      (displacementAlpha ‖x‖ w σ β + β * ⟪‖x‖⁻¹ • x, y⟫) • (‖x‖⁻¹ • x) := by
  rfl

private lemma norm_inv_smul_self {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']

private lemma inner_inv_smul_self {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_inv_smul_self hx, one_pow]

private lemma inner_inv_smul_right {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ⟪‖x‖⁻¹ • x, x⟫ = ‖x‖ := by
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
    inv_mul_cancel_left₀ hx_ne]

private lemma continuous_radialDisplacement {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ) :
    Continuous (radialDisplacement x w σ β) := by
  unfold radialDisplacement
  fun_prop

private lemma measurable_radialDisplacement {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ) :
    Measurable (radialDisplacement x w σ β) :=
  (continuous_radialDisplacement x w σ β).measurable

private lemma measurable_sub_radialDisplacement {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (w σ β : ℝ) : Measurable (fun y ↦ y - radialDisplacement x w σ β y) :=
  (continuous_id.sub (continuous_radialDisplacement x w σ β)).measurable

/-- Inner product of `radialDisplacement x w σ β y` with the unit radial vector `‖x‖⁻¹ • x` when
`x ≠ 0`. -/
theorem inner_unit_radialDisplacement {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (w σ β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪‖x‖⁻¹ • x, radialDisplacement x w σ β y⟫ =
      displacementAlpha ‖x‖ w σ β + β * ⟪‖x‖⁻¹ • x, y⟫ := by
  rw [radialDisplacement_def, inner_smul_right, inner_inv_smul_self hx, mul_one]

/-- Euclidean norm of `radialDisplacement x w σ β y` when `x ≠ 0`, equal to the absolute value of
its projection onto `‖x‖⁻¹ • x`. -/
theorem norm_radialDisplacement {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (w σ β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖radialDisplacement x w σ β y‖ = |⟪‖x‖⁻¹ • x, radialDisplacement x w σ β y⟫| := by
  rw [inner_unit_radialDisplacement hx, radialDisplacement_def, norm_smul, Real.norm_eq_abs,
    norm_inv_smul_self hx, mul_one]

/-- Perturbed Gaussian law $\mu'_\beta = \mathrm{law}(X - D_\beta(X))$ on
`EuclideanSpace ℝ (Fin d)` obtained by pushing forward $\mathcal{N}(x, \sigma^2 I_d)$ along
`y ↦ y - radialDisplacement x w σ β y`. -/
noncomputable def perturbedGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
    (fun y ↦ y - radialDisplacement x w σ β y)

/-- Definitional expansion of `InformationTheory.perturbedGaussian`. -/
theorem perturbedGaussian_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ) :
    perturbedGaussian x w σ β =
      (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (fun y ↦ y - radialDisplacement x w σ β y) := by
  rfl

/-- `perturbedGaussian x w σ β` is a probability measure for all parameters. -/
instance instIsProbabilityMeasurePerturbedGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (w σ β : ℝ) : IsProbabilityMeasure (perturbedGaussian x w σ β) :=
  ⟨by rw [perturbedGaussian_def,
    Measure.map_apply (measurable_sub_radialDisplacement x w σ β) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma map_inner_unit_multivariateGaussian {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) (σ : ℝ) :
    (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (fun y ↦ ⟪‖x‖⁻¹ • x, y⟫) =
      gaussianReal ‖x‖ (Real.toNNReal (σ ^ 2)) := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hlin :
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (‖x‖⁻¹ • x) =
        (σ ^ 2) • (‖x‖⁻¹ • x) := by
    simp only [map_smul, LinearMap.smul_apply]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by simp
    rw [h1, smul_comm]
  rw [TauCeti.Probability.map_inner_multivariateGaussian x (‖x‖⁻¹ • x) hS,
    inner_inv_smul_right hx]
  congr 2
  rw [hlin, inner_smul_right, inner_inv_smul_self hx, mul_one]

/-- Under $\mathcal{N}(x, \sigma^2 I_d)$ with `x ≠ 0`, the radial component
$\langle \|x\|^{-1} x, D_\beta(y) \rangle$ has univariate Gaussian law
$\mathcal{N}(\mu_D(\beta), (\beta\sigma)^2)$. -/
theorem map_inner_unit_radialDisplacement {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (w σ β : ℝ) :
    (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (fun y ↦ ⟪‖x‖⁻¹ • x, radialDisplacement x w σ β y⟫) =
      gaussianReal (displacementMean w σ β) (Real.toNNReal ((β * σ) ^ 2)) := by
  have hcomp :
      (fun y ↦ ⟪‖x‖⁻¹ • x, radialDisplacement x w σ β y⟫) =
        (fun t : ℝ ↦ displacementAlpha ‖x‖ w σ β + β * t) ∘ (fun y ↦ ⟪‖x‖⁻¹ • x, y⟫) := by
    ext y
    exact inner_unit_radialDisplacement hx w σ β y
  have hm_in : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪‖x‖⁻¹ • x, y⟫) :=
    (continuous_const.inner continuous_id').measurable
  rw [hcomp, ← Measure.map_map (by fun_prop) hm_in,
    map_inner_unit_multivariateGaussian hx σ,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · rw [displacementAlpha_def, sub_add_cancel]
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg _)]
    ring

private lemma psiOrlicz_two_abs_div (t lam : ℝ) :
    psiOrlicz 2 (|t| / lam) = Real.exp (t ^ 2 / lam ^ 2) - 1 := by
  rw [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs]

private lemma lintegral_psiOrlicz_radialDisplacement_eq_map {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (w σ β lam : ℝ) :
    (∫⁻ y, ENNReal.ofReal (psiOrlicz 2 (‖radialDisplacement x w σ β y‖ / lam))
        ∂multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ∫⁻ t : ℝ, ENNReal.ofReal (psiOrlicz 2 (|t| / lam))
        ∂gaussianReal (displacementMean w σ β) (Real.toNNReal ((β * σ) ^ 2)) := by
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (psiOrlicz 2 (|t| / lam))) := by
    simp_rw [psiOrlicz_two_abs_div _ lam]
    fun_prop
  have hm_in : Measurable (fun y ↦ ⟪‖x‖⁻¹ • x, radialDisplacement x w σ β y⟫) :=
    (continuous_const.inner (continuous_radialDisplacement x w σ β)).measurable
  rw [← map_inner_unit_radialDisplacement hx w σ β, lintegral_map hm hm_in]
  refine lintegral_congr fun y ↦ ?_
  rw [norm_radialDisplacement hx]

private lemma lintegral_psiOrlicz_radialDisplacement_div_w_eq_one {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {w σ β : ℝ} (hw : 0 < w)
    (hβ : 2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2) :
    (∫⁻ y, ENNReal.ofReal (psiOrlicz 2 (‖radialDisplacement x w σ β y‖ / w))
        ∂multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) = 1 := by
  have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw
  have hτw : 2 * (β * σ) ^ 2 < w ^ 2 := by
    calc
      2 * (β * σ) ^ 2 = 2 * β ^ 2 * σ ^ 2 := by ring
      _ ≤ (3 / 4) * w ^ 2 := hβ
      _ < w ^ 2 := by linarith
  let νD : Measure ℝ := gaussianReal (displacementMean w σ β) (Real.toNNReal ((β * σ) ^ 2))
  rw [lintegral_psiOrlicz_radialDisplacement_eq_map hx w σ β w]
  simp_rw [psiOrlicz_two_abs_div _ w]
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (t ^ 2 / w ^ 2)) νD :=
    integrable_exp_sq_div_gaussianReal (displacementMean w σ β) hτw
  have hint : Integrable (fun t : ℝ ↦ Real.exp (t ^ 2 / w ^ 2) - 1) νD :=
    hint_exp.sub (integrable_const 1)
  have hnn : ∀ᵐ t ∂νD, 0 ≤ Real.exp (t ^ 2 / w ^ 2) - 1 :=
    Filter.Eventually.of_forall fun t ↦ sub_nonneg.mpr (Real.one_le_exp (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_sub hint_exp (integrable_const 1),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  have heq2 : ∫ t : ℝ, Real.exp (t ^ 2 / w ^ 2) ∂νD = 2 := by
    rw [integral_exp_sq_div_gaussianReal_eq_two_iff (displacementMean w σ β) hτw,
      sq_displacementMean hβ, displacementMeanSq_def]
    ring_nf
  rw [heq2]
  norm_num

/-- For `x ≠ 0`, `w > 0`, `σ > 0`, and `2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2`, the rank-1
displacement `radialDisplacement x w σ β` has exact sub-Gaussian Orlicz norm
`eOrliczNorm (psiOrlicz 2) = ENNReal.ofReal w` under $\mathcal{N}(x, \sigma^2 I_d)$. -/
theorem eOrliczNorm_radialDisplacement {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    {w σ β : ℝ} (hw : 0 < w) (hσ : 0 < σ) (hβ : 2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2) :
    eOrliczNorm (psiOrlicz 2) (radialDisplacement x w σ β)
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ENNReal.ofReal w := by
  let μ := multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  rcases eq_or_ne β 0 with rfl | hβ0
  · have hconst :
        radialDisplacement x w σ 0 =
          fun _ ↦ (w * Real.sqrt (Real.log 2)) • (‖x‖⁻¹ • x) := by
      ext y i
      rw [radialDisplacement_def, displacementAlpha_def, displacementMean_zero hw.le σ, zero_mul,
        sub_zero, zero_mul, add_zero]
    have hlog2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
    rw [hconst, eOrliczNorm_psiOrlicz_two_const, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hw hlog2), norm_inv_smul_self hx, mul_one,
      mul_div_cancel_right₀ w hlog2.ne']
  · refine le_antisymm ?_ ?_
    · rw [isOrliczFunction_psiOrlicz_two.eOrliczNorm_le_ofReal_iff
        (measurable_radialDisplacement x w σ β).aestronglyMeasurable hw]
      exact (lintegral_psiOrlicz_radialDisplacement_div_w_eq_one hx hw hβ).le
    · rw [eOrliczNorm_def]
      refine le_iInf₂ fun lam hlam ↦ le_iInf fun hint ↦ ENNReal.ofReal_le_ofReal ?_
      by_contra! hlt
      let νD : Measure ℝ :=
        gaussianReal (displacementMean w σ β) (Real.toNNReal ((β * σ) ^ 2))
      let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (psiOrlicz 2 (|t| / w))
      let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (psiOrlicz 2 (|t| / lam))
      have hf1 : ∫⁻ t, f t ∂νD = 1 := by
        rw [← lintegral_psiOrlicz_radialDisplacement_eq_map hx w σ β w]
        exact lintegral_psiOrlicz_radialDisplacement_div_w_eq_one hx hw hβ
      have hg_le : ∫⁻ t, g t ∂νD ≤ 1 := by
        rwa [← lintegral_psiOrlicz_radialDisplacement_eq_map hx w σ β lam]
      have hfg_le : f ≤ᵐ[νD] g := Filter.Eventually.of_forall fun t ↦ by
        refine ENNReal.ofReal_le_ofReal (psiOrlicz_mono two_pos (by positivity) ?_)
        exact div_le_div_of_nonneg_left (abs_nonneg t) hlam hlt.le
      have hg_meas : AEMeasurable g νD := by
        have hgm : Measurable g := by
          dsimp [g]
          simp_rw [psiOrlicz_two_abs_div _ lam]
          fun_prop
        exact hgm.aemeasurable
      have hae_eq : f =ᵐ[νD] g :=
        ae_eq_of_ae_le_of_lintegral_le hfg_le (hf1.trans_lt ENNReal.one_lt_top).ne hg_meas
          (hg_le.trans_eq hf1.symm)
      have hae_zero : ∀ᵐ t ∂νD, t = 0 := by
        filter_upwards [hae_eq] with t ht
        have hψw_nn : 0 ≤ psiOrlicz 2 (|t| / w) := psiOrlicz_nonneg 2 (by positivity)
        have hψl_nn : 0 ≤ psiOrlicz 2 (|t| / lam) := psiOrlicz_nonneg 2 (by positivity)
        have hψ_eq : psiOrlicz 2 (|t| / w) = psiOrlicz 2 (|t| / lam) := by
          have := congrArg ENNReal.toReal ht
          simpa only [f, g, ENNReal.toReal_ofReal hψw_nn, ENNReal.toReal_ofReal hψl_nn] using this
        have hdiv_eq : |t| / w = |t| / lam :=
          isOrliczFunction_psiOrlicz_two.strictMonoOn.injOn
            (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hψ_eq
        by_contra ht0
        have habs : 0 < |t| := abs_pos.mpr ht0
        have hstrict : |t| / w < |t| / lam := (div_lt_div_iff_of_pos_left habs hw hlam).mpr hlt
        exact hstrict.ne hdiv_eq
      have hv_ne : Real.toNNReal ((β * σ) ^ 2) ≠ 0 :=
        (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero (mul_ne_zero hβ0 hσ.ne'))).ne'
      have hν0 : νD {0} = 0 :=
        gaussianReal_absolutelyContinuous (displacementMean w σ β) hv_ne Real.volume_singleton
      have hνc : νD ({0} : Set ℝ)ᶜ = 0 := ae_iff.mp hae_zero
      have huniv : νD Set.univ = 0 := by
        rw [← measure_add_measure_compl (MeasurableSet.singleton (0 : ℝ)), hν0, hνc, add_zero]
      rw [measure_univ] at huniv
      exact one_ne_zero huniv

/-- Under `x ≠ 0`, `w > 0`, `σ > 0`, and `2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2`, the perturbed law
`perturbedGaussian x w σ β` lies within `psiOrlicz 2`-Orlicz–Wasserstein distance `ENNReal.ofReal w`
of $\mathcal{N}(x, \sigma^2 I_d)$. -/
theorem orliczWassersteinEDist_perturbedGaussian_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) {w σ β : ℝ} (hw : 0 < w) (hσ : 0 < σ)
    (hβ : 2 * β ^ 2 * σ ^ 2 ≤ (3 / 4) * w ^ 2) :
    orliczWassersteinEDist (psiOrlicz 2)
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (perturbedGaussian x w σ β) ≤
      ENNReal.ofReal w := by
  rw [perturbedGaussian_def, ← eOrliczNorm_radialDisplacement hx hw hσ hβ]
  exact orliczWassersteinEDist_map_sub_le isOrliczFunction_psiOrlicz_two
    (continuous_fst.sub continuous_snd).measurable _ (measurable_radialDisplacement x w σ β)

end PerturbedFamily

/-! ### Gaussianity, directional marginals, and exact Rényi divergence formula -/

section PushforwardRenyi

/-- For all parameters `x`, `w`, `σ`, `β`, the perturbed measure `perturbedGaussian x w σ β` is
Gaussian. -/
theorem isGaussian_perturbedGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ) :
    IsGaussian (perturbedGaussian x w σ β) := by
  let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (β • innerSL ℝ u).smulRight u
  let c : EuclideanSpace ℝ (Fin d) := -(displacementAlpha ‖x‖ w σ β • u)
  have hfun : (fun y ↦ y - radialDisplacement x w σ β y) = (fun z ↦ z + c) ∘ L := by
    ext y i
    simp only [radialDisplacement_def, Function.comp_apply, L, c, u, FunLike.coe_sub,
      Pi.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, add_smul,
      PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply]
    ring
  rw [perturbedGaussian_def, hfun, ← Measure.map_map (measurable_add_const c) L.measurable]
  infer_instance

/-- When `x ≠ 0`, the projection of `perturbedGaussian x w σ β` onto the unit radial direction
`‖x‖⁻¹ • x` has univariate Gaussian law $\mathcal{N}(\|x\| - \mu_D(\beta), (1 - \beta)^2\sigma^2)$.
-/
theorem map_inner_unit_perturbedGaussian {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (w σ β : ℝ) :
    (perturbedGaussian x w σ β).map (fun y ↦ ⟪‖x‖⁻¹ • x, y⟫) =
      gaussianReal (‖x‖ - displacementMean w σ β) (Real.toNNReal ((1 - β) ^ 2 * σ ^ 2)) := by
  have hcomp :
      ((fun y ↦ ⟪‖x‖⁻¹ • x, y⟫) ∘ fun y ↦ y - radialDisplacement x w σ β y) =
        (fun t : ℝ ↦ -displacementAlpha ‖x‖ w σ β + (1 - β) * t) ∘ fun y ↦ ⟪‖x‖⁻¹ • x, y⟫ := by
    ext y
    simp only [Function.comp_apply, inner_sub_right, inner_unit_radialDisplacement hx]
    ring
  have hm_in : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪‖x‖⁻¹ • x, y⟫) :=
    (continuous_const.inner continuous_id').measurable
  rw [perturbedGaussian_def,
    Measure.map_map hm_in (measurable_sub_radialDisplacement x w σ β),
    hcomp, ← Measure.map_map (by fun_prop) hm_in,
    map_inner_unit_multivariateGaussian hx σ,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · rw [displacementAlpha_def]
    ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg _),
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- Along any vector `v` orthogonal to `‖x‖⁻¹ • x`, `perturbedGaussian x w σ β` has the same
directional marginal as the unperturbed law $\mathcal{N}(x, \sigma^2 I_d)$. -/
theorem map_inner_orthog_perturbedGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (w σ β : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ⟪‖x‖⁻¹ • x, v⟫ = 0) :
    (perturbedGaussian x w σ β).map (fun y ↦ ⟪v, y⟫) =
      (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun y ↦ ⟪v, y⟫) := by
  rw [perturbedGaussian_def,
    Measure.map_map (continuous_const.inner continuous_id').measurable
      (measurable_sub_radialDisplacement x w σ β)]
  congr 1
  ext y
  rw [Function.comp_apply, inner_sub_right, radialDisplacement_def, inner_smul_right,
    real_inner_comm (‖x‖⁻¹ • x) v, hv, mul_zero, sub_zero]

/-- Along any unit vector `v` orthogonal to `‖x‖⁻¹ • x`, the directional marginal of
`perturbedGaussian x w σ β` equals $\mathcal{N}(0, \sigma^2)$. -/
theorem map_inner_unit_orthog_perturbedGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (w σ β : ℝ) {v : EuclideanSpace ℝ (Fin d)} (hv_orth : ⟪‖x‖⁻¹ • x, v⟫ = 0)
    (hv_norm : ‖v‖ = 1) :
    (perturbedGaussian x w σ β).map (fun y ↦ ⟪v, y⟫) =
      gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hlin : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = (σ ^ 2) • v := by simp
  rw [map_inner_orthog_perturbedGaussian x w σ β hv_orth,
    TauCeti.Probability.map_inner_multivariateGaussian x v hS]
  congr 1
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      rw [hx_eq, inner_smul_right, real_inner_comm (‖x‖⁻¹ • x) v, hv_orth, mul_zero]
  · congr 1
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]

private lemma map_orthonormalCoord_stdGaussian {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (b.repr.toHomeomorph.toMeasurableEquiv.trans
          (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
  let e₁ := b.repr.toHomeomorph.toMeasurableEquiv
  let e₂ := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv
  have he₁ : (e₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = b.repr := rfl
  have he₂ : (e₂ : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) = WithLp.ofLp := rfl
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map e₂.measurable e₁.measurable, he₁,
    stdGaussian_map b.repr, ← map_pi_eq_stdGaussian,
    Measure.map_map e₂.measurable (by fun_prop), he₂]
  simp only [Function.comp_def, Measure.map_id']

private lemma map_orthonormalCoord_multivariateGaussian {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (b.repr.toHomeomorph.toMeasurableEquiv.trans
          (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv) =
      Measure.pi fun i : Fin d ↦ gaussianReal ⟪b i, m⟫ (Real.toNNReal (σ ^ 2)) := by
  let e := b.repr.toHomeomorph.toMeasurableEquiv.trans
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv
  have hm_eq :
      multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ m + σ • z) := by
    simpa [multivariateGaussian_zero_one] using
      (TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one m σ).symm
  let f : Fin d → ℝ → ℝ := fun i t ↦ ⟪b i, m⟫ + σ * t
  have hcomp :
      (e ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ m + σ • z) =
        (fun (w : Fin d → ℝ) i ↦ f i (w i)) ∘ e := by
    ext z i
    change b.repr (m + σ • z) i = ⟪b i, m⟫ + σ * (b.repr z i)
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
  have hf_meas : Measurable (fun (w : Fin d → ℝ) i ↦ f i (w i)) := by
    rw [measurable_pi_iff]
    intro i
    dsimp [f]
    fun_prop
  change (multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map e = _
  rw [hm_eq, Measure.map_map e.measurable (by fun_prop), hcomp,
    ← Measure.map_map hf_meas e.measurable, map_orthonormalCoord_stdGaussian b,
    Measure.pi_map_pi (f := f) (fun i ↦ by dsimp [f]; fun_prop)]
  congr 1
  funext i
  dsimp [f]
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  congr 1
  apply NNReal.coe_injective
  simp [Real.coe_toNNReal _ (sq_nonneg σ)]

/-- **Closed-form Rényi divergence along the perturbed Gaussian family**: for `x ≠ 0`, `1 < q`,
`0 < σ`, and `β ∈ [0, 1)`, the order-`q` Rényi divergence from `perturbedGaussian x w σ β` to
$\mathcal{N}(0, \sigma^2 I_d)$ equals `ENNReal.ofReal (perturbedRenyiObjective q ‖x‖ w σ β)`. -/
theorem renyiDiv_perturbedGaussian {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (w : ℝ)
    {q σ β : ℝ} (hq : 1 < q) (hσ : 0 < σ) (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    renyiDiv (ENNReal.ofReal q) (perturbedGaussian x w σ β)
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ENNReal.ofReal (perturbedRenyiObjective q ‖x‖ w σ β) := by
  have hd_pos : 0 < d := by
    by_contra! hd0
    obtain rfl : d = 0 := Nat.le_zero.mp hd0
    exact hx (Subsingleton.elim x 0)
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := norm_inv_smul_self hx
  have horth : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict fun _ : Fin d ↦ u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [Set.domRestrict_apply, hu_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hbi₀ : b i₀ = ‖x‖⁻¹ • x := hb i₀ (Set.mem_singleton i₀)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    b.repr.toHomeomorph.toMeasurableEquiv.trans
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv
  have hmap_zero :
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map e =
        Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
    simpa only [inner_zero_right] using map_orthonormalCoord_multivariateGaussian b 0 σ
  have hmap_pert :
      (perturbedGaussian x w σ β).map e =
        Measure.pi fun i : Fin d ↦
          if i = i₀ then
            gaussianReal (‖x‖ - displacementMean w σ β) (Real.toNNReal (((1 - β) * σ) ^ 2))
          else
            gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
    let f : Fin d → ℝ → ℝ := fun i t ↦
      if i = i₀ then -displacementAlpha ‖x‖ w σ β + (1 - β) * t else t
    have hcomp :
        (e ∘ fun y ↦ y - radialDisplacement x w σ β y) =
          (fun (coord : Fin d → ℝ) i ↦ f i (coord i)) ∘ e := by
      ext y i
      change b.repr (y - radialDisplacement x w σ β y) i = f i (b.repr y i)
      rw [b.repr_apply_apply, inner_sub_right, radialDisplacement_def, inner_smul_right]
      simp only [f, b.repr_apply_apply]
      by_cases hi : i = i₀
      · subst hi
        rw [ite_eq_left rfl, hbi₀, inner_inv_smul_self hx, mul_one]
        ring
      · rw [ite_eq_right hi, ← hbi₀, b.inner_eq_zero hi, mul_zero, sub_zero]
    have hg_meas : Measurable (fun (coord : Fin d → ℝ) i ↦ f i (coord i)) := by
      rw [measurable_pi_iff]
      intro i
      dsimp [f]
      split_ifs <;> fun_prop
    rw [perturbedGaussian_def,
      Measure.map_map e.measurable (measurable_sub_radialDisplacement x w σ β),
      hcomp, ← Measure.map_map hg_meas e.measurable,
      map_orthonormalCoord_multivariateGaussian b x σ,
      Measure.pi_map_pi (f := f) (fun i ↦ by dsimp [f]; split_ifs <;> fun_prop)]
    congr 1
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp only [f, ↓reduceIte, hbi₀]
      rw [inner_inv_smul_right hx, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · rw [displacementAlpha_def]
        ring
      · apply NNReal.coe_injective
        simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg _)]
        ring
    · have hx_orth : ⟪b i, x⟫ = 0 := by
        have hx_eq : x = ‖x‖ • b i₀ := by
          rw [hbi₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
        rw [hx_eq, inner_smul_right, b.inner_eq_zero hi, mul_zero]
      have hf_id : f i = id := by
        ext t
        simp [f, hi]
      rw [hf_id, hx_orth, Measure.map_id, ite_eq_right hi]
  let μ_coord : Fin d → Measure ℝ := fun i ↦
    if i = i₀ then
      gaussianReal (‖x‖ - displacementMean w σ β) (Real.toNNReal (((1 - β) * σ) ^ 2))
    else
      gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hprob_coord : ∀ i : Fin d, IsProbabilityMeasure (μ_coord i) := fun i ↦ by
    dsimp [μ_coord]
    split_ifs <;> infer_instance
  rw [← renyiDiv_map_measurableEquiv (ENNReal.ofReal q) e, hmap_pert, hmap_zero,
    renyiDiv_pi μ_coord _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq)).ne',
    Finset.sum_eq_single i₀]
  · dsimp [μ_coord]
    have hσ₁ : 0 < (1 - β) * σ := mul_pos (sub_pos.mpr hβ.2) hσ
    have hσq_eq : (1 - q) * ((1 - β) * σ) ^ 2 + q * σ ^ 2 = perturbedSigmaSq q σ β := by
      rw [perturbedSigmaSq_def]
      ring
    have hσq_pos : 0 < (1 - q) * ((1 - β) * σ) ^ 2 + q * σ ^ 2 := by
      rw [hσq_eq]
      exact perturbedSigmaSq_pos_of_mem_Ico hq hσ hβ
    rw [renyiDiv_gaussianReal_stdDev_of_pos (‖x‖ - displacementMean w σ β) 0 hσ₁ hσ hq hσq_pos,
      sub_zero, hσq_eq, perturbedRenyiObjective_def]
  · intro i _ hi
    dsimp [μ_coord]
    rw [ite_eq_right hi, renyiDiv_self]
  · intro hi₀
    exact (hi₀ (Finset.mem_univ i₀)).elim

end PushforwardRenyi

/-! ### Strict failure of the shifted Rényi divergence conjecture for $q > 1$ -/

section Counterexample

/-- Whenever `1 < q`, `0 < w`, `0 < σ`, and `w * √(log 2) < ‖x‖`, for all sufficiently small
`β > 0` the `psiOrlicz 2`-shifted Rényi divergence is bounded above by
`ENNReal.ofReal (perturbedRenyiObjective q ‖x‖ w σ β)` while
`perturbedRenyiObjective q ‖x‖ w σ β < q * (‖x‖ - w * √(log 2)) ^ 2 / (2 * σ ^ 2)`. -/
theorem eventually_shiftedRenyiDiv_le_perturbedRenyiObjective_lt {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {q w σ : ℝ} (hq : 1 < q) (hw : 0 < w) (hσ : 0 < σ)
    (hsm : w * Real.sqrt (Real.log 2) < ‖x‖) :
    ∀ᶠ β in nhdsWithin 0 (Set.Ioi 0),
      shiftedRenyiDiv (ENNReal.ofReal q) (psiOrlicz 2) w
          (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
        ENNReal.ofReal (perturbedRenyiObjective q ‖x‖ w σ β) ∧
      perturbedRenyiObjective q ‖x‖ w σ β <
        q * (‖x‖ - w * Real.sqrt (Real.log 2)) ^ 2 / (2 * σ ^ 2) := by
  have hlog2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  have hx : x ≠ 0 := norm_pos_iff.mp ((mul_pos hw hlog2).trans hsm)
  have hcont_bud : ContinuousAt (fun β : ℝ ↦ 2 * β ^ 2 * σ ^ 2) 0 := by fun_prop
  have hbud_zero : 2 * (0 : ℝ) ^ 2 * σ ^ 2 < (3 / 4) * w ^ 2 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    positivity
  have hev_bud : ∀ᶠ β in nhdsWithin 0 (Set.Ioi 0), 2 * β ^ 2 * σ ^ 2 < (3 / 4) * w ^ 2 :=
    nhdsWithin_le_nhds (hcont_bud.eventually (gt_mem_nhds hbud_zero))
  have hev_lt1 : ∀ᶠ (β : ℝ) in nhdsWithin 0 (Set.Ioi 0), β < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hev_lt1, hev_bud,
    eventually_perturbedRenyiObjective_lt hq hw hσ hsm] with β hβ_pos hβ_lt1 hβ_bud hJ_lt
  have hβ_Ico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hβ_pos, hβ_lt1⟩
  have hfeas := orliczWassersteinEDist_perturbedGaussian_le hx hw hσ hβ_bud.le
  refine ⟨?_, hJ_lt⟩
  exact (shiftedRenyiDiv_le hfeas).trans_eq (renyiDiv_perturbedGaussian hx w hq hσ hβ_Ico)

/-- Explicit open-interval form of
`eventually_shiftedRenyiDiv_le_perturbedRenyiObjective_lt`: there exists `β₀ > 0` such that every
`β ∈ (0, β₀)` witnesses both feasibility of `perturbedRenyiObjective q ‖x‖ w σ β` and strict
improvement over the deterministic mean-shrinkage divergence. -/
theorem exists_pos_shiftedRenyiDiv_le_perturbedRenyiObjective_lt {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {q w σ : ℝ} (hq : 1 < q) (hw : 0 < w) (hσ : 0 < σ)
    (hsm : w * Real.sqrt (Real.log 2) < ‖x‖) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo (0 : ℝ) β₀,
      shiftedRenyiDiv (ENNReal.ofReal q) (psiOrlicz 2) w
          (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
        ENNReal.ofReal (perturbedRenyiObjective q ‖x‖ w σ β) ∧
      perturbedRenyiObjective q ‖x‖ w σ β <
        q * (‖x‖ - w * Real.sqrt (Real.log 2)) ^ 2 / (2 * σ ^ 2) := by
  obtain ⟨β₀, hβ₀, hβ⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_shiftedRenyiDiv_le_perturbedRenyiObjective_lt (x := x) hq hw hσ hsm)
  refine ⟨β₀, hβ₀, fun β hβ_mem ↦ hβ ⟨?_, hβ_mem.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ_mem.1]
  exact hβ_mem.2

/-- **Strict failure of the conjectured shifted Rényi divergence value for $q > 1$**: whenever
`1 < q`, `0 < w`, `0 < σ`, and `w * √(log 2) < ‖x‖`, the `psiOrlicz 2`-shifted Rényi divergence
between $\mathcal{N}(x, \sigma^2 I_d)$ and $\mathcal{N}(0, \sigma^2 I_d)$ is strictly smaller than
`ENNReal.ofReal (q * (max 0 (‖x‖ - w * √(log 2))) ^ 2 / (2 * σ ^ 2))`. -/
theorem shiftedRenyiDiv_lt_of_one_lt {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {q w σ : ℝ}
    (hq : 1 < q) (hw : 0 < w) (hσ : 0 < σ) (hsm : w * Real.sqrt (Real.log 2) < ‖x‖) :
    shiftedRenyiDiv (ENNReal.ofReal q) (psiOrlicz 2) w
        (multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) <
      ENNReal.ofReal (q * (max 0 (‖x‖ - w * Real.sqrt (Real.log 2))) ^ 2 / (2 * σ ^ 2)) := by
  obtain ⟨β₀, hβ₀, hβ⟩ :=
    exists_pos_shiftedRenyiDiv_le_perturbedRenyiObjective_lt (x := x) hq hw hσ hsm
  have hmem : β₀ / 2 ∈ Set.Ioo (0 : ℝ) β₀ := ⟨half_pos hβ₀, half_lt_self hβ₀⟩
  obtain ⟨hle, hlt⟩ := hβ (β₀ / 2) hmem
  have hsub_pos : 0 < ‖x‖ - w * Real.sqrt (Real.log 2) := sub_pos.mpr hsm
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hrhs_pos : 0 < q * (‖x‖ - w * Real.sqrt (Real.log 2)) ^ 2 / (2 * σ ^ 2) := by positivity
  rw [max_eq_right hsub_pos.le]
  exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hlt)

private lemma sqrt_log_two_lt_two : Real.sqrt (Real.log 2) < 2 := by
  have h2_lt_exp4 : (2 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlog2_lt_4 : Real.log 2 < 4 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr h2_lt_exp4
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  calc
    Real.sqrt (Real.log 2) < Real.sqrt 4 :=
      Real.sqrt_lt_sqrt (Real.log_nonneg one_le_two) hlog2_lt_4
    _ = 2 := hsqrt4

/-- **Refutation of the Altschuler–Chewi shifted Rényi divergence conjecture for every $q > 1$**:
`AltschulerChewiConjectureAt q` is false whenever `1 < q`. -/
theorem not_altschulerChewiConjectureAt_of_one_lt {q : ℝ} (hq : 1 < q) :
    ¬ AltschulerChewiConjectureAt q := by
  intro hconj
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
  have hx_norm : ‖x‖ = 2 := by
    simp [x]
  have hsm : (1 : ℝ) * Real.sqrt (Real.log 2) < ‖x‖ := by
    rw [one_mul, hx_norm]
    exact sqrt_log_two_lt_two
  have heq := altschulerChewiConjectureAt_iff.mp hconj 2 x (σ := 1) (w := 1) zero_lt_one zero_le_one
  exact (shiftedRenyiDiv_lt_of_one_lt (x := x) hq zero_lt_one zero_lt_one hsm).ne heq

/-- Complete characterization across orders $q \ge 1$: `AltschulerChewiConjectureAt q` holds if and
only if $q = 1$. -/
theorem altschulerChewiConjectureAt_iff_eq_one {q : ℝ} (hq : 1 ≤ q) :
    AltschulerChewiConjectureAt q ↔ q = 1 :=
  ⟨fun hc ↦ (hq.eq_or_lt.resolve_right fun hlt ↦
      not_altschulerChewiConjectureAt_of_one_lt hlt hc).symm,
    fun h1 ↦ h1 ▸ altschulerChewiConjectureAt_one⟩

/-- Concrete two-dimensional counterexample at Rényi order $q = 2$, unit shift budget $w = 1$, and
unit variance $\sigma = 1$: there exists $x \in \mathbb{R}^2$ in the nondegenerate regime
$0 < \sqrt{\log 2} < \|x\|$ whose `psiOrlicz 2`-shifted Rényi divergence strictly beats the
deterministic mean-shrinkage bound $2(\|x\| - \sqrt{\log 2})^2 / 2$. -/
theorem exists_fin_two_shiftedRenyiDiv_counterexample :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      0 < Real.sqrt (Real.log 2) ∧
      Real.sqrt (Real.log 2) < ‖x‖ ∧
      shiftedRenyiDiv 2 (psiOrlicz 2) 1 (multivariateGaussian x 1) (multivariateGaussian 0 1) <
        ENNReal.ofReal (2 * (‖x‖ - Real.sqrt (Real.log 2)) ^ 2 / 2) := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
  have hx_norm : ‖x‖ = 2 := by
    simp [x]
  have hlog2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  have hlt : Real.sqrt (Real.log 2) < ‖x‖ := by
    rw [hx_norm]
    exact sqrt_log_two_lt_two
  refine ⟨x, hlog2, hlt, ?_⟩
  have hmain := shiftedRenyiDiv_lt_of_one_lt (x := x) (q := 2) (w := 1) (σ := 1)
    one_lt_two zero_lt_one zero_lt_one (by simpa only [one_mul] using hlt)
  have hmax : max 0 (‖x‖ - 1 * Real.sqrt (Real.log 2)) = ‖x‖ - Real.sqrt (Real.log 2) := by
    rw [one_mul]
    exact max_eq_right (sub_nonneg.mpr hlt.le)
  simpa only [ENNReal.ofReal_ofNat, one_pow, one_smul, hmax, mul_one] using hmain

end Counterexample

end InformationTheory

end
