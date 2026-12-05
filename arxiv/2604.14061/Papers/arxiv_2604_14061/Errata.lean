module

public import Papers.arxiv_2604_14061.IncrementalPhi
public import Papers.arxiv_2604_14061.OptimalTransport

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.LowDimension
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Sign Coupling and Disproof of Literal Theorem 2 Formulas

In `ISIT2026.tex` (`arXiv:2604.14061v1`), Theorem 2 (`\label{thm2}`,
lines 318–327) prints at line 320
$$\phi_{\mathrm{lit}}(\mu, \alpha) := \inf_{\sigma > 0}
  \left\{ i_\mu(\sigma^2) + \frac{\sigma^2}{\alpha^2} \right\}$$
and states at line 337 the tensorization identity
$$\phi_{\mathrm{lit}}(\mu_1 \times \mu_2, \alpha) =
  \phi_{\mathrm{lit}}(\mu_1, \alpha) + \phi_{\mathrm{lit}}(\mu_2, \alpha),$$
whereas Definition 2 (line 267) parameterizes $i_\mu(\sigma)$ by the distortion radius $\sigma$ and
the proof of Theorem 2 (lines 634–666) applies Lemma 4 to
$y(\sigma) = \sqrt{R \wedge i_\mu(\sigma)}$, yielding `incrementalPhi`
($\phi(\mu, \alpha) = \inf_{\sigma > 0}\{i_\mu(\sigma) + \sigma^2 / \alpha^2\}$).

This module constructs the deterministic Gaussian sign coupling `signCoupling` on
`E₁ = EuclideanSpace ℝ (Fin 1)` and proves three genuine-carrier counterexamples showing that under
`literalIncrementalPhi`:

1. **Failure of the literal upper bound (eq. (325))**: for every $K > 0$, there exist a probability
   measure $\mu$ on $\mathbb{R}^1$ with finite second moment and $\beta > 0$ such that
   $K \int_{\beta / K}^\infty \phi_{\mathrm{lit}}(\mu, \alpha)\,d\alpha <
   {\sf f}(\gamma_1, \mu, \beta)$ (`not_infoRegularizedOT_le_literalIncrementalPhi_integral`).
2. **Failure of the literal lower bound (eq. (323))**: for every $c > 0$, there exist a probability
   measure $\mu$ on $\mathbb{R}^1$ with finite second moment and $\beta > 0$ such that
   ${\sf f}(\gamma_1, \mu, \beta) < \frac{c}{4} \int_{4\beta / c}^\infty
   \phi_{\mathrm{lit}}(\mu, \alpha)\,d\alpha$
   (`not_literalIncrementalPhi_integral_le_infoRegularizedOT`).
3. **Failure of literal Euclidean tensorization (line 337)**: for $\mu =
   \mathrm{symmTwoPointMeasure}\ e_0$ on `EuclideanSpace ℝ (Fin 1)` and its Euclidean
   $\ell^2$-product `l2ProdMeasure μ μ` on `WithLp 2 (E₁ × E₁)` at $\alpha = 10$,
   $\phi_{\mathrm{lit}}(\mu \otimes_2 \mu, 10) \le 1 / 50 < 3 / 125 \le
   \phi_{\mathrm{lit}}(\mu, 10) + \phi_{\mathrm{lit}}(\mu, 10)$
   (`literalIncrementalPhi_l2ProdMeasure_ne_add`).

## Main declarations

* `Papers.«arxiv-2604.14061».signCoupling`,
  `Papers.«arxiv-2604.14061».isCoupling_signCoupling`,
  `Papers.«arxiv-2604.14061».mutualInfo_signCoupling_le`,
  `Papers.«arxiv-2604.14061».integral_inner_signCoupling_single`
* `Papers.«arxiv-2604.14061».not_infoRegularizedOT_le_literalIncrementalPhi_integral`
* `Papers.«arxiv-2604.14061».not_literalIncrementalPhi_integral_le_infoRegularizedOT`
* `Papers.«arxiv-2604.14061».literalIncrementalPhi_l2ProdMeasure_ne_add`

## Source correspondence

* `ISIT2026.tex`:
  - Theorem 2 (`\label{thm2}`, lines 318–327, eqs. (320), (323), (325)):
    `not_infoRegularizedOT_le_literalIncrementalPhi_integral`,
    `not_literalIncrementalPhi_integral_le_infoRegularizedOT`.
  - Tensorization remark (lines 332–337): `literalIncrementalPhi_l2ProdMeasure_ne_add`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_14061

section Counterexamples

/-- Ambient 1-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
abbrev E₁ : Type := EuclideanSpace ℝ (Fin 1)

/-- Sign indicator on `E₁`: `true` if `0 < y 0` and `false` if `y 0 ≤ 0`. -/
def signBool (y : E₁) : Bool :=
  decide (0 < y 0)

/-- Definitional unfolding of `signBool`. -/
theorem signBool_def (y : E₁) : signBool y = decide (0 < y 0) := by
  rfl

private lemma measurable_signBool : Measurable signBool := by
  refine measurable_to_bool ?_
  have hmeas_eval : Measurable (fun y : E₁ ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable
  have : signBool ⁻¹' {true} = (fun y : E₁ ↦ y 0) ⁻¹' Set.Ioi 0 := by
    ext y; simp [signBool_def]
  rw [this]; exact measurableSet_Ioi.preimage hmeas_eval

private lemma measurePreserving_eval_zero_stdGaussian :
    MeasurePreserving (fun y : E₁ ↦ y 0) (ProbabilityTheory.stdGaussian E₁)
      (ProbabilityTheory.gaussianReal 0 1) := by
  have h := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : E₁)) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one (i := 0)
  simpa using h

private lemma map_signBool_stdGaussian :
    (ProbabilityTheory.stdGaussian E₁).map signBool = uniformBoolMeasure := by
  have : IsProbabilityMeasure ((ProbabilityTheory.stdGaussian E₁).map signBool) :=
    ⟨by rw [Measure.map_apply measurable_signBool MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hfalse_real : ((ProbabilityTheory.stdGaussian E₁).map signBool).real {false} = 1 / 2 := by
    have hpre : signBool ⁻¹' {false} = (fun y : E₁ ↦ y 0) ⁻¹' Set.Iic 0 := by
      ext y; simp [signBool_def]
    rw [map_measureReal_apply measurable_signBool (measurableSet_singleton false), hpre,
      ← map_measureReal_apply measurePreserving_eval_zero_stdGaussian.measurable measurableSet_Iic,
      measurePreserving_eval_zero_stdGaussian.map_eq, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have htrue_real : ((ProbabilityTheory.stdGaussian E₁).map signBool).real {true} = 1 / 2 := by
    have hcompl : ({true} : Set Bool) = {false}ᶜ := by ext b; cases b <;> simp
    rw [hcompl, measureReal_compl (measurableSet_singleton false), probReal_univ, hfalse_real]
    norm_num
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  cases b
  · rw [← ofReal_measureReal (measure_ne_top _ {false}), hfalse_real,
      uniformBoolMeasure_singleton false]
  · rw [← ofReal_measureReal (measure_ne_top _ {true}), htrue_real,
      uniformBoolMeasure_singleton true]

/-- The deterministic sign coupling between `ProbabilityTheory.stdGaussian E₁` and
`symmTwoPointMeasure v` on `E₁ = EuclideanSpace ℝ (Fin 1)`. -/
def signCoupling (v : E₁) : Measure (E₁ × E₁) :=
  (ProbabilityTheory.stdGaussian E₁).map (fun y : E₁ ↦ (y, twoPointMap v (signBool y)))

/-- Definitional unfolding of `signCoupling`. -/
theorem signCoupling_def (v : E₁) :
    signCoupling v =
      (ProbabilityTheory.stdGaussian E₁).map (fun y : E₁ ↦ (y, twoPointMap v (signBool y))) := by
  rfl

/-- `signCoupling v` is a coupling of `ProbabilityTheory.stdGaussian E₁` and
`symmTwoPointMeasure v`. -/
theorem isCoupling_signCoupling (v : E₁) :
    TauCeti.IsCoupling (signCoupling v) (ProbabilityTheory.stdGaussian E₁)
      (symmTwoPointMeasure v) := by
  have hg : Measurable (twoPointMap v) := Measurable.of_discrete
  have hm : Measurable (fun y : E₁ ↦ (y, twoPointMap v (signBool y))) :=
    measurable_id.prodMk (hg.comp measurable_signBool)
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, signCoupling_def, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.snd, signCoupling_def, Measure.map_map measurable_snd hm]
    change (ProbabilityTheory.stdGaussian E₁).map (twoPointMap v ∘ signBool) =
      symmTwoPointMeasure v
    rw [← Measure.map_map hg measurable_signBool,
      map_signBool_stdGaussian, ← symmTwoPointMeasure_eq_map]

/-- The mutual information of `signCoupling v` is at most `ENNReal.ofReal (Real.log 2)`. -/
theorem mutualInfo_signCoupling_le (v : E₁) :
    InformationTheory.mutualInfo (signCoupling v) ≤ ENNReal.ofReal (Real.log 2) := by
  let γ₁ : Measure E₁ := ProbabilityTheory.stdGaussian E₁
  let ν_flip : Measure (Bool × E₁) := γ₁.map (fun y : E₁ ↦ (signBool y, y))
  have hflip_meas : Measurable (fun y : E₁ ↦ (signBool y, y)) :=
    measurable_signBool.prodMk measurable_id
  have : IsProbabilityMeasure ν_flip :=
    ⟨by rw [Measure.map_apply hflip_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hflip_fst : ν_flip.fst = uniformBoolMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst hflip_meas]
    exact map_signBool_stdGaussian
  have hflip_snd : ν_flip.snd = γ₁ := by
    rw [Measure.snd, Measure.map_map measurable_snd hflip_meas]
    exact Measure.map_id
  let κ : Kernel Bool E₁ := ν_flip.condKernel
  have hdis : uniformBoolMeasure ⊗ₘ κ = ν_flip := by
    simpa [hflip_fst] using Measure.disintegrate ν_flip κ
  have hκ_β₀ : κ ∘ₘ uniformBoolMeasure = γ₁ := by
    rw [← Measure.snd_compProd, hdis, hflip_snd]
  let M₀ : Kernel (Bool × Bool) (E₁ × Bool) := κ ∥ₖ Kernel.id
  have hM₀_prod : M₀ ∘ₘ (uniformBoolMeasure.prod uniformBoolMeasure) =
      γ₁.prod uniformBoolMeasure := by
    rw [← Measure.prod_comp_left, hκ_β₀]
  have hM₀_diag : M₀ ∘ₘ uniformBoolMeasure.diagonalCoupling =
      γ₁.map (fun y : E₁ ↦ (y, signBool y)) := by
    have hdiag_copy : uniformBoolMeasure.diagonalCoupling =
        Kernel.copy Bool ∘ₘ uniformBoolMeasure := by
      rw [Kernel.copy, Measure.deterministic_comp_eq_map]
      exact uniformBoolMeasure.measurePreserving_diagonal.map_eq.symm
    have h1 : M₀ ∘ₘ uniformBoolMeasure.diagonalCoupling =
        (κ ×ₖ Kernel.id) ∘ₘ uniformBoolMeasure := by
      rw [hdiag_copy, Measure.comp_assoc, Kernel.parallelComp_comp_copy]
    have h2 : (uniformBoolMeasure ⊗ₘ κ).map Prod.swap =
        (κ ×ₖ Kernel.id) ∘ₘ uniformBoolMeasure := by
      rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ measurable_swap,
        Kernel.map_prod_swap]
    have h3 : ν_flip.map Prod.swap = γ₁.map (fun y : E₁ ↦ (y, signBool y)) := by
      rw [Measure.map_map measurable_swap hflip_meas]
      rfl
    rw [h1, ← h2, hdis, h3]
  have hg : Measurable (twoPointMap v) := Measurable.of_discrete
  have hpair_meas : Measurable (fun y : E₁ ↦ (y, signBool y)) :=
    measurable_id.prodMk measurable_signBool
  have hsign_map :
      (γ₁.map (fun y : E₁ ↦ (y, signBool y))).map (Prod.map id (twoPointMap v)) =
        signCoupling v := by
    rw [signCoupling_def, Measure.map_map (measurable_id.prodMap hg) hpair_meas]
    rfl
  have hprod_map :
      (γ₁.prod uniformBoolMeasure).map (Prod.map id (twoPointMap v)) =
        γ₁.prod (symmTwoPointMeasure v) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id,
      ← symmTwoPointMeasure_eq_map]
  rw [InformationTheory.mutualInfo_def, (isCoupling_signCoupling v).fst_eq,
    (isCoupling_signCoupling v).snd_eq, ← hsign_map, ← hprod_map]
  refine (InformationTheory.klDiv_map_le _ _ (measurable_id.prodMap hg)).trans ?_
  rw [← hM₀_diag, ← hM₀_prod, ← klDiv_diagonalCoupling_uniformBool]
  exact InformationTheory.klDiv_comp_right_le
    uniformBoolMeasure.diagonalCoupling (uniformBoolMeasure.prod uniformBoolMeasure) M₀

/-- The expected inner product under `signCoupling (EuclideanSpace.single 0 r)` equals
`r * √(2 / π)`. -/
theorem integral_inner_signCoupling_single (r : ℝ) :
    ∫ p : E₁ × E₁, ⟪p.1, p.2⟫ ∂signCoupling (EuclideanSpace.single 0 r) =
      r * Real.sqrt (2 / π) := by
  let v_r : E₁ := EuclideanSpace.single 0 r
  have hg : Measurable (twoPointMap v_r) := Measurable.of_discrete
  have hm : Measurable (fun y : E₁ ↦ (y, twoPointMap v_r (signBool y))) :=
    measurable_id.prodMk (hg.comp measurable_signBool)
  have hint : Integrable (fun p : E₁ × E₁ ↦ ⟪p.1, p.2⟫) (signCoupling v_r) :=
    integrable_inner_of_isCoupling (isCoupling_signCoupling v_r)
      integrable_norm_sq_stdGaussian (integrable_norm_sq_symmTwoPointMeasure v_r)
  rw [signCoupling_def, integral_map hm.aemeasurable hint.aestronglyMeasurable]
  have hpoint : (fun y : E₁ ↦ ⟪y, twoPointMap v_r (signBool y)⟫) =
      fun y : E₁ ↦ r * |y 0| := by
    funext y
    by_cases hy : 0 < y 0
    · have hs : signBool y = true := by rw [signBool_def]; exact decide_eq_true hy
      rw [hs, twoPointMap_true, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
        abs_of_pos hy]
    · have hs : signBool y = false := by rw [signBool_def]; exact decide_eq_false hy
      have hle : y 0 ≤ 0 := not_lt.mp hy
      rw [hs, twoPointMap_false, inner_neg_right, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, abs_of_nonpos hle]
      ring
  rw [hpoint, integral_const_mul]
  have habs : ∫ y : E₁, |y 0| ∂ProbabilityTheory.stdGaussian E₁ = Real.sqrt (2 / π) := by
    have hmap := measurePreserving_eval_zero_stdGaussian.map_eq
    have hmeas := measurePreserving_eval_zero_stdGaussian.measurable
    have hint_abs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
    have h1 := integral_map hmeas.aemeasurable (hmap ▸ hint_abs.aestronglyMeasurable)
    rw [hmap] at h1
    rw [← h1, TauCeti.Probability.integral_abs_gaussianReal 1]
    simp
  rw [habs]

/-- Lower bound on `infoRegularizedOT (stdGaussian E₁) (symmTwoPointMeasure (single 0 r)) β` via
the Gaussian sign coupling. -/
theorem le_infoRegularizedOT_stdGaussian_symmTwoPointMeasure_single (r : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) :
    r * Real.sqrt (2 / π) - β * Real.log 2 ≤
      infoRegularizedOT (ProbabilityTheory.stdGaussian E₁)
        (symmTwoPointMeasure (EuclideanSpace.single 0 r)) β := by
  let v_r : E₁ := EuclideanSpace.single 0 r
  have hmem : signCoupling v_r ∈
      admissibleInfoCouplings (ProbabilityTheory.stdGaussian E₁) (symmTwoPointMeasure v_r)
        (Real.log 2) :=
    mem_admissibleInfoCouplings_iff.mpr
      ⟨isCoupling_signCoupling v_r, mutualInfo_signCoupling_le v_r⟩
  have hw := le_infoConstrainedOT_of_mem hmem integrable_norm_sq_stdGaussian
    (integrable_norm_sq_symmTwoPointMeasure v_r)
  rw [integral_inner_signCoupling_single r] at hw
  have hf := le_infoRegularizedOT_of_pos integrable_norm_sq_stdGaussian
    (integrable_norm_sq_symmTwoPointMeasure v_r) hβ (Real.log_pos one_lt_two)
  linarith

/-- **Counterexample to the literal Theorem 2 upper bound (eq. (325))**: for every constant
`K > 0`, there exist a probability measure `μ` on `EuclideanSpace ℝ (Fin 1)` with finite second
moment and a regularization parameter `β > 0` such that
`K * ∫ α in Set.Ioi (β / K), literalIncrementalPhi μ α < infoRegularizedOT (stdGaussian E₁) μ β`. -/
theorem not_infoRegularizedOT_le_literalIncrementalPhi_integral :
    ∀ K : ℝ, 0 < K →
      ¬ ∀ (μ : Measure E₁) [IsProbabilityMeasure μ],
        Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ →
        ∀ β : ℝ, 0 < β →
          infoRegularizedOT (ProbabilityTheory.stdGaussian E₁) μ β ≤
            K * ∫ α in Set.Ioi (β / K), literalIncrementalPhi μ α := by
  intro K hK hall
  let m₁ : ℝ := Real.sqrt (2 / π)
  have hm₁_pos : 0 < m₁ := Real.sqrt_pos.mpr (div_pos two_pos pi_pos)
  let β : ℝ := 2 * K ^ 2 * Real.sqrt 2 / m₁
  have hβ_pos : 0 < β := div_pos (by positivity) hm₁_pos
  let r : ℝ := (2 * β * Real.log 2 + 2) / m₁
  have hr_pos : 0 < r := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let v_r : E₁ := EuclideanSpace.single 0 r
  have hnorm_vr : ‖v_r‖ = r := by
    rw [PiLp.norm_single, Real.norm_of_nonneg hr_pos.le]
  have hhall := hall (symmTwoPointMeasure v_r)
    (integrable_norm_sq_symmTwoPointMeasure v_r) β hβ_pos
  have hlower := le_infoRegularizedOT_stdGaussian_symmTwoPointMeasure_single r hβ_pos.le
  have hupper := setIntegral_Ioi_literalIncrementalPhi_symmTwoPointMeasure_le v_r
    (div_pos hβ_pos hK)
  rw [hnorm_vr] at hupper
  have hK_upper :
      K * ∫ α in Set.Ioi (β / K), literalIncrementalPhi (symmTwoPointMeasure v_r) α ≤
        m₁ * r / 2 := by
    refine (mul_le_mul_of_nonneg_left hupper hK.le).trans_eq ?_
    dsimp only [β]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hK.ne', hm₁_pos.ne', hsqrt2]
  have hm₁_r : m₁ * r = 2 * β * Real.log 2 + 2 := mul_div_cancel₀ _ hm₁_pos.ne'
  change r * m₁ - β * Real.log 2 ≤ _ at hlower
  linarith

private lemma integral_norm_sq_stdGaussian_E₁ :
    ∫ y : E₁, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E₁ = 1 := by
  have hnorm : (fun y : E₁ ↦ ‖y‖ ^ 2) = fun y : E₁ ↦ (y 0) ^ 2 := by
    funext y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sq_sqrt (sq_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have hmap := measurePreserving_eval_zero_stdGaussian.map_eq
  have hmeas := measurePreserving_eval_zero_stdGaussian.measurable
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have h1 := integral_map hmeas.aemeasurable (hmap ▸ hint_sq.aestronglyMeasurable)
  rw [hmap] at h1
  rw [hnorm, ← h1, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  norm_num

/-- For `r > 0`, rescaled Cauchy–Schwarz / AM–GM bounds `infoRegularizedOT (stdGaussian E₁)
(symmTwoPointMeasure (single 0 r)) β` above by `r` for all `β ≥ 0`. -/
theorem infoRegularizedOT_stdGaussian_symmTwoPointMeasure_single_le {r : ℝ} (hr : 0 < r)
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (ProbabilityTheory.stdGaussian E₁)
      (symmTwoPointMeasure (EuclideanSpace.single 0 r)) β ≤ r := by
  let γ₁ : Measure E₁ := ProbabilityTheory.stdGaussian E₁
  let v_r : E₁ := EuclideanSpace.single 0 r
  have hnorm_vr : ‖v_r‖ = r := by
    rw [PiLp.norm_single, Real.norm_of_nonneg hr.le]
  have hpoint : ∀ y z : E₁, ⟪y, z⟫ ≤ (r * ‖y‖ ^ 2 + r⁻¹ * ‖z‖ ^ 2) / 2 := fun y z ↦ by
    have h0 : 0 ≤ ‖r • y - z‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, mul_pow,
      real_inner_smul_left] at h0
    have hdiv := div_le_div_of_nonneg_right h0 (by positivity : 0 ≤ 2 * r)
    rw [zero_div] at hdiv
    have hcalc : (r ^ 2 * ‖y‖ ^ 2 - 2 * (r * ⟪y, z⟫) + ‖z‖ ^ 2) / (2 * r) =
        (r * ‖y‖ ^ 2 + r⁻¹ * ‖z‖ ^ 2) / 2 - ⟪y, z⟫ := by
      field_simp [hr.ne']
      ring
    linarith
  have hcoupl_le : ∀ {ρ : Measure (E₁ × E₁)},
      TauCeti.IsCoupling ρ γ₁ (symmTwoPointMeasure v_r) →
        ∫ p : E₁ × E₁, ⟪p.1, p.2⟫ ∂ρ ≤ r := fun {ρ} hρ ↦ by
    have hint := integrable_inner_of_isCoupling hρ integrable_norm_sq_stdGaussian
      (integrable_norm_sq_symmTwoPointMeasure v_r)
    have hfst : Integrable (fun p : E₁ × E₁ ↦ ‖p.1‖ ^ 2) ρ :=
      hρ.integrable_comp_fst integrable_norm_sq_stdGaussian
    have hsnd : Integrable (fun p : E₁ × E₁ ↦ ‖p.2‖ ^ 2) ρ :=
      hρ.integrable_comp_snd (integrable_norm_sq_symmTwoPointMeasure v_r)
    calc ∫ p : E₁ × E₁, ⟪p.1, p.2⟫ ∂ρ
        ≤ ∫ p : E₁ × E₁, (r * ‖p.1‖ ^ 2 + r⁻¹ * ‖p.2‖ ^ 2) / 2 ∂ρ :=
          integral_mono hint (((hfst.const_mul r).add (hsnd.const_mul r⁻¹)).div_const 2)
            fun p ↦ hpoint p.1 p.2
      _ = (r * (∫ y : E₁, ‖y‖ ^ 2 ∂γ₁) +
            r⁻¹ * (∫ z : E₁, ‖z‖ ^ 2 ∂symmTwoPointMeasure v_r)) / 2 := by
          rw [integral_div, integral_add (hfst.const_mul r) (hsnd.const_mul r⁻¹),
            integral_const_mul, integral_const_mul,
            hρ.integral_comp_fst integrable_norm_sq_stdGaussian.aestronglyMeasurable,
            hρ.integral_comp_snd (integrable_norm_sq_symmTwoPointMeasure v_r).aestronglyMeasurable]
      _ = r := by
          rw [integral_norm_sq_stdGaussian_E₁, integral_norm_sq_symmTwoPointMeasure, hnorm_vr]
          field_simp [hr.ne']
          ring
  have hw_le : ∀ R : ℝ, infoConstrainedOT γ₁ (symmTwoPointMeasure v_r) R ≤ r := fun R ↦ by
    rw [infoConstrainedOT_def]
    refine csSup_le
      (Set.Nonempty.image _ ⟨γ₁.prod (symmTwoPointMeasure v_r),
        prod_mem_admissibleInfoCouplings γ₁ (symmTwoPointMeasure v_r) R⟩) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hcoupl_le (mem_admissibleInfoCouplings_iff.mp hρ).1
  rw [infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
  rintro _ ⟨R, hR, rfl⟩
  have hR_pos : 0 < R := hR
  have h1 := hw_le R
  have h2 : 0 ≤ β * R := mul_nonneg hβ hR_pos.le
  linarith

/-- **Counterexample to the literal Theorem 2 lower bound (eq. (323))**: for every constant
`c > 0`, there exist a probability measure `μ` on `EuclideanSpace ℝ (Fin 1)` with finite second
moment and a regularization parameter `β > 0` such that
`infoRegularizedOT (stdGaussian E₁) μ β <
(c / 4) * ∫ α in Set.Ioi (4 * β / c), literalIncrementalPhi μ α`. -/
theorem not_literalIncrementalPhi_integral_le_infoRegularizedOT :
    ∀ c : ℝ, 0 < c →
      ¬ ∀ (μ : Measure E₁) [IsProbabilityMeasure μ],
        Integrable (fun z : E₁ ↦ ‖z‖ ^ 2) μ →
        ∀ β : ℝ, 0 < β →
          (c / 4) * ∫ α in Set.Ioi (4 * β / c), literalIncrementalPhi μ α ≤
            infoRegularizedOT (ProbabilityTheory.stdGaussian E₁) μ β := by
  intro c hc hall
  let s : ℝ := (49 / 10000 : ℝ) * c
  have hs_pos : 0 < s := by positivity
  let r : ℝ := s ^ 2
  have hr_pos : 0 < r := sq_pos_of_pos hs_pos
  let β : ℝ := c * s / 4
  have hβ_pos : 0 < β := by positivity
  let v_r : E₁ := EuclideanSpace.single 0 r
  have hnorm_vr : ‖v_r‖ = r := by
    rw [PiLp.norm_single, Real.norm_of_nonneg hr_pos.le]
  have hvr_ne : v_r ≠ 0 := by
    intro h0
    have : ‖v_r‖ = 0 := by simp [h0]
    linarith
  have hhall := hall (symmTwoPointMeasure v_r)
    (integrable_norm_sq_symmTwoPointMeasure v_r) β hβ_pos
  have hf_le : infoRegularizedOT (ProbabilityTheory.stdGaussian E₁)
      (symmTwoPointMeasure v_r) β ≤ r :=
    infoRegularizedOT_stdGaussian_symmTwoPointMeasure_single_le hr_pos hβ_pos.le
  have hthresh : 4 * β / c = s := by dsimp [β]; field_simp [hc.ne']
  rw [hthresh] at hhall
  have hint := integrableOn_Ioi_literalIncrementalPhi_symmTwoPointMeasure v_r hs_pos
  have hsub_Ioc : Set.Ioc s (2 * s) ⊆ Set.Ioi s := fun α hα ↦ hα.1
  have hint_Ioc : IntegrableOn (literalIncrementalPhi (symmTwoPointMeasure v_r))
      (Set.Ioc s (2 * s)) := hint.mono_set hsub_Ioc
  have hphi_ge_on : ∀ α ∈ Set.Ioc s (2 * s),
      (49 / 1250 : ℝ) ≤ literalIncrementalPhi (symmTwoPointMeasure v_r) α := by
    intro α hα
    refine le_trans ?_ (le_literalIncrementalPhi_symmTwoPointMeasure hvr_ne α)
    rw [le_min_iff, hnorm_vr]
    refine ⟨le_rfl, ?_⟩
    have hα_pos : 0 < α := hs_pos.trans hα.1
    have hα_sq : α ^ 2 ≤ 4 * r := by
      calc α ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hα_pos.le hα.2 2
        _ = 4 * r := by dsimp [r]; ring
    rw [le_div_iff₀ (sq_pos_of_pos hα_pos)]
    calc (49 / 1250 : ℝ) * α ^ 2
        ≤ (49 / 1250 : ℝ) * (4 * r) := by gcongr
      _ ≤ (6 / 5 : ℝ) * r := by linarith
  have hint_lower :
      (49 / 1250 : ℝ) * s ≤
        ∫ α in Set.Ioi s, literalIncrementalPhi (symmTwoPointMeasure v_r) α := by
    calc (49 / 1250 : ℝ) * s
        = ∫ _α in Set.Ioc s (2 * s), (49 / 1250 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          ring
      _ ≤ ∫ α in Set.Ioc s (2 * s), literalIncrementalPhi (symmTwoPointMeasure v_r) α :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint_Ioc measurableSet_Ioc hphi_ge_on
      _ ≤ ∫ α in Set.Ioi s, literalIncrementalPhi (symmTwoPointMeasure v_r) α :=
          setIntegral_mono_set hint (ae_of_all _ fun _ ↦ literalIncrementalPhi_nonneg _ _)
            hsub_Ioc.eventuallySubset
  have hstrict : r < (c / 4) * ((49 / 1250 : ℝ) * s) := by
    have hdiff : (c / 4) * ((49 / 1250 : ℝ) * s) - r = (49 / 10000 : ℝ) ^ 2 * c ^ 2 := by
      dsimp only [r, s]; ring
    have hc2 : 0 < (49 / 10000 : ℝ) ^ 2 * c ^ 2 := by positivity
    linarith
  have hle_total : (c / 4) * ((49 / 1250 : ℝ) * s) ≤ r := by
    calc (c / 4) * ((49 / 1250 : ℝ) * s)
        ≤ (c / 4) * ∫ α in Set.Ioi s, literalIncrementalPhi (symmTwoPointMeasure v_r) α :=
          mul_le_mul_of_nonneg_left hint_lower (by positivity)
      _ ≤ infoRegularizedOT (ProbabilityTheory.stdGaussian E₁) (symmTwoPointMeasure v_r) β :=
          hhall
      _ ≤ r := hf_le
  linarith

/-- **Counterexample to the literal Euclidean tensorization identity (line 337)**: for
`μ = symmTwoPointMeasure (EuclideanSpace.single 0 1)` on `E₁ = EuclideanSpace ℝ (Fin 1)` and its
Euclidean $\ell^2$-product `l2ProdMeasure μ μ` on `WithLp 2 (E₁ × E₁)` at `α = 10`,
`literalIncrementalPhi (l2ProdMeasure μ μ) 10 <
literalIncrementalPhi μ 10 + literalIncrementalPhi μ 10`, and in particular
`literalIncrementalPhi (l2ProdMeasure μ μ) 10 ≠
literalIncrementalPhi μ 10 + literalIncrementalPhi μ 10`. -/
theorem literalIncrementalPhi_l2ProdMeasure_ne_add :
    let μ : Measure E₁ := symmTwoPointMeasure (EuclideanSpace.single 0 1)
    literalIncrementalPhi (l2ProdMeasure μ μ) 10 ≠
      literalIncrementalPhi μ 10 + literalIncrementalPhi μ 10 := by
  intro μ
  let e₀ : E₁ := EuclideanSpace.single 0 1
  have hμ_eq : μ = symmTwoPointMeasure e₀ := rfl
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have : ‖e₀‖ = 0 := by simp [h0]
    linarith
  have hsingle_ge : (3 / 250 : ℝ) ≤ literalIncrementalPhi μ 10 := by
    have h := le_literalIncrementalPhi_symmTwoPointMeasure he₀_ne 10
    rw [hnorm_e₀] at h
    exact (by norm_num : (3 / 250 : ℝ) ≤ min (49 / 1250) ((6 / 5 : ℝ) * 1 / 10 ^ 2)).trans h
  let μ₂ : Measure (WithLp 2 (E₁ × E₁)) := l2ProdMeasure μ μ
  have hint_norm_μ₂ : Integrable (fun z : WithLp 2 (E₁ × E₁) ↦ ‖z‖ ^ 2) μ₂ :=
    integrable_norm_sq_l2ProdMeasure (integrable_norm_sq_symmTwoPointMeasure e₀)
      (integrable_norm_sq_symmTwoPointMeasure e₀)
  have _ : SecondCountableTopology (WithLp 2 (E₁ × E₁)) :=
    (Homeomorph.mk (WithLp.equiv 2 (E₁ × E₁))
      (WithLp.prod_continuous_ofLp 2 E₁ E₁)
      (WithLp.prod_continuous_toLp 2 E₁ E₁)).secondCountableTopology
  let f₁ : WithLp 2 (E₁ × E₁) → E₁ := fun z ↦ (WithLp.ofLp z).1
  let f₂ : WithLp 2 (E₁ × E₁) → E₁ := fun z ↦ (WithLp.ofLp z).2
  have hf₁_meas : Measurable f₁ := measurable_fst.comp (WithLp.measurable_ofLp 2 (E₁ × E₁))
  have hf₂_meas : Measurable f₂ := measurable_snd.comp (WithLp.measurable_ofLp 2 (E₁ × E₁))
  have hmap_f₁ : μ₂.map f₁ = μ := by
    change (l2ProdMeasure μ μ).map (Prod.fst ∘ WithLp.ofLp) = μ
    rw [← Measure.map_map measurable_fst (WithLp.measurable_ofLp 2 (E₁ × E₁)),
      map_ofLp_l2ProdMeasure]
    exact (TauCeti.isCoupling_prod μ μ).fst_eq
  have hmap_f₂ : μ₂.map f₂ = μ := by
    change (l2ProdMeasure μ μ).map (Prod.snd ∘ WithLp.ofLp) = μ
    rw [← Measure.map_map measurable_snd (WithLp.measurable_ofLp 2 (E₁ × E₁)),
      map_ofLp_l2ProdMeasure]
    exact (TauCeti.isCoupling_prod μ μ).snd_eq
  have hmap_prod₁ : (μ₂.prod μ₂).map (Prod.map f₁ f₁) = μ.prod μ := by
    rw [← Measure.map_prod_map _ _ hf₁_meas hf₁_meas, hmap_f₁]
  have hmap_prod₂ : (μ₂.prod μ₂).map (Prod.map f₂ f₂) = μ.prod μ := by
    rw [← Measure.map_prod_map _ _ hf₂_meas hf₂_meas, hmap_f₂]
  have hcoupl2 := TauCeti.isCoupling_prod μ₂ μ₂
  have hint_dist2 := integrable_dist_sq_of_isCoupling hcoupl2 hint_norm_μ₂ hint_norm_μ₂
  have hint_d₁ : Integrable (fun p : E₁ × E₁ ↦ dist p.1 p.2 ^ 2) (μ.prod μ) :=
    integrable_dist_sq_of_isCoupling (TauCeti.isCoupling_prod μ μ)
      (integrable_norm_sq_symmTwoPointMeasure e₀) (integrable_norm_sq_symmTwoPointMeasure e₀)
  have hint_pull₁ : Integrable (fun q : WithLp 2 (E₁ × E₁) × WithLp 2 (E₁ × E₁) ↦
      dist (f₁ q.1) (f₁ q.2) ^ 2) (μ₂.prod μ₂) :=
    (integrable_map_measure ((continuous_fst.dist continuous_snd).pow 2).aestronglyMeasurable
      (hf₁_meas.prodMap hf₁_meas).aemeasurable).mp (hmap_prod₁.symm ▸ hint_d₁)
  have hint_pull₂ : Integrable (fun q : WithLp 2 (E₁ × E₁) × WithLp 2 (E₁ × E₁) ↦
      dist (f₂ q.1) (f₂ q.2) ^ 2) (μ₂.prod μ₂) :=
    (integrable_map_measure ((continuous_fst.dist continuous_snd).pow 2).aestronglyMeasurable
      (hf₂_meas.prodMap hf₂_meas).aemeasurable).mp (hmap_prod₂.symm ▸ hint_d₁)
  have hpt_dist : (fun q : WithLp 2 (E₁ × E₁) × WithLp 2 (E₁ × E₁) ↦ dist q.1 q.2 ^ 2) =
      fun q ↦ dist (f₁ q.1) (f₁ q.2) ^ 2 + dist (f₂ q.1) (f₂ q.2) ^ 2 := by
    funext q
    rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
    simp [f₁, f₂, dist_eq_norm]
  have hdist_eq : ∫ q, dist q.1 q.2 ^ 2 ∂(μ₂.prod μ₂) = 4 := by
    rw [hpt_dist, integral_add hint_pull₁ hint_pull₂]
    have hi₁ : ∫ q, dist (f₁ q.1) (f₁ q.2) ^ 2 ∂(μ₂.prod μ₂) =
        ∫ p : E₁ × E₁, dist p.1 p.2 ^ 2 ∂(μ.prod μ) := by
      have h := integral_map (hf₁_meas.prodMap hf₁_meas).aemeasurable
        (hmap_prod₁ ▸ hint_d₁.aestronglyMeasurable)
      rw [hmap_prod₁] at h
      exact h.symm
    have hi₂ : ∫ q, dist (f₂ q.1) (f₂ q.2) ^ 2 ∂(μ₂.prod μ₂) =
        ∫ p : E₁ × E₁, dist p.1 p.2 ^ 2 ∂(μ.prod μ) := by
      have h := integral_map (hf₂_meas.prodMap hf₂_meas).aemeasurable
        (hmap_prod₂ ▸ hint_d₁.aestronglyMeasurable)
      rw [hmap_prod₂] at h
      exact h.symm
    rw [hi₁, hi₂, hμ_eq, integral_dist_sq_prod_symmTwoPointMeasure, hnorm_e₀]
    norm_num
  have hprod_mem : μ₂.prod μ₂ ∈ selfCouplingsWithin μ₂ 2 :=
    mem_selfCouplingsWithin_iff.mpr ⟨hcoupl2, hint_dist2, by rw [hdist_eq]; norm_num⟩
  have hrd_prod : selfRateDistortion μ₂ 2 = 0 := by
    rw [selfRateDistortion_def]
    have h0 : ennrealSelfRateDistortion μ₂ 2 = 0 :=
      le_antisymm ((ennrealSelfRateDistortion_le_of_mem hprod_mem).trans
        (by simp [InformationTheory.mutualInfo_prod])) bot_le
    rw [h0, ENNReal.toReal_zero]
  have hprod_le : literalIncrementalPhi μ₂ 10 ≤ 1 / 50 := by
    have h := literalIncrementalPhi_le_of_pos μ₂ 10 (Real.sqrt_pos.mpr two_pos)
    rw [Real.sq_sqrt zero_le_two, hrd_prod, zero_add] at h
    exact h.trans (by norm_num)
  linarith

end Counterexamples

end Papers.arxiv_2604_14061

end
